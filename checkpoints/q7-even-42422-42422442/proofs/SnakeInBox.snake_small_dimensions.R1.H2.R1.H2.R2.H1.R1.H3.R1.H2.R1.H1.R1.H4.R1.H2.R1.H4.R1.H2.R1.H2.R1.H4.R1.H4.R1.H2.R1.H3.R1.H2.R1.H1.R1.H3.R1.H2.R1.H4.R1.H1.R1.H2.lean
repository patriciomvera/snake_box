import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 8560090984400371990570) (lf 57349)) (node (lf 22542605918217) (lf 8265042148516679974936) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527527676485877768) (lf 9372062982216054931510) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 8560081958509419560968) (lf 7315742763) (lf 7315742763))) (node (node (lf 92919001325701) (lf 954852741401444376) (lf 7674728344649111994430) (lf 92919001325701)) (node (lf 33538124849165) (lf 1117005965339246620) (lf 33538124849165) (lf 33538124849165)) (node (lf 1745107) (lf 1044951121154342920) (lf 1745107) (lf 1745107)) (node (lf 16712114405) (lf 747674507715854348) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 1008900885470511148) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 139649252048936) (lf 135802505322663) (lf 135802505322663)) (node (lf 761883) (lf 1004393987374891044) (lf 761883) (lf 761883)) (node (lf 8523817057) (lf 8707628892800135020558) (lf 8523817057) (lf 8523817057))) (node (node (lf 1302559) (lf 1117009268907638868) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 9150512896649229615148) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 129756532932664) (lf 1925283) (lf 1925283)) (node (lf 3309867) (lf 8560036937906308562980) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3260777) (lf 9002866885365735079978) (lf 1335435)) (node (lf 57727649128457) (lf 954849988058529820) (lf 57727649128457) (lf 57727649128457)) (node (lf 647243) (lf 9150593969139103825978) (lf 647243) (lf 647243)) (node (lf 15906726061) (lf 7674728314962298044424) (lf 15906726061) (lf 15906726061))) (node (node (lf 13624254603) (lf 105564055535644) (lf 13624254603) (lf 13624254603)) (node (lf 1062946280693907596) (lf 7379472335485979164702) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9003002017000365523092) (lf 116007872462860) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 792710503989641228) (lf 16712130743) (lf 16712130743))) (node (node (lf 1677910035) (lf 14228414548) (lf 1677910035) (lf 1677910035)) (node (lf 11511056563710617518104) (lf 8265042157312772997160) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056395) (lf 1062972118612672548) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 747678906030800916) (lf 3350935) (lf 3350935))) (node (node (lf 106113677910169) (lf 86871619387416) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738356260913) (lf 105565599039546) (lf 35738356260913) (lf 35738356260913)) (node (lf 15906709733) (lf 1071972722542493758) (lf 15906709733) (lf 15906709733)) (node (lf 3326265) (lf 8707664933691781955620) (lf 3326265) (lf 3326265)))) (node (node (node (lf 13221568645) (lf 3342709) (lf 1044931877553012784) (lf 13221568645)) (node (lf 1044931881915957384) (lf 837764092583575580) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 61028331806735) (lf 8265096218100487585864) (lf 61028331806735) (lf 61028331806735)) (node (lf 1144045712696983758) (lf 6272559594774731063308) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 94567463469188) (lf 819744752982736926) (lf 94567463469188) (lf 94567463469188)) (node (lf 11289920815357227327522) (lf 8264961087021922041886) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1827015) (lf 1004392886386851854) (lf 1827015) (lf 1827015)) (node (lf 136905708437720) (lf 1044912086343680012) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10330573011789929414664) (lf 1008906383028650038) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124557991190806554) (lf 113261241024556) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 950357389318963242) (lf 1040479) (lf 1040479)) (node (lf 3408153) (lf 91270202982438) (lf 3408153) (lf 3408153))) (node (node (lf 1466531) (lf 7084324427007554584600) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 136352864600136) (lf 565315) (lf 565315)) (node (lf 16040927463) (lf 7674476113383164837896) (lf 16040927463) (lf 16040927463)) (node (lf 3195205) (lf 9003056033251550101540) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3277185) (lf 130849266171960) (lf 13355786375)) (node (lf 26941055131685) (lf 1116992771199516700) (lf 26941055131685) (lf 26941055131685)) (node (lf 663631) (lf 950340894362599432) (lf 663631) (lf 663631)) (node (lf 129757943038128) (lf 1044923083876270092) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3288457229) (lf 878307491728326696) (lf 3288457229) (lf 3288457229)) (node (lf 134152365310100) (lf 9150539910550412492830) (lf 134152365310100) (lf 134152365310100)) (node (lf 5973286937) (lf 950367283447365652) (lf 5973286937) (lf 5973286937)) (node (lf 16443613405) (lf 7674728317161321299980) (lf 16443613405) (lf 16443613405))) (node (node (lf 1946378259) (lf 954870336271843392) (lf 1946378259) (lf 1946378259)) (node (lf 1423172670715281452) (lf 8264979109117012951084) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942181) (lf 122607358148656) (lf 942181) (lf 942181)) (node (lf 3522847) (lf 127554087092280) (lf 3522847) (lf 3522847))) (node (node (lf 10846928731713944436742) (lf 7379517368183718068248) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 5302198343) (lf 9371783759039157452854) (lf 5302198343) (lf 5302198343)) (node (lf 16712016103) (lf 738665109706276872) (lf 16712016103) (lf 16712016103)) (node (lf 3359055) (lf 1044926379994873894) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 155659) (lf 3440993) (lf 882798990016839722) (lf 155659)) (node (lf 57727649128487) (lf 9371873814539030609944) (lf 57727649128487) (lf 57727649128487)) (node (lf 114912455598217) (lf 8265006138411358617658) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846266603) (lf 936823494652919816) (lf 16846266603) (lf 16846266603))) (node (node (lf 900803497552822404) (lf 1116982327987077144) (lf 8707908152260916215888) (lf 900803497552822404)) (node (lf 97318390292645) (lf 1144037459110920220) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 1004380791624548364) (lf 1744981) (lf 1744981)) (node (lf 16712114389) (lf 6494019602851450667020) (lf 16712114389) (lf 16712114389))) (node (node (lf 15944596496389) (lf 1144008874291871788) (lf 15944596496389) (lf 15944596496389)) (node (lf 1107986125593821334) (lf 7084387486198430908456) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 104576584825608356753915930) (lf 1004399484933111844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 211114689232960) (lf 855761998687174670) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 10551960982613777367054) (lf 1144037463741677664) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911309471) (lf 9371900847131911159852) (lf 105015911309471) (lf 105015911309471)) (node (lf 8929278100447367282850) (lf 122608297689148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3244337) (lf 765702100633337892) (lf 3244337) (lf 3244337)))) (node (node (node (lf 7158066364012550996100) (lf 3195245) (lf 9003074050948594499626) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 11274616860) (lf 128104447402149) (lf 128104447402149)) (node (lf 5033730061) (lf 8265042170506912530496) (lf 5033730061) (lf 5033730061)) (node (lf 1957999) (lf 9002947931467330224136) (lf 1957999) (lf 1957999))) (node (node (lf 11476885643) (lf 116559171977244) (lf 11476885643) (lf 11476885643)) (node (lf 35737416605737) (lf 9150359766565317345310) (lf 35737416605737) (lf 35737416605737)) (node (lf 729111) (lf 1004407179904008204) (lf 729111) (lf 729111)) (node (lf 17114783927) (lf 7674638245168773726220) (lf 17114783927) (lf 17114783927))) (node (node (lf 3691175943) (lf 16644333688) (lf 3691175943) (lf 3691175943)) (node (lf 94300641436780481776779288) (lf 8265069178910537269288) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1810525) (lf 116009617260582) (lf 1810525) (lf 1810525)) (node (lf 3358987) (lf 7010528441314304147476) (lf 3358987) (lf 3358987))) (node (node (lf 105563922088088) (lf 9150296712871999160344) (lf 105563922088088) (lf 105563922088088)) (node (lf 4362592305) (lf 123157785346106) (lf 4362592305) (lf 4362592305)) (node (lf 16443613413) (lf 1098994321514725456) (lf 16443613413) (lf 16443613413)) (node (lf 3178813) (lf 1098968476816965668) (lf 3178813) (lf 3178813)))) (node (node (node (lf 11074183301) (lf 3449251) (lf 7674728336952530599984) (lf 11074183301)) (node (lf 10994736881380184383522) (lf 12214255644) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100949364644900102929432590) (lf 9372062992111659581512) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040927441) (lf 7010429357724455305228) (lf 16040927441) (lf 16040927441))) (node (node (lf 5301723147) (lf 878307491057238046) (lf 5301723147) (lf 5301723147)) (node (lf 16308953267) (lf 8264979101420431556638) (lf 16308953267) (lf 16308953267)) (node (lf 1630359) (lf 116008006680590) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 855760899175579660) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028832560971784) (lf 1144021519950659638) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 138001528610987) (lf 139649520484396) (lf 138001528610987) (lf 138001528610987)) (node (lf 2089183) (lf 122606955495466) (lf 2089183) (lf 2089183)) (node (lf 3522841) (lf 792727003643379754) (lf 3522841) (lf 3522841))) (node (node (lf 88255274378863047984037892) (lf 9150359763266782461976) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663171) (lf 136353267253326) (lf 1663171) (lf 1663171)) (node (lf 16040911015) (lf 639585917903945736) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 6567833615037838524454) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 107212584484888) (lf 1062953972912341052) (lf 1122313)) (node (lf 33538124898341) (lf 1116994970222805020) (lf 33538124898341) (lf 33538124898341)) (node (lf 6510223433) (lf 950350789967396872) (lf 6510223433) (lf 6510223433)) (node (lf 16443662515) (lf 6272631652368769122316) (lf 16443662515) (lf 16443662515))) (node (node (lf 5436219407) (lf 13087637548) (lf 5436219407) (lf 5436219407)) (node (lf 34638441930803) (lf 9372062969021915398174) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 1098994317488193556) (lf 16711885013) (lf 16711885013)) (node (lf 16779149532) (lf 8707908114877520871436) (lf 16779149532) (lf 16779149532))) (node (node (lf 10671579275) (lf 1116999922857476160) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 7600923344060025405484) (lf 35738356244535) (lf 35738356244535)) (node (lf 942187) (lf 116010422566962) (lf 942187) (lf 942187)) (node (lf 3260709) (lf 107762877497404) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912192639614982) (lf 7084387477402337886232) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15503843527) (lf 7600959378354602573878) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 747672308692598792) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539279) (lf 7674728331454972461094) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3539297) (lf 882798990016872490) (lf 1204357)) (node (lf 31339370061861) (lf 9150593950447406153752) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906121) (lf 8265042167208377647162) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943819) (lf 882780298319200264) (lf 16040943819) (lf 16040943819))) (node (node (lf 900812294652502148) (lf 94568939094044) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 130303739125925) (lf 7084306415907579953182) (lf 130303739125925) (lf 130303739125925)) (node (lf 102762974726248130400632852) (lf 950349690724188172) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023543) (lf 7010528436916257636364) (lf 2023543) (lf 2023543))) (node (node (lf 10182981044251920580612) (lf 13087719478) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 66524816023607) (lf 9371783751342576058408) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056413) (lf 122606552842276) (lf 2056413) (lf 2056413)) (node (lf 3162371) (lf 1062927584633257998) (lf 3162371) (lf 3162371))) (node (node (lf 88521357582479) (lf 10200776728) (lf 88521357582479) (lf 88521357582479)) (node (lf 864796144299327646) (lf 102266795671606) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7047258181) (lf 127558314950716) (lf 7047258181) (lf 7047258181)) (node (lf 3227955) (lf 8781415881189735350308) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 96761050234928) (lf 1409392645)) (node (lf 97318121808009) (lf 900812289282998300) (lf 97318121808009) (lf 97318121808009)) (node (lf 6241689613) (lf 8265069192104676802624) (lf 6241689613) (lf 6241689613)) (node (lf 1648378493627318350) (lf 6493893502061884063756) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 3020136461) (lf 136350381572124) (lf 3020136461) (lf 3020136461)) (node (lf 1369129474381414440) (lf 105563719991326) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1777875) (lf 1004417075508805644) (lf 1777875) (lf 1777875)) (node (lf 8121131113) (lf 9002803818478277361676) (lf 8121131113) (lf 8121131113))) (node (node (lf 12282175639) (lf 17046683715) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399019) (lf 9371900844932887904296) (lf 34638710399019) (lf 34638710399019)) (node (lf 761941) (lf 950367284655325222) (lf 761941) (lf 761941)) (node (lf 3457297) (lf 81367887446036) (lf 3457297) (lf 3457297))) (node (node (lf 123158188531864) (lf 7379454317788934766616) (lf 123158188531864) (lf 123158188531864)) (node (lf 4362543153) (lf 113262583201856) (lf 4362543153) (lf 4362543153)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813)) (node (lf 3326269) (lf 1044925280483246116) (lf 3326269) (lf 3326269)))) (node (node (node (lf 1006706695) (lf 3416479) (lf 1044932977064640562) (lf 1006706695)) (node (lf 102815948431499) (lf 13825064988) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297862) (lf 9150593983432754987092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906709681) (lf 765699906978791436) (lf 15906709681) (lf 15906709681))) (node (node (lf 113810124955787) (lf 1008895937332641822) (lf 113810124955787) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 8265006123018195828766) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6510288981) (lf 1044957718626762766) (lf 6510288981) (lf 6510288981)) (node (lf 2056427) (lf 1062926485121630220) (lf 2056427) (lf 2056427))) (node (node (lf 119307817394313) (lf 954870335869190202) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998013082) (lf 7600878308063751618604) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123709890896033) (lf 1044951123436044330) (lf 123709890896033) (lf 123709890896033)) (node (lf 3473693) (lf 1062942981286101034) (lf 3473693) (lf 3473693))) (node (node (lf 11342749829) (lf 105563317338136) (lf 11342749829) (lf 11342749829)) (node (lf 5704818693) (lf 139652204838996) (lf 5704818693) (lf 5704818693)) (node (lf 1908841) (lf 87970057486344) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 8560081975002093977638) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2751668233) (lf 774708756306296856) (lf 1062957271447273532) (lf 2751668233)) (node (lf 59927477723179) (lf 954868679756480540) (lf 59927477723179) (lf 59927477723179)) (node (lf 123709085573321) (lf 950357387037261832) (lf 123709085573321) (lf 123709085573321)) (node (lf 1675405039932162148) (lf 738667308729532428) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 5436219401) (lf 878304193461829676) (lf 5436219401) (lf 5436219401)) (node (lf 34638307680295) (lf 100066832859176) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 122607358967856) (lf 15101272217) (lf 15101272217)) (node (lf 8523833455) (lf 6493992582353198022670) (lf 8523833455) (lf 8523833455))) (node (node (lf 837756402512576650) (lf 1008916280780783688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823350956087) (lf 9371810775139363586092) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925349) (lf 1071972721737187378) (lf 1925349) (lf 1925349)) (node (lf 3211559) (lf 130852622024764) (lf 3211559) (lf 3211559))) (node (node (lf 819747502366670982) (lf 9150422813661565763608) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535120453701) (lf 9371846809433940754486) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899561) (lf 6494019600652427411464) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473749) (lf 792726996932493354) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 1071950177185005610) (lf 1204359)) (node (lf 57728185999397) (lf 774706000279355420) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262138234951729288) (lf 9150512904345811009594) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1071931485487333384) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 80396297311661228071944203) (lf 100066497314844) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 130304007577741) (lf 94568603549726) (lf 130304007577741) (lf 130304007577741)) (node (lf 9003002018649834406084) (lf 1004399483322499084) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523800631) (lf 8707628891700623392780) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295441557) (lf 12886237248) (lf 14295441557) (lf 14295441557)) (node (lf 35737953443865) (lf 8265006128515753967656) (lf 35737953443865) (lf 35737953443865)) (node (lf 1826971) (lf 1004417077119418404) (lf 1826971) (lf 1826971)) (node (lf 3252619) (lf 765699907515662356) (lf 3252619) (lf 3252619))) (node (node (lf 8191210140627843104918) (lf 1008889885857382424) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1144019871287656606) (lf 116560447045686) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7315693605) (lf 130856849883196) (lf 7315693605) (lf 7315693605)) (node (lf 3211577) (lf 8560081973902582349860) (lf 3211577) (lf 3211577)))) (node (node (node (lf 4630814725) (lf 3178869) (lf 1098975073886732336) (lf 4630814725)) (node (lf 792726454291169416) (lf 1116985074618007580) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12249124497688330010636) (lf 9371900858127027437632) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 16040943823) (lf 7674485122781442850828) (lf 16040943823) (lf 16040943823))) (node (node (lf 94567463469188) (lf 774708756708950046) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953460905) (lf 139648580960286) (lf 12953460905) (lf 12953460905)) (node (lf 1777815) (lf 1071979316256817164) (lf 1777815) (lf 1777815)) (node (lf 113643491687329514818043960) (lf 8707664920497642422284) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6715326495144419672198) (lf 878307492667850806) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 67624059232307) (lf 100067101294636) (lf 67624059232307) (lf 67624059232307)) (node (lf 1843421) (lf 1071972720931880998) (lf 1843421) (lf 1843421)) (node (lf 3227925) (lf 90170691354660) (lf 3227925) (lf 3227925))) (node (node (lf 417827) (lf 9371702677753190219800) (lf 417827) (lf 417827)) (node (lf 12953567392) (lf 139650862661696) (lf 12953567392) (lf 12953567392)) (node (lf 7047274535) (lf 630578718380752904) (lf 7047274535) (lf 7047274535)) (node (lf 3440961) (lf 8707718976887310499876) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 107756703416376) (lf 4765048839)) (node (lf 1053936882281627786) (lf 17046683676) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092016033906830) (lf 630578720192692232) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 130857723297968) (lf 87970325954572) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 113260302033034) (lf 1144003926154002462) (lf 113260302033034) (lf 113260302033034)) (node (lf 16443023509) (lf 9371846796239801221150) (lf 16443023509) (lf 16443023509)) (node (lf 6510288969) (lf 950357387842568212) (lf 6510288969) (lf 6510288969)) (node (lf 17114816699) (lf 7674701295563557027852) (lf 17114816699) (lf 17114816699))) (node (node (lf 972865490711134344) (lf 1116999922454822970) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738222026781) (lf 9371765739143089799212) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976714698912) (lf 1071972721200316458) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3408159) (lf 855780696961564720) (lf 3408159) (lf 3408159))) (node (node (lf 8412490009117514285188) (lf 123155503644696) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026930679425286276) (lf 7600896327959819272246) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13282128667113555558440) (lf 1062937482117349384) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3440973) (lf 1044926379994841126) (lf 3440973) (lf 3440973)))) (node (node (node (lf 79791760605869319544422404) (lf 878304192119652376) (lf 1071984262045827132) (lf 79791760605869319544422404)) (node (lf 59926672416805) (lf 1008916274136809500) (lf 59926672416805) (lf 59926672416805)) (node (lf 123159329751240) (lf 122604673794056) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712114419) (lf 8707601870102859120652) (lf 16712114419) (lf 16712114419))) (node (node (lf 1225023082331209736) (lf 954857684640038947) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 105015642841255) (lf 113260972589096) (lf 105015642841255) (lf 105015642841255)) (node (lf 9150593986187708924056) (lf 14966587452) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1148555360443547838) (lf 747675607495917582) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 10478164980977407000588) (lf 1144024269602144328) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 9150485875051465343020) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 116011630624824) (lf 1990887) (lf 1990887)) (node (lf 3326247) (lf 6272640672762163413028) (lf 3326247) (lf 3326247))) (node (node (lf 1035927981061849222) (lf 8265006119719660945432) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874249) (lf 9150539923744552026166) (lf 57729796874249) (lf 57729796874249)) (node (lf 136904835670185) (lf 9002776794681489833992) (lf 136904835670185) (lf 136904835670185)) (node (lf 3473751) (lf 8560081977201117233194) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 8707664936990316838954) (lf 90117)) (node (lf 57727112241189) (lf 9371846792941266337816) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485861384) (lf 7379562422871689527354) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 801715504489578504) (lf 7449960491) (lf 7449960491))) (node (node (lf 110511187370117) (lf 954870333587488792) (lf 8560172060188781084734) (lf 110511187370117)) (node (lf 59927477723173) (lf 1008922871206674460) (lf 59927477723173) (lf 59927477723173)) (node (lf 1728707) (lf 1044957718224109576) (lf 1728707) (lf 1728707)) (node (lf 16712114389) (lf 747674507984289804) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 1008913530458210348) (lf 1220629) (lf 1220629)) (node (lf 855784546461073558) (lf 7379517376979811090472) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 680011) (lf 950352990869733412) (lf 680011) (lf 680011)) (node (lf 8523817025) (lf 792711603769704462) (lf 8523817025) (lf 8523817025))) (node (node (lf 10551960965571011592206) (lf 1144030864524427348) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691372703) (lf 9371873825534146887724) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990851) (lf 130856044576824) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 6494019616045590200356) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3309929) (lf 8781532978078582079530) (lf 1597579)) (node (lf 57728185999369) (lf 1008893184392282140) (lf 57728185999369) (lf 57728185999369)) (node (lf 15772278987) (lf 9371954898024021098554) (lf 15772278987) (lf 15772278987)) (node (lf 1941733) (lf 8560226073697495678984) (lf 1941733) (lf 1941733))) (node (node (lf 10403045515) (lf 107215269134364) (lf 10403045515) (lf 10403045515)) (node (lf 1062944631225090188) (lf 7600833264370896437278) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729171) (lf 76972189777932) (lf 729171) (lf 729171)) (node (lf 17114783987) (lf 792710504258076684) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080579607) (lf 14228676692) (lf 2080579607) (lf 2080579607)) (node (lf 11511308769138242404392) (lf 9150485872852442087464) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1663131) (lf 1071979317867429924) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 6494019607249497178132) (lf 3547567) (lf 3547567))) (node (node (lf 123705863954585) (lf 6862900447727854010392) (lf 123705863954585) (lf 123705863954585)) (node (lf 4362592317) (lf 109963645616186) (lf 4362592317) (lf 4362592317)) (node (lf 16443580645) (lf 1071979319612260414) (lf 16443580645) (lf 16443580645)) (node (lf 3359035) (lf 90163980468260) (lf 3359035) (lf 3359035)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1062946276330930224) (lf 10000375941)) (node (lf 1044931881915941000) (lf 1008900880973791260) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 100949364644900102929465414) (lf 9150539933640156676168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960233) (lf 6493920523659648335884) (lf 16040960233) (lf 16040960233))) (node (node (lf 11543879812) (lf 878301993499017246) (lf 11543879812) (lf 11543879812)) (node (lf 11289920813158002606098) (lf 9150404802561591132190) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023647) (lf 950352989393338382) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 1062926485121597452) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988180) (lf 1008913531129298998) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911276715) (lf 116559775957036) (lf 105015911276715) (lf 105015911276715)) (node (lf 778271) (lf 116009885696042) (lf 778271) (lf 778271)) (node (lf 3424537) (lf 91270203015206) (lf 3424537) (lf 3424537))) (node (node (lf 1351717) (lf 7379472332187444281368) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 139651399532616) (lf 581699) (lf 581699)) (node (lf 16577798375) (lf 8559919828922833928200) (lf 16577798375) (lf 16577798375)) (node (lf 3260741) (lf 6494019617145101828134) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11208351879) (lf 3342721) (lf 134148203708472) (lf 11208351879)) (node (lf 33538393350187) (lf 1144014369366392860) (lf 33538393350187) (lf 33538393350187)) (node (lf 53331750412361) (lf 116009215262728) (lf 53331750412361) (lf 53331750412361)) (node (lf 1990771) (lf 1062937482385784844) (lf 1990771) (lf 1990771))) (node (node (lf 5435940877) (lf 900827139132686376) (lf 5435940877) (lf 5435940877)) (node (lf 134152365310100) (lf 9371900839435329765406) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 950373880517230612) (lf 8120901657) (lf 8120901657)) (node (lf 137455329968348) (lf 8560226075896518934540) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1946378251) (lf 1008911880586788928) (lf 1946378251) (lf 1946378251)) (node (lf 1423172670715281436) (lf 9150422824656682041388) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 827427) (lf 1044951123838697520) (lf 827427) (lf 827427)) (node (lf 3178789) (lf 129753110380600) (lf 3178789) (lf 3178789))) (node (node (lf 10847144912192706764834) (lf 7600878297068635340824) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 98531217785703672605851654) (lf 7822284278442500816950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257865) (lf 7674584199774221926408) (lf 15638257865) (lf 15638257865)) (node (lf 3408207) (lf 1062940778772791334) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473761) (lf 1062942977796014122) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 8265096191712208519192) (lf 31338833174537) (lf 31338833174537)) (node (lf 128106595131529) (lf 9150449853951027707962) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 1044909887320424456) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 1116999920173121560) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 97318390292621) (lf 1144050653250650140) (lf 97318390292621) (lf 97318390292621)) (node (lf 64327135043605) (lf 87970326142988) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443547861) (lf 6567806579146423091212) (lf 16443547861) (lf 16443547861))) (node (node (lf 46731190542357) (lf 1144021519279570988) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107989974220062870) (lf 7822257249148155150376) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827037) (lf 116009483042852) (lf 1827037) (lf 1827037)) (node (lf 211114689036352) (lf 882783596854083598) (lf 211114689036352) (lf 211114689036352))) (node (node (lf 86441664369572064459407374) (lf 1144050657881211000) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200551866551) (lf 9150593961442522431532) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 116011630624828) (lf 1876069) (lf 1876069)) (node (lf 3309873) (lf 7674611236765148987428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1089541) (lf 3244397) (lf 9003083058147849257002) (lf 1089541)) (node (lf 97318121824393) (lf 819747494782369820) (lf 97318121824393) (lf 97318121824393)) (node (lf 7315529797) (lf 9150485886046581620800) (lf 7315529797) (lf 7315529797)) (node (lf 69826438324303) (lf 720654015100207116) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13624500363) (lf 116561319460892) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 9371720695450234617886) (lf 3288703017) (lf 3288703017)) (node (lf 680007) (lf 882782498349154316) (lf 680007) (lf 680007)) (node (lf 16577781943) (lf 8560081960708442816524) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268893331) (lf 16644595832) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242289688) (lf 9371873823335123632168) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510321749) (lf 122606687027238) (lf 6510321749) (lf 6510321749)) (node (lf 3375377) (lf 8781415872393642328084) (lf 3375377) (lf 3375377))) (node (node (lf 123156108132504) (lf 92369177608216) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738222010417) (lf 136351925076026) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 5239505895649074839560) (lf 15906676933) (lf 15906676933)) (node (lf 3195197) (lf 855774093315112996) (lf 3195197) (lf 3195197)))) (node (node (node (lf 13221666949) (lf 3506553) (lf 8707908134668730171440) (lf 13221666949)) (node (lf 10994736873683535806474) (lf 12482723868) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858300559) (lf 9150539936938691559502) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040927409) (lf 7674512144379207122956) (lf 16040927409) (lf 16040927409))) (node (node (lf 2080497671) (lf 900827138461597726) (lf 2080497671) (lf 2080497671)) (node (lf 12550824083) (lf 9150422816960100646942) (lf 12550824083) (lf 12550824083)) (node (lf 2023575) (lf 122605076447246) (lf 2023575) (lf 2023575)) (node (lf 8523833403) (lf 882782497342455820) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929289) (lf 864793393975787578) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 6863008545114027376684) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1826975) (lf 950363986388828202) (lf 1826975) (lf 1826975)) (node (lf 3375389) (lf 93469226237994) (lf 3375389) (lf 3375389))) (node (node (lf 10773348921001831055364) (lf 9371720692151699734552) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1613893) (lf 139651802185806) (lf 1613893) (lf 1613893)) (node (lf 16577781927) (lf 7674485120582419595272) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 792724797640802342) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1677795335) (lf 734173610880778264) (lf 1071961172301299772) (lf 1677795335)) (node (lf 24741897609229) (lf 1144016568389681180) (lf 24741897609229) (lf 24741897609229)) (node (lf 663625) (lf 950352988990685192) (lf 663625) (lf 663625)) (node (lf 16577880243) (lf 6493992581253686394892) (lf 16577880243) (lf 16577880243))) (node (node (lf 3288440841) (lf 819749701120606252) (lf 3288440841) (lf 3288440841)) (node (lf 31339772796967) (lf 94569274638376) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368537) (lf 122606553661476) (lf 14564368537) (lf 14564368537)) (node (lf 137455329968348) (lf 9003056020057410568204) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12550660251) (lf 1144021520621748288) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244511) (lf 7822284272944942678060) (lf 35738356244511) (lf 35738356244511)) (node (lf 942147) (lf 116010422599730) (lf 942147) (lf 942147)) (node (lf 3309861) (lf 114359947362364) (lf 3309861) (lf 3309861))) (node (node (lf 100616656707719) (lf 7379535382582227583000) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893165191) (lf 7822320307239519846454) (lf 13893165191) (lf 13893165191)) (node (lf 16712016101) (lf 747672308961034248) (lf 16712016101) (lf 16712016101)) (node (lf 3375445) (lf 8707908129171172032550) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 936842186350624810) (lf 1335429)) (node (lf 26940786647049) (lf 9371954879332323426328) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769540) (lf 9150485882748046737466) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943787) (lf 936823494652952584) (lf 16040943787) (lf 16040943787))) (node (node (lf 1138699) (lf 107213926793244) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 7379454321087469649950) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771141) (lf 1004392886252634124) (lf 134704738771141) (lf 134704738771141)) (node (lf 8523817079) (lf 7231889365801174908940) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981046450943836164) (lf 12483584058) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772715033) (lf 7379562412976084877352) (lf 31339772715033) (lf 31339772715033)) (node (lf 1810587) (lf 950363985986175012) (lf 1810587) (lf 1810587)) (node (lf 3187075) (lf 1071934784022216718) (lf 3187075) (lf 3187075))) (node (node (lf 105014166282383) (lf 819738698689249304) (lf 105014166282383) (lf 105014166282383)) (node (lf 1144019871287689398) (lf 105565330604086) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7047258149) (lf 129756532932668) (lf 7047258149) (lf 7047258149)) (node (lf 3359031) (lf 792723698129174564) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2483134469) (lf 3309935) (lf 855780690384846896) (lf 2483134469)) (node (lf 128104984289445) (lf 927833887449874460) (lf 128104984289445) (lf 128104984289445)) (node (lf 7315431437) (lf 9371873836529263165504) (lf 7315431437) (lf 7315431437)) (node (lf 1648386740300103758) (lf 639588116658765836) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 237581) (lf 136352529055772) (lf 237581) (lf 237581)) (node (lf 106114751766697) (lf 116558836432926) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827033) (lf 1044951121422778380) (lf 1827033) (lf 1827033)) (node (lf 8121131065) (lf 801717703244398604) (lf 8121131065) (lf 8121131065))) (node (node (lf 12282159251) (lf 17047249022) (lf 12282159251) (lf 12282159251)) (node (lf 67624193466427) (lf 9150593959243499175976) (lf 67624193466427) (lf 67624193466427)) (node (lf 6241820701) (lf 1044951123167608870) (lf 6241820701) (lf 6241820701)) (node (lf 3522833) (lf 1062930883168141332) (lf 3522833) (lf 3522833))) (node (node (lf 303139) (lf 7822176175558769311768) (lf 303139) (lf 303139)) (node (lf 11806208975238779568176) (lf 116561118134336) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15369543845) (lf 6272523563778688778248) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1062939679261163556) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3359103) (lf 1062947375842558002) (lf 2617319431)) (node (lf 129205167038635) (lf 14227767324) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 9371954912317672259668) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906513073) (lf 792721504743063564) (lf 15906513073) (lf 15906513073))) (node (node (lf 86871016292486) (lf 1008913529518686238) (lf 86871016292486) (lf 86871016292486)) (node (lf 12013838485) (lf 9150449838557864919070) (lf 12013838485) (lf 12013838485)) (node (lf 5973385289) (lf 950349691261059092) (lf 5973385289) (lf 5973385289)) (node (lf 2056379) (lf 1071933684510588940) (lf 2056379) (lf 2056379))) (node (node (lf 720660063086346376) (lf 1008908582051905594) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 7822239236948668891180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123709622460577) (lf 1044957720505810986) (lf 123709622460577) (lf 123709622460577)) (node (lf 3490077) (lf 1098971778305130538) (lf 3490077) (lf 3490077))) (node (node (lf 15369314469) (lf 109961363914776) (lf 15369314469) (lf 15369314469)) (node (lf 97926681115941660810297348) (lf 136354475212896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66527500509225) (lf 87970057519112) (lf 66527500509225) (lf 66527500509225)) (node (lf 3539273) (lf 801731996895559718) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4899151881) (lf 878296495538143256) (lf 1044949469739221052) (lf 4899151881)) (node (lf 59926403964941) (lf 1008911876090232860) (lf 59926403964941) (lf 59926403964941)) (node (lf 14027448521) (lf 116007603994632) (lf 14027448521) (lf 14027448521)) (node (lf 13724918087124272316500) (lf 7010501415318493364236) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1225023080049508360) (lf 864785697394393132) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 93696104730989123407855638) (lf 102265856147496) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 10738098232) (lf 16711885001) (lf 16711885001)) (node (lf 8523735103) (lf 738668408241160206) (lf 8523735103) (lf 8523735103))) (node (node (lf 33537051025429) (lf 1117002666804314147) (lf 33537051025429) (lf 33537051025429)) (node (lf 69823350956063) (lf 7600959372857044434988) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990885) (lf 14160461880) (lf 1990885) (lf 1990885)) (node (lf 3227943) (lf 134151156957244) (lf 3227943) (lf 3227943))) (node (node (lf 1035927981128999074) (lf 9371783742546483036184) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 57729796874309) (lf 7822347328837284118582) (lf 57729796874309) (lf 57729796874309)) (node (lf 16712016073) (lf 765686707470549000) (lf 16712016073) (lf 16712016073)) (node (lf 3539285) (lf 7010555475006696325162) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3178857) (lf 1098971775351881770) (lf 1335431)) (node (lf 57727112224777) (lf 10603446300) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769480) (lf 9371873833230728282170) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 7231979435594699227144) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 107214597963804) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 6715389548831227346974) (lf 130303739076749) (lf 130303739076749)) (node (lf 8117540287063797563540) (lf 116007872430092) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130803) (lf 8781415867995595816972) (lf 16712130803) (lf 16712130803))) (node (node (lf 14295408773) (lf 13087801408) (lf 14295408773) (lf 14295408773)) (node (lf 66524816023593) (lf 9150449844055423057960) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728715) (lf 1044951123033391140) (lf 1728715) (lf 1728715)) (node (lf 3293443) (lf 87970862792724) (lf 3293443) (lf 3293443))) (node (node (lf 8191210140627843104910) (lf 1116976278524887064) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1144019321196298398) (lf 123157516910646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 134154579509308) (lf 7852564549) (lf 7852564549)) (node (lf 3227961) (lf 8707655926492527198244) (lf 3227961) (lf 3227961)))) (node (node (node (lf 9463472261) (lf 3195253) (lf 855780690384879664) (lf 9463472261)) (node (lf 1044931881915957412) (lf 1144006672784883740) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12249124504285802479628) (lf 9372062987713613070400) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 17114718439) (lf 8559928838321111941132) (lf 17114718439) (lf 17114718439))) (node (node (lf 9463480452) (lf 878296495940796446) (lf 9463480452) (lf 9463480452)) (node (lf 105564995944616) (lf 6863008537417445982238) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728711) (lf 950340894765252622) (lf 1728711) (lf 1728711)) (node (lf 136905775554793) (lf 76969840934924) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1253401) (lf 900827140072210486) (lf 1253401) (lf 1253401)) (node (lf 34638576115755) (lf 102266124582956) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 1098994318696153126) (lf 1810645) (lf 1810645)) (node (lf 3277077) (lf 90170691387428) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 94568200896536) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 113263120072776) (lf 106115624206496) (lf 106115624206496)) (node (lf 7449927751) (lf 630578718649188360) (lf 7449927751) (lf 7449927751)) (node (lf 3473729) (lf 7674728330355460833316) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3539327) (lf 114354578489400) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 837769590141796380) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1712209) (lf 950336496316022792) (lf 1712209) (lf 1712209)) (node (lf 1071986469257216176) (lf 855771899526365196) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 113260302033030) (lf 1144021518340046878) (lf 113260302033030) (lf 113260302033030)) (node (lf 11946721428) (lf 7822347315643144585246) (lf 11946721428) (lf 11946721428)) (node (lf 8120967257) (lf 116008409301012) (lf 8120967257) (lf 8120967257)) (node (lf 16846315707) (lf 8560145011103226118156) (lf 16846315707) (lf 16846315707))) (node (node (lf 972865490711117960) (lf 1144016570873266234) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 33539064438813) (lf 7379535393577343860780) (lf 33539064438813) (lf 33539064438813)) (node (lf 1013431976446263456) (lf 1098994318964588586) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3440927) (lf 97867272749106) (lf 3440927) (lf 3440927))) (node (node (lf 1368103) (lf 136349643374616) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 7822257256844736544822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751456828358694338600) (lf 6125057697579801018376) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457357) (lf 855775192826740774) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325703) (lf 864780748853870616) (lf 1099005860212703292) (lf 92919001325703)) (node (lf 33538393350157) (lf 1117002666804314140) (lf 33538393350157) (lf 33538393350157)) (node (lf 696403) (lf 950363984107126792) (lf 696403) (lf 696403)) (node (lf 16712114419) (lf 8781388846397831544844) (lf 16712114419) (lf 16712114419))) (node (node (lf 1204243) (lf 954857689941966892) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 116559507521576) (lf 105015642841239) (lf 105015642841239)) (node (lf 761939) (lf 104464342736958) (lf 761939) (lf 761939)) (node (lf 1148555359906676926) (lf 7010510423617259749390) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 10478164998020038606868) (lf 954876381639639118) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 69823216672799) (lf 9371846803936382615596) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 116012436029496) (lf 1892547) (lf 1892547)) (node (lf 3162411) (lf 6494001601647080685604) (lf 3162411) (lf 3162411))) (node (node (lf 1384489) (lf 9150449835259330035736) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485877828) (lf 9371900852629469298742) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 792708304966385672) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539287) (lf 8707655929791062081578) (lf 3539287) (lf 3539287)))))) (node (node (node (node (node (lf 90119) (lf 3375457) (lf 93462515351594) (lf 90119)) (node (lf 31339370061863) (lf 7822347312344609701912) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 7600923351756606799930) (lf 128106595147913) (lf 128106595147913)) (node (lf 7181262891) (lf 7674647250169005228040) (lf 7181262891) (lf 7181262891))) (node (node (lf 110512261243017) (lf 1008895936929988632) (lf 8560226103384309628990) (lf 110512261243017)) (node (lf 59926403915789) (lf 1117009263874179100) (lf 59926403915789) (lf 59926403915789)) (node (lf 1990867) (lf 1062965519663857672) (lf 1990867) (lf 1990867)) (node (lf 2040053) (lf 7010510422517748121612) (lf 2040053) (lf 2040053))) (node (node (lf 15944596496403) (lf 1116987276527599660) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107989974220161190) (lf 8264961092519480180776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 614427) (lf 1004396186398179364) (lf 614427) (lf 614427)) (node (lf 8523620417) (lf 7674638246268285353998) (lf 8523620417) (lf 8523620417))) (node (node (lf 10551960982613777399830) (lf 1144030866671910996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117047) (lf 8265096202707324796972) (lf 140200686117047) (lf 140200686117047)) (node (lf 1990819) (lf 134154579509304) (lf 1990819) (lf 1990819)) (node (lf 3178801) (lf 6567806592340562624548) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1335443) (lf 3342697) (lf 8707800044979138199594) (lf 1335443)) (node (lf 97318121824421) (lf 1116979577059786780) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893197963) (lf 9372062984415078187066) (lf 13893197963) (lf 13893197963)) (node (lf 1941677) (lf 8707800026287440527368) (lf 1941677) (lf 1941677))) (node (node (lf 11476787339) (lf 109962102112284) (lf 11476787339) (lf 11476787339)) (node (lf 1062946280693858444) (lf 7822194193255813709854) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 729159) (lf 122604942229516) (lf 729159) (lf 729159)) (node (lf 16577880247) (lf 7010555458514021908492) (lf 16577880247) (lf 16577880247))) (node (node (lf 3691192343) (lf 15033720928) (lf 3691192343) (lf 3691192343)) (node (lf 11511308769138242404376) (lf 9371846801737359360040) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 2056347) (lf 950352991003951142) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 765693304271880212) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454623) (lf 7084261376612771282968) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738356228145) (lf 113262180548666) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 1098994320306765886) (lf 15638241477) (lf 15638241477)) (node (lf 3391803) (lf 1044925280483213348) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11074117765) (lf 3408249) (lf 1071953475719888944) (lf 11074117765)) (node (lf 1400875) (lf 1116987273641295900) (lf 1400875) (lf 1400875)) (node (lf 100948774286038799349235726) (lf 9371900862525073948744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 666609714423037964) (lf 16040960209) (lf 16040960209))) (node (node (lf 1171471) (lf 837759151492251678) (lf 1171471) (lf 1171471)) (node (lf 12550856883) (lf 9371765731446508404766) (lf 12550856883) (lf 12550856883)) (node (lf 1826967) (lf 116008006647822) (lf 1826967) (lf 1826967)) (node (lf 136905708339416) (lf 1071933684510556172) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 84628054252196339615170568) (lf 1116992774085738550) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105015911276699) (lf 123156845821996) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843423) (lf 122606955462698) (lf 1843423) (lf 1843423)) (node (lf 3473689) (lf 1044926383753330726) (lf 3473689) (lf 3473689))) (node (node (lf 10773096719422698307588) (lf 7822194189957278826520) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1614019) (lf 116562057658446) (lf 1614019) (lf 1614019)) (node (lf 15638257863) (lf 8781280757807751200776) (lf 15638257863) (lf 15638257863)) (node (lf 3293509) (lf 765703200144965670) (lf 3293509) (lf 3293509)))) (node (node (node (lf 11208417415) (lf 136352529055779) (lf 1062977062656868408) (lf 11208417415)) (node (lf 26941055131661) (lf 900822184887795740) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465225) (lf 950349690455752712) (lf 5436465225) (lf 5436465225)) (node (lf 7852679219) (lf 1098966279404814348) (lf 7852679219) (lf 7852679219))) (node (node (lf 3288457225) (lf 1008913530189774888) (lf 3288457225) (lf 3288457225)) (node (lf 16375906452) (lf 9150593953745941037086) (lf 16375906452) (lf 16375906452)) (node (lf 15101272277) (lf 1044951121959649300) (lf 15101272277) (lf 15101272277)) (node (lf 16779215084) (lf 8707800028486463782924) (lf 16779215084) (lf 16779215084))) (node (node (lf 3959660571) (lf 1008913531800387648) (lf 3959660571) (lf 3959660571)) (node (lf 1423172670715166748) (lf 9371783753541599313964) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 876647) (lf 1044957720908464176) (lf 876647) (lf 876647)) (node (lf 3195173) (lf 134151156957240) (lf 3195173) (lf 3195173))) (node (node (lf 10847144904496058220550) (lf 8264961083723387158552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893181639) (lf 8265006136212335362102) (lf 13893181639) (lf 13893181639)) (node (lf 15638257833) (lf 8560027915313891016712) (lf 15638257833) (lf 15638257833)) (node (lf 3440975) (lf 1071947978161750054) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1106053) (lf 3490145) (lf 1098971775351849002) (lf 1106053)) (node (lf 57728185999399) (lf 9150539907251877609496) (lf 57728185999399) (lf 57728185999399)) (node (lf 119311039013001) (lf 9371810782835944980538) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 1098953083654176776) (lf 15906726059) (lf 15906726059))) (node (node (lf 7379454317793297612932) (lf 1144021517937393688) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 130304007577771) (lf 92369580261406) (lf 130304007577771) (lf 130304007577771)) (node (lf 102762974726248130400632900) (lf 116009215295500) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007269) (lf 765688906225369100) (lf 2007269) (lf 2007269))) (node (node (lf 46731190509573) (lf 12215148598) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558569) (lf 8264979106917989695528) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810643) (lf 122606552809508) (lf 1810643) (lf 1810643)) (node (lf 1729451534196670528) (lf 936826793187835918) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 88521357615247) (lf 756688302966538264) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866527) (lf 9371954890327439704108) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 116012436029500) (lf 7315726437) (lf 7315726437)) (node (lf 3162419) (lf 8560054952304818077732) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3342701) (lf 801737494722134064) (lf 1409359877)) (node (lf 128104984289447) (lf 837761893560287260) (lf 128104984289447) (lf 128104984289447)) (node (lf 5436383245) (lf 9371846814931498893376) (lf 5436383245) (lf 5436383245)) (node (lf 69826438291535) (lf 6051171644292049518604) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7453250302387237781643) (lf 123156241842204) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 100066161770526) (lf 4362477613) (lf 4362477613)) (node (lf 581655) (lf 950367282910494732) (lf 581655) (lf 581655)) (node (lf 9372063017957968363702) (lf 8707655913298387664908) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10671562903) (lf 17046683683) (lf 10671562903) (lf 10671562903)) (node (lf 1531963) (lf 8265096200508301541416) (lf 1531963) (lf 1531963)) (node (lf 794717) (lf 116009617293350) (lf 794717) (lf 794717)) (node (lf 3408145) (lf 9002776801278559600660) (lf 3408145) (lf 3408145))) (node (node (lf 1008911880453079192) (lf 6715371531134182948888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 4362575929) (lf 139650460008506) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 5460866824533992112136) (lf 15906676901) (lf 15906676901)) (node (lf 3244349) (lf 882795691481989156) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 9003056039848619868208) (lf 13221798021)) (node (lf 90068884532266470469812234) (lf 12885426204) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967695) (lf 9371900865823608832078) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040730801) (lf 738678309214519308) (lf 16040730801) (lf 16040730801))) (node (node (lf 5301723143) (lf 954852741804097566) (lf 5301723143) (lf 5301723143)) (node (lf 16308986035) (lf 9371783745845017919518) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002143725928598) (lf 1004407180038225934) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2089211) (lf 936825693676208140) (lf 2089211) (lf 2089211))) (node (node (lf 88520954912905) (lf 878307492936286266) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 7084369473998944649260) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1843297) (lf 950367284923760682) (lf 1843297) (lf 1843297)) (node (lf 3391773) (lf 93469226270762) (lf 3391773) (lf 3391773))) (node (node (lf 10773348923200854310916) (lf 100065759117336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5704851525) (lf 123159530176596) (lf 5704851525) (lf 5704851525)) (node (lf 15503777959) (lf 7674512142180183867400) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 792724797909237798) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4899020807) (lf 878288798956634136) (lf 936856480001851452) (lf 4899020807)) (node (lf 59926403964965) (lf 900825483422728220) (lf 59926403964965) (lf 59926403964965)) (node (lf 794705) (lf 1004396184519131144) (lf 794705) (lf 794705)) (node (lf 9224480056519836713138) (lf 6567779557548658819084) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5435924489) (lf 878301994438541356) (lf 5435924489) (lf 5435924489)) (node (lf 34638441930791) (lf 6862963506918730334248) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 116009886548010) (lf 15101272265) (lf 15101272265)) (node (lf 16376496348) (lf 87970460172302) (lf 16376496348) (lf 16376496348))) (node (node (lf 12550627475) (lf 927851487487967304) (lf 12550627475) (lf 12550627475)) (node (lf 69823350956091) (lf 8265006130714777223212) (lf 69823350956091) (lf 69823350956091)) (node (lf 106994141370981130044981282) (lf 950373882530496562) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326245) (lf 127554087092284) (lf 3326245) (lf 3326245))) (node (node (lf 127005875314855) (lf 7822257240352062128152) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486430125394151096454) (lf 8265042165009354391606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241481) (lf 7674593206973476683784) (lf 15638241481) (lf 15638241481)) (node (lf 3391829) (lf 6567833617236861780010) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 1044928579018129450) (lf 1597573)) (node (lf 57727649128485) (lf 9372062965723380514840) (lf 57727649128485) (lf 57727649128485)) (node (lf 7969930299079227113608) (lf 9371846811632964010042) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16846250155) (lf 1044909887320457224) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 1335324) (lf 2885787659) (lf 2885787659)) (node (lf 97318390243469) (lf 7822176178857304195102) (lf 97318390243469) (lf 97318390243469)) (node (lf 134705007206597) (lf 950352989259120652) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 7674611223571009454092) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876947) (lf 13087752250) (lf 10268876947) (lf 10268876947)) (node (lf 66524279136297) (lf 7600923341861002149928) (lf 66524279136297) (lf 66524279136297)) (node (lf 1827019) (lf 1004407181514620964) (lf 1827019) (lf 1827019)) (node (lf 3195139) (lf 7674728318260832927758) (lf 3195139) (lf 3195139))) (node (node (lf 105014032031887) (lf 837753097467166744) (lf 105014032031887) (lf 105014032031887)) (node (lf 9371810785588751548574) (lf 109963377180726) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 7852630117) (lf 129757338239036) (lf 7852630117) (lf 7852630117)) (node (lf 3424567) (lf 792723698397610020) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483200005) (lf 3342703) (lf 1044931877552980016) (lf 2483200005)) (node (lf 128104447385737) (lf 954855485616750620) (lf 128104447385737) (lf 128104447385737)) (node (lf 12249124504285802479684) (lf 8265096213702441074752) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1648386740300070990) (lf 639588116927201292) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 368653) (lf 139651063988252) (lf 368653) (lf 368653)) (node (lf 11879686313) (lf 123155906297886) (lf 11879686313) (lf 11879686313)) (node (lf 1777863) (lf 1044957718492545036) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 801717703512834060) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10671546503) (lf 837769597188259894) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 9371954888128416448552) (lf 33539064487979) (lf 33539064487979)) (node (lf 761885) (lf 1044957720237375526) (lf 761885) (lf 761885)) (node (lf 3178773) (lf 747687708834709540) (lf 3178773) (lf 3178773))) (node (node (lf 319523) (lf 8264898033328603856920) (lf 319523) (lf 319523)) (node (lf 106115691323553) (lf 123158187999296) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 6493884492663606050824) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 1071946878650122276) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8560145031993947045938) (lf 2617368583)) (node (lf 837764100167843978) (lf 15033171996) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8781650092566125297806) (lf 9372062998708729348180) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15638077617) (lf 801728703997820940) (lf 15638077617) (lf 15638077617))) (node (node (lf 927828394254614662) (lf 1116982328389730334) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443138213) (lf 7822320294045380313118) (lf 16443138213) (lf 16443138213)) (node (lf 8120901717) (lf 950350790772703252) (lf 8120901717) (lf 8120901717)) (node (lf 17114816755) (lf 1098955282677465100) (lf 17114816755) (lf 17114816755))) (node (node (lf 972865490711134356) (lf 1008913531397734458) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 9224227823600260169882) (lf 8264961094718503436332) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764496) (lf 1062965521945559082) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3522845) (lf 96767761121328) (lf 3522845) (lf 3522845))) (node (node (lf 11611185285) (lf 113259898847256) (lf 11611185285) (lf 11611185285)) (node (lf 1026937276696404162) (lf 139653010145376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196222757368004680) (lf 882793497022201864) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375437) (lf 801731997163995174) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899282953) (lf 13087473688) (lf 1062963868517138492) (lf 4899282953)) (node (lf 33538393350181) (lf 1116998268757737500) (lf 33538393350181) (lf 33538393350181)) (node (lf 15101206735) (lf 122604673761288) (lf 15101206735) (lf 15101206735)) (node (lf 1675403390463279188) (lf 7674584201973245181964) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1225023082331226124) (lf 878307491996762156) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 93696104703966975552176150) (lf 105564391079976) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 14966587448) (lf 14564270233) (lf 14564270233)) (node (lf 115457101795695841518534718) (lf 7674584203072756809742) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33537050976269) (lf 1117002666804314179) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 7822320301741961707564) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876163) (lf 14965768248) (lf 1876163) (lf 1876163)) (node (lf 3260711) (lf 936856485370658884) (lf 3260711) (lf 3260711))) (node (node (lf 1035920284480454790) (lf 7379562404179991855128) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 44535120437257) (lf 9371873831031705026614) (lf 44535120437257) (lf 44535120437257)) (node (lf 16712016041) (lf 7231889363602151653384) (lf 16712016041) (lf 16712016041)) (node (lf 3359063) (lf 7231916403891613597738) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3211625) (lf 7231979454286396899370) (lf 1597575)) (node (lf 31339370061833) (lf 819741997224149020) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262142083443753096) (lf 8265096210403906191418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194860933164) (lf 7674701293364533772296) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10403029131) (lf 102265520603164) (lf 10403029131) (lf 10403029131)) (node (lf 792728653582860428) (lf 6862963501421172195358) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834406036) (lf 122604942196748) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114800375) (lf 9002776796880513089548) (lf 17114800375) (lf 17114800375))) (node (node (lf 954846693886673028) (lf 13423370312) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023577) (lf 9371810772940340330536) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056403) (lf 1044957720103157796) (lf 2056403) (lf 2056403)) (node (lf 3318163) (lf 87970862825492) (lf 3318163) (lf 3318163))) (node (node (lf 8191210140627843072142) (lf 1143997876691763224) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1581121) (lf 136351656640566) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 1004417078864248894) (lf 7852564517) (lf 7852564517)) (node (lf 3277113) (lf 801730897652367396) (lf 3277113) (lf 3277113)))) (node (node (node (lf 10000343173) (lf 3228021) (lf 882802288551755824) (lf 10000343173)) (node (lf 8560081976655523119240) (lf 11543085084) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12249124504285802430476) (lf 7822347338732888768584) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16040911055) (lf 8781289767206029213708) (lf 16040911055) (lf 16040911055))) (node (node (lf 94567463469188) (lf 10940039198) (lf 94567463469188) (lf 94567463469188)) (node (lf 1466419) (lf 7084369466302363254814) (lf 1466419) (lf 1466419)) (node (lf 2023635) (lf 122606285078542) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933528) (lf 855760899175546892) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31337759285257) (lf 954863187500105782) (lf 31337759285257) (lf 31337759285257)) (node (lf 94905178124558541550665754) (lf 105564659515436) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 950356289807319082) (lf 794719) (lf 794719)) (node (lf 3293461) (lf 1044925284241702948) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 6715389545532692463640) (lf 1368227) (lf 1368227)) (node (lf 12953452704) (lf 116561655005256) (lf 12953452704) (lf 12953452704)) (node (lf 7449927719) (lf 7010393326728413020168) (lf 7449927719) (lf 7449927719)) (node (lf 3506497) (lf 8707800041680603316260) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3178881) (lf 127550328635448) (lf 10134560903)) (node (lf 1053944578863022218) (lf 954863182198259740) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5436465225) (lf 1004379691844468744) (lf 5436465225) (lf 5436465225)) (node (lf 130857723101360) (lf 882793497290637324) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 927828394254614662) (lf 11275624488) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16376021156) (lf 9150512888952648220702) (lf 16376021156) (lf 16376021156)) (node (lf 6510288921) (lf 116008409333780) (lf 6510288921) (lf 6510288921)) (node (lf 16846250171) (lf 8707718963693170966540) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269787) (lf 1144021520219095098) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 7600896322462261133356) (lf 35738221912093) (lf 35738221912093)) (node (lf 843877) (lf 116010288349232) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 10737909816) (lf 3473695) (lf 3473695))) (node (node (lf 30239321546759) (lf 139648178307096) (lf 30239321546759) (lf 30239321546759)) (node (lf 1026937276495052932) (lf 8264979114614571089974) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13282196222757367775272) (lf 6272631650169745866760) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3490125) (lf 882796790993616934) (lf 3490125) (lf 3490125)))) (node (node (node (lf 110511187370119) (lf 878307490654584856) (lf 1071986461069115452) (lf 110511187370119)) (node (lf 59927477755949) (lf 1144024264971190300) (lf 59927477755949) (lf 59927477755949)) (node (lf 942163) (lf 950367282642059272) (lf 942163) (lf 942163)) (node (lf 16443662549) (lf 6272640659568023879692) (lf 16443662549) (lf 16443662549))) (node (node (lf 3422724115) (lf 954857684640227372) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322675) (lf 123156577386536) (lf 135802505322675) (lf 135802505322675)) (node (lf 761931) (lf 129757338665068) (lf 761931) (lf 761931)) (node (lf 1148553160883421374) (lf 765690006005432334) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 10478164998020038606860) (lf 1008922877850550356) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 106115691405495) (lf 7822347323339725979692) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990891) (lf 127557509644344) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 747687701855387684) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663461) (lf 9371810764144247308312) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135164195684672269221896) (lf 9150593966940080570422) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 792708305234821128) (lf 1925227) (lf 1925227)) (node (lf 3359067) (lf 9002803834970951778346) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 155655) (lf 3408225) (lf 855777391849963562) (lf 155655)) (node (lf 26940786663433) (lf 9150512885654113337368) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035269) (lf 7822284280641524072506) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040960235) (lf 74770817679368) (lf 16040960235) (lf 16040960235))) (node (node (lf 756688309476966532) (lf 1008913529116033048) (lf 8707800059272789360708) (lf 756688309476966532)) (node (lf 59927477723149) (lf 1117015860944044060) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728659) (lf 1071972718918615048) (lf 1728659) (lf 1728659)) (node (lf 16712114405) (lf 8707610877302113878028) (lf 16712114405) (lf 16712114405))) (node (node (lf 46731190509587) (lf 1116999921515298860) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107989974220161174) (lf 9371765736944066543656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007643) (lf 950356289404665892) (lf 1007643) (lf 1007643)) (node (lf 8120967233) (lf 78069352562702) (lf 8120967233) (lf 8120967233))) (node (node (lf 10551960982613777399822) (lf 1117015865977405536) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 140200686117023) (lf 9150539918246993887276) (lf 140200686117023) (lf 140200686117023)) (node (lf 1597603) (lf 116011227922492) (lf 1597603) (lf 1597603)) (node (lf 3211569) (lf 765702100364902436) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1597587) (lf 3178861) (lf 8707908131370195288106) (lf 1597587)) (node (lf 92919941079177) (lf 1144001175226662940) (lf 92919941079177) (lf 92919941079177)) (node (lf 1053955576127045770) (lf 7822320312737077985344) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15906676909) (lf 8781587002582412951560) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 109964249595932) (lf 13624270987) (lf 13624270987)) (node (lf 1450033) (lf 8264916051025648255006) (lf 1450033) (lf 1450033)) (node (lf 974937) (lf 950363984375562252) (lf 974937) (lf 974937)) (node (lf 17114783975) (lf 7231916387398939181068) (lf 17114783975) (lf 17114783975))) (node (node (lf 3691241495) (lf 15033983072) (lf 3691241495) (lf 3691241495)) (node (lf 11511308765289750265880) (lf 7822347321140702724136) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9224371956932425629850) (lf 950357389050527782) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 765693304540315668) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454617) (lf 7822131139562495524888) (lf 123708011454617) (lf 123708011454617)) (node (lf 4362592313) (lf 116560715481146) (lf 4362592313) (lf 4362592313)) (node (lf 15638241445) (lf 1044951125986181200) (lf 15638241445) (lf 15638241445)) (node (lf 3440955) (lf 1062939679261130788) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221601413) (lf 3424633) (lf 1098975073886765104) (lf 13221601413)) (node (lf 10994520700901422022666) (lf 1144008871808172060) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100949364644900102929465358) (lf 9371954905720602493000) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040960177) (lf 666609714691473420) (lf 16040960177) (lf 16040960177))) (node (node (lf 2080497675) (lf 878304192522305566) (lf 2080497675) (lf 2080497675)) (node (lf 12282388627) (lf 7822257243650597011486) (lf 12282388627) (lf 12282388627)) (node (lf 2023623) (lf 122605076414478) (lf 2023623) (lf 2023623)) (node (lf 136905574121688) (lf 1098955282677432332) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 10330573028832560988168) (lf 1144014371850010678) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105015911211163) (lf 136350985551916) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827023) (lf 116009885728810) (lf 1827023) (lf 1827023)) (node (lf 3490073) (lf 1062940782262845478) (lf 3490073) (lf 3490073))) (node (node (lf 10773348923201055662114) (lf 8264916047727113371672) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 15638257831) (lf 6493893499862860808200) (lf 15638257831) (lf 15638257831)) (node (lf 3227975) (lf 7010528451209908797478) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13356032135) (lf 89620398440472) (lf 1044939574134423612) (lf 13356032135)) (node (lf 59926672416811) (lf 1008908577555300380) (lf 59926672416811) (lf 59926672416811)) (node (lf 6510223439) (lf 1004392885984198664) (lf 6510223439) (lf 6510223439)) (node (lf 16577896691) (lf 6125057699778824273932) (lf 16577896691) (lf 16577896691))) (node (node (lf 5435940873) (lf 11544059948) (lf 5435940873) (lf 5435940873)) (node (lf 1499191) (lf 9371954882630858309662) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 1071972719723921428) (lf 14564368585) (lf 14564368585)) (node (lf 16779215068) (lf 8781587004781436207116) (lf 16779215068) (lf 16779215068))) (node (node (lf 3959676955) (lf 1116998271643877440) (lf 3959676955) (lf 3959676955)) (node (lf 1564735) (lf 7379562415175108132908) (lf 1564735) (lf 1564735)) (node (lf 942183) (lf 1062972119417978928) (lf 942183) (lf 942183)) (node (lf 3227941) (lf 104464342564924) (lf 3227941) (lf 3227941))) (node (node (lf 88859811120682653817520134) (lf 9371765728147973521432) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503794375) (lf 9150449851752004452406) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 6494001586253917896712) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 1098969576328626214) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 855777391849996330) (lf 1138821)) (node (lf 57727112241161) (lf 9371900836136794882072) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107132035209) (lf 7822320309438543102010) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 855758700152324104) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812294652502150) (lf 107212987154460) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 95119232770189) (lf 6862945487022662680606) (lf 95119232770189) (lf 95119232770189)) (node (lf 102762089264516544363790356) (lf 122606285062156) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007253) (lf 765688906493804556) (lf 2007253) (lf 2007253))) (node (node (lf 10182728842672787832836) (lf 12214362166) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35737953558553) (lf 9150422822457658785832) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 116009483075620) (lf 1810635) (lf 1810635)) (node (lf 211114286383168) (lf 1044913185855340558) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 105014166282395) (lf 774702701744455704) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551833759) (lf 9372062976718496792620) (lf 140200551833759) (lf 140200551833759)) (node (lf 7852597349) (lf 127557509644348) (lf 7852597349) (lf 7852597349)) (node (lf 3195187) (lf 8707628904894762926116) (lf 3195187) (lf 3195187)))) (node (node (node (lf 2483101701) (lf 3162479) (lf 7010564485504485965872) (lf 2483101701)) (node (lf 128104447402121) (lf 864783491727163420) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315529741) (lf 7822347334334842257472) (lf 7315529741) (lf 7315529741)) (node (lf 1648386740300103782) (lf 6272532573176966791180) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1155085) (lf 123158389325852) (lf 1155085) (lf 1155085)) (node (lf 4362477609) (lf 102265185058846) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038938879508502) (lf 950373879980359692) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2039929) (lf 8781442889593360089100) (lf 2039929) (lf 2039929))) (node (node (lf 10268893319) (lf 17046986878) (lf 10268893319) (lf 10268893319)) (node (lf 34638710399027) (lf 9150539916047970631720) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321693) (lf 122606687060006) (lf 6510321693) (lf 6510321693)) (node (lf 3440913) (lf 792714902304587796) (lf 3440913) (lf 3440913))) (node (node (lf 123158188531870) (lf 6862945483724127797272) (lf 123158188531870) (lf 123158188531870)) (node (lf 4362575921) (lf 109964048269376) (lf 4362575921) (lf 4362575921)) (node (lf 16443547845) (lf 720652915320127496) (lf 16443547845) (lf 16443547845)) (node (lf 3277117) (lf 936838887815741476) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3219847) (lf 9003074054247129382960) (lf 1105927)) (node (lf 10994736881380117200906) (lf 13422362652) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 131405532717199) (lf 9372062995410194464846) (lf 131405532717199) (lf 131405532717199)) (node (lf 15906709713) (lf 747685508469276684) (lf 15906709713) (lf 15906709713))) (node (node (lf 5301854223) (lf 954870333990141982) (lf 5301854223) (lf 5301854223)) (node (lf 133603213631667) (lf 7822284265248361283614) (lf 133603213631667) (lf 133603213631667)) (node (lf 1777753) (lf 1044951121556996110) (lf 1777753) (lf 1777753)) (node (lf 2056435) (lf 1044912086343712780) (lf 2056435) (lf 2056435))) (node (node (lf 119307817394325) (lf 954865386523361338) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 7379517379178834346028) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12986944728738600517712) (lf 950373881993625642) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440925) (lf 882798996190953514) (lf 3440925) (lf 3440925))) (node (node (lf 11611218085) (lf 102264782405656) (lf 11611218085) (lf 11611218085)) (node (lf 6778691653) (lf 136353669906516) (lf 6778691653) (lf 6778691653)) (node (lf 9076870068535266164902) (lf 792721504474628104) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 7010555472807673069606) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1677795333) (lf 756694357796782104) (lf 1044942872669356092) (lf 1677795333)) (node (lf 33538124898317) (lf 927847081589604380) (lf 33538124898317) (lf 33538124898317)) (node (lf 6510223433) (lf 950356287525617672) (lf 6510223433) (lf 6510223433)) (node (lf 2007157) (lf 738667308461096972) (lf 2007157) (lf 2007157))) (node (node (lf 5436219405) (lf 837764099630121004) (lf 5436219405) (lf 5436219405)) (node (lf 65424767508519) (lf 7084324435803647606824) (lf 65424767508519) (lf 65424767508519)) (node (lf 16711950553) (lf 122606956314666) (lf 16711950553) (lf 16711950553)) (node (lf 2089087) (lf 936836692953399310) (lf 2089087) (lf 2089087))) (node (node (lf 12550627467) (lf 954873085252239432) (lf 12550627467) (lf 12550627467)) (node (lf 35738356211743) (lf 9150449846254446313516) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892581) (lf 1044951123972915250) (lf 1892581) (lf 1892581)) (node (lf 3162407) (lf 129753110380604) (lf 3162407) (lf 3162407))) (node (node (lf 127005875298439) (lf 8264979098121896673304) (lf 127005875298439) (lf 127005875298439)) (node (lf 1646665) (lf 9150485880549023481910) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 8560036922513145774088) (lf 15638241449) (lf 15638241449)) (node (lf 3424597) (lf 792726996664057898) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3309923) (lf 1062942977796046890) (lf 1138823)) (node (lf 31338833158153) (lf 756691601501437980) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560226109437932765320) (lf 7822347331036307374138) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1062924286098374664) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885804043) (lf 1597468) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577765) (lf 9371702681051725103134) (lf 130304007577765) (lf 130304007577765)) (node (lf 134704470204565) (lf 950356287794053132) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523800679) (lf 8560054939110678544396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10268876933) (lf 12885426211) (lf 10268876933) (lf 10268876933)) (node (lf 66524279136281) (lf 7822284270745919422504) (lf 66524279136281) (lf 66524279136281)) (node (lf 2056415) (lf 950373881590972452) (lf 2056415) (lf 2056415)) (node (lf 3219847) (lf 8560226076996030562318) (lf 3219847) (lf 3219847))) (node (node (lf 8191075032088930599054) (lf 954846689523630104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1144019871287689374) (lf 113261912113206) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7315693637) (lf 130856044576828) (lf 7315693637) (lf 7315693637)) (node (lf 3178809) (lf 7674638258362913259556) (lf 3178809) (lf 3178809)))) (node (node (node (lf 4630683653) (lf 3482023) (lf 1062946276330897456) (lf 4630683653)) (node (lf 128104984289417) (lf 1008898681950502940) (lf 128104984289417) (lf 128104984289417)) (node (lf 12249052440094292082700) (lf 9150539929242110165056) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 17114718443) (lf 7010402336126691033100) (lf 17114718443) (lf 17114718443))) (node (node (lf 3020136461) (lf 878294296917508126) (lf 3020136461) (lf 3020136461)) (node (lf 12953460909) (lf 136350046027806) (lf 12953460909) (lf 12953460909)) (node (lf 2023641) (lf 1062926485121818636) (lf 2023641) (lf 2023641)) (node (lf 8121032761) (lf 8560090967907697573900) (lf 8121032761) (lf 8121032761))) (node (node (lf 12282224791) (lf 878304194132918326) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487963) (lf 9372062974519473537064) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101305045) (lf 1062965521677123622) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 765702107344224292) (lf 3195157) (lf 3195157))) (node (node (lf 352291) (lf 9150341748868272947224) (lf 352291) (lf 352291)) (node (lf 12953567408) (lf 136352327729216) (lf 12953567408) (lf 12953567408)) (node (lf 7449944167) (lf 6567671468958578475016) (lf 7449944167) (lf 7449944167)) (node (lf 3408193) (lf 1098968476816998436) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617434119) (lf 3408255) (lf 104457765879864) (lf 2617434119)) (node (lf 1053944578930204834) (lf 16643981340) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8781650092566125265038) (lf 9372063005305799114848) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 130857723298000) (lf 87970325921804) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 113259295359110) (lf 1116999920575774750) (lf 113259295359110) (lf 113259295359110)) (node (lf 16443138197) (lf 9150485867354883948574) (lf 16443138197) (lf 16443138197)) (node (lf 5973385241) (lf 950352989795991572) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 7231979437793722482700) (lf 17114816747) (lf 17114816747))) (node (node (lf 972861642219094152) (lf 1116994973108994106) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738222026797) (lf 9150404810258172526636) (lf 35738222026797) (lf 35738222026797)) (node (lf 1013431976714764448) (lf 1062972119015325738) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3359007) (lf 96767761154096) (lf 3359007) (lf 3359007))) (node (node (lf 15369347237) (lf 116558433779736) (lf 15369347237) (lf 15369347237)) (node (lf 954873085387358340) (lf 139654620758136) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757368004648) (lf 936836692550746120) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3391821) (lf 91263492096038) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 878301993096364056) (lf 1062977062656868412) (lf 40134926082057)) (node (lf 26941055082509) (lf 1144019866924613660) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 116007604027400) (lf 15101206729) (lf 15101206729)) (node (lf 1675405039932047444) (lf 8560027917512914272268) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 1225023082331226120) (lf 900827139401121836) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 93696104730989123407757334) (lf 109962437656616) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711884953) (lf 14161281084) (lf 16711884953) (lf 16711884953)) (node (lf 1148555360443678942) (lf 8707601871202370748430) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10478020865789331144716) (lf 1117002671837872200) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 69823216705591) (lf 8265042159511796252716) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925351) (lf 116011227922488) (lf 1925351) (lf 1925351)) (node (lf 3309863) (lf 1099005863165591656) (lf 3309863) (lf 3309863))) (node (node (lf 8486322021408760414342) (lf 7822284261949826400280) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57729259970569) (lf 8265096208204882935862) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638012073) (lf 7674611221371986198536) (lf 15638012073) (lf 15638012073)) (node (lf 3424599) (lf 7674638261661448142890) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3228009) (lf 8707718980185845383210) (lf 1204363)) (node (lf 57728186064937) (lf 864777994168942620) (lf 57728186064937) (lf 57728186064937)) (node (lf 1663051) (lf 9371900854828492554298) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 8560145008904202862600) (lf 1941739) (lf 1941739))) (node (node (lf 11476770955) (lf 107214866432028) (lf 11476770955) (lf 11476770955)) (node (lf 1062946280693907620) (lf 7084324430306089467934) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 9002984002601856041108) (lf 76971384471564) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130791) (lf 6567833600744187363340) (lf 16712130791) (lf 16712130791))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 66524279021593) (lf 7822320299542938452008) (lf 66524279021593) (lf 66524279021593)) (node (lf 1728667) (lf 1062965521542905892) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1062937482922655764) (lf 3326211) (lf 3326211))) (node (node (lf 8191210140077751713934) (lf 6346391613663047041048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356260921) (lf 139650191573046) (lf 35738356260921) (lf 35738356260921)) (node (lf 6778560549) (lf 1044951124778221630) (lf 6778560549) (lf 6778560549)) (node (lf 3309881) (lf 7010564478907416199204) (lf 3309881) (lf 3309881)))) (node (node (node (lf 11074084997) (lf 3277173) (lf 936845484885508144) (lf 11074084997)) (node (lf 1044928033423917192) (lf 819749693805658140) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1695823) (lf 9371873840927309676616) (lf 1695823) (lf 1695823)) (node (lf 17114718415) (lf 720657313635139596) (lf 17114718415) (lf 17114718415))) (node (node (lf 11543879818) (lf 13087522846) (lf 11543879818) (lf 11543879818)) (node (lf 11289668611578869858322) (lf 7822239229252087496734) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1728663) (lf 950349690858405902) (lf 1728663) (lf 1728663)) (node (lf 136905708437736) (lf 936825693676175372) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 94905178124558541550600218) (lf 109962706092076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778319) (lf 1004399485335765034) (lf 778319) (lf 778319)) (node (lf 3375385) (lf 1062939682751217700) (lf 3375385) (lf 3375385))) (node (node (lf 1400995) (lf 6862963498122637312024) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 123158724870216) (lf 1597507) (lf 1597507)) (node (lf 6912794663) (lf 7231754255613330292744) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 8707908128071660404772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3244417) (lf 129749620326456) (lf 11208302727)) (node (lf 1417261) (lf 1008906378532012060) (lf 1417261) (lf 1417261)) (node (lf 6510223439) (lf 1004380791356112904) (lf 6510223439) (lf 6510223439)) (node (lf 130857454665904) (lf 936836692819181580) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 1006739465) (lf 878301994170105896) (lf 1006739465) (lf 1006739465)) (node (lf 16376021140) (lf 8265096195010743402526) (lf 16376021140) (lf 16376021140)) (node (lf 8120901705) (lf 950363984912433172) (lf 8120901705) (lf 8120901705)) (node (lf 16846332141) (lf 9002866868873060663308) (lf 16846332141) (lf 16846332141))) (node (node (lf 2080612379) (lf 900827140743299136) (lf 2080612379) (lf 2080612379)) (node (lf 11658630518499585654812) (lf 7822257251347178405932) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 876645) (lf 116010288382000) (lf 876645) (lf 876645)) (node (lf 3490079) (lf 104464342564920) (lf 3490079) (lf 3490079))) (node (node (lf 56628540153895) (lf 6863008534118911098904) (lf 56628540153895) (lf 56628540153895)) (node (lf 1630279) (lf 9150422830154240180278) (lf 1630279) (lf 1630279)) (node (lf 13282196222757233557544) (lf 6493992579054663139336) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3539277) (lf 936839987327369254) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110512261111943) (lf 900827138058944536) (lf 1099008059235991612) (lf 110512261111943)) (node (lf 59926672416781) (lf 1008919572671741980) (lf 59926672416781) (lf 59926672416781)) (node (lf 679955) (lf 950373879711924232) (lf 679955) (lf 679955)) (node (lf 2007283) (lf 6494001588452941152268) (lf 2007283) (lf 2007283))) (node (node (lf 12013707411) (lf 954870334929666092) (lf 12013707411) (lf 12013707411)) (node (lf 105015642742935) (lf 136350717116456) (lf 105015642742935) (lf 105015642742935)) (node (lf 1007709) (lf 950350791846445092) (lf 1007709) (lf 1007709)) (node (lf 9408965512754617893054) (lf 7674611224670521081870) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10478164998020038557708) (lf 1117009266760155220) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 106115691405471) (lf 8265069181109560524844) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 127558314950712) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 747687702123823140) (lf 3244331) (lf 3244331))) (node (node (lf 31338833174565) (lf 7822320290746845429784) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527523827993837576) (lf 9371954895824997842998) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449976939) (lf 7674638242969750470664) (lf 7449976939) (lf 7449976939)) (node (lf 3391835) (lf 801734196187250730) (lf 3391835) (lf 3391835)))))))
set_option maxRecDepth 524288 in
private def p33981 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6416a80451b9a38247028e131b820eac19a90eaa20f37dc0db81131bfe06ec88b8e130542441c02286730ef61dfc16c82d50e261c646e68e091c0a1e143c883ab221e0ac417382eb043e37b471185c70176005c0fb5107a20e37da88bcdf71c26445c883c335220d445e14d8dc11c2637dc0db81131bfe0b646e68e09075643aa416c7211059206640c82b0a22b21343b748198f12078c3b9c7190ee5182e2b6872110311826304860b0a4d19ce12f81130ce637fa885c2b121ff1dbc42687848ce719cc1248dc10c020a6c7124673812a0994123458b8ee21076427877c8227044c0dd841d044a43dc6fb86731c3a162c0ec800d03e20be470290ff066a384a87fc113083a43dc6fb82250ce638740dd858b03b200340fa85c91c4e180c0f882f91c0a01146e0809505ce448c87f8dcd221e1e44709871904de1dfc1264673883a448c88f91148b1743fc6e685b11c52044c20e822521da169c20b910b1c12388c35a858b0ade43dc6fb91231c4200dc1e081bb03e607d402780631b96025c88c911d1c3a0be470280fd0cca002c33991170e21446617390ff1b9a16c47148113083a089487685a7082e442c7048e230d6a162c89191151c3a0be488c50f7844a06ec89081d90ade15c487b5123844a044c0dd81b7037237dc702912103b215bc2b881f3058a095a890c00d001e07d42bb8258a23f089408981bb065a44746fb825704aa15c400781d8a23b0cc470951158226107411281bb222a003c00b81d90ade07d288ad1152237011405d51199c0a199488786730f1a445e42688388e2b1c541b051159b8243fc6e68113083a08948768e21222a38a4245859b1c12384c1cf90ef02ea0d8c3d68719107a19dc35a86511c45445620e822521fe37340898e09037616c40ec800f008a0b546e08e051c2605d407e832f05d20e7c15f878d0e261ea41af828704de38946fb91138c1a0962887c0fd057d441e16a8e04a1d705d404a826f06be1c56123856ba20a1ea220ed1071c52443c7098e25083a37dc13886011bda06d487f8dcd1c120b5470280fd05d60cd415f87910e321dfc875824c883b441c714910f0b6237b40da90ff1b9a044c70481bb222607640fd823305aa388c70280fd05d6445404980a5013e372c6e08055006210743b887170e2a1e3c005856b058544566e68e0501fa16e40da8255065a0afc3c787170ee2078a889ce25008a0134888d0f91b81443e70991071c5216c46f690ff1b9a044c70481bb0ca2388c869820d0d6e443c6fb860d04b2003c04f81d91b820ae40ba8a4ca21f441c7148ded036a43fc6e68e0905aa381407e82eb066a0afc191878d109a1e5a883cded022606ec8838e230466169c87681d9008a194487751079c121ad42c7820d0b72441c2eb510d878a01342d983d8a21712242458e2122130f1402685b307b5441e70486b50b1e43fc6e6881d0e2e20ec33b84890916388439ec3c5009a16cc1ee471d8e3a1cf2877cdc121de3882882c84d0ef544062dc85d6a1ff044c0dd8049220238942d681d904660b4c16c8e231c0a38a42c790fea207213c3c751018092044c70481bb2202370416982d91c26381471481b90cca165487f81d90ade15c42d38e230d6a19c441c87130ede1e3487e8ded22060b0419683351bee027c12d510385ce07ca87ec1b9041a0bac87e50ff8cca06e487f8e08a203044c70482d305b2381471481b90cca165487c90ed21ff07ec11282331bda388c17586b50ce220e4389876f0f1a43f620e90fb800e0b0a87cc4331c4143de0fa90f3802e0962878c1930351044e8788e210b660a5c7128e13052a37041448df703aa0254300825f21e637340898e0505aa31fc1e283d907ba139c87ac53b0939044e0188175078a02540db833501fa09343bd87130e6a044c24483dca1e718040db82d305b238247028e29066a1654332824d0ef61dfc38987190f5220e43c883610ce20c4416050f1852a370414b90ef88663892876c1bb009a16cc0ec50eb812a370414a809321d3011405e50e7876a375a872c2eb1c11438e41590e190861d9a86fc6170156096a40ac719102a15b286ec61304b1436e0db805503c9436639590d790aa1d5a86ac5ab0dc5036e257875b10921fda06cc0d9002e036a869ce13075a3822868c0530b720792706c6b70d623832867c63d0b114336052860d04b9432e2e486070c8143262a285530dee148422850c784c60cd459d47d1906e1f426f2c20903fa3792853c547214d431604f828b0171430e1a182d10afa0972860c57d04ad0d1633581c105fa0b441a18345015942fe30a8258a17b0d4c36ec6dd0db6162285dc3ab064110762dc81e6882f107425a8416a173163c35885da8c2318443078526a16f13d40ab45df90a21fb22eec5df0aba177285ac533091e05e4859c7ef216321243a750af8a5e05e42a790ad8e9a214440350ab884210da854c42508b1429e1f28456a14b1b6437d50a38da61baa850cde71bf60834700509f8c26097284ec147069b1d5c42a873e82b71aa41cb415382b612e40a9434b869a14941a5509b8c02187284cc5b70c0618c284bd09714ce0d5c521509786b20d745b046278a86057c84846218c42189c2c4509582d60662849c085083142461b7908f824e0612050c52d08da10da04ec09d0142149a846c1b706620922845c1b30391) (ReplayFast.packedGroup 6 0x43e602590f8a253029412c511d8a761b9a0f4c76f0ef607a288bd11701a543ee8828762a1cb003406947c590061f12863c0031bc60a047094c7fa22a1d8a124c28104d20a0c6e08df71c4a027c3068c7e83d30cc412482470aca00140f4508d8b86162263fc28b04b521063b48831107e19c240fc3c109160f4a40cc1c10aee15f40fc801905a11ea67138e1d0f23180c84647218eca44a41584719802e007c0fc857905a10f762d480031bc600ac01c80351c4237341e2849707b91c4e0d9859d038d1b1e2ff861c82271d9c42187ad06c1000e00181cf0226384a2b5c7211081044e0898dff1c120eac389856b0aca157c00182291c46382463f81fb022637fc15887890e321adc40f85d68ad7000c38982291c46431c2db8e271c261e443d482d51c3a2064196856a8d7f1afc25b86c6a18f384c00187130452388c7048c7f03f6044c6ff83ab0f220b54714858f0d6a0ac42eb87892183210c40f48198e260be40018e090452388c71486b518fe06ec2e48b4703f20064168866b0d7d1ea640c8df7223a15aa3c8c8191bee381419a856b822637fc2b58e088f1f05bc0b680288e2f018c0fc43a1836e0cc41d090ea8e2720646f68df7036e31fc00181fb1c121e443898e0505d6078c3b887170efa1e3c7098335226615a41244713822638246ff90c1226a1e4486388191bda37dc63f800303f6384c0e882d31b9a43947128601226e1c4c3d4913d06c9439600181130482190c71381131bfe2064704800321ca31fc0fd8df71bda1e4430190fb226f06dc3b7877b03ca001412550e582260ec46ff47918006073c00181d11c26439400181131bda159470488191bee06dc63f81fb1bfe0eac3c8824b000a442c0f050fb8e2644da3c8c1131bfe38241d590e5000637b440c8df7036e07ec3bd877d0e261c5c3cb87710646078400287911c0a0b543598e28a1cb20642b290c71bee06dc63f90e50e261dec1258095227543967048ded1c2643946e690c70f5243ec89ec175227702e46e0456b875620646fb81b718fe15ac12450fb822637fc1d58c7f06c91e4640c8ded1bee06dc63f800303f615942b3824b0efa1dfc38b87191c121dc43c882eb21f60782895c77f0ee6436a863c003039e024c40c81131bee06dc63f8dff218e0cb4123877b0e261ea47048e1307560d82872c2d321ca3812863c003022609047098e09103237dc63f8003022637fc8638e0505aa38a435985f5168d1c46388800a9033044c6ff8e09103243061d58e129033044c6ff912b103237b40018229226a044c0dd82590c1a184c32d48199032387489a8e09037644ec1758e050686095440c8e1d1c1244ec1758e0506860b9c89a81bb003e4304168513b822637fc89588191c3a44d463f81bb04aa2cf41be8b38a273018c12c857703f120660898dff225644e4389876f1032382400181fb022618343098e270cb608a46f681b505da16f40f1513998fe000c0fd81131bfe44de3c282b0a257027c052912b1b81206640c9135839e000a899c1b505d60b02898c8430f59445e0c98dd698ff097c0898dff0376384c13d826304fa37046fb8e25013e444a40cc1bb04b11eae2db85d68f1b1854293472389ce1272001c1131bfe06ec001825f0e4607640228dc104f6384a391c00304be044c6ff85ad1c4a09fc1338dc11bee0114372c09f018119d6426878c8ce71c8c3a44003800638222b1c6e50a221bb2001ce130f5638a40898dff0756000c6e08c7f0cea157c2b1859b1c4243b41488df7012a092c3bd87130f5220646e682d30ce520666e08e1302ea0d9233acc7f0b5a000c6e081131bfe384c1d587ab1c5219cc898881905220b4c6fb8dcd036e02540ba83650f521eb438987190ef620f41258569222e19d2898c0031b82044c6ff8e1307561eac714804d009238846e6817509160d943d68719107a444635986768ce71eac70286731032012416f4673837231fc0898dff1c260eac14886731bed43be03384cc98ff444402683c5022637fc70983ab0f5638a471290ef03ae16540018dc107ba443424484e718fe0b4c70286650cea20f438c87ad01660d9263fcc7f21e944467128003222144b635986708f871f0c893c831107d43be00190ed21dd000e0898dff1c260eac0228819051e37dc0db80031b9a0b4c7028673866a19cc2b5c56b06c1000e02288190f5638a40eb8003222f12242458e2100130f141ee4003822637fc70983ab008a206414d87ab1c5238942ca828f1bee18040db91170c3a209c41587130e321dec39c883d049619dc0018009063e044288bc7ab1c5238942ca8601022637fc883c61d056244a44144819822606ec0ec85a70b5a19823d5ce13220e445c1478dc11032044c6ff82d905aa37347048e0502ea00c41d581b901fa0d7c3d487ab0f5a1c4c38b87190f1a1e1c39c910f05620c4c0874819865a044c8839117051e37fc0dd912d014a427c12e8e270aee44bc6f681b50b7a0b547048e05075608148938818a25f018c0fa512d9b82044c6ff912b81c2372a894c84f0f0d449e17382eb224b37b4891c1f103e6005c2bb825ca23f07cc88cc5c71c45445e88385b1022637fc0dd81d905b20b5400780451b9a38247028dc102ea0eac0dc911706be1ea438991210f1a37b4175910ea22f06ec1968254a20f16c40898dff037637dc0db910703b2)) (q (ReplayFast.packedGroup 6 0x18ec2c4514d89ee05528a5c855100945262a58383228f04dc0cc51458a96068c71150f389ae11ec879480d901a203c3de51438d4244ee27985f30d8910a6214850890a72154429513781be05e289ac2c5060d44ce1c4813721291df61c5877ca1cf1514873513187ca106a892c54306d6059c0c2511f816601cc6d751198806445e3f687cd90a21f32869c4f721a543e642487eea1e712440a190f18fda21443a050e789de388a86ec4910fde21243a7817aa1a706840968154a18f170437b50c58d3a15242f085890dae18dc37b50c38a921b3434e86f70c7618dc3608e298cf21a042c4475f901e1d7a713c8510e99388e29c85568f6b1d5c42a87b49c1b04c435483069c13057c3138dff82f637de3ab88550e9537b629d84e90939378e34e86891b9b13a43604aef89ba153a0e4c03903912bb604f90dc907f17342e584cc8efb1b643bdc6a90df11dbe2c786b10bad16062c0857700be07d23b3c04301810f763b3884310561872089c6f30c5d030e1ee81131c12000c6f180c31bfe08443b2884f0f0e0ec41584717801a02ea1eec0c31bfe000c6f182751c25093e306809f0526096a124c2ed0b7a44ca0f4c5c70e2d044e70480031bc6030c6ff821107b9030e0018de301863704019824f0366044c19690c7038a1d9c42187ad2276384a089c1c11c26092412783dd0ec621343b2884f103a1dbc41f8df70ef6389c325877d0382384c124824f21a6044c0f48003047e439c577477d8382384c124824f07ba1d8c4268765109e20743b7883f1bee1dec713811305f209343be477b82261dec1278e090382000c6f181b30c0644dc14c8ded1b960be4126806303f2388c2da859310831adc2eb483f849e044c0f481c10006378c0d9825504ae007c052857d05a2430c6e582e71bda01540f047a98152149a38cc1c10e311df671185c903f2006441f424f822638240018de303fe08646f6824d1c45044e08990c71b82030e0f480bf817e003c0614113849e0b14089439fa2621d9a089c39f0efa07ec12780031bc61ea46e0803302251ea63d4877d03f6093c1968e1d03d238240018de30366431405c8df701262ce412382ed0efe37b4421822d0ece388c2c981c68f530e7c3be81fb049e00ac089c39d065a000c6f181b3038a044c709477d873e0e74127832d0efa384c08983dc8f2313dc0ab477d9c1207040018de303fe086488f8dec873f38740f48e091c260e7c59e47158b92184c87981f8849f38740f48e090382093c709839f04920ae459e47138c1a095a127ce1d03d20704389824f1bee384c124833116751c4e70e81e903821c4c6fb8e1304920cc4576471383d207040018de30e26095412b809f0c1a37041428e248e2707a4575424f83d238240e080031bc607fc12b8ded0aee093a124c0030492378a127c255002e07d2126c1c105f2171c11681f283d307a46fb825f051a38941458dc10e2604ec127824d1c51093e0018de3036638247098599006607343b388430f5a1d9442787990382434c359836106560c9419681fb03fe0b9c892424d83d237dc16b90f883d30ad41268ded0006378c70481ff03d2434c8738af4849b38240018de31c26097c0e081b3049a093c10c8e230b8e375c89a8dcb1c3a025c38a424f8e2604ec12f83dd0ec61d94426884f0ef61e643be81c10006378c0d987a903e6006403185790b920b446e58e27065a025c301824e849b000c6f18e1304be06cc0fd83dd0ec621343bd824d0b921e447138dcb0533180c89e424d8e2604ec70981fb04be38240018de307ba1d9442787990efa1d8c426877b045a388c0e081b303f200640318dcb012e20fc196824d0c02389435b8298907f000c0e082d10cd20b9470688408efb382417382f906420e7c70e471383821c4c6f6877d1bae388c0318dcd107e37dc12f8e090006378c709879103f20b9c17c8e1d073e44fa3c8c0630f5237341ee8763109a1dec2bc81ed0b92389c30187911c3a43c400f9116a1e307040018de303660b44196824d0126445a3d4cdcd07ba1d8c426877b038207d40f885c905f21ea26ebc5c7045a44ba6e6ce090382000c6f181fb043244640fa477d8efa372a14cc25f1c120f743b388430f5a0eb414c8dc106ca0d840ba832d108237323bec83f1bee025c12f80031bc606cc3be83dd0ec621343bd824b0c02180c71286471c4d0f760018de303660f723bece090006378c70987131bda20fc6fb825f036607ec10c8e230b8e44d470e8715873e0cc438a4713907e37dc12f8e090006378c0ff81e91bae372c02a81b30e2607942ae8565038e43ec89e471383661dbc3b8884d109e1d8c3be81c70abe44f20f4c0031bc607fc12f81b31c3a0bb470981e9109a1d8c1eec1c70e2607142cc8e2907ba38926ebd0e721e2375a864c4b5096e43223d7c8310f5d210607f81c10006378c16886630cd238a42ce88410e25450636686e6a27f06cc2c986b7038e0c8c3b2884f0f3144f604b824aa26f16f489b513ba1a60d8289ac1c105f207ca888c537093920fe41f90f9851637047098dcd02ea097c1468e250006378c0d985990066384c0e6876710861eb48698364907f097c1468e250516370416b8e2921f220fa861c1c105f20b448618579002e07e241fc0ff0006378c0d98599006638240e68769106220fc08e8489222144ce0d981ff03c5) (ReplayFast.packedGroup 6 0x1b4c373866f0e0627248dd8b86a39f14cc8e6c10b21e51df63f6853923de1df28e2c07501f12d9e71387b69383181c8d3477d8fda13c429c85450aaa270422d8a9f0e8e1fb429c854315d6469423a877d16f22e0415780cf07c210845b391e28efb02fc3f68539234a2a7c3a3854503022bac157877d16e6033c05982bb01b238c23bec2af00ea2dc442a87570c4e1df406791bda3c203dc3e788490e5d1df65c1877d16a12dc603a872b16df02cc07c49c1953e1d1c3f68aeb06e614e42a2855502be150c23a870310972e043f0c2af019e061c86c91e28ebf0abc067875f07651d1e3f68539153e1b4c57587e10e8e47bc5b747479382048c0af85430302138c8e7873f0e8e21544078757109606141b389c1063e138c29c8545234212dc37c91e916e146862a281a90aad2da61f084008fc31fb429c91ef0fc12d9e22291df0e551f865b78aeb153e1f843f64b4d8a6a46f23f0c4f10a7215142aa845b0a86469423a8b4d16ce2da43e580cf07c2108442a87e0969b469423a8b6723c22da23f6ca9f0da62bac8ff87ed169a46844e38319024647148e68756a38b057c2a18627030a2d541b991f5171946865a691ff2342134426e91c5138946868ff87ed234247d438289090d0a0b1416e82df009207642d68562a34347fc3f686850e0a46848e988f509d22d0a8e9cb89238b14ec8f751a1953e1fb45a6870502be47fc57586850a861b4c90391d306ce23d427991c5061a4244093875710aa1cfc8d089baa38b150c5a789bd00ee0c6409191c5028d481e0af854313962d6418c8123021644948484b4da3fe13dc5a689011206481634291c6a1bb14cc86e520389ee1b025a6d1ff169a1fb2900c6a116db1a143604b6b83760b725a6c4f70d0a1c14360869d121624248e348f58d3a1b02479c8ff11f645423f6c8f316da47fc54f8aeb0d0a47bc2b1853b16d6134447a89c10fda0c4c35f8b4d0b420b148e8c2dd23a20b7a8ffd1ff16891c6e00588030e3538361c58e0ca3ff47fc5a3449d8d1e12728ffc707167947f62d08588a3f7048c0a151f98c86158a8fbc071028d423e2a1837b211d47d62a4877ca3e311ec0818490a3a301240ec51cf82460c7c8e8517187ca45c23f6c53b16d611ec297815f0a86048c08591d10e821d0c42888490e9a1fb44048179091e10b45774a9fa39e14e48f78a9ea3d7389c3964a9fa39e47ac5548a9f0a72151457591f3035247c42ac51f395522a7c2a28aeb09e215548f8c2af08b6469423a8aa1154601d48f080b30fa603e4399c7bf0e6547ae29c91ef23d51f863f08444a3bf21543f050338576477c81951ef8da61a1437351eb967a05ac57591eb06360c345ab838923d947ae8d491eb167947b63699152a3d714e457582af05764694889caeb011e37ec4e1c07100ea270a0a4c1bf222504fe0a484a9027d47a634985390dce19bc8d286b90ba62d9a8d4c5390a0f15140d191a889ff141c27f817aa3cf45ec3dc50f5890243d28f2c4670a5e14f421091e30e561cc442a88370fc2202c22284a50a9d129e25484a705ed478e059846101e947862e984df00ea0f842328400a3bf2ce41b88b48a3bb1c0c5c651db8e0e47663828b8ea3af12e426586c0a3ab1a7c2f086bca39f473c8ea8a989c1b0b1470651d5968a2cf41c687070da62d1c8e9c5490d3a1be28e8c143028e040c085807716d62d9c391c4810a761a3c39151cf9692473c59e50f58d0643d28e7c7051689473642a873f0d0a1b9c29d8b852397135c8d051c99fc610bc741449d890214ec24e48f589ee1a1447a50a19fa2088c85048f591e623d48e3c5630d82188c30f91789bdb1a146f651c5869a06128e1c535216302cc3a190b102f147062a5813702d6067a8dfc53b0dd546f60598178860b045c01443038606132c18251bb8a66042c09190f2a3731aa48aa51b7826213ac0aa51998a22144c1a751338a9644ca3f7c47b0a66042c8b2874f10921fbc8cc51b58a8a46a28d9c44d01b1451e289850b228d46c61c59134a35f152436686a9070a1be23d2c8510f4946b623d83cd091946ae01d80bc8f2721543c951a989e2155a3fac8550fea12ba8d3c6a30d4e16228d2c54508ee13b42aa47e7906e1f9a8d1c073028d4476347911ca343042c0a1519f8a8a388a8cec125062e466e23d85330216050c3a088510fda46661e6848ea32f188c8cac68d0dc542562a5838d2129127608c849ca3270b1416f5191890a149a8c7c6a10d8146362f591850b11462e8c285890d9e1b9a8c4c4ad028110a63ab875910aa21443a587eb0ffe05e4214848ea30f01cc0a051858c3e1b4437151818a9646028c1c4d908de153a8c0c37f212937b62408deca223120488847618f7e1d828bfc5250dcd1e564248794a2fb20248bdc8490e8545e634f91778d3616228bac53922e71b4c373483d908620f28b8c63f08a145be2a483870332149437c514ba2961d5a8b6c6d70daa16228b5c4850daa19b28b4c5490db20e3437f5167890212723afc7bd0ebe061a24cc481093145960b2835902f5458e0bd91619c4e1d026ffc15f024637fc0c25125869a050a048c1232249023e047800d0121457e366915d8a721b9a862c5eb2189454634e85490cf21a043669150a2b7042c86ec47b21b94566162834aa2af1a748aac5490d9a1be28a9c2c5069d454637b914f8c6e))) (q (q (ReplayFast.packedGroup 6 0x1fda04cc85501311e8e42a87a28e3f1ecc38f48038f66218a400c7b310691ffe3d988248e4f200c39347fd906221823cec8310f391cee418873a8adb21342b64711909a1c423fdc84d105d15b6409856c8ff3205c2b64509900214223fbc7fd0a111f263ff8508895f1fe425747c78ff612ba394c7f7095d0f8e3e383e28e3f1f241f140998e520262005c71f0015485e2dc81e7836a079a906c127030b150c0c251ff89ba153e29e854ea123150c84850c78a92431a8fcc4f72419388e2a48e2283d306f40f44299836e0a62894c1bf225144be0de912e95db06fc57650cd837e433285fc1bf217d42962a490a4a153151c854509f837e427a1eac3c507a90f6e1e283da8cdb12143364101890e04020ecc1bb03b107de0de81f683f306f40fc4255837e09522acc5450ab1155e2a285568aab15142aa41f5837a07d20f9c1bd03e507c60de81f089431204250449b8902126a24fc481093d109e1e4842687af0f141eb43d9878a0f62229c54708a5156e2a2855a87db0f1c1f6425d837e09728f9c1bf04ad096e0df825a84b306fc12c44558a8e1152228c54708a1115e2a3845688b3151c22c46ff8a921bfa37bc5490ded1bee2a486fa9c0b030c70242d183820b420cec54b0339065e2a581968333152c0cc419b8a96066a37cc5490df11bf62a486fca3830e248e0516b8d4645aa127c1bf049d375e0de8dd6a1bf06fc86f50f7851243da8e9c46b23a547a62e886bea31b1b0435f91d50d36463236ac6d70daa18ec86291db9c521afa0cfc54b033d0f9e1f384cca3b3060c282844495df049426e853d028e45f457751bd89e646de2f986bca2c700ec0435147871e451a863c6a7218d444e345867d229d43d6366877aa067187c8d34b5d8b8617ea376c6230d1a1bb254ecdbb1d06083c76749c3871204dc18347dd901e1f723e6c3e121560ff43e687d690e304c40ab47e1a2c604fa3ddc1a322651d5e08c91b68e9b150c09181848e9314cc08591648e8f1b44367858882e72cf4575875702e613dc3a3831913751d1e3ab8173099e13dc2748b3d09de2bac3a384f30fc21d3436684b709661bdc3a48aeb099e13a427984f70d9a12dc25986f70a5e0d6431b863b02ca1eec43888728f9f21243e7448f88f6042c8b290b3091d21c63378e2911f6456c4384873a3f21afa3f0cb7716c22e144e387cb80ee0c6490d474d8e9a0c6438289ca8e9b1f2c382921e82e71d5c3a681728f7721cc47f921d11ed1d3634e8b6c8e871624714869b0d791cbe31191bc82e705cc907875682e71d5c59e874715d61f848198a9d02e61cbc5bd89cb00ee023c05f80b31b711cbe59e875715d60db439791dd0a722cf457587572066152c2aa845b06b20abc4e183b30f7620dc3988b6e8e5f40cc5bb89c700ee486c5c290f5020604fc3a088510e9a14d48b24173967a1d5c3f08aeb0e8e40cc54e8b65137e2d6c5b0854100ee151429c855508b611d40478b5d017e0abc29a8421016631646da80f90c9a1cac39787311b8a215442488370de61bc43fe87430f76142409f817307652a7654e87caa0670c3418c920113792a76297870516f6272c90f807721ea040c8ff47e18eae2cf43a38aeb22261f8454e830d2066151429c8555235202fc900839516b202cc905836d055e19547525033a4022d5254ec747167a1d5c54e8aeb072e48041579032953b2cf488991a916891f865b28b61153a15042a285390aaa057c1b984750fc22d72889c70516911f2e3828b648eaf2cf48ec87568f7f2d9c1d9475795d61d1c59e875723b648543e5911315d51d2631f89bf16b62d7c5ae807702160f8409f845d079a1d241fe87bf0fa51f2e36684b709661bdc31f8629099e13c42758b7717162e145bf85d30a7e0f8422e8421079a110c3e583faa3b7476c276875e8eab1efc3aa51dba3e6476c90c921709ca47a490f870313922de490e8b86a43f272c5bd8b89243b01dc90dc533021647fe09f916122c947ce278875e8eaf2cf48ec8756a3bb14e48d0475795d62cf43ab9113a3d22bac15782bb22251d5e59e875723b348544258b44a37b187c2c44b718f6e2d46428874d0fd9212e29c91a48ebf1d7c8ec8b8a8ebf1c1c8ee4757967a1d1c5759215109615243ab8b7716f22d6c29c855523520c6c0b2835908ea2a845b9854306d61d7a3abc84b0a922cf43a38aeb23fe14e42aa91a908ea47cc2a1815f0eae2d8c5c0836b0fc11d5e0af854308b60c6c2e9921b0d520abc5a890910eae21545b84b51a37a2d4290dc6cd0a921bdc324864d055e40d2425cb3d242a212c5bc870316f5212e5758747167a48640b292170a8a14e42aa91a908b611d48f9854306d6212c3818b83055e46f606791bca4332d8c3818b64a42f47745c54a9d96c246a454e52158e0e2d1a909c69d242313dc5b650c389ee430a907c5f32415483635086c4a4171a1435f52098166397a8dec0752379481e2e886b8a3a7174c03a83cd08051276275849c8ef7152c1c7877a8f97477c3e551bb81ea08740794a9f88f6123a3f6c0b302f91df6059842108751d1e3f6853923de2bac3a3877d153e1fb429c85450302468425b84e523a647a436986e70cde19fc34691bb0dee239c474914ea377272c8dd8b88a3a71fb454f81810a721df48d08aeb0e8e474c8f4c31b063227228e9c7ed09ca14e43be8a9f0e8e) (ReplayFast.packedGroup 6 0x1a7437c86d50df91a062e381f8869b14e40d28aa511f623fc34089c1170e2d7c920834d24f927063668381138245ca91ac00f0111461e277920096f3135c08585390a66048c89b866f22e64c9c5b1923524da2de48c3875aa64f13bc8c751378246057c26b810b0a66460c24887eb0fe6435c3aa91370305461e8bd9186a64b1ecc3a5521d8cde4872991c123021614cc18b927121e61cfc33790d722e649f48a08b648d0314e4340523582be13b42aa8471016648d45c0468189de1a02990c0a5005120ee052883aa63f2e3c9388b58a63b0df41db531b8b42158a98cc38722ad01ae305806b00154c5e1c1816b23820b141a5834f014a42fa98ac61304b14c4e29887c8a26b14e4369837d226a1ba41db93118ca61552987d25508914c3615c8240a617143c2aa530987064c1e34283b725d34ba42b15305830206aa981d2a90cb94c068aa86fb0d464aa48a792ff8d1a158a97ec6cd22a21a7443986f6a5ef4bdc4e552fba35e2d2297cd17b028143ae40390eb10114bde38089c8a5eb1c045c351f7863e47da979c46d25b54bc65a392ef8e022d22976c09f04b14bae5228701148d458e02f9162a5d3194435f52e7a5524b968a786f6a5c7191c1db52e18082002296fc3c90a4d4b7615c83b687e30fc42464b738c7e2dca96dc52b0a9d4b6631f84508d031b3434e86f711ea1b1437486810cf2170496852d78b82168c2c45135897212dc1be9134a5ab05ac8f649c18dd216a48aa89c10df54b4e2d492d18c0e1622967d0f706954b3616286d9069d49ee067927b088d4b2e06780f2a593033c0c152c7901245ec4028793024a050c0a3810300d20b7c12082bd03b60bd2936c16724d94b1696289c509ba2e12962c4d709a2271a961c07115dd4ade37b86f90c520d9c95b8448a583057c84752bf82be061295ec3ed099948d60679234a47f033c91f5231891a48c421e52bb8a6242ac918848ca5731ecc3ea52b78fd21d840c352b58e96435c8ef927fa4fe060a959c5af07a93bbe0678eeea563188c1ec52af87ca1142956c7470dc54aae29584d108d20f3494052a98c4640ca953c4210f654a9634d866ca547011c1eb52a18996055294fc5f524154a762d783daa537033c0c3529989ee4a5e2fa86c4a52b018c0fc5293a296153a948c6cd251f1a7437b528d879a4a2e0598ee0a51312d426481568be317c42c45287810a42da942c46d0a9d4a0e3f3880aa5032a7c2ef88070a9d49fe2568444a4fb0dd40b3920ca4f714140c1527981660f343e652778a72499a93ace2702f149ce36986e8a2fb45f489c52538166494a938c125062e472a937c38f033144661e6853122322a7a936c3790e991f968bd87e4a4d7132c0cc524388e6490a934c5f50d7d10061f080cf08021f928c1d183092110063e78400a4cf13b42ab526583da1aac2e75263808202223c5c2b10e361e2a930c43b24bf1f6c3a845f98d7e17e42f883d8a4bb016c044443589c20f3408584350a0a213a92dc38d24b31b6437c52578df21bdc1b386290312111c92ac7e70eb947c633791f0a4a714d471387d702f249462828436a49f43c409f524d8d4a0b24336524b895e1f442005249884618e4228511782d6067a6ffc03d0111100e20182c7a22e1232099c133058d1f963ad87e51bfd491e8d386f6a48b00ec05e80170111113e308844f084d490e1f28452a31747548c55241824a0c5c0a3523f87c2111291ec04107ad48ee04d80c0a47313bc2aa5237896a155291ac179246737dc0c14435879a2a7c21a92318fb61fc2890c4e5233d443e89086830a76443a890c683224148be03483fca45b174436142c7858e0402915c5af07b143ae2ef87cf22f612440a0866f095a43aa2b5c56b0f4148a629c8558a44f13bc2ad52258a0a1112911c593211548862e481f8a43f128488682e4a43b186c2b1433986721eca90dc6cd0df548661e68a9e8ff31c6c3fc40c38186000c16e51e98a7213b42aa51d987c2110a8e9c5a507b1460e8788140a2e314dc2728554a2b718fc89fc6cd0ded444e88986f688871084221513d85a608a418451398a5e47fa887c4e90d7e12648b385f1221d448e24c916702360f62890c5f90d7d443e02583d8a1d747a420050d18e8e1bda867c3e508252bbe1898aeea16b018426650af886a110c8ef87d49bff14fc8ec4de58c0e433a431c5431bfd2186299915a90ab086489f4851836e43aa427c47b216914f629e90ae909b134c8e941138b6e044a1a2c01f068921262399170908f14f48c141c98b3e0722389c1bd0e25210e0df9122907706fc89c48378b1a1b1a41ac1bf0e2520c60da913c8e2b06fc38a482f840e3792414c1b9221d209610790d0901f06fc8904257837a095a0c3c543030d07860da81e0858706e416142c183720b0215fc1b9057d07960da81e483c706d40f1424b836e092a123c1b7048d0f4e1e083d2838f06cc0e341cd83660732222c53f0889124623d8490891b11ec246418b8a86062a0c1c543030506262a181888deb150437a44498a7e1122221c53f0885111e29f8446839706cc0e541c5836607123a9c80f0ea50f8e42183e28e73210c39c479b90861e6a40bc84f10751f0642787c08e6f213c39b4765909e1d92409c84f10511f6e41b87da8e6320dc398472990921ca23fbc849108d1f2642887c88faf21443eb47b390aa)) (q (ReplayFast.packedGroup 6 0x5fa9bcc53b0c461a2c3715377888e4dd627e854ea6e71bec37e86a722d94dc6023936f813602ea9b6c09f01754dae330844d0cb11bfe0fc86a70b921bfa889c6e922261b9a9b4c1b503720bd22d1c5a3100d4d9e1a5834f02de0962281c503088949d693a8758a6cb138c0a153638c421ba29b0c16b03554d7e288851306a14d762128028a6b7148c0cf535984b2184c306865ca6af010c023849aa6ab1d1c37451138d9a4aa488953538136035a8bed17d23954d46239863f0cbd4d3e2ec934d8ffe1db23ecc3cd07c214ac3ec534b8bee197a3bec4610ef94d261bf816b069d4d1e0b5819a899312e42648418a68b1c044ce534386fe066a9a0c4d10a6611b4059854f0a7a201c28287d70bbe10ec90e849090471c9c411533f813e4cf601d80baa677189437453398da60d3a21ac12508694cde039813ea66b02cc71f51258216135c0af9124a65f135426f89fea4d71a543498a62a2df49ac2ab84b7097245ba935c5130a220e1c93583870df11f6685592bb0fb21f3c35883faa49714fc1f0924aa65b1f4425751cd8a6604948e6532b82be1d32994c6250ac54c9e271807324814c3e987818aa647149437c52318a620f349185125824e4494906531f8972155a98dc62505494c165d492f58e022eb2970cffd0d623fe2962d2c525e64b847f882811d114bce130827704ea3a3a970c26904d63a8a962d1f71f2a39ac1378f82a3ef47dc734827b1f114ab6130827904ea405a93cc26904da410a8fbc26504c639c28f6d0471d6209bc7fe519da33a2ab41bc8b90a33b0ddc1bd8aaea163136c85851418c4a0a7a89ac123224a1d3288cc04b001142c626a84e31415314629884908b8717142e184cc96bf283426e8c5096b70e7c3a345a38fae10ea1cfc5a326350d960e3839f06c92d4e31280bc969f152c2a4839a91fb04940a148fb8d261a545fd48f98d261a545ff478b801e096221ac12315850ffe23a855885270a4c0a4434d85660a92084c4db0a79041659e8a3d07fe271421a81a5154a0d345a99187170e2cf48d78b8910962dd403984e10246057c47e88f9226a2d7c93687590eb61d7429a80b308d6389c8bd873101e605e48fb80f9018e032c08481050f150d364258b7500e6138429c81a5154a23ec47f834d17124b043ad917b24822e1c34284ef23192a8e35f84c70d0e106c550d2e1082510d64e28b85260a2a9421a91af17120e0c98392f4886b10d45c388fb11fe2a843668387260110d62978b530d0a2d3c21a86bf00e617d45778aea95431c045c4443591f623fc8e384f308d22dd21ffc3ff137510a6713817c87ff2cf41ff81a5147a14cc08584d70a72212c21491af22322a8c5558aa9117222ec550869300e610d45ad84910fd61fcc4298673027e0c7c57586ed05724b74374874706ce1b242f286f516f318a432c4b5b8cde158a21ac5330c3602cc23584349547212c29c92fb16f244dc091815f09ae042c299866f22e62a8c5ad807321620502551c12324da1d6c359917b239510a642584d7034a4504551919d0a72048c89b866f22e610a435991cb0e7e435c93692c1169510a626b84289547212c29c84d7034a14cc91c845b08ea47b45508aa300e649e28f6c539247244dc33786bf0c9e158a8a0c84b0a72135c0d291ed2282467654d8aa9233a2a828a0d1370cde4ab4991914116b14ab68a08b8ea3db14e40d284ef24724ca489b866f23aa1afc47a85eb0c9e242448592aca233135c08584ef264e1a84337913b0d8a17442fa8aeb226e2a84038846b223146261bd8b3887ff0ffc4dd51778a2643ae1be91ec9dcf178435f4ed989e646f48ea9176971b452c96d43ffa58a28f459e8b8d21d63b641ff8b8b021614cc0d5838325ba02cc575831f00e204fc3a08e2702f205740b291ed16c10ffe08592c50a661a8489d8b770d0a1afc2e885f515d601dc1e68a9f0fe21fcc3e8867323120ffa76cc10b258a14cc97981ab07060edc99685630ca602fc059846d1dce1bcc76c50f38e022aa2214c541021614cc23d8aa916c6057c365842924d943ae2a0810b0a6611ec59e90eb120624045aa81250d324c7c5c5831724e243cc39f87410cde435c3fa8e270fae4b041ef8aa70ac6186c31180b302f20574282816508762d8422d84610da645cc1bf834f16fe143c1668de508a14c7e092931f06264a7c575531f821614cc879866f0d7e17cc8cd8b76a1d72cf487581ab265e042c995931f06260c5c57582b9076e0dfc5b1933382ca4cc623680b30a794cbe092931f8e022d5a875c10b0a6643ac5a792f38cde4bca5a7c6bf0bea17cc5758b4f25fb01c42368aee971b28f408592c50a662cf497e931f235e2e345c781ab07064cbc979c4910bbe201c979532f8cde0edc96e85630ca62bac18f80b3017e11b475f531f821614cc98f890312022d545c58b8d024a0c5c34a92710d9a43cc39f866f0f26158c31192a922aa1bdc1b3914f05e60af48b5531f83564c7c0928b38a63f14cc085932f0922460c3f980710ce62bac98f82b9070e0eda997d32f070e4c7c8bd880925e54cbe337932f16b22e3c18b932aa65f1b3437d932d876e191c2b1532b8a66472c8bd880925094bf6995890312024bf45c6532b967a28f4962810b0a6606ac98c90eb241e2dea994caab117222ec97e50eb80e6211c23790ea938313cc2f984128dab) (q (ReplayFast.packedGroup 6 0x15dc12c534da69a175a6bfc2611a2134d66ca8d6104f23442695c5ad0dd5340632893971a56340468e81ff1a69340610682191a0134ae6958d7f04063432a1fc045272d50f62b881d8a877011c0045439a84e072aa1bc09f04a950d62d39433808a0762a18c5490a9643dc19cc339073150be1ce93f699d7323c675828119f132662e381f2992750b464c8ca504ea324aa16d42d1a1209ec688542d84ee0a046b0542b8e0a2cca3a6c1670e991f6626f87d8a853169c11a8c75807e0762633cc671a1a31d410d8d7ea84f1c9c3b55425881e022aa11c68f0011508633f858894ef29cc53a870114ed507e2e381f6a83b033c65e541b8ac20b0aa0cc05f03ed505e300824aa82b0a9c32c433989861314185830906724f22668cbb517721c045db4cc78b9207ca099c1150265317e0fd8cc71982086410b8cd12812317a9f9c4c3098a0c2a9edc06303e146768ce85490a962ee49f98c8327b5504e0678bb0a7b74f6c558837115594f6e1b9837b172546762a4854b233a2eb41b98aaea33b15242a5836b06da2ae28a9c5490a96467455c93db173d426622090989907146428b915298cf319c11182171a39319e641821918cd504601e808aa81f171c9fa540d80be07d2a05c05f03e1502602f94078b8e07d2a02c5170a164ceaa01c701146d500657e8b010e022bfa9ffc2d50dcd4ff61758a2aa7f731fc9ef43398a92152c1a18396866f0cdc19c4c2789b2309a9fcc59d0cca19c255dc37306e20db455d53f78a8a152c0d74cf599f20eb467a53f583ea00742c453f38a92152c5d08ab106f22ee29f8c05327ad4fbe2e481f4a7db151c2a580d8a7d70bb40f153e980a6079a9f3cc7f038d4f96301824aa7c7164c2db934f038d4f862db85d8a7bf01549eb53c98a92152c9e48398a7bb017c01453db86ea2eb29ecc5490a962bcc580837915194f5e2de81e4a7934f241cb53d58a8e15242a58ab9019e2f2a8cec54b23392e962a3854b155e033c5d253d38c26172432053d1814a427a9e7c15f0a5e05e29e6c80527954f2628c851727914f2e26892daa7930b141a953c78a2e142c37453c58ffe1de29e1c5c9225d4f0601981c4a77f13dc36253bd85ba125c16d53bb805e422a9dcc06700c6114a9dbc60d051a44a29dac03321154ece204910ca763025412553af80764dba9cdc4e90a761a0c24c52cb8c7a0fa422852318816169402083daa0ab11849655051892242cc5a6500189a648c27d0c0630dfd3e7e25284ad0a9e452c0c24f9d8d2a174c35c4eb79d463e5414290429d6747cc12e809f054923be02085a508160f62448c28f21d103068d786cd22aa1a8c47788911f0a15d401180270afe00549cd86e90a7614e496e83b7056e03040ec825926be0b4416d8eb70206224c47f9341120539b60ec92c491bb14ec00448918d9a1bec448864b076d224646e8891037e06ec0098021056602ec14e4891837e06ec0098021038223bc8ab80bd1cda241444880b31d653a1e00980210171237647781bf03820d2c0dd88dd1f3e3e7474389129f3f3e840de81c104063e7a7d0c1bf03820d2c828905520020cc44894de78b5616bc2b147d988d21f626edcde7042a08241108dda9bcf3e8410d82031bcd3e867d08ddea1cb439405d53ada75a40547d8826120814eb69d6826304ea3e329d6cf9904d23fe29d5c63f08f219827ffc2b7017d3e169c0915525524bfa736ce6d1f0a3ffc1408e8a9f0b09a41358eb49cdb3e147ce826f1cd94ea69d48faf04d63b329d4c26f04d239d29d3d0131d2a0a047c5539585ca4e3607f82d0a7034554971c6a30d9a453c37d5007a00e4b8c747826d1ce14b8e1399380a00f3b447d9826b202d3f4e7e9826f05023e3a7e9ce9904d239e27e3c0bb05453e7e10c8fd29d0f3e7c1988f84926b09cc83a48f1801e007c08e4019801a006408e48ef8d9a1bec97186cd27260af48aa86a30df61ba42b191990d1a3a1c47793930d9a1ba48d791550df623c42b182bd23321a3480389351f8d3a1e05a93930d9a1ba48d791550df623c42b182bd23321a3405f90071d0e24d696e89349d0f3a1c73e82711d053f1e9ca8fc7065e3f1249ac6a703e523c63669393057a455435186fb235e23c4178939b0dd2158c8cc868d200e18dc49a832f067602fc9d38e8f03764e3405b889b234d4e9e05f833b065e3a3c80b8f89050a4e329d2c20304123e529d1c18d0146034a9c8c023002a0302803c1bf0c264e4412d48f1a7260af48aa86a30d9a1bec8d7939b0dd2158c8cc868d1d7202fc80f88f11d924e34175905691e302fc8038e91066a23be47788f1229d401e9c682eb27420cd480353a18166290280fd3a12746407c1378edca74709c41438e90a74341a480782731d914e7e0a68086a73b006c00e91a6a7371b3497186faa73300fc9cbc5ad03b14e5619a833b1fb54e4e15b83b6a723008c8d3538f8d6e3aea9c6c0b3147d4e2e3998810a71306840cc4b8d89a22e329c3c1a7233d4e160859340a70739441348e4ca7030a147c4442988521d629bfc0b114d1435694981828d1714ec34590d509314df67138176a6f742b40be4935926a24dc8a7500380f600a27d0c20f1ef53ae630991f29d6f3adc7d0826d04d63ae27d0cfa104e639b275bd0031f0a0a147454eb39d661adc75b5295802600548d3417f8b924a520bbc1770a02) (ReplayFast.packedGroup 6 0xb141db8303259e0b6a90fc4e7243d4e7e0dd82daa59b0dbc1b58be095772aec9668acca72f003400780d2a26313b42389130a4ab1084067818324aa11129c4c5e50bde45b2780cf9b23623fea77bcf111dee09a47805387839e08e29b3d00b0d6a40a29aec3c70906133298fc2cb263d3ac6758848b1c854cbe2b885770bf54c7e0958100a62712c425f8154a54312dc95052f3838206f418452dba07a411c2458f2ea5b340f481f842b20854b361b592cca5ab016c01d808a915311ec989489b915222ac01443fb9136226401442c7858e0fea461c2e505b619a416848c19182230c014419b83360674289931ea43314c490c52cd86d20db4562529b837a4fd2940c1bd281d49e610a93e29f3b0c547ce526f816a4e823f6c5350fd9113e287844e9b3b138c6ce524184ca4ec28fbc03d273d46c6130927896bf42c45af519da5e647da1c5c38b25991c7e271924087870f0c38f43e387860f8a6ccc5491b31125e2d78496a2c708ac8b15189825a4e22448c09f11214606271932ea2df029412a515389de23d2424c13724dd1c4e1c492d48393152442441b383660722146c28d0e2545361468834a297134429592809f7704b47dd45f189ca17c2879c4f1270d433e0d2916ea15f14e491c50938da64472824c2cd22d53fa622b845507d64d72633c2c503a607446334fbb83424602710c527089f029c2274ddb8d5246c26d1c421215d367634a83170d71202e236843d10164f2a6ccc483078e13dc34e84cc9b23417c75d8d8988664162488c375122135fe34285629acf139429b84989aaf22ac45380b52001354e34e93be9a9300542ba8d458462076267ac5250dd120be6ed8cf5105e3e041098dee9a7f4ea49d34d35857217d41204d2385720ef2690c1c3200e0a0c7e94347868e149a68ac46b2001344635b8f8c9a133acc14f4d0589ea0f141e385f7212534062a48483078e33063548cc099fb1b4c293496d86f24a6a4b5c45b1382117c234896c8b4714b422f84210b464f2a405c7db101525a64b487070e0a262a4b4c9690e0225aa67cc3c9078e4b6267acddb1c023e641008fd093830f141e389c099e314ac9bd93ca99df2524675c4f7240133361199434999713dc24183c70d42330609884cc997b04b48a64b8d870e03020c2cb8d030932d61e2939a995304dc1854c9d839e0acc1214c79852e158a636c979079a2612633c30303d607b43c786dd069d317e8248fe9040e07f471094291f752e9623990ce8be314dc24d4497892e0f6a2f4c5e90be1218626b886097071704307858896ff13c47114aa7819e2d023bec0a52629130e2628293076e2e94a0284c30a9215142a584b30efa2aac5538b6d21e51df61b3877d280a2e9426185490a8a12cc5218a470e022db4522477d8a960a4c26283bd0a8a06ac0af9405174a151c28b84c30a1612cc5b6849d0dd2186c5c18b7f170a033c29981870eb21f5c3be4b838a8e2e0c3808b81170e119c06784d118bd2e0e2a3854917062e3c5c48467019e136c62fd2db2296061a5d2c29319262e94a258c0d981a317c6a482751a09317e1318d7e981b358468482691a7d02f6006801701792e9669a8ba504ea0a0c6b34ba59a1209f46904b4f808e14662d58008898b4fdca028cf5167a0a4c6788cf9098a098c13e8cef289633f2262ccf119f209ec64742c9981a30243808c0a8527146428b829319520d9c1a8919d057232a428c851705260d9c1a8915327e64fb40de84c3098a0c1c1648b4f27b2327462f8ba51a8a341410b8d57043231b46a985810b42503a5d2c5190a2e0d9c1a893d918ce017c0fa85c718f20cc45d24c799aea364410c8d1098cf319c65a826918f2085c6ba4cb59a2209c43288d20993b32a428c851705260d9c1a893d9280a454c9f984c3098a0c1c5a7850b09820b5464e8d2b03b13276022803f197a32d466082231aea09bc64e4cc198ba09bc63c4cb5996a09bc6c84cbd98da354c1118d4481bb151c2a5800d001e0372654cca9052633049e483b50a8e152c06c8cbc9983151c2a580d9199932a626184b316da151c2a2854b27aa32a43808ab51973033c5e34ca98a8e152c644cbc9019e2ada260c5c7044a169c0ec800d03e90a4ea02851705264f1c9db860d0c8e47cc9b38259059a003c011809f0982322468a8d89199a32a414086471b46151c5a084410ca63672644d405278e191c30691f30526145c9b382cd04b2003c01184c1013e4edc5a78ccb197233041408c8899734f1c32394050c1a096404f91f30526145c9b382cd001e008c2608b4f199633ac65c82811a4513062d684c104660762665c647276e332c6cc8ceb8de64f525a7d4050a92152c54c8b4923120de46418b3a898318340df84c1098643dc2d685cf0b110ce612a91f3001e50f2149c293076a4fda149d3c7052643dca02833919ea20d43068259002e027c0f8837d285d0a4e28b850b0dd2501419c82930c1a09640078d01272e50146758aea8527142c04f829328990ce619c82b928610ce62a4854b169e0ae419c4b4f8456513c17c8343169d513e26284b302b2501428b82db278e183412c800f003e447408e544d8a2e1ba2a17cceb167933d6a178cf4a897027c1495449838206fc1a94d579aae35241368d949aaf09a41418d56a88f18642c44825836a2092a22c2c50731510e02f8086a883))))) (q (q (q (ReplayFast.packedGroup 6 0x3e4e7c98fa504123df275bd4d11d6e09d413b8ed09d6f534475682811d6d5346141828504f23a8a782d4d11e0a39ac1438eb69e0b09f478254d19f3639e413d8fb2a57b20fc95e54cf8d320bdaa5ec61523e552c68ef90d724fd514629d86cd0dc54d668fa86a904ba185437b444988ce532c2248189900a0622977c6d90ded39b636991730a2651242b184f70d821afc265869f0d360e7c97783b5017e51442c48023002a193c2fa93591cd951462bf860d217a4b14a1482d302ad4bbe32883bca26b138c29c919f1096139459f83ff16860f345a0853100e61ca635e80b31479185e34e9298891b185c12c41c9947a1c045a4815f09b603043668367039244744dd8b43062e0fc6085913483930fc454c81c9076a28f4297848d16760e04977448d89b623a44738701169246bc59c927d21ae20142a7884708ce2cfc9a88b4083930fc454c8a3d039212745a143f1a8a22e345a441c989aa14cc23d854302be07248798b450e022d2406091af06ce2ce490681270d2a12343ac875b0e52061459f85df07e14a861b380c11691123627a8695024e07240af854309aa14cc23d90f3168a1c045a480c10d9a0d9c0c2920d08b61d643ad85df0e520ef4248848d07be040c1e592a10826192c37b41c982be19bc8798b4529622ce409387011692030436683670dce0614287846908be2cfc0e48b40a96346bc5a494518e0243cc5a253778216218a93dc367030d30ce09886a125e53016602837906d630ca602cc0506e6306a0c4c189030e12a4a5844a5a3be435c93d44498eba4ddc3f384a508912aee9668aba9f3b137c7ce444f8a46113a90cc4d12979466e26992189033185ca28471985f20d0c38c881904b9319e0dd8c66a0a314cc828440389a6100a8c1c4d723351f3626b91828d7b11743e645e78bce1af29bac4d908de033c9ba54cd89d21a0c8c753cd819e2f22947c36f1739111e23394cb2799060e0678183088d495e36c928e8a031be41b380cf08ce140425484a524ae1414987537587c24dd2a65c46729893c1613f8e70963f01cc58f4aef9c7203ac782456d8ada19c20a3c071028d01de03b8aee828f0c4c0a354c9803a008c1e380d308a5531e2f586bea98b477c86b80cf244b06240c384ad2449530e04285f70991178e2f685e2899313d426481568bc7178c2c452df89064b7a823d07f2036099c823539f83824e7aa60c07d216d52fe18e89dea97b14ac24654bb855a0abc57554b980d2055aa5bc5f7082552d67f7826f1d411f063e0881ca4f7033c93d54b380d2327293dd27b095a11229bac75d21ae1f9c402937508894d2e15c934a8a031bdc37c862906ce4ddc0c385010a0a153c9418446a50b119c296854f100a435c8ef94aea32314b494246dd8b121b748c854b18a02153a37ec6a9070a1bf2a57c42124ff033c93f54ada3be20148ff53778eba435c3f3880526ed4c360ed85f7261945ae8b5914ea9570d6c59e54a982161242971c6cd26f24b8aa53c35b290d4b8e97186f8963b2c643808b1ca94b0c4418e89e4892f012c24b499386220c744c954a386de2e42a50c8010ef105b608a816ca93f09f421d52cd86e64b32a4ec27524f1526e3479110a933388c25b9154a92f081c9f85495838206fc1a551bf8d1e46fa90fc53b243d524e1ae948687fb0f8422e83fca9231bdc824914ea91f16ac2d48498a91b010c08e41838fd21d840c1548b80b600a25b3cb6702f9522605983cd109d4c7e01781ca82db05b498f44fd89fa05f22b6c56d1071521e29a9484a1b343640c353bd83824ef24b6c16712d9263e4c781cf13195216058817ca907018c0695461879a51848ec50c9a19218fc23a850f0a22114426386f6a3b311748ec525f8842497c21b5481863a44d295ac0cf08424ad40be547b855e28a2a30d46128f551fe1e6947aa8fb1ccc3f9547b89aa14c424654798c7e2f1a1f3c6ab07cd0c6e18d8311160951de14786e487ab16ac1ea54758d9a0e4437c54218d1a5082a39c0cf13a951c623a91708fbf1f7c21d44278c2e109aa37c461215551b683684331d9948fe2358421247d4446272911087cb13b41f2847108291f7e07a87330fbd51ae39580f6954311c41f284ed154244c286cd0d901e9432631f847507fe43242aa54678a86519aa34c6a90ded519e21080cf08c249540c184ab0f921d62a22c353288a0d42a32c71b0eed518e366933aa8c31f9c3f844438842477c3d984ab0885517e1b58ba887d307e41f485c908b141962e482409fd73efc83281ff1fd51ab62bd85830d5a4d72a2ec23903d2090aa2dc05b01a54ef60dd93bca8b301d44d942b385660ef2a2bc6450ded51561e689eca72b379c1ea4c0da72a0b7204ecc0d0139514e16c910d1acd5146055825ca89f183412d443d837606fc14e4439887213f421e544da89a0de41ba8bfea89b308c1bd8bdca43f1a3c90f543b896e12e4184434d839e0d328e9c40723a550c615b83bca85f12dc25c8306a81f016c04353f7941e0f3450153f58b620a54a1953f385f20b429f6c5af28750bf609192c885f70bf417d84cca7c71aa437e53d98966149a9eacbd506f22ea29a8c63f26a14f2636686e8a78f0a7c3688eb2a6a307249a88521084617b492353aba75619629d8c46918894d9e9b39026a7530e041db53a784564e8602f808aa43f487c8b352cf86fa) (ReplayFast.packedGroup 6 0x20c25a0c1e5278a175a59dcf171b960fdc78a4aab8c4a49ca554c38d22ad2a9623493ca9537437c30687a904b522e659d8b3d027622e45548701155646bc3668a9b223a049418b8aa508da45f245ccb3d117622e459fc6851afe1a1c1a0810525d20ef259dc39d0e0e2aa4556d29f02e52a9e1b7836b17bd2a660e081bf06a9065e09681968f9b1f345568369155d21662a48cc090af04bc85a47cd86d6528a394c2731f050cee2ce931e85e30cec1788b908d7b2d1435e89bb09e21ca43d2c5390aa91ca63d28729034e2cf451e81a31532116c1d883a708ea2d0455394c50e56478a3d2c7a516921ca451e81a31532057c27885390d9a155422d847708ea2cfc5a08aa707c24adc92a86a9024e2ce23d2c729034e2cf451e81a315321c0c5a390af08ea02fc06c8aa7016638ca35ecb45147a1e945a384ef0d7a04949008b388d7b1e945a390af0f4a2d1c277845b10ae2cfc270807308ea2d0429a80b30f9a1af45a183cb27351f361f0853f09c211ec08585330f9a0504337873f0e8a1fd43e88691245a2da242bc7290f4f15448d247a582761ca43d2839d020a14dc3d391a5167d1e9e09d87290f4a0e7408281a5153214dc3d38b3916764bea3d3c729147a069454c815f02464c9c39f90d7257e423c95047a591d2239c59e87030dda2d223aac47b0e921d543e347298f4a26ec890927716862cfc26b8531079a1e9c5a3922708ea01cc3948b408f4f1e9489a89ba8f4b14e48da4757a3ea52f475c86f68e9b476426c852d24b10e161c292ad23623fc21c2cf951f66099c7c4434189d214ec8c5424d86822f4c342824c870301c426b909d0e990d0673686b705720adc126866f076a2bf418f831513b22e6c3ab838306fa2f3455a8ba909aa059c1a0810320a229521a0c38517aa0df45d486cb06ce1a4c5a287a50dea18a41da824d07062ad43ab8bcd0d1a0e040b3813115fa054c0aa84b509ea2efca7d825528b6215c1a087a70f9e213242bc6550ca2115c5e380cf08ca3bdc78682831de91e961da824d070a2f543378383156a0df45d48757179a1354346838102ce1b2c0988afd10ae21643d285df0f9e31440a981550682195425a84f50c962efca7d91e128b6115c5e34c51820631421a0c13106ce0b6c0a98155057a0be427a833d068253ec137826904e239dc7f5803b16a50e0616c950e849b093463c83810d7e2f4c1da8b452a263d843588f64aa270e0435f8bd32a263edaa8bc01105a10e061268c79049a08cc57e83b5168a50a42608a551ba20e047a1820b1ba541ee1bf838305a10936736824d07020adc5a2424d9cda093435f8bd31f6f1adc83d424d85720b741268e6d15fa3edc0ff95171fcd3ede7368fb72a2f1acc9748bd2aa2b085c1058f7e9cdb0adc5a283b51ba229521c0d51317a6097c52a835b17520e041bf837d212639b48b98bd5156a2e6c5e689d90a52057c085908f016e49d2a89d5152a262e6aa8ac37d2a2354445d45513862a544a83dc6b320f5544e15c8afcaa230d6c52a440388d60f34201550f877a054c15c82b718e94bfe31192fea61f18e495752a587c21194067930e8cf719ec16692a4aa1b064c06c47c18f3a20821e9c02d0b1e0fdc24583d30f82176a9dacb0d161e1c1c58453438b320a149da52e7834a4d0a925c3e109c6492c3e386b70ce6468a376c6cd0a72457c37486ed0cfe4b9aa85c3810181542612c8352aa0f14e4a315505a552191c89f528389ee481292cd2830a9d38861c692590df6132c25e8e21222d540e29c91eeaa03019c0fa4143824a0c5c0a14f5ba34e44fa7a5c6251afd3c6e25f84b102ad1a1e34385a10d7d37467ae8dd11eaa098c13e827b1e3537466e88f39050609a41408f1b9ec63d2ca258e569ba3374478d8175017e395a6e8c04905b23d94a8081d905a6089411882331eb63d046e88f610cca20942c78771102e1ac433855018ae216b47b18271050e3d2c9768e56a9570d64a55512ba25620c2a2cc5c7225d511e24184850a361474a2347c38b361f0a58fd45900e22c7aa2cd45913fd53fe2d283da8f87122c40f87c30ced53f617388288d8f04c427a83e6839b166414186c721c60732a74c40b29d14fee9fd81caa9f7005c007808aa9f30a44a145007802e003c0434fd3a00e3f4c14382711cd119ae81e8fad03fa3f72171c6670cd60b8aa7bc665058553d62ce8035039553ce2c981caa4a70bac92954f183fe072aa77c7790f0600160f28005049553b69b893af082953ae1b9886291fb0c3c47e54e98b4a17ea8d1c4e12345539e296846d23fd539602d9352a823065c02d9410a95f069c8da524fa49e466a92fd1df21ae057ca5751118a6a44446b381030796497c0bb54e381fa043a9e7c42308b148ce0af9233279d5386052825ca1ab057c26d852f21a9537e9c580f4a9bb090c11d805f03f1536e1c6816b24b24294265877d033d494e88a867527d2159c1614247848e162c0f1418b82ce049c1ba818a9e0b016c044800f01ad3ade75b8f049f4301d423580028dff1bfc7d08135033d2cee59e81a7147a26ec082917108b61a3c8b991111ace2cec08183cb24da494c3ac4c6786fa319aa6cc20527d507265a28b39168e072454c46158c2a096aa6bc3830771531e34f869b0b1238a4a6354d58c7e4a421f5c45108aa0fac06954d3802e07d2a68c05503c9)) (q (ReplayFast.packedGroup 6 0x2eac4739385174d09361bf8387133e2df4480899f049a0e0c1c38b8b14ae182c52c4b8b97160ef415b8b4706b602c47bb4b8b8e022e7c1de82b9056e2c045a483151ba12e065c589dc9203267c1c18387049a2e045cf8a5917ae277418b83bd1eba0adc1ad890097030ef415c82b70e022e745c08b4697171c044ed4b89996a239a126c24d07792e1e73f8ea103fe39aa5c0c9db15fe295c1898dd096d72dac8e84b7da60a2eaa305c7010c152dde52c870114ad2dd65e88701179d182e8798a54836b06d42de860a96e737841038f7e8d0308e4340824296c70dfc1dc4b6187ce19024e4c30f062227225aac1ff20692d0e33f91e08adb459c54f859b0ad92cfe3379166955b1a8494b47e58232127a378c461236912ae3ea843a880301cc26f812308021adc3f241838a6a057c2a0842108c24954964818309561d6437887c8954713bc8d284770be644ec29b8aa2948f11d48574a438a66042c1b994eb075a0fc250cc38f27c51f96067846507c2048c3f291a2921306f40dd823a885314d4059815f08524242483c0c30a9a1af2482c3f1075a4dda481d0ef25790b1e26983cd08ba0f8416348f7861e47320e4c10b00e6466ca3e8b6e81871af40e492f10186127435e8ceb0d0a35fc90592030d0e1a7c34d88f3253e187c32785f3272a23dc2c488ff83822daa47bcaeb003a23fc47b941f08da0f3462f49018d7a072497848ed845e5022475c13105ae0c2245ccf4504323cd20c4c0cf26ea532c0c4475f8d3e1784362411b85724a6493485f50d3e0b64a6e40c38392030c59e875f02362ab4521411b81862cf40e487050ebe2ab452340c3873a22e4082909311d60e7445c81050186072408d89cb09ba2424485911d0d9e1a3c17392ff243e239c3a3938d171e474434a83170572179496394e682370e7445c8105223a1b3c34788eb01860b9c0e4870125fe487c081938d02360b740ec926916c6546c99984dd25ed23ae1ce88b9020a030c4e38a4316c2059409289031202239c90f8b8b02060c5c8e1936491731af41de81c911e64bc2061c39d0392030c5aa88eb11da2cfa061c6bd120a030c45c8a1881870e741c180c3020a0ee2061c1c9299a4bdc1c181370d1e447490f83b725ba158c292811b15d6194c0cf940f00e211b406149058d7a072459c8b73120a2e24a6692f0920b2dcc3808b43170e24148498b62920b072497b8907120a1c0493690d7100a4bac89c845b25fe4474290874708be2e025a1d4cd16852dce0e492f1073a1224082899f877a23ce34292e891d30df41dc48e78a7613a4341918c917322e44cf41c996e62cf4479848916ea04141de8b8d235e23a447381c922a24ba25bacb73167a2e348d7921303912dce35e8707168e1a1443986bd25224852479d53111e61af45c38707167a46bc5c681c891e71af434e92910c5223cc6e6920311ea27142798b7522b62dcc5bb8b7caa670c3ca9755318d9a4472a97c1252a5b1d248b091ca96e30da45b883b2aa57177c8cd55298c6e1862a28c68f28a1549ea6d8b6882730074013813926b954968f391a2aa473f6410a8fcaa3bb54546f54fc987661ed43134fc39f863f3419a8fc896ef14b48ee4b7396ee11a45b943f182be135c1f8414789ba04940a3490792161c04483551d83e6331c353913eaa374bac5214905aa3624120b8c023004e05c496f4b81a5962e02957c473255d2d56a8e8b54a5ef4bdc4e355218cde457a201c531080505168788144a6ef14cc9bb551f8a6a3bd2a8ecb570e022d62a8dc9010e022422a8cc1a9224120361d9880d2795444e29d86cd2225544e22f913891e71a0c4794b7788ba117c5bb54ad8a5a153a8eed4ad23b10fae27791dc832b12dc8d040a3832a028c1f580d8aa1f114c3204b418b72083402a8b40a953089415d54a3827a00b403c4825a22a209240bc817225951be19682d0a8571ad43e1c0370f85207e01b881ea4a703f492953c5a22a20e298fc2d90ac53d4617382d08b3b3d4472c8e5104e2398a19dc59d07ee086c19d87690eda449c3ff86710ace176a7bbc0bf1cb13d362dc8b409a8b00fc6a24f379eee3cdc1408f4c9eef09bc1358f3a9047176c41180789ea33ddc7a8826f1edd3dde14382731e993d9698f8f650d6e3dda98fc6b30d623d827a4d2fb1ca7394c7a4827b04ca3d327a4ce5904c63942729d2fb1e92394c1378f56a5f7097c05f52b7a1821dfa27ec0cf02be02c415680f50e561cb4a588e2709f9479e8f383b288e313b4238930b255d48963f1875924494ad6a158b3680df018c06b406b80de01aa950c1b1035e04b488b512586de0c3c89252598a66042c1b5835910c548b6039846501e5489e04d8b52a3c31b3c9264a9f82162a7a8a9c68522a5459e29994a8a11f13bc29b91710d12459c24c811b211d47163478d66a0a3042c26b9050a36b02cc92f872b20a946c600b80baa2eb14cc0858178a26b19bc8ba50db834a467a85ac535016651ba855c5410a6611ec0b287490d964c9284ec53b0a4d423e8e986be9fd718846bf4f7587de0f342358e5f25463dd27c4c2ab23893c5e04081569def040c5a64b6d89962db277ac15f0166118495a4e6d88424ae48554dcb84fe385a660c6cb0de931e60e081bd060531463798b0096d305ac36c838d06a12d162b381e6800b16f430180049063445488290db0aca) (q (ReplayFast.packedGroup 6 0xf144b5450982ce0594447418b8186247c3d3895f031633bc464418b8a8a332c49c832d0a7e0f140c08167019e062c3b0939b0a72228c0b889610d9211ec29984210a11257e87987a789de030c48f8a430f4e359c4af90db119d257e48f8a4301861e9c4af8421002a359c013811d0a8a0cb429f802308f614c487381a5111e02ec0b2810b08c202cc5a68e4b0e9615443d986c902e1257e27790db10d91e9e6b3896110fa228c0858027002a047401180bb08c202cc2708e4b1c7e1e9c4af4a43923e14e41e2939b02ce06042a2832d02e21b24366818512da40e429a814092db059c2988140830b10840b3853f110625b444641418246519a061c0c3030a13bc67a8141240221da0a0ccf5030a15140a08a43123e0f1400a802700460074665939b07f624fc1ac85331de933d648f8141148606142a28167065a424467a86c91e8b14e40b84cf599ea059c3ac875d21de1f9c91f41858282290c0c280c3123e221c7a2916113113d1682686cb0842059c29f896d91521d644b64141830a030c48f8f45028233bc4c486cb115e0d640b2853f084214d43f6874b0f6611ec82651c58a7e108429a87ed016602ec3a58c8b0f653d164438cf51ace21a443f888306b205943f683cd0ea21f6c85a4cef8346439a521c185123e234c1e28cf51196223c29a80b306b205940be87510fb642d41e6896ba736233a0c2ca431e8a0cb40c284f7073a120c1e3870511b61a7442c9474830b290c7a2836b02ce1c144b5818522c2438a0c2c185023e049c6cc8ceea2c30f1c24184f710b21a741ce832d28e93d16061887494871c1452190e3116a25ac0b293cb100e389ca498ef79e96241a521c0c3078a0504434939b12d60d640b288830fdf4f2c40384a99c4e1fb20a0c12d1b31030e48f8a4322c2152c061811f095204947a28141128633cc77b84f312fa1fbc4b851b5879a123a0a0ca43123e458406181251e8a047c38281410e92389c403896b279505062a590e30d3a4d7427490f5127d030e0a090390282247c5219161209a059448f8a4322c225ac7a591390186201c471ce272925050648f8a4322c2135c8da82e719e613cc7a2835902ca21843a4810b0a6654b4337874f1c4e123c18c917b100e1afc0a085f511ca238c1fa93ca9e8b22bc3828f45116946d648f8a4322c246d44578705116a1a74948896b0c524f2c40291df0d0a46f48ec88a6a36b0d640b288612a5a19bc187831924d2237a8b0cd6709de33cc67a83fd0e8a1f464b7953312751d163e88125061e1d123e8c4e1127d1d160b283590fda45848d143fd802a009c011801d07f6226c4538125061e135c8d18073079a1d143e883fc99eb11dc4e04a4394860cb48da8cf50a8a14e40b886cd21c6496445a4cf599ea413492c88ae99eb024486b880519ea40e44b5913899eb059c1b58cf4a387117ca5651b5923e290c1e288db0d9a4e6c2a488cf065a223c0b887490a72389c46988072a25290e09d839d0e0a290c1f588d2948704ec1ce83eb0e0a22bc521904ca1df14fc1e2939b084222a44b750e3878a4e6c4c2504d878a4e6c4be5039878a00540138023003a4e6c44d4f45802a009c011801d07f60e3c8ab4f35861e54b26b3c3c50d12359a736c6d31cd93bde27486a126b9127e2748689093d1f9634487e49cdb152c0b592de9ba31b340b847e589d61f926e6c3c5238933d6091896b030933ce3508cb58a9604dc9ae4c5f8a76126a5ddc6d3174714e499d4b8f8a3a145c266450b8a1614342e14b8b8bfe166430e90e327752e06306912896fb0e9c61d4b779cde3a341368ec296b7537c2a749d586b6521231ac51319e918ce36989d48acb18cc2b2863495ef2d6c37449d5a3321ba24e9c53b230a12641e28588922740d4359904c92033b1c35b8eea91f71adc81c4895a3d62dba126c3b7077a05660c9945a828b09340d28d230c1609340d2927706fe2bcc0a289cf025a52bc278851302b250440aa414586fe182c12681a524ee2e8c03a9121174e0e0c5c88125062622542698145233522560858a4a8e2f026c38b9352909f293c1e68a528c170934879824d034a448493b8383070e439c86d853907fe133c2ac845b0c1627744c889d313ae27542a086cb02ca14c405983cd08f639b221bc7db086d182e3058a5714b229245278a5324d629442a0812500e60f3423d83e1265a0ff2305c60b17322f445e788fb177a2f140928541062e01cc679924a8c1705943058bc1172a2f0c5dd92710a821b2c21088a90e8113860b284e10c170f34059810b109d14ae29589ab00e62bda295c07100ea274a126c37f070609340d083b50a562e6c5d489d914aa182c5e98927124a35fc3428f4b106a49a48e386bf0d7a02fc57e84f30c9e4b145df808f1f41182e0b28125062e182c3a08e27112a2f348e791750cde02c499486bc912b3bdc90f460b862e04949389365179a040c90f452b849a06841bf83870c1614ac5c08b7702ca137444a890117a2487c0819330920313740859330912b059426e87012662040c085921f179d14ae0d0852b132235fc3428f4b0d7e26ec05f864f06b602c42368ecc8a570e0c2958a49121a2e249c28b988a57240444a8b8914a614ac342926925fa28a2480c90117124ef49cd49018a5e2404085868524d24bf457d490182ca1374998460b922a244c52589cf260a) (ReplayFast.packedGroup 6 0x242c17dc68f265106766e888da830b0cb444685490a762e346e841678a5a247c035810910d2119c8ff880521ae0bf44478b8d0e0222d2084c11b123e008c00e819d1a0a04240c0816701aa127c0b38015004602ec21088af11ca02cc23080cf29621cac8dd8e328213067427a811b021206144694109877e067427a8015004602ec48f842100d6030c29f85830906009c1e3801d09b614b48e18805100e389c17d888f0a960ccc09c815d1152042444d413982720e1c8c443338d962e3445a42fb865a059405987ed191e322c19b87b31caa0ccc16882fb1cb50efe48f8461002a008c05d8421023601ac196857f0342142444788d30a5e02cc26d91c3100e389c3eb87ed08760d6c30d88bb056e0974150419d823601ac48f8023003a11e40ce81a10a1203541df888f1196234c05987d90212233a1dfc015004602ec21083c508c2033ca588e391e2a201421880b3114e211c457419d823611e448f8023003a12a41df8489023611e40ce888f119602cc7ba419d80d6008c00e812d01ae05140ce44e7816a241a1dfc11b08f20efc48f8023003a12a60c080d508c23bba1dfc91f023611e40848015004602ec4be88ab08be4822084c11b123e0f14275853b0936040c0c284610211061603580c30a9604b45c686ad070623aa084c509111e234c0598108823701ac879811a827345241df411b830a01ac48f853f023612a4434886d10fe059429a90cf034a108444691210d96220c23d83cd027112a608d8015004602ec0c2806b08fe069444788cb09c23734467447f802a007404483c5004e008c890811d08fe229c44d83cd00e6375223fc47f223e25ba23fc10b266906162a2832d123e060408d8dcd1e8a1b24366818512da22ac4b780730de111f601180ba8703048c1c04463a4fa0bf443b44158e02234a1b5d0131fee09d47c5406b88c601ac48d870708fe0dac20a884b02ca0d644a1888706220da468288e5055e0ecc25487b6882b105423e83fd109625f223ec31d2a5a04944258942882b13d427684e70e0e11fc4a194a5110e54bc4be436b88fa1c1c23f884b0aea1aa42a4888706d6139c4be925921ea234a1b5c4e3063a05941e2935d196a047c469952d06d652044be810318bd046e1e28015078e0074276811b08ee10522bac84b0a031c0c4c4447f909622ba23ec483078e13d442c87030e0e212c4c4446380d6246c061891f08c6261c459816506b211144c084670fdd118e425806a888b139c1fec5830b0e15ec2ba8500877f04b4356418b861e468a035c91b0186247c23187d100d622cc1df8545065a14e4366818b02e21dec4348dcd07f90efe38188b480d701ac2a2832d0a721b340c5817121ea37343a2887480d72444035853502ca0d641e287ed1dea1d443ed8703216a236c63685f109ca040c1df914511190efe18e80730fc101ae00a8023017605941ac83e10a7e0f141df801d10ca262c210845d0a6a02cc3f68ef50d961d2c46b91c523be1ecc22181a3088a11f423f8cb7195618b43158089111603242cb806b18b124e631289069223186c0b283590c4a241c210845d0a6a521c05b92608fa3118c48d80c3123e25dc3e8870312f11f46453816506b2108423085350fda02cc77a875111961f6c21d861b235221fc45390f528a21f42231c91b0186247c23188b78e0e249a231c98712ee136423188b306b20594297854f16a2201a280c68f13a510560438414893f136c942418b8a9214e436691a902e104e695c90b482370f141e384ed08ee52da061c49f0d3a152408d818b0186247c8ab929106ce18a42808965110e46bc98c894311a604e4092816709e64a944b84501893e4a4431486cd0d3a152408d80c3123e00542bd801d123646bc98c81f9027213cc0448d3510ea14b400a80270046007428088c125fa22da46fc1650a5e44e4058835b26f5127e48f88df08ce030c0c5811b093e1b2c29f83c5084214b4488887d23fe201c9cd8961115205944514911923e237c23380c302360cb41e280150afe008c2ba939b1afe1a147a58b5324d21afc4cf825b03b2193c69f810491bf247c061818b0236127c2c180270aea2594443904d0d0a237c46993071e9649a483d8b6a91bf1b2c4b6449f911a2624233849f11690bf60b382fc893f059489c88071c4e2d341e281030216127c4c24617900a470a251c14519f5046e251811a8c17189432c44a3865a009c2c182e705a215d47a5929f0d0a2daa0fbc907031334847e9411b89ee062c061891f0046007408d8939199633cc46480d5035e507208dc18b03ee128c08d86a12531046e4a1891f08ce0d9c00a802700460074682893b031223040d0811b1979128e0fb818b123e00540138023003a33ac4a184670c2e34144758949127623041bc818883ef13dc00a801d094623ac0fb81310d42450c8c7830701160b5c0ab41f78af6007446f81f70c1523ae011801d034204b406b819c8c17062c4a1891f002a009c011801d01aa230448880cf08ce3c2477d94cb04160814a3544a38316247c00a8027004600741b388eb1286119c25184cb025a44ec46081891275128e475818b12860d9c48f8015004e008c00e8d9912921b2c251860b1181128e296842108ce14fc0b380cf244a4a1425187c891d713dc00a857b003a04c43509143231e022c0fa88eb02ad257e94992be8f4f)))) (q (q (ReplayFast.packedGroup 6 0x53408e49158b2616e40ff94f312231db43ff884092170a0c1348d5491d71204243948c91b7337c09e8c7a91a7337409e8c76919731a409e8cd4919312c49ec48c78b7a4f7c460d4a10c6122fe92987249177098c76848b7916e22ec74482711d4522ee14382731fe122de7568ffb04de410a45ac8b504ee09fc1328f8e916b22d473c82611d3122d613382791cd122cea29823e915716dc017821b07f24d3c84548a9803a008c069489b83260ed4a86889b08ea06ba453c4d32359227e28784509137064c1da889787f606ba449c02f038a509c03c488f872251a41cb415b82b60e42284c1b30a1241c22c5c60327e2162c125434786920d1a2bac22b0ae921fe7698fb5050a41f243cc6a5211921de07f811c90eb3ac475340c390ea24ac43b892701861c1c48d40c390f221d44958877124e2e34061487990ea24ac43b892700d60f241e38023003a034c22c863f018521d6035887907920f1c011801d10ea034c22c86451afd21d643b892710f2116c1e2939b124601ac239891d079a21fc48d914b0206434c43a487f80d6535449988770e0a249a43ac8750216225a43cc7d9126621dc49383c5002a008c44b870112564e6c4e080bb12462474236928c90ef21dc523806a90ef21dc03590c9126624ac43c8703123521e60358475034a1e9a43bc7f500d521b61fb8e2490d30c8c1b082e728dd01be04d844d00dd050e271814282b302940ac42c78a620b1a36bc6d72a51219629692fc90b3135c54f47578d521d5a224c0cf089113f613384fc903f135c8b3442388464c3a405c59b103d1fd629c83fe8f4f0f243d3444f8a36113a3f0c29519991f6e14d943e884f02ac213448d815612323ecccf900d51f56897857722511f4636c9490888714fc22147bb8a5a202a3d3d4c900d51d366fb87ec8e8b1a7c2e393be8d5b14bc4af462d86ba521230bc03b2475182e75b85f1854a241a2c3c3a90561160e09e80788aeb017c9f74549872605141cd45098b32422a27ec097282d127e7d286b11f511116222849f2142087c10e8dee893f11146f48fcb04423f62222c445093e081c1048e0a893f11146fd820f20691116102820d0416380220ac445082a3e4c102820d1f3111162229523042208647e844459efa3dec10f8f80882b07f41018b54877f16649dd4187856243fc0f14139a12a132c8b440d5927a24fc382870717f62fe48a892910d3a18a431f91bd17e6117c3a68bea80d70efc06a8139030e01ac45188af2a16030a035c06b02be035448f849f124e061e03583bf1776241c42586d30a72247c0c3917308c21ba46e6866f0c36355a0c3cbbb120e02dc06784210a6a118492f8ef50e561f54a4f91e282730efc0358181123e0e7409c818707f6116c5dd83fd120d0fee29c82fd8ab21e9427881a8830f212c453845d07c211140ae8015004e008c00e80cf247e49543f481270ec20fec0c391f506e622d209cc8b701a9046e25b913e81871c04499406b80d61054061813905fa255427e894d034a14e4933801510f2008c08d44fd827201ac17e80c312aa035420a84fd113e21e4867894d063a3734366877b12a224dc280d521239913f6381895c85fb030c49382fd082913ae265925a827310542a580d50d5e04b409c84eb09fa13c43dd86ac89fb13ac20a81391f76030c06a850112c913ae20a8139025a008c00e838d01ae445a09cc415018601ac4aa84f10346388c035895d01aa04e4381894c8273152c27881a30d5e04e428994ae8187030c20a44b38d2a04943fa449b89320b6424d44a98a7639b223fd2a1268d030e06a86af00d6008c00e870708fe25344b4816b071a496c26580c288ff0354380806b08fe2e344ae447f81aa1c047dd8b8d116a2234736853b270a261220ac0d508fe01ac46388d3082a236ca858707119111fe03588c701aa247c89a884b1196137c6e6884b1196117444786d30a72233c1e692bb267602dc45d4463873a0faa222c5450792120c29c8cfc8877057c0c344319776241a1fec35d09f9035606a892b00d6540c48a40d581aa249a17ec5391cd903de26c91d923be185a06ac92b07fa007401180d50a9a247c1e283c7086211e427985f3083201a417e846701ee1e9c29684d1111e153c05988110e6603ca07bc0f70de240e207bc6f108ce4f2c4028811094a1ccc314905501ee02d4153860b112510c61e28467138210c40678f15078a4e6c49183cd123910c61e2801500461e9c46583cd01764a2c44743fd9256008c00e83bf02d60ff41bf80d7033e12e45b643fd923624ac1fe870512650ff655483bf80d6245219bc4f308310cce1bf930685fb033c45f419d820652e20c2c367257d059e08588fc823702ec23f410982d64b9a061c0d7033d01ae061892b02ce046c45781650212221c035832d123e14fc00a8023084214d40598461017606740c28445131225f4365847b264a45d20cec887002a0074044847912e201cc6e04185915e15245c680c1235e1b344698367128605c418b853b07e225f20b3c1670a5e136c084806b123e119c2a7880521ae1c040c2819d111a2e348d7846310d9067629784db08ce153c404917b100e177c40290d711be0bf40ce890b130a2cfc994419d802a009c011801d171a46bc46792711181061629784db08ce153c40290d7065a061446f82fd0a760ff4259819d171a) (ReplayFast.packedGroup 6 0x16e43e28d4d07ee160c392911503ce0bac16a8d408f8b014c0288d0305b2335c016848122120fbc16a8583117e35021e9c0ad00a2340c2408d5b07a61f140fd8225046634946a18d510b1e1ad439e8d510b7231ac02980511a0635341fb85db103644540f382eb05a635023e2c0511a0601246ad8c6b097612f425890ed03b235346a185a71aa21b0c20c86b50446246a1e9cd43015a31ac66b802d00a2340c24084bf096204f40ab87c503f608941198d251aa2014c2dc858f0d6a0f4c6a6910907de208a3e2c0ad18d604f40288d03090243b46a6848b13660ba610582231a4a13046a840ad80a2340c0dd8231015a249c64a82e91a8a43b42d6891485d302b402d80511a0600fc118808710d24c4c44d8d4b19ae06ec4938c951a86147c28e84bd097e351c1a881750f8a0b546a0830705d20cbc52d47c580a21f14681486980a2340c056805b046247dc67640ad80a2340c28e850d015a0b644348d2b1a8921a60288d03015a0b643e2c51d0a1a0a5c37540ad9a860144681803f046206ec28f851b0906120424384bd097e335c3e28295052e32540568d471aaa05d4014805f1a4a202c16a83091a820bac515820d1aa248c42198d4c9017147428686ea8f8b335c6a180511a0608c424084bd09623514a1490ed0ade16c46a88d4d1ab61b0c24586b5165e0834a068d248b5716e4a6842c18b821f120e6c481125501be28684b1262101466a182c11a4a014469e821100de07343b4879d0b551f1624284830b424b422d5cd3d0f8a330c0318d47075616aa3e2c0e101ca03a464a8c6b1a9e1dae01d805f045e50922d5c5c703ea07e411782e718d60c84075813b027a24dc64a41cd80a234f41088d4704ea07140e381cd0b323552037c0511a7a351c13a81c300de0a7c483406f80de33b20e6c481007200cc6a68b4f192901be0378c6b090207340208518839b01bc63580511a7a351c13a8d51038635340e6833b853a241a0e6c2c11a4a017c0288d3d0422351c13a8593038e1da43ce803b123a335c0e683ef011204ec1eb41cd80a234f41088d4704ea164c0e3876b0f8a0b0469281bd090a120ca4e880b1ab2356c2e492d280df35440288d3d0422351c13a81c3090201a41218aeb123e0a741fb8b4f1a9901461608d25037a121424181cd1ab217242ba8c6b00a2181c2c485a10b5216ac6a88d5b1a9a1ad419d405192be0e741608d25039a35642ba8c6b042e00bc6a381c3121607143b4879d12660144116893f193101460e182c11a4a07346ac857518d600bc10b895f1a8e242c0e289330ed2449c3d7879d073a12142438d5100a235340378d5b0d6a4fe44348d4080df12049f64051858234940e68d590aea31ac01782171a8e242c0e2876b0e4e35541fb8433085632546a7806f1986014449d889292ab147428686e8927f0b9c190813b027a24da0e6c6291a8e0b04692851d0a3612ec25e84b112aa073422c8dd71aa2086437b86c5075a1adc59b82b9187507364aa893f0c520b04692851d097a12c437b81cd281a171c6a886c504321adc59b41cd9a8e18a428e84bd0dee12ec28684b118d600bc10b81cd1656355432986511a9e155420d846508ce2c8249fc2c11a4a07ec115822d18d63544017893e92ab25544afcd47058234941d6895f0b8e08b4a068c6b042e2bd24afc4bd0962354436286b7176d25563798d4b076a33b249fc593127b53cc2db891092570fbc1fb92a31a99247e1608d2524f203946ac93c31985246e1fb8b22922b35342198d5487af1adc1d8832a86cb08aca0442c1858212041b2859f0b32164c6a68d551aa22d3c918893f19290d961b28c9507ae026c1608ced11d7064c87243d799da24ac47582eb1a821214173848705a2351c19687690f5e0f5c69e83ab04ea0d821ebc91f12560f5c6a68039058223ac1758d41090a0b9c24382d11a8e0cb43b487af076a246c48a491f83fe24ac1eb8d4d0072330c9fd8d5918d6039c0728d4f0c9a34f248dc25f123d23ae6a38365192a24ac3b4879d0ec644540ff83ad064204ec4758cd7273e04f46358927198601540f0436599da24f40e18365090e0b9401e848112350d960e181ff127a351c14089551a820b5c66b8175075a0d924aac1db0a3e14742408487097a12fc15e830906a6255466b803d12bb04740a68cec92ab121c08188c2927b24fc16049338546241a1ebc933192a12041eb893d18d6102491e493d927a0b0249fcc6b127b037c0758cc319da226c69e43d7926632540ff8d4f07ae010449e43d79a9e32543b687ff090224fc6a885b90bb20fbc1eb493f890248c449ec0ed18d524ce3b687ff0ed61c9c0ff8481008e24cc6a8923129fe31ac1f7802f00a601e449dc583027624de4758cd69267120402385b90bb2175c1f786b5253a356a495c92b03fe120449b42c183fe120416087710eca24cc49bc59f0b3235346aa8b4f192a4f041408d4692670b043b88765125753c4015802f006a31ac66b855d923a33b2160cd4b05da07fc24082c10cea1d8c495921703ce35442ae94f1007200bc6a6923118d524ae0ff84810002014ca7894f318d6167c6a892311a990b066a38d4b05da12f425f81db061607fc28f851d090a121c1a882d11a820cbc15f82c1000e2d12493c03b0906121c491c09b2915247e1d68360922b0aec11b89151aa1247624084871237)) (q (ReplayFast.packedGroup 6 0x5d41328245054e02bc02880eb18e228f420e829c80a30e841328095090a121c16882f91aee36849f2877f220a43843c28313039a344c0758d9f05aa31ec0288da4836b06dc242848719b215a416881b505f20cc466f4569836e336416281f900c6091e0708cba836b02541328ce727ca44143c2877f21c206dc66c82450902336c18981cd19a6339416a8ce9036a00b49188ce0836f099404a82450a3e147415e81b7066a0d4c2b48cdb05b60eac1238ce727ca1dfc88287730f0a1c740e68cd519ca171c20e81b4848f06dc19a851f015e147412282bd06a615a466d939f05be099404a82a70e6e16d42e085c919ca335410f82eb048d1cde20c87358542241a2b4c265048a0a9c057817514820a740e78a2d055e21420dbc1b703860af416d4419890a120c96941b7836e343a0f3c61b0c0e10620dbcd73057a099412282a7015e121424184bf096206ec0db81e705be365c2d885c90b121074303815711a60a844dd441d844e50320f3cd73057a12f425f8309036e34b40f382eb04ca091415380af05422ce20f3c2eb0376121424185ad1b2e181c2c485b503ce1dc4881841d248215a416180fd19b906de6b98265012a4f943bf8773036e1c7469647258e7a34c238ec20505d616a62de81e283cf081417581e2836f025413293e50f0218a42d4871d03ae07540db85c703cd06de0dd8095048a06dc24094470a3233746c5803101fa0f0438d804f03e91c762d4826515d6087c10e8d8f285231da2d4c2270acf03ac63b455d8412346a20cc485090606f42e481f50b12074c17085a91a3d0f4e10f86b50bad0c4e01982110389079e132809527ca44143c283b11b1e073610f82b0836b0eac075885118c100b6028802d036a07342198c84839b02bc0008265054e0a84575821d086636020dac001039e02b61328906805b000413280510b360f0404a81bb090212fc25882c1015a07ec11481cf039a00b4081848b02ae271409e88cb190e318c2de93e5020a1dfc187877303c500b6114800104ca0254016860327ca1e0c0758c6118d20b4c0da866518e100b60e782290002147c28e84bd097e339c6cb8d39227a0b4c1a98d71066a00b20e6cc731b06162c69440ad83760b04000826500a2166c1e080950b4e06dc2428483039a079c66d8d8300920b4c30193e503b202b46b441e780a200040e681e701d60ba6000851f0a3a318463b82d306a631c419a8af283cf06ec2d38485090608741028c6118d201242e3862103b10736337848b096212fc081815709020b7c0e68175074228d44cb81e701d631ca0f3c481043a236c102831318d20be452e41cd896212fc0ab84811ae631dc469821d1365043e245848102ea294a028c0510c4a50a2056c6650efe20542da862080a319bc405400180a2340c1e98000805b0bac5a540018a3a1434374841900a2340c3ed829b0002351c0568d3d097a12fc6a183ab005a0b546a0810f2852089c6a88d2506120bac34286b717cd043e66b80511a0600b416a8d4101fa147428f83530002106414d8d47015a34f46a183ab167a12045a78d4d006e1f6c0fd84bf096231ac0ab813d13d20d6c342810f13f61cd435b92531aa208a4692402d9a8e02b469e8d43075610642408b4f1a9a014468187db0536000466b84bf0962356c016848b0b3627dc0e6815680030144681851d0a1a4ffc00041cd83f610640288d030376249ca1482271986354469286b50b564f1433b402d9a86106428e84810a1a00b46a68b4f0dd500b66ad851d0a1a1bac0288d03083204f4635813b053650a49228d5107de50aa000ccd71a82157400081fb1a860e7420c80511a0606ec09e8c6b124e089c11a8cc31a4a354417585ab0eea1e7435b8322800315740fd81cd19ae350407e8d43073a00b469282eb06421e5c3cc91150cea1cdc16194e30ace00040f3402d8aba07ec0e68d4119ae350c0568d3d00a2340c113822918d6354401694e30e3a1e7c1eb41cd8aba014468181cf19ae351c28e851f06a635046a18419097e12c4483835b0e4a0bac6928227045231ac0ab8d5105d204f40e689ea8e4b014468181cf03f6350c1ce8d47015a34f441486750f2e0c8c85d86b7027a3544a148c6a8abb014468184190a3a14343ed86e888331c9420c80ad1a7a350c3e2855d040a5024692455d883212043e292311a9a350c3928c951a8e014468184bd097e157466b8175146a122c6ad82d5104635022aec0511a06106401f855c904723b4692830927f91f160288d03083200fc240848712ba02b469e8d431aa2087c3928c951a8e12f42588cd702ea1b1435b8a388e4b10640568d3d1a8e325413d80511a0612f425881cf044e08d46a18d510e4a335c0ba87c505aa356c36186b514891f166928d43097a12fc6a0830905d628fa392cd511a4a350c0288d03097a12fc25882d905a6356c3618d4106121ad41758b568b07073c4834419992a31ac05680eb1a790f4e28e82d90a1a1b9a174c481097612c439e8418815b014468182e9052e147428686eb1a8602b463580511a060ba414a8c951a8e097c25f84b105b2335c0ab8175027a263c10582231a4a35446eb80df19850ba60568c6b00a2340c25f84b107a60b6466b858327ea351c64a81751a86055c09e82e91319160e0568c6b00a2340c1e982d919ae00b40fd8225046634946a18d5100a6) (q (ReplayFast.packedGroup 6 0xe64a7e8d6a837304140e68051021e06d439081c4836b043c0828907036a334c028802d00020a9c687817501c232fc51481b9014a093464e41b99a1e342c1d58a4c836b0a9c082810f036a06e20eac3b1145d06e605785f0836b04146698051005a0004687817514521794056410f821e0416018802d000212ec25e84b1036a04140eb81cf048e09ec0ea81e70b9e089c0dc8f1b11a61d7c4ed42478b06075e0188051036a00b400081d715d60a44a0a41d784be09ec0ea85ad03b200fc2b34105836a00c40168001097612f408281d704be07542d681e703b2203c2e741d7805a0004028810515d60a444aa4105839e041448381d584f609fc6c941b999b635cc0ba827b147904160e781b5006200b400084bb097a12fc25881e70b9e49941138157020a07546b94105854e1204082827b0d6e363a082c6af03722cf408283bc83730c744e489bc836b14340da851d0dd106d6028802d0002079c14885e50c9e2bac876827b1b1610b46c64051805a00040dc805103ae06d40fe82051a1501460da81fd040a342c0da82051b0201442198d78837306d4102827f1b02097c0da820703fa08140fd8d0b273231ca0dac1b5037209ec69641b98372120439e81b5048e34dc2198d30848f06e4016800103af0a4448341b9836a33fc1088d28815b06fc2428483015906d60dc81d70b8e091c0da8d1a848f084410a8d7c83af06e40fd940d03ae319410e8d0a83af08441098c72837300b400081d703ce07ec0df81b929a6091c6428051086631f2123c483090e00fc9ee41b983f608741108d7d28b206e20f3c1bf090a120c30685ad0b11075e2e381d7043a08846be41d78b8e075c640821f18e5075e0168001007e120c24381bf00be00a405285c701c2333c10f8cc4815b18348fe4031815a00c466d40ad806235cc0eb8175075e02b40168001037e0a9c3be80af27a20a941608031039a097c1968251048e0ba41af81e70f590ba60fe855c848f091c67f81c50ed21ebc1d7835e84a3172420c82e4848f07ec9e18cff042a34ca0f3d0e12782342a0ebc0310371075613d8906838708242d541b981c23312056c02d000206fc3098251006235f466d8485090635cc13d8175147a073c0eb85890b9234a41048a28806300b40008613037e12f425f80ad0386075412f827b04fe1df412882471d7209641a18017012633746c98cc91b1e35ac0f38031043e06e407e8d2d061201542d582eb121e5192123c02d000202b40ea825f0a3e147412382d5069e3ae2128c485090617042d38588848f12f425f802d0002075412f827b048e076c18582a709620ec43608d9b1b0e0edc35982ed17cd091e16f8d2d1d720b1438a41d5815a00b40008613037e121424181d50b9216240e981d70b62331c8c98eb883ab02b401680010c2606fc242848303aa16240e981d70b4e0ba457541d586761704056890705d200b400081bf0906121c14881cf03aa0944014824700b628a41d080eb18c10e8624081751b2610cc2b4433b8b820ba4056802d00024f4475c81cf048f091c19d831381c23322174c205043e34ca056c02d0002184c0df82a7015e0ba412f82e5054a02b420c85b50b9208ec20a83a105b600b4000832d058a0d0c1e983131a1e334c67f8d1302ea0bb451543d38ec61da488a87af083653646c383d319bd106e6968cd507a70eac0ba835e87430a9c0168001037e184c17280ad05d202bc15284190b92105411d825f090e4f4446182e7074203846648ccf075621521d0cd0f19a60cee0ba8a2885d300b40008613037e0a9c16d82e51d720b1438a80ad0676043e13b827b1a1d02b6242848325ad00b6057810f005a091415382e901590cee11d841515d50ba632282a0839b00cc0188cd2836f120425d84b1039906d610f8d0a821f043c0e0802d036a06dc1608ce3090212ec258842d19c2073628c83d50082106a0dbc0af04ca09141538734836b099412282a7015e1cd408781c1005a099412284bd09620b040778d8d1b4e05d419d82d51af61b0c6d4821f0d6a29140e78a38821f06dc08780ef1ad9043e0168265048a0a9c05786450e690146240873c805b01440db8265012a00b46b88d6b1a4e4f9488287851ad20eac10282b0805b0e84028848105aa06d4016810f19b500b602883a1036a02b40e7802d19ce34e40ba8205145100b602883a1036a0eac16a8265012a091424093e5220a1e140e682e91a7634cc016872485d3099402883a1036a0eac04a93e5220a1e140e6877f0ee602b40ea81cf048a121424385bd040a525c0f193d705ce03bc02782d1065a214467282e9284a338a0dac2d504ca025412284811a5a365c6cd8d73040a06d42c58d8f18ee00b49188d8a87430994122833b854e02bc19d4051836e01446b583a107a6099404a8d971ae6343c9f290fb06250f4e16a8d9a87430144122848107420f4c6c7802d0ad31cf46c543d38cde0b921d0c265012a06d62c78d971ae64f9495b81b4866316dc2c783d2836b16dc1e94051836e01441d58cdb1ad205d41d58265048a0a9c0578481036a0b54087c73d1b0a043c6bc41b5853a28f2028c1b704ca02540da85c700a2339c67293e5220a1e140e68cda80a3099404a83a110a20cb419893e500a244146b78785039a35a2198c485090e15a20dac1b7036a0cc419688508ad335c49f98da08663) (ReplayFast.packedGroup 6 0x497c255419b8e5603ca0a0cba713ae05940a38141016614e40d292670a6a2ef40a38539034a0ffc8678bd10d962f140d282f50e56066c9164141828e0acc42580b30282220444189ed134e27fc2358333140a11d438f4141974e050405981471096110c46688cf15b62b5423a846b0e3f1c7c5d18625056e22dc1cf86608e3f241c05f8b388887051c0a084430a6a2f4493687591c4e27544838ba3178a030c490847525fe22da251c73101e5110e8648bc48283051c42582b302822b1c1998c0e8283051c159814115650cce06786f1247e2c7c3f492dd0ec249ea0a0c5390a6a0504a8f86c906b64cec48342f58a82069421082f50f661bcc25142f588c2110a159c15f02ca2b1a0a3ca530566051c505950b12160ccc0a38a0b0566542c506890a828f0acca8586d301662f3423694e710221ccc4cb816b06fe0d3c15e873525ba4c1ca73880922f60bd4380814685eb539c404917b100a1e4c62a8bfb062e1a54993871f024a219417a8ae300d24c34598473586fe470496e80c501e601c458f8b3122861cd24cbcbcd0566542c0d5899f16e91dd614580be85670acc3ba8a83132e2cbc9848a5d10ca4a7c51a477585662f345a289ed0eea1a14984926917b621945854775968a2b1c1598bcd13da253c58e8ac9183e2f6c1bd846d0ee92d165e682b3016611b459fc6851afe3d2c35f8907017e193c59cc35b1d992cbe50682b2963b1a14439929095931a1435f8d7f168622ec32787a70e5d237e28785210dcd0ace5298ba7179a2c744eb853508da539c46f8809120e1fdc8bd93290c4a19bc1598ac91656051a564c70117f64b0c38f8ac91b390ace2368b8d018206ac1b382b30eea2a544328abe96570ae4591c1cf069a0a7c04f80bb001a00ec3404b1d979a46bc5ba419b818a05140cd4af187060eda575c17723d603e2571cc430e0231120a3cbf9028e2cba564c5d129662cc24eac16513a92a9e3818bd0953f4e4c48340d581aa2f8a485c90b141d2916040823894871c145714a4188b201aa516ca410e0a28b2520cc370e0230e251fc1ab077128f625f91168cdb45e42878511259638a43368588945b30e43838c54945702c40bb4a0d8356267a275c4eb21291006232840093a705ac2a58e208a0f2e8c48341a38346451c28347218e4226c2481c90313a63ec41438e7693a70a0c1428ece92073ba47df828120ed0c06213834685ff0bfc18089028937443424d47df8a5a02d423687de8037004c00d84f709e6022214ed2c5053a2baa4e4c2031fad27167238f3304e63c9a4e0ce290ac526f6714918c92df25bc95a49bb93761c1c3828bd693772f543818bd28907120c8058b7704d63e9a4dbcb1d163525be3838703166925b68b58f5a86d70dac4b7826912d925be4b78fae936737f41348df0931f390c6da813d1d41262e3698352930b15ec0fc497d9ff23aac137904092f340f4753826f1fe91f0e35887c292ef099413d901492e309bc7fb842d1fe925be1b582631f2d25b68098261207d25ae1ad8b0c92c30f1c1e4845100d5257e4838385870a257c4b0826304fa3e3a4b0cf9b04e23e0a4afc385255a0a0c78048939126241a13fc27f12be3a8413e8ec292bf0a1c13d903684ff40c475d827f20bd093e04f824f0c2b1854374495da89a2b04564837715cd25560b294a6927f1b4ca5e493b813e096a49bc45112671df424684528f171e2c0ec41858246207c3f583b721ae0612495c531114d249e3808acc923f51544f5491d8c76508248dd3c72675245641a94bd0dd1243e32e85c10cc119f629d86cf0cfa1b9a485c701141923b69a2899a91b72b8c3808ae091a7004c012811d273d232e9ea8ab4917f0c7c8e748bb8d0a3b9a45cd1ed11723b54132901a917309ec1318e9c916f14849658746912722dc44988b904ca22ea45cc893202e09ec74c489384fa09fc1338e8e90d326e438089b690ab120484e485189ee1d7c71494c7240520a61558dce8bd322d42f4482391de1afa250c53b09411ca60988157096e0c1a2f4c5e910460a1439448239cd609b474448158b8617ea05cc01f002202e2405d4870fbb42b48e147c58e0229523d7c70114cd1e7e3808a248f330a9c07880e515dd1e5e3cb88b91e811e5e3cb8f6103fe3cf23cbc203041a3ce23c0c11b233d0fc618f83f08eeb048c26e86ac8ea7016c06c80d702d246248034737907e503239ac701165d1c965788af306ee2c02018c03115e11c861e689b2825f04bca60466d859a19b2361c74d258118b60588f888be3049c356441ba2a2106a2f4c8b51f363fec1358eac8b5702cc3a987dd24a21fb22b4cb670765159e3df862c8abb2a9c56183691595146612c848d23e605bc2934487aa1647ca241cb7704e60a147c3441b89e61a748db44198bd21afa1e9d0b323350eae02d844d06bd0e8617682eb205d0d7e05280d68677164c10d908a86272d7c85884d109ae2842174c66f10c1043e0878dea85830f1c03588a90c7e1162128c52f108d091e02a8f4c83cf171c184410f821e3f820ebc29d039b4b1448341b9853e0e1448341b59bfa083c820410f84363dfa082c4f7231d014625e84bf060d00c6580837b151900b6082810f054e02bc2f880310a3a12f437b8051020a073408781b5038a1d8c33a802d000206e41ce83af075233746c38cf7062643340c9832d0686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x194c75144d389a65222050cb1d073a0284445867907221b341608929260119e622186cd0582518c31292ff0a1e242c8a786788e570aa4395488b920e02841ae839d016e06bc7bb455d82be189c22fc8e30eb1110e33f904881430c4c58e80a10aba204c221884908be0d645d5445f963a117c444839d17be4ed4236830d1019212631281cf056a2122444c1650fdd110e31282a70886073c424d1412636342404f80bb0aee00340fc8a4490270e34a4a87dd94a6225490d455d963a2f4a280c8130c390286189812d163a241c1ae8bd32a4e10d40508165016a11b467840a1963a117c268835d06260e742998bdf26fe11b42a7880d19e2201c18685051c4e1f5c9da81770142040c1e692871825117e4df8baa88870abc57f4435855a2d1a1d4c1171e2d0c4e58e84351112222c1d486a906261b3429c8b43232e4b9221ac4d707520c4c58e839d0a6610d428085392372110c1b3845f26ee2b2c8da8ad688bf2c741ac845f159514068fa83a888bf49645d54435a1ea0ea61898b1d0752222c44486ec87530c4c22f8501163a10d42ae83a926ee2352280c313163a2e7418791352399117e1898b1d08be14045ef884b09c22fba280c125061e1f72275c10b09ae049418788fd2a5a1d04a958c1288bf051c18943a9963a0d645ef830f0a010c4e58e89db09d60ea458e84890626117c42448d595863cd45654849963a0b044248ac3251e2412424cb1d224a0c3c8e688d50cde54142b144eb963a0e742758849128a28444f8816506b21fbe23687ee90931aa41c786f90a4a06c4424494582160e742758b1d09120c4c5538959163a0e741d484eb154e0a9c24483130a6625141b3895717be05941ac848f101a10b42b44957824a1f76a968baa87532c744ed8957163a122418983a908bf1aa48fa845f22aa0d9c4828acb22b61d243ee8adc88bf308492c8ae48753255c58e8a05075215744828ac3061e117a1d4c957163a0b041d48367120a2354561830f239a19bc97f856320661f421d4c39d035a27b41d44a05940a2ff24abcb1d12ae276a52ed329120d255e58e84890626042c52e838d071e2a9c4ab8959861e4ccc5ef4957963a2a9c5ce845f963a049422f952d22fa456c31f895712b2116c9814a5da1ea29744a283ad07620e9c81d4945963a2a9c366921b0c7e01ac22f89452601117e58e81252a5a45f422f8c18954f3084a998bfc94bb1b640b58997153218fc0358a538db24c0251ac1371bb528168928ae493db0ec41d38f5887533d541d48f5e93cb1aa4991819e93af14cc8e590f110b1274e02d835e937f0da45ce49a78d520e3c654499f9e3a3da42458f72932f0e3485249818a1e18624bfd25b071a132c88b4355871a05ac1aa42f588c20bd24bdc03b29f602ea4afc591048d255682f8921a0b210ac82d490b8c6a512246dc1bf037605cc74385e8919f233c7ae429f853e257a467c3b11ead23361ac835d1e9626fa408c81113c90b061e482c08bc31afc2f085eb218a45b492648958c7e01aa408c30d13691fa60e08013004a06ec170c11d05c11f9e92b863f00d61b6434e868523de4bfc28994490fa11ece75981b88e570c341d944fb9e92241a259cbcf13ae140c25984fa8cf344fc8d382530dad12ce28184b3154e43240848ab3178a14e442591a1177a12dc8aa913f06ce18a4995875d0fce4762259cbcf0966140c084872b0cf213ae0d884ea8cf3140c259872b021219e2395c147154d12ce5e789d70a062a9c5d384b309f71c1c5e644b3a1922f1429f90f510962e645de81250d2a01cc395932709661194925874101c213ec713817c8a0704245d944b38a7e138c993846507c21cfc8ef850309651cd64aa846b11291cae1ac831d264e0da48f341958a720654a3a46798e0628b4629417d82ca0d640be447f871a11fa224c35d120d110e0d49266828f1b4c29c89d281ab03545fb414183fa3eba084ca53021205047dd8443119a233c9418146888704240a0815f2a16110c0a384490eb2389c5a6810309b313dc3428d7f24164e7c43991c70c9e2582224cbd125822e620a3c141028e542c5ba4443828e0504a85837d260e2dd21a6c1cf069a0ffe9b6829e828304240a083bb834205141dc41998342535a0a0cba7021243cc059814115be11b40cc8b3f11b5066646788cd021206648618ae0833346bc55f810921e62b7c23688cf119a14d426d86950a9e201c4048e270fee25544838625056e158c33792ff0cfe2cac8a78a950cb20c549034141821214d41dd814107364e4c48389d50e96435c0cc4141828233ac5ba43bb82120acc8d780c1028e0d9c1dd84f729aa4a4447a8d530cf201ac31490c5089225ea1ddc53508da3e7c5cc927d024e1d6492a86ad1c4e136c26c895512fe26046258c43120e0adc9a84199a4fa2e620a3c109028343cc5e64135981e03dc60b410994a6275c0a3814107fe05ac1bf81a50212066493b84b9026a156c23a80b307764d4c78282b9163e36ba1ffc1470282542c369853910962eec48386e9017e02dc1ff82b90ca6191c3288b1f011e42bc6e28dc324520ed46dc8dbd0de61adc62a43ff9096110c36985390dd2187c3738bbb120e15141ff84750f4a1e9c2588519258a06ec16a898b0a461c7e965942089570ccc340444380e62ef21ffcab30de22f12199c00d23610bd605985350842) (ReplayFast.packedGroup 6 0x19ec85192b10c12523c8bc85e70b11068e2348076826b53549488629129e106c09a40a1861e0c64582400b81420fac005839d07f6116c23a81a30d320aa41b980b3067a4f3486c8bc9075e547a19ec00b01422ada0d1c3eb073a02841fd81218a722eec2248907017e02d43da40a187d60cfc05091a900160fac42589db0016042c275812100e6068c1d6924e8243002c609897512e604820d1c10b034502861f591a90016028419f83eb142a135c425833c867f0fac8d483eb00162eec48380b513b60fac5dd8449021605dc3a790f9226a207a19ec00b014214cc6128a15236a3122090d0ab06da1b2c0b283590e921d2c3d1833f0c0a218419e86650e9e43e4429853309ae123c2cd85410ce215b441c86970cea1bd4a7b85bb02421d523dac6d30dd2194c75183b11d751cfe3128ba3056a4f1a29fc53f254d144e289917e8e3f11cc211871e8e57222c16e437386e62ada34cc15f02ca2b2a1f5c00b014226ea154c00b01422f5a005c3eb073a0aa4005455d81623a8a186c8a7216605f2154c4f70ebe1a147a5920b253e1a62005c3eb19d61cac186839d00164a7c7a5920b02e617cc2ae873f05521c145ee81c917d91cfe3828b048017002c186870515691cae33683ea861b028400583eb0cda13dc1ce86851e96482c94f88bb240217cc55d830d0d3342bc29c84750c9e19548c2806b11b626f2186c39d253e3d2c0b9835d24020c340af94870e96389c86b88070c4e2ffc5528bf0861b0e7494f8f4b02e60d749008ae715b22b1454b830d055211a4406466d8da61a14908920b23de17ac43985630a26187c327944912c245e22d5c64f0caa182a2b4c6270f6a1caa1f5c00b073a0fac0d6839d1e964a7c0b988f306ba233a237c6851e960b1497f8b6a8173042c431400b814202e400541a38166068a1e1c0b1074302fc75040b989ee1d7c8d4839d1e9648449059201253e16aca5d81730d3617cc1ae80b1072607cc15d80b907420dc41b68b90874302fc75240b9873a0aec1c994bb0a660f0c237866d0ad23f3c75283a101720b42336c369175911be5f08bf102ca11bc67845698a6615a4406816508de30521e1cb3517fe308c1b4830d078518ae1428e588b57482c34286d302d621cc2b194490c9e258494144ff856a241a1e9c2af06250f461578afc82cf24bc014c0c3005105861568b48801702840b0800b2a06461c857847500d6116c2778539109614cc3428f4b119a4a7c48394bb13ba059c4f589e1136205941b6830d0acd059e29983cd0b561ef40b389df135a072603a873482cf0dc4395886f2319002e0b091870142059c08590af08b6212c7a5929f0892241c00580b72976072457580711605059e8c3810b1096059c3a78f4b0869059e0858166878705942b4431388d601d45b741a387a605da0b3d17b21f2059c8cd8bf082c7042c2998163016e05dc3a7917b21f2059c44a885882c72d640d18b7a82c302840b083130e0a058c4ec431382c627cc509816506b21a1418986a1237a280c2348f4b19e202dc4e5431386b2059429989e706d205ee7a59269139626e446a80b70785058e0b1870502c605ec09b831306b20d747a58b6486271a8426b810b0a6612241ce86851e9648049348b43237a12d40b988bb25e61afc2f5831302ca1d242478e2718da201c2c4854f08b64924955880b187d0c4e9558c1482f73bdc26b853306ba05ec0b29533091e0f2c1e6880b17e20c4c5fa417b821622345f0416382c605ec350810b0a660e743428f4b24d246f484b817314561d3c87c80b723363044590816506da0c641e1c2a90ad10c4e2f984f3174905ee1ce86851e9649a484b817302f62f74582836d0e920c6415487be82f7059ca99837122f61ee45864163984605941ac953310c22ffc33786a106250586050866d02c21c14442888709120e743428f4b24d2271c97f8563136a0d7430f82a922f246f45009395079a0aec81e41618142235c336400b89ae042c2a0853308f623dc0928167061e1a641b881a313ae1cfc3a086730f8e0f042cd83d10f26214c71382f3299e4da40bd84ff0cca01642df816302c21bd400587f90c560f0a46bc16b0da60e743428f4b0e2649a42b192ff289205cc30f870506ba042c05b81770e9e45ec87c81672336250c76c8bec8f731ee4395488d824a059c18789d722fa1d04216937c8cdb05ac3698489073a1a147a5871324d24bfc2b1944902e6187c1ae866d111a45e405b91bd272a4fdc05f8eca8cdb0e747a5868524d205cc1ae85630c3e186c97f91ef0a66042c26b88d711c6153c22d80b70b4605dc3a7917b02ce25243368bf491c7042c1ae88071c4e28aa46bc98917fe45e40d191bd188d0c4e8de926906252356187830d1371225e3e58308912b0f345f84863920a0e8c0af853302f61d3c8bd84d710c60e9c8fd467b8da619ea445d1f105b51f2e266883f2a0110d62248a2b120d0c4e6118a13188e1f2c59a40db8d321504960812701b5059e26b816683470494187918281430c4c1ce80a102621aa4979843509e234040d18b4316fe225c3bdc6cd0dee14e49728645232910d605083131c1a2c74366877b086a057c5d583590fde2f4a21acb1d01421aa4189913f168604c497988d725fe453a050c0a1086a541c224443581421b3429c86e9062613c43d28b1d2a0e241c21a80b1017e)) (q (ReplayFast.packedGroup 6 0x306a0a3c13f024203540af818101ea002c1ce884b07f6116c23a87ed2a3e1d2c3a78c4d183630fc60290d70f9e135492c83cd09a64afc5048103095a13c49178870827f048406a815f030203d41ce813f07f6116c0a3890708920ab41fe816110960654a3a847509e2132c5ec8bf317d21cd40ce84d282c3002c188817a828f541c09fcb9f01aa060409092cd00160c4409f8359175904fe1ce839520ad048609f84f102421e9209fc39d01aa06040d486d30a72467c2ac86e9096e2eeca2b813f02c20c0209fc39d01aa06040d4919f096e1b4c29c86e90ab203d402584b31776515c0b140d581f204fc0a386cd0a72151406a91a902e213c43d283130d5204c45a192f30ef50c4e06a91a9073a51d435384f10d9a14e42a281710f4a0e4437d86370c8a0c36324864d0dc6518ca10890911b505de156856681ab03d402584b3073a05dc1ac816501aa432403586cd0a7243d4a3483fb0c7618dc32286e30cde2184435942081ab05941ac90c9109603d402584b30a6614e40059463120e0ab405889d50e9e1d4487c873101aa159c188831d0d6624ac4f040d586d22e545cb80d5139905de1ce830d0a7205dca318448861b432403586a921ea0fec4628b430ef505de36685390016518c48382ad016205dc18683b306ce455437d84b70f4a19341d0430d862252fa0bbc0f5009612cc3db8e27086a042c4e7413f862605dc42580f5009612cc00589dd02160c7421a874f22f604fc0398bc282ef051c07a804b0966212c994866f00160c34085831d20a2207c0b287f30ce605da186c0b30a6627cc1868a02828f051c5dd841a828f051c8d48313058222f43764313a3522ae20a3cbbb028e0c0622486d30a720e7438986e903520fec3298f56828f2eec4838539073a0c4c0a381a907f65264711878109621514864864d06023d22189c3131776058e224890701ea212c9ca80bf016e058c9fb8eca88370ab448343eb871a1f72189c0f5009612cc07a91a9156505de18989f281eb12742728537073a4694a8c94710aaa116c1f5868f2126126ca4d8499230a448c99491f30c46169434580bf120e112445a85e90a4a02d415d810302ee1d44398813709ca12042a28aeb01ea01a406288b305fe067a1f5c4e50a6e155422d947100160fac188831d13c61a3c0599329089244421f5c4e50a6e4694005868f0932448c99485a5017e241c05b8ec70d623b021e9c5bd0c610f264b08fe8878f1b4c48543558db20d5219dc02f06750ebe0848a708727011c8e9437388e6108a1b8c515089d0dbe383800a80971abc02543418c7618dc31f806b0b110cfe94886370c7653540358e28867b1a0c1a0424d814a093218cc20b24a5028e29180a286274cdc60a42b38882231a07cc70300150356039846501f1002e025800b179e035417d844881ab035427285390aaa116ca38804b179202cc347911081ab012c0058bcf093a0352157c16b0db20e3454c84a925c5072636c838d15321f720d1c6290cb9035602580d5137505ce84984b281ab002c025953109650286a8286530fb102461e383c91481012e005804b0122423c23184ef0a8a02845568c33199647e4551875f0bd603540b984490e8e2e8a0b9c15f0fda547c3a88731215e11d459383d3187903560508aa309de2ab40598535152a2b5415783130e5a389c0be9503158d02860508ab30d0a03540af86c32a3e291c5f940a18d0a03540508ab281ab4ca422440a18852547c5fd90c917e50246025809109d2480406a80a10a5e4e6c1e28ded02060e747a5929f039205cc1ae8e090e0a0cf206ac0a11bc62e2438288d88143127406a839d035a443c84981c9014251341ca8f5e81ab4e6c1e288d111cd0246005804b073a1a147a5929f02e60354350920119d646f423787e9099e0acc29a94930e96389c86b8807034602442a787052761024656f8a0b012230720d1c68529aa01ac2f040d5873a3d2c94f817303460724521815f29261d2c86b862701a9072634e87e728e9068e1ae8adf17ee2cb41b7856882f70dbc7e441358d1204d2050c0a1102104d68eb83188097002c025908f235202cc29c91a5215e1a147a5929f297602fc58f808f1b6a195435f404b8016012c09a870502f6127460e849d241617d42f98f4b165a31045c294bb039105ee826817b179a53344a088e682f70e740d8904d0dde0b9c1b8817b03460d641c98f66834714ec274868512a646320bdc371183a282c0b28359061e3d2c94f8b85297614d42b341358096002c15487051799012e00581a3026a12740258de327360f140bd404b9bc6012c6114135826a314c60f8535016605f47138807108e483c6224135a4262f3429780b3026a05f47138807108e539c4ff88831102106a09ac95102690c6634483188347002c15481a2863304643f288230f21068e5548c531552068c3368a0e834714d455481a2855312a4154417b9bda040c34184e90a5e480418c816506b245943a7917b067a0da40bd84dd11f90cf6341853b09d2251c8c643198d0614ec274895b2319068e4c190e30e261a1494f8bfb25fe158c598861f034645e48de8c44809714d46f6810322ca389c3db874f22f61d2c3c983592736012c34184e9142648045ff88fd06d20c3c25383b3027e081c2fc8b3485531b4c0b594490a9614ec0b584811bda4e6c025868309d2) (q (ReplayFast.packedGroup 6 0x13f46e44501951a2bf457c844715f5133e70380e51e0d117e70a80e51e1d04ae095873683d3182c22f84cf1f2a07a46fe8217206113ae1028fa2899f12a426744e9a67e182a271c4e31bc208847d844e3842a084c70a44cf83d2133c6f0821d1f45133e0f482130422381a1eecb73042607f46f541e98c1607a41ee845f1bf912b60c994828953182c22fc03b08bd129e834815982b23dba1eec1e90372182c04f83dd267a38621eec1e90372182c04f84a704be02ec015803b008e378470b85090bfe16641ee44a7920e1b9401d82799bc209e470b449b8b6e16f47f0449987261dac70881b30eca1e1c15883b11c0d123e8b79129290605ac3c64483903a1d94a7941e98cb2182c0f4865c890310ac81e443581e2039478641e983d210d405f447f8b7a23049f844498bfe0e4221ac0530726097c1df8f95208a00bc2848763222a4f5a1dfc25f08fe11241df80e51e250efea4b87710eca0efc21a447fa0fa3ecca4b802f18fe1422224c25f08923eb47da85970bfe525c28087708893097c0dc802f0a121d8c3b291150f0e525c2c3906b08923dc2227c44f1efd118e09e94e283d307a405f444f9f9a09e47f141e983d2113c2318fcd01ca3be2237c1b320e1118e2e381f5001a117e9b681b8889f097c0dc94591f9a3dfc7f183bf0eca1e1c2c38fdb1e86112604f88ea83d301a411c85e5072607a4214c4291f2a10d60728ef2885310a412f81b30eda20b42cf81b9086a11242fe861d01ca410a224c563013e06fc05d8015284110d67898b8b1e2110a681e80e51e1507a62f785f50bca097c0dc809f00c607a49a980d326b211d4214825315e202ec02182db061a1c64834906b17163eaa214c1bf1d660e2402583b70b1225a44574423906a1b4c28c441b8c260ff614592ec87a708bca2c43d180b6022a1e1c5c90c2611349e8817f23ea19021d9d11d0e790ea6203910c874300eca1243958b7217643ff94ee8723525ca5083d286df16b414b8d4486db0a243be435d90621d8c0d94359931a01cc518431d85da485a02cc5bf00b2079218dcc35079a30a2189ca5108ba293a186ca4d060b292c1b68a5885f714e49e442f9a8262ac2179c08508f10ba60678a5083d7183440c87a904b9058e2108162835b16347a641739c7e39742458e6482c7150c3e487590fc649fa0a3cebb1f4609ac80241219ede18ac79d40f99d7603567d1828520bd02e67da8ed304d64062025c6a5059e270a005c36f0242058c091815f028e002c07c86cd0d52241c37c836708be4afa005c04b01aa048409d839d02c606040d6800b063a1f341c88f5e8097048409d804b02c602e40b9416382c6002c06a87071569058e06a804b02c643d44dd4163828e241c005870701aa07ac5d480f9173605940b194930e961d3c3c9917b0d9a048400584e3063a04ec0258695024a49c447e82f30966040c15e853b26f21a3c39184a1230a0f141ec801312d907ae0a380d50096549c4dd40f981aa03e45ea414786de048409d804b028e02e40f54147828e2d0c17c80d5001623443818ae725fe1b3417442f986de051c38990f5024204ec06a800b00961c0c9948c230cde1a3c1ac816510c212ca174c34128d1051e00587070242051c07c816506b204ec06a804b05f22ffc312945126520ba425942f98242051c09d804b2a6607ae17d84b2828f0484005831d0276035402587070e0607ac366911d096602e4994866f239a2f740a38ac083d7002c381870702420c7409d80d50096308c5ff9329155619bc29d91cd096507260d88f4282430dbc00587030241058633c8906824304840b0835901aa2ea20b0c1eb0242035417c816128be1aa40af80d5227e07243a6843a82c3058409080d5073a06bc46583971ecd0be60b080d5073a06bc1c887cd1ecd07ae06a8161156907260679478824304841ae816101aa2f5433c86bc8243058406a839d035e04847ae81c90262376c5ea41c980160c4406a8b9a82c3002c3818160827f073c31282b5054a450404f81cf027e0be40f5830505b506766fe80df1e0505861b7816082d305a40cf41958c06014c0b8c5bd03ca5284317416386d22ea20b0c16302e204840ce819521ea05820bec6b5208105de9c78ece82c302dc096817706ba0354005831117ba059424e8bf70a6a13540be874f0d6643e486e947f020605820bbc49d06ba03545cd8ba9179a0da40b2853302ed0656090812d032a0e3c4d38a19278627920cec163071a28d436c816b0dfe0e7406a847f02e20ab412f8121001606740e480b106023a841888b9a8603185c04d90e9047107261c686d9146a097c37c84b7073a035423f812d075248ec00581c90622051a0e4c38d0db21be4351816b1532097c4cb94db0c8e0d040e98482833b28d40cac0d500160c6c12f839d05760ab41e1417186de05c209fc1cf027e4e1a0b8c17121ea058a0b8c171024203545cd800b0622241c06a88490a6a2ea41e8835902ca2dc20bdd4210ac505c60b581c902c703545ea4161a50e2fb20a3cbff12820faa09fca452005048606a800b0e0e276206ac00b0e06035207ac47507f50356090813f01ea03540c0839d07f614e42a286cd02e251a435486cd0a720e74a2b863b0c6e0c3207ac12101aa060407a800b073a051c1ac8449183e189442584d50ac60fec60a866f08b611d405983cd2576) (ReplayFast.packedGroup 6 0x44a49cb943c8ef744bc9cb856f03b107ce0f981f10ade00340ec45bf8ef616fc3618fe2883b107483a87391da11f3e83887cd9d9609cc80845bf8ef616fc107907708663b3a3c3cfe31d0610cc7ee4253908607c40f9825325de15bc9ce410f8f0e043a3e4c45908f11f1e3de87c5876a04823dfcf111c6a0a1477947bd9f5641a43dcc2851d911ede0f881f3002e51023dac6f725de52f23d9d0a5297a1bea3d4c89b02411e8e1518fe28f0f1e1c101820f1bc11e36779826d1df91e262c9821b269a0cea3c3cfb11c2a08047f0477ba0de38441078fdc8eab4b5423994e48ea33f847bf82191fad1d2e2ff861d106e16647d8433788b20cdc23c4739885a41c2151ce83050a3dfa0fbc2a303ed181683a86019f5e0a14766441da8da10bc2158eca878b375c2e3940d1e22039c70b4301a02609b47d7402d8e9614e437486d30ac60c048218735005a212c1e290410cc211d403586e30b6244343a3903d0b6a17247e68605083a1802302c605208518060228891017e02ec7f8825f013618048958f02878b00b4180874b0a721ba436790430e6a19241cf8b83207e0f14240441da06208341118fcd083a37f235ed3a51e991a961008dfc833b0674751467ba0820834818460f81ce3c0a180c74b060242bc29c86e90d9a00b4307884b08ea19ea180c74b0602212c35286bd21e6023c2928a288d4b1d2c180866108ea14e437486cd005a1d443528739054201141a680be8e7314e439c47518372182c9e9809f267a08f2352c74b0a721ba436686a514991d2e2b186850e951d3652a8a590e0a29323a5c5630e6a00b434186370c7e18ec03594208e9313a40dc44cf88be1adc26747398dd249cc0e794bc8e6f05440a584cc8e6b06ec0df81b88e5b28e45178707146d03de07b8a808e47295c52686f98e0e2952274c1cf017d0c0601685c10ac6192418084e90c6e542c3ec86e303765082274c39f005a17042b184e90d0a1be237fc1bf0c26270237cc5fb10961a0e52b86818f8a2962313ca390c23500c51d44e9860200b4274802d0c921842274c64909d208d4341854689d3182c371809f0176003401d92dd06fa1a02180c02d0c921af42fa83010c6e18fc3ec84e90c2306e41508235008a4dbc30444e9873e06fc8d386790c1208d427443018d7a00b42e086350dea15143d28539096212d437486110a421b4c32087b30c4e114c11482a1039e0c0237ac9bb14ed1b8e0dc86130f651b0e2198e828d7b51ec52645478ce6151a352ca570e06296210ac21503fa08247d842159efe08547f046a393763342350d1f527a11a5e12f91f28d17184c66394d3263a0972344cecb01c23c2a17cc2f91dd91a0e1478aec8cf7190423c84ef0ebd19e606c925b27a110762e4841c8ce703c40758ecc8c5717042d385fa8c4f4f4430988192a1d182621a8e1301d237222a0c5411dd9101e58b8b131636518458a43a9807e510a0f4c433085e40f41d4903e806f4a240d5402d805a196432e904303d200dc75186090866101c81e4609a21a118e219903c806f00b481886090cb21974821904503d22244a1a83931fe2097c81e85970ac6426c16c82d5104e20ac797902d220a1ce401b829908c63c0c9d78dfc8c1300b40f486590bee443481e82291f9a08d46fe81fb208a410c3028093808a224405f80bb1fe2097c049858a8c0b10cc75145f992d226244b28703130d00b60168658895b0294256450b896a12dc2e790d083ab0294a41405d80ba021c0a583bc80db103c1e880910116023c1de806100ba05440d38479279e116428d885722f22052016c1e900da075411a865d007e50a42d3840f07a25014045806100ba35fc207808f0bf617e427888150a1632842ab814d005917e623c84590bcf143c29086e8889700b465041d588960754203865c889707a488681d583aa112c03683b7077a1784a2c85e12a1a10fc22441d58bce17cc0ea45eb9fce3f742458f2083ab07a4225806d221a1784a2c81d48bcf112c0f4806d0bce19722f4c5e128b201ac2f545e78b4e06ec2f3806b0bd2101c23b85e128b216fc2f5c0eb1d063aec72c8207076254349c089b68bd3169c88685fb0b8e07562df80eb1d063aec10381d48bcf169c21f8473221a17ec2e38449889216fa225c5f5089516fe6dd8e17086638422a3cdbb01de000a225c1e90452169c03681bb0cba17dc2f2910d0b7e0edc1de8635089611d429c806b26a9112e23c8547087e1784225819311521d1c42a8449109e3842224c0eb1da63b442248e828bc315b46dd80e11b9116fe03681e90bee44346c883b10bca169c2e881bb14da228c53a86b30e8e1ba429d83af079a100c2ddc0eb1d950a8615088928b4b372c6dd456d81ca03ac71a406d80da196228ace2922f21b1425a85ce80db01b40f4823512f6103c32e43918116023c27b885680db07a402294770a2a02fc05d825f013619642b68a290bee293c1c8854f0562039403687891e263be43b993d68adb15b46f58587840a381a2b6c2070ad308747eb456788e601ac2f1454f9be638646f582b10f121e143b98543a20a00121c8c3b11c0e418482f8fd7200a17fc2de94ef072220b430e859708c241648e9905a8a2b07a402285150176005c29281fb280d15060728dd28a4b149470a821d20b91496110821f1c0d145651481e904521962284cdf31c2e)))) (q (q (ReplayFast.packedGroup 6 0x6ac1b3804500c2158c34782d9251202ec04d90a90a01061e023801100c2043c016800b1c0e061c3248003110e00b40058045286a097c14782b10f0a44149b78508830f385c70c85bd0bfe06d415085a50562061c3c282e705da0bac3fd8e0f1c0618bc1a186ef0a9106d6a1a825f051e153a0b8c7e3026b158c049c67f0681011e0878dfd2086004403080470c9240fc30c8649207e37f4022936f0c1d011e82280931d4607a4821402b8bfe1bcc0b84011821e0184008802b1c2e182c0dc809f01e202ec05f90750c9209e2015c10f00c2004409a83b7021e018409a81b90c164db40158047036a02fc13c86490c263acc1bf9397086909e63058047077d06d66f082791c221664845876d105a187421585ff1c26192470c41358e6a00b400588e10fc60e7c88986cd27022c5c86385fb26a22c543f1800b16321fbca8f816515220e349da40118372182c6fe8f95206200bc09a83b70ac6410c7ca8599005a002c9b6802f0022010c797813d03961d8c3b483190f3a40b4190866906863d4209ad0430b321cd4016800b163223843f18563073e444c36693ed218e40f42fd842b26a240fc58a8649208a4fec8f24101836a08241038e1480c313ac24085691bd600fc6978d2d021e3f347f187351fae087c7f085a72852097c03086af0be6023c0458391026a007435d917924623f9c2fe85950c3a20ac41e912d0cee19942f582d31fa901862b1810f09d612042b48deb1fae3f3410f8fe100c200fc02e82d905aa50a47e68fe30e6a18d4347810124623f742cb86c304be00fc147847d1f8a426c413910509fa248c77c40618eea169c01f8d2f1a5a043c3c3840f011e022c5ae8f4300c21cda2b4c10f090215a47e6448189d6043c39284810b0e170c1048205007e0ef46b98d7520ba17cc0478391026a053435d810924623cc4831848b20b1170e6af8d610b0e00fc1de9031041a41042f9808f072204d40a686bb021248c496d44818e4a13ac08787c709021f14104820520ba00fc02e85a7285250141db83bd1d76417c6b981450356054440a840b1b11120639287c7021e13ac2408209040a4174087803f00ba50d42d39405076e0ef482f8d73028a06ac0a885c3102a53a42078920890319ec82190310e5a243c81f94e909011f1e08785868e4b35fc275810f0b0e1c943c387c70412081482e803f0b4e50a42079405011e022c5ae80611ae61cdc7ae47c78b0e1f163c3867b1abe358401f85a7081e023c0458b5d00c21cdc7ab4787921e1984a74841c8e4b043c27587250412081482e8775a86a0a3c39147258e4a161c818872d807e0834820886301751c962c3890f0cc253a496c820512a91a96821903f0c3310bc75145878c32081c2c346199bfa082c81844eb821e13ac7e68f7f04223f5a275c10f0c3213ac7ca461983fe07f481845bf87ba1a947ca45298416417a178ce831d76082c6dd410f9afe158c29482b7021e1cb487685b11a8a186417886550b7e500230cc5630b62076400a867f0376542c9e486cd06820ce42878619248d0bc63968529056e158c2d88d4505aa43b4483810f0eea18cc1818339203e0bc43928787041636423bac10f0a520adc3968907076a167419c837f0fba396477680e31ed51cb629482b7120e043c0fb87a30e5a193432a887f0f8a1ef43d98c510d0602dc405472d8a520adc08789070e5a1f14060472d821e07dc29482b7083a379c39693151d72003c46e92728e5b043c29482b7120e21fc4218c510f8d14a63ba852905120aea294c5630eea06fc087888911161b3419f86e90e5a14a429d800b16322c6c58b84db054e11b49a080b3021a3b447418e711d9a2d6c2cc93fb0c9a3b4a445c4071113222432587509113043c42186550ea1210e32b841d11de210c8e4888704023ecc2178e70910f385c442c42f1b75220e7e29005041637ca440c1bb0ac618d42039463067e14ec39682d50016262c58b8b1911122c22439c89b1e851dd608781f70e4718d42b181bb018617b4889833f05aa1c8c4c5800b17422ecc4448bb48bdb158c34286a2880f35fc3f1410f8eea043c9fa8562821f3ffc15d85ed10e618a4325864d0c6e18fc31d810f0fb2270401080130175043e3ec94630ac614ec33793ed021e00ec05d80212841043e08784170e5a002c20348739afe17b432587510fc517b67ff85ec90df2ed40058a548bdb35fc2f6872300161d4457a45ed857619544b086a310d617b4a3186cd227e143c30c91a7252a008405d486ba27e0e7c5ae4863881e53ea42bc5c9198e215c0fa48618e8a216636284f3011d1bf62ba86fd2815215e00b91f5213d215601d93a090a707fc82f42f19be637ac70782f11c05210e4218e12908f211c8ee8fd6908f211c10095151f45211e6f081ff1c0d1f96031835e8ea31d443f2905d03fe3ec2421cfaf04023f7a41bce131b76038c6e448318d6e2d02411c06326a509b61368de0903f41dc40cd01504e63b3a408c81120de0fe4708481187e60fd470a480d8aea192c3f3480b9ce2080c76747f98b1a164c7d9426d84da37ca3f9d13b10a2023a3f2c7e50ea11f9e3f38fb11bc2088c7d147e78fce085c10c8e148fdb2bd4580870515f91fa649789250e0a24623f3d05d0436381a28bc5170a3a458ca05940d00be022c098840d07cd1f9610682031f451f8e4b789b68fbb) (ReplayFast.packedGroup 6 0xaec3db863502f607d400b90eb04a905ee31a857721d6095a096c03f00be0ea4363808a805b05ec008802d03ee089409681c38aea4f0c32681c31c2d04b609682b702f6004401681f7064a41dc6c98d95044a195c2178e1711021126111905e885f017c1d4803f09fa022a096c02d02f604b21e2c0b51da10c9611283c482f70c94008802d03ee08940bd93c308bd0c96008802d02f615d46dd864d085e384a0bdc17b005a07dc15b872282f700b4483801103ee14240bd8481103e089428b81f3064a07d400692ff03b10c96173839d120e07dc87687cf07ee16342b785b503b201244e28449089e04f419287c10ba9145e0168011295207da0bdc1bd1a9235142b7857102f514260088dd7012200b40fb85a70b8e06f42b18af70e8e2604a10402d817e0ad401680bf002214242ba864d2786385c83a80e71e21142615b82951f66097c6c98d95002241f41e290770cae16dc2758e1722c6215427ed40d281604c4206883e89d7086c3c486af0fc6011c274c6a92a390f1632a83c520e90c0610c905e805b3ffc016426d866607e2016c011005a17241368391225d09b6016864d002215d42748225056a241c136878d01ce0c02274c02d0022133e2e4833303e9118e8fc874503f100b61c8802c880f1f9c203402d805a195c00882bb052a118c8b18855281a502c01d851702621034a0286e90a1a20fa231c3a7066607c600881f103ea1aac89f43a78fce1fb20cac82d0e9500b6008822d00570ccca034011805600b47e68011074e0654150860b1d0608d433086590756038477c43a780560044120802d1fc600ac00883a70c163a0c2fb8433221a3f721dfc8dd0dd106762f0819c874f00440159387017d0be62c885d6805b00ac0ca8011074e0be40fd8659054219841d5860b005a4ecc1df8689016610fe7678e35271e257a1dfd04308c63a8a17cc02b05f20e9e01581950022182c0e780110056065430582350bee00b40fd8907074e192405b84791da236ec769843f0bfe11fa1d3c60b046a151c35242f984820042151c02d00161b8c4bf82f8832b06542748010832b00ac25481948393183c81f4195802200ac11c41878a823d5a015c011057200ac7f181871fc2163400881fb056a241c1df82a31d0608c41398deb1fae3f1435b819501be3be43be8fe50936175c410879d06560e9c4398fda832b04ec0e44171a02624d4766402b80220ad41df802b025b139c768406d81be385a02ac64d20e900ae00882b500da0efc483818703f601543be916f02e208c40ca8053099e02d42c685b91da63aec9c7802b0bae04b440d82eb222a485a267c05320f200ac833889b1ed906562738dba82e31df448381fb120621fc0b887f90b72241c3be887f225217f405281fb00b606b406b86b7087e175c40d87fb0c6101561df8011030e065411880550c9a07a60e18836825b3ad41a18ec880ab00440c383bf00da065411882b903f6015404881bf048e158c0d881af0b620b6409681570f22142c35140559c2a3724703858d00aa07a20cac2b5120e07ec48181ad120e1efc02a87f903d101b61df8011056a241c15c81fb03ee08c403690171c2e3b440ca8435a0fa193421a4195832a1bbc058874c80db01b41df8011056a241c0c3881f0b7207dc11881fb0b1a113c2eb881b222a12049f4844905da407c44d859c8893112475d44819b7609cc6f9406d80220efc0fb823100da3c4423ece1701be3b42036c011077e07dc11882b5120e061c40f81fb0b1a01b4029844f1e99117e32681c2889f1adc9c7844984e64012036ce151b9201b470341878022061c11982b5120e02fc3d1418780220efc0c38ed1046e385c32a843581da41d21dfc01107234bec27f4285a0d2226c7b74187830e004213cc13b0361091e72c80df1dd9070e0e18ecd01be3c320e1c0ed01ce38d20dac25f090d06b67d182851d75061e11b823303f60ad432a864b120e02fc300887f0bfe0acc3df8171821e014c01587a90f79043e6f082851b75018688581c2802335fc08780110cb2018431f86370c7601ac0b8406180c25002036c58d10610046087806d002219243ec86370b8205c639a817a8023004403685c129d21924030810f0fc612a41db81b5083901b6008810f0cba103c4358011021e197403087350fc60e7c4318171007e50a4a02806c82e34cf430540119afe158c0b8801100c2043c39a802d030e06b46f58fcd01ca3d0c77c936b2a1a0eda0d6c10f00c200440b88279005a1cd42b18187048e014c07283bd076e06b41908f10835b0c8422f84cf0359091e2b1802d0e6a061c70b8e150b1a0ef41db8e070d6e091c6e48321a6d6543218cc6b70f1109e68218dfd20821634029903103d31adc7a64187801623843f18637123905c6008810f0cb1004608780111bd63f340b8864901e23f7a0b8c0111fca043c7f18fcd1bd60184016800b02e217fc07280eb1df23a0c9b894351fba097c2cb910682e33f8c2278b8b1efd00466bf8010808f44fc3f14011808e00440c386490a8e061c00885a700c2043c39a8171076e06d61b380450b82018408787350ac61a3c23e94210c7205142804187830e011c00885a700c2043c39a802d001619740da81e9076e0ef42b681932a1a4e5c21f91d3089107a647087e310d64d442f441b5821e00440309435051e22041db83bd028a)) (q (ReplayFast.packedGroup 6 0x9e414d80c50546206c41091150f3a1ff405a8ca31da63a0c64f80f31d9e3aec9eb80590b521cc49c783d700ae0bbc38784dd095d0a8e15182652032404480a90050936164442042a39da63b2c767849b271e0be214dc68905360a7607082651df90a6e21f8e8284f302d47514243845a040405e8240845b040412e80bd0022006c11a864f04d904061218011003602f412e85ad0c4a241c0ec803f2802040454e822d1f8909b62a38dfd1d4603b481f42438022193c00d80bd04ba189448394290486189c2a3855c8487090c483425d8022006c12bc29b017d094e008801b0d4606ec123d13f01864aa2121c58711060bc4116c2651f9908a60229226842b189448381d505563a8a0eac0b70de902f6008804b0022006c3298961052e16b40dd81d9001a003c0ea821501a602f41c39372817b006c00882970b5a0764006800f03aa02f410a80d306de194c32890ed082e241c11481a10a561a0c0588dba8453006c0ea82150036004414b85ad03b2003400780d329ae2d8c2a483b8842b00440fac29705750756008801b017a194c1b781e8817b1f6c025c2b90179006e0ea804b056a004432981f512c2194415c80bd0036241c02580110fd2187c3119179253207e60d88104817b1a8c05e80a083eb0e44025401b8d3a08fc34386c50036142a0f8d2a9227d07560dc801083931894008404b8022012c0dcc17b03ad06567d88ecf04d64052033cfab201e09ac764404b80ce0adc48380110ca6012c57e8fff030f11b469f41059e6e3962046d35f0dcd012e0088625009602fc0eb406780ce023414e80110c3e189431193911d0e041494887ec820b1f8c8d38046811b0044033810f0c9e2584082861f0c4a241c962808d252244fc95480bd924a24643838928811b00ec4b087e90d4617cc05e8851011905ee31280be828340fc0a08fde821f08547e693a5208104162df83dd1f99019e00880658c4a0aea025c6510ea100b629290412062088c6fe402b89c63e546fe821b20810046016802b00ca0044113806700960edc1de8321033a0194022802b017e012c016834c8057004401585c9009600b4082868b0541041600884cf0055019e032801100561724025802d04521a2c01682a1021e0196008802b009600b430586e30b920edc1be826c8057004401686590cba00ac0d6804b0b4e08a42e383bd280e32640328af10356019c2fd810505b21e42033d31f025d00ae01681b90096004401583bd076e12b432c81fb0c1619741c985c7032a02fa015c02d0cb20044015860a809700b40258661002205ec0c383c300ce0724113889103390726033804b005a12a41214187805a0a843a48066826b45e49df4067802205ec9e1802d0b92019ca06819c80cf0044267817a809705ec32481350bea17bc025802d002208a40dc86e300ce25fc31f81af0545012e0168011045206e43718613045e17240de93d30bf22bdc2c4850f277207e4025802d002206bc0ea8186826b00440bd802d037a17b442b81b90b4e04d20e1c609039237f20bdc02d0cb219740bd8011005a182c1149459033a06b6114840f007e4e820cac25f08521dac6fe84991bc105ee0bd809f002200b432c865d0ed622440ca81ad03864d64a2e41c3802200b432c81ad02f6224432e876b032a06f4048938928d212aa0d6c195002200b432c839f28b202442e381bd22da51a464c4195805a19640ca85f50d4506560168659005600420bdc02d0cb206e4087c045002208a48d8940680cf1a840bf402d82f6004401690f7056a0ae4483806708361c543be8eb923820652033c17b002208ac11681fb005a43dc0338fb320ee417c70b907d005e1fe449e4067802205ec11682b5120e0ae401690f700ce1d5c087916f03aa44cc1c481b1017e47e443f8903035a1ef435b86f316f9043e008802d02f60ad4033875705ce08b448382b9045607ec87b81f110fe240c0d6810f0b1a16dc35b85d710421e740fa91f9038507d637a800b065209e412341f1872205ea033c17b056a241c15c8011005a43dc03387b50b9607e400b80bd04aa265c0cac1af0241019e0bd82b5005a004441d848d045608b40f881f9001a005c0338259217e15c40ca8657077e0cda0f8c02d002205ec15a8907057243dc2bb85cb07fa065494c81c3836204820cac17b05721a8a0bdc195002200b40bd841b038505ee0f882b702f507c60ca907d002200b487b8fb31b26365415d825f0516095c83b86570b6e13ac70b832500be50342c085cd0b9607c409b83e70f96003c206825d011e1cdc89941f1835e3dba0cac011005a43dc0bd82b7032a20342e488570fc607d400e86fe832b05ec0ca806904a600b41d39359002e07c21d3c069005a0a2c15b8257002243dc2034253805a0a2c15b8257002243dc1298406832b00b40bd828b056e095c0088325032a075489785770e2653820cac17b005a0a2c12b825f002243dc1d3940d03290e9e0bd82b7005a0a2c12b83250cae00442bb85cd0b9607bc1d383e7001e010412e91c1035e39642198f6887cf022c043840d02622e3c37494050a1a0f9a1d3c17b005a0a2c12b825f002243dc0cacdbb1bc238641d381950ed90e9e016817b0516095c00890f70fce4d0a192c011005a43dca058253074d095e00881bd0b8e375c32a9407012200341cf8af711ba10720bdc011005a) (q (ReplayFast.packedGroup 6 0x2b40ca8d3f07f2011c0ca87e7028e1adc2368b32808f450c3f3846d164100b600d804b00560044016822503e900b6112829703e644bc2e585ad03b20374024800f21da375c031826b0ca61dec06b8417243e04dc0cc92cb09f2146c3e5402b8022006c0258087005600b403194072786197c31287d50eaa075a016d12f0ade094a015c01b010e012c89785cb00c6501c08793c3037a00440fe802d0fb6512c01580470c4a2e2432f8907169e03349a98473054500b600d808700964f0c0fe912f0af6018ca038011005a02f40eb402d821e021c00886250059043e043804b0036004431287d527b602fc0eb8af10ef5021e00d804b0022021c113810e810f012c0088087021f06e405ec6251701021e025801104524a7c00d804b00c606f40088087017a1a8c36681f128d2261205ec6450459021e30f8625010e16b403181bd077a0edc9d1950d0326034c45480a7021e02f4957910d02a207b45a1872e82a3241c1cd86d321260d4c16a82d3021204d605a8058821f06f42e4817f1bca1d1ca10924c8123204409a408785222e02042d40d0b96017ca03846310b1012e00d81e900be0044025822b0aea0dbca0685812816501c04881fd0b9a172c3128653120e0aec08780bf010a0a3440788e92742021c0a88413036e1cdc05a8ca4810b241c0ca80b90576051c35b8105076a019c3798bd68097006c0f4801104ee012ca0685c903fa1894351940d0ade31d42c080bf03ae07241db404b84ee006c0de8011009602440f886a3003607a4117804b0cbe004430f8625076e0ef40bd822700be075c41a807d091a0dfc1f482f30355012e00881e90c8a1894483804b02f6021213bc01b03d2017c0088277281a1604a03857b021d09de0f4801b045e482a0f4c0110c4a02fc008819d0ca607a2087c1bd0d0e476c8bc8860819b043c9d683f70199043e0878dfc805b006c0de80110b5a076401f802d0fc622ec30f91da84d7130490541fd89d244fa0e4c07d0f6d02b60568dba821f37cc1308de0819b3eb40fe903c80af0c6c14d8c2d0e0230aa00dc057003618fc0e480cd00224d4c04d800d16a5033600d80110c86191c135810f00ae0724a25863f0c8a09dc57e8af908ce40fc78690731f5e0dac7ef80cd0b26018438386bc84ef09ac00d82e3002109ae00882570393015c00d863f0022191c13581c903ae274c13b41c980ae06ec008801b0c8a1f642d6938104ee18fca868607234e19e432381c909f509de008801b0c8e1914011426b8022006c32286470459094e01f862503b1093613b88ac848727e418b8be4826b41cc70983f720d902b66f9826b1bc1015e008862500ad008e01180ad04990216011829d0499015e13c80110036191c09a85ad04a60edc1de81bb0c8a015c3be805b032654349d187a71bca2d0c1cd82cd1315015e008801b026a094c01f805704f202fc32385ad03b20ef41db81fb120e190c0a281ab0d06021424e80b1272a090a11dcfb7200904d6008801b0c8e241c05f92c50c86043c129823b0022188c322877d037e241c32186470c0e0bbc09a814885df189c058802285c7191c321823a856b0994766425380360044323864504a50a8e5898b250e0a2c8214dc3cd145a0c6a13cc0110036190c90586a284ef002c4b141fd84c24042025c90704ee02d4011c1fd1c69006e008801b0046012a126cf0301c640fa011c1bf03e218940118148842b183421141fd9d4603a4766405d801e0522025c04b0036004444881fd03f6017410a865f0522241c12093b3170202d4121ce83087e3b2a10ac0110ca6006c9db804b06de18341fe81e883fb004400d804b052207562d681d48203005c91a404b80ba012c11d805d009600443128623003618340df81fd0202096409ac023026a401a080c0110c4a04020fec04b00ba043ca00404b8022188c02e801b0c1a06fc32989610096145435f404b80961d44a0041d58c1a1e2a02ec011003601740ea889129f2193c11641d58036004402e82910b421834119878a80bb0044312805c815b03bc0708f0c80bb004432789610ca20754121801b0c1a06fc02e85e50bee093412c8017001e007c1e483ed002218343288259001e005c483944b192606fc2d08589015a0ef4044814d05c61cda0a0c3b700fb0df48f9405d8022193c4b081d50486006c30681bf042a21440088651120e183413b825d192623bc32781bf04f2101420885e3010601f433e805d099a199c0a081090c4e02c402c91f71cb1050633581fd085a050213cd4fb04b10856306900704b107560ea82430036004430681bf0b42193c4b091790bea004430681bf0fe5075612180110036193c47782150bca17dc0df80110bf21cbc33e8625120e09dc37a81d500163b34765846d063508560088651042a090a0fecea31d0607f473842158fc60044312801b042a09de04f91aa84bb343c6af82771941090e0088625048600443278253817e08b2121c651002108b61168243207e19cc709424381da03bc6fe422d9d4619cc6dd41018c1a512c12c80a50339015e2d68625253e076200dc0572416015c0808011003617d4312864f0fb650a4136410191e6015a079c44b1abd015e008801b0376094c02b80bd971a0b040f840599c8e3b2c2458ed480af094c05e81010036090c034822d0cbe116c0fd825d073a004431293b3120e) (ReplayFast.packedGroup 6 0x292a0b3ca03058e2822097ca6b0f5e29a2086c021002602ec21e410786f20ddc50e40cb9492292c1bb8a58818f135c24840c5924e2b2a02ec1670212031c06282512a160174268812f0e022e7c093846d04821ab2063c9070162031405f82512a16059c0af805d021213442a6812f0e022e7c4968931024e11b494293410d5a4354086810706ce032c06392dd0e36500441983b7062a159475f864d1d8904be5eb8b9d08da0dec2f840c58212059c06280c106ce111c02b82c1235e05ac48393290cde0adc268846d01321ab4093890d172e4d445ca40c582ce04240b58907265219bc89b80c50e02134402b8bad13ba46449c9812f073505ae0628167021213442a681c925ea46bc060836708da1ab40938b90818b059c02e810902d6241c994866f0cfe44dc0af84d123224a1404c88070bbe4864061892913b62f045e483cb06e6178c062416b80ba15340e48baa82cf05aca85805702ce1c0455c416b80ae2abc14881fd0182090c97f805d021215340e4816b120e0ed49948625109219fc9a08103273e0d0489f86590cba12dc265828d16b90a4608480570a9a0a4448381c9270a268a148c54d035650c20fec24302ce1c0402b854d073607f4566424382ce1c0402b91af1571059e02b805d156d04be0af852f09a2201c2ef82431c4e27545a480c32652189494293410cde18d45e58103013204cc5e18083025e1c7c2128166851b103c0ab405d80ae153402e866d1419009e675868524221a6c606869f23ae23fc16f879105a250a40138fea84a31b4c162837d190645dc8ac80510c664e4c30f8518848707040dd872a82ff021c50640c589ea2e9204cc2911549017602e808789b21a146758d7f24223d2c94f81150d360b44121405d80ae1534506405780ae01744cb863f00d609ac1c68099001605447c2405780ae002c1358bb880bb09ac04c800b1741015e02e849d04d6153402b86ef0d45015e90787010dde09ac2a6800b02fe02cc8c888070bbe031461b8057010e48743dd40c5818a19b402e40c58dde0264135805d0a9a002c4a5894d25060b2204cc26b0a9a031404c8021002606ec0df82458c4a3f1a04cc05d093a0262064c4f7067e23d2062d4ab00210266196826b00ba1534005801129560a3431292ff265219bc33f80c504a243d4366946306821bec37b88490a1e4abc1b386a700d650842fe86d7048a2ecc2a6801106b60594135800b01664d04086810715ea136c8c888070bbe48641e783c1100a1e4c5d884210b4618745c98917104e04a438880c901310946357826b0a9a1a8a062c26b0a9a0044a55828d265219fc97f862509b61abc196805d0a5e094487a946306822124287913f16ba131c9d58657054e116c23c8459018a02cc5ad425184d6153400894ab051a4ca433787010d5e002c5168c2d04a20a4640385df12550a36135854d002252ac0058f4b176d09e61ff82a484ef0ae47a4426b877601720b5d43102d5094e1348e50848730342d68b6a84830d9c9c941fd83922a7a02ec05d03fa09047a586cd223a12cc9c2805d00162742120c00b1e96090c994868f270a12ca0fec1fd2a4e07f4005805d167a1534008835b02a227a44a69113270a301a0fec05d001607f4120909309664e14121c9fb0e0227f2120c1fd00ba090400582a9270a2eca120c1fd0016017459e887b10fa1a1415492050ac627dc279861b016e27d41e6846908721f5c4038aa483fb002c02e8b3d0a9a07f4008835b059107f60fe800b00ba2cf42a6801106b625344a586850ac64bfc5c4861f180e45e408591bd2556300a0fec00b00ba2cf42a681fc845320d48df41fd839227a202ec05d057208ba0b5c1c9120d017602e8139828a4e4a02ec13902d60dfc98b9527120e08a498386d3212602fc05b834f06a204244ee810b03fa0174722831f062e2c1a02ec2d710ee01742b142298e0204e41bf822921264e140844229a60e276a09cc9070a9a08bc114870104820a9c5c681c902722c42120c907171a07244f9422f828a0eda114c145076e08a448382a70a9a00441ad88f3161e04e603894e7271604e2114c54d0022241c1ad930713e107f659b8865180104e62368b6e80c704e40318b6883f352941214061841201820a3cbbb0e7d04a60948146819b117406641f580160c12032c10900c907c6115885483d3089c1d441dd86fe0eda0e4c35b0021020e27a808283731b34447921a836f2f940058a5e82d345bc0b4825483332b440058a2282ff13446134151838206fc1aa894a828f1a5418a81dd05ed043e006803f24420902066c3cd0a620332041c131022e020c0ab40dd8fe2141421b40cd87c2368a05ec4a50de65312053c30f024a0da4a924087985624ac61b40858a7e1faa032cacf00162882031c77d268d012e07480ef1b55011e0768e30805b20fc897402b89660eba00dc01b1d2a039c717401b81be03b477f40118022006c015802d0456019400d802b005a08ac025940d0b9a502c008836f0aea4edc6eb82a7018a186c37e80850ca60adc02389070706185c0338753032a02e437992cb083e051c35b87df18ad011e06c9483014e1142016c0110056006c0de80a1008e1a8c015801b0022191c32989610c3e06f43128047005a012c9db8851017e07e44834047805a012c008802b276e006c6eb865305720adc9ed890702f6))))) (q (q (q (ReplayFast.packedGroup 6 0x1740e48c22804f23cc545401d89420424004890704de03040ba8027201a37e4810902b027a1bcc5448a6b133a00540d0801c804f0304245901d1bea4024811813d0d661bcc545899d004e482a046c00921da158c2d681d9009212843ed89070da604240be8051076a02320bec00903aa158a0b9d05f0d6a41da09bc1ab026e189a02cc6d300125422028c99f02e609bc7a78f1909163d4a00cc8b900324b6c02c82651e4e122c80840198032014443a415782ae4b84138904702fa40c2183c95d026e00740974305933207244f74303936a01746f6953110d10bfe88a85428187030c3a142f981861c7a17bc0c3116d0bce061896c85e3030c42842ef818645e2174c0c308310b8e061938085bf030c39742d18186444a166c0c328410b1e0619282858b030c37642c181860cf215bc0c318cd0aa606185e2854f030c36e42a581861f42151c0c30f1d0a7606186d48537030c3a34291818638a2146c0c3234d09ae06190bc84cf030c310425381861622122c26326cd055e8258157206d08ee1068e66840708641018e80845308a410c89c884533dfc1068fa283df0024483826f05023e3468d82148243048430241e7a0e60a1c771412182420a0c1438e7483bf098c6ee41078012041c48341cf85060a1c73741cd9f220a0474d41219f7a0a047724117822e04820c4cd171a32149a0c3c245120d060e32981f682ff06fc0dd843d039905ae06181bf264105a61408f8c82cf30345b5951703b1058e06185630d0e14e4277918a82af1ad4827413f87e6387a09ccc07079a300a09bc49d00b904ce13e8267047504c61069100824f302c0058a68810f2bd40058a28802b005424e805d235e0944043828d0251047ea1d8870817f002405f4117822e0a0c1408e62822f39341438f3e818b02fc75b401584a2153400a930902fd01461318e4109163a4a00cc27b04de3c8c2458ff4802b00545a18251235e002448392ff00320e0c09b8af118f205a496e80bf00a2194c32389610e5e1aac185830703de061c16a80c50a26067a06bce691d1a086474b40c585aa076446f800f2596035a028c1370a9618d42b18189033e0b54028942f005a0c0a00cc54d25fe00440048907052206ac1de82b9018a23b448380bf003202d471f8e57027a36bc6a290071c9a09541294019817e241c478801922320954069859d016a38ac32886530c8e395c72e82e91cc2397c85386b707e629ea062c0090d1e045c5b580bf243e02d41699382802b09448d78009120e153402e80570a5e0724a6680c5147e0d9c90f80b702064bd400a89f0822f52f4114410d84de3fca083ceb7286e0e12082c0a5091a42fc29340839d6e1b941c2406b9e6e4e0c082401d820e298c1ba8a26802b057c93a932a80133d2c004801521e60adca1881a5265219bc347810908f614c45d186c9021a4bfc3128127010601ac3a3890f08b6007452b869920a100764cd89a9140e1a640b14015a6521a3c004801500ba2f4a00aca570013049ca0282b70c4a50c49c992ff265219bc347867f001243cc29c8ba31096069446993c9021200740e781df05aa020c00a81171466285c4c684011461045e08b8a8f152613844d04117a26e26aa041c4750f4e22da00ac84b039e023c8c08ba30a3a14e41b3862500d60364135890f0d56116c2a982ff112e111408f85d10106005445f89a0802b14cc1f89473257e059c3ac86930bbe005424880af02ea0672041c991063e05aa00ec0090c4a14e49e49431034a4e4c093839a802b1d6c3ae87f70e6246ec35c400982720adc08681170c4a18d49c99431024e06ac1cd8133001204fc00a834c8013045c994868f0012184402e8afc80134ca4347811703060adc0868127022e4e4c1cd943103561894994868f0cfe0d9c97f868100ba055c286850f0262198432c91b3001211e431e863925361624222801d002a022a004c66108b61964a02808308e60a6c13c80091972184c16c84c908760a84034875d015e128a098c2b7021a4ca434794310356049c08b868102ae143c286805d27260e6c098867f06ce4bfc3129405053a0b6416a81e70afe4cbc27a90b70e3e225c20786910cba18a465c843b0ec2216c5ea8cc126090a7615b8625024e342413c8083265d055e9948127022e4e4c1cd81310c4a19fc97f82b7280a4cec0ef851d0a421b4416a81e70cc219648d9829b08f2030c0ab429b826213d49218b6083cf4a04184887916ba159c3d34157a65219fc97f8625056e09ac0ef863d0d560b540f38658822f4ca433f92ff2862189415b8127171a46bc0d5810d10920d0489f86590cba12dc2658b5d081e055c08b82d904f10a5e48986b111f5077e093891a83bb24ac5df412784be0e7419686d32126049c5d1801106c21ec4401870f0253017452b4127a1260944369950b065a097c1ce82b70c4a2e8c9c98aab265207741e3801106ce143c1b087ad0f62200c094812703070a4402e8ab4824f04241ce82970e16049c5cd41298c4a0adc1288b22824f049c47c84d508f619bc52a92c101b61d643ad85df0fee1e5414d83151f3a04a417b81df03060f8a14dc66f11ca060c4958b290e3e2c8214bc05d05190a46513879f14450a363808a58839f073c0a3426b8e8e4d8a121ca11135209ac4cd4241942609ac4ce40998cde02620fec2e501fe0b720b5ca1b0702) (ReplayFast.packedGroup 6 0xe34031433981d2038c6da432981ce0ca2023caef01e2011a061c61f01850cde01781c486531e6457780df1d510c96604800b14cd0c862e78252863f1794832431ba0763b24132900e84bf097c49d431384be24fa082c25f0209031612f80c48107097c041427984f2241a004c009120d018e12f8062861f097c922430b84be1eca10ac25f042901f612f807c8613097ca19430784be1eda182c25f091d051e0a389068293097c0a4430384be1e2a17cc849120d0bbe12f8932849f097c12742c184be245215ec25f126d0aee12f8616852b097c54d429384be2e02147c25f2a4d0a2e12f94bc8513097c8b7426784be1232130c25f1069096e12f942884b3097ca1a425584be3ae2121c25f0ef9090612f923a845f097c41d41f384be44a20ecc25f0ecd075612f90de82fb097c85f417584ce241a0b3c28f120d054e14a890682830a2448341378516241a09ac25f03b104be12f82ba81a7097c12a40af84be096a038c25f04b10006000807104c6098468740719abe09a46834059825e034c004890700e20a0413d800d015e4b1475b860d090e04dc09a884b00b202346ef4137825e034c0048907001a02bc9628eb70c1a121c87981358162189a097c0af02fe003400489071d6e4b14306868705de48440068009120e02bc75b868702fe0b04962860d04b2007c007811d0d0a0b92069c009120e003405792c51d6e18340a0800d01a610540048907001a02bc3db92c481a7002448380710502003413d80af1d6e193c7cb8009120e01c4140827b001a02bc9628eb70c1a096405280e31de1023605b835880e302bc0048907001a4b1475b801104ba50b429c821480b343cc425808e80a3014474f82631d15014613d826f1fd9007600e804980a209ec1318db2803b007413d826f01a500764c7826302f90036004801d0b6250cc63a82d9001a009c02c8049076a395c6d7813d1c7d012602c8135026e009c00d8009003a1a3c08485b1286631d434282d505b2241c060834b025e02340388048825f36dc6d98dad066a042c0974059826a04dc013801b001200742d8943318ea1a1416a82d900b203041dc834b02a60684394811f060e07cc75e8dbd04163a120a9c009120e28fc0c0824104861c041824059826a009c00d800d001200742d8943318ea0b640dd8907076a16740a98e571b5e38fc050865100b2088c730413580360034004801d0b6250cc4838135026e009c00d8009003a1a3c16a834b0a7243cc08485b1286631d416c90ed120e46940b3852b02e905f6746813d1c8105d66d68dbf0216213a0b3c1671b6e36cc6df8335123d059e0b3835b1321059e4d7807513d504de0138009003a16c4a198c75002236ec8798539234a14aa09ac3b50b3a194c914408d80e2189a013c00909cd006e004801d0b620764007801b0a72009c0a492728037003487b8009003a16c40ec800f18ea0b5416c89070022006ca858135050e052431983b502a63d8c6ec8f1f011a3d1a09ac009003a006ca85800d21ee0a4c16a8135076a4ce48cc86330a3e085209ac009003a16c4a198c7505b2054c72b8daf1c7e393c046c20b00b1006e0048338801b006c09a808d0036002400e85b103b2003c29c800d004f513c30a400d8a7246941178009003a1a3c2d881d9001e0034a198c7505b243b401340d39fde04f47914027877a069c069819d0012241c01382ab0a56014209ac009003a16c4a19867f03760d0419c824705410236004801d045e0ef40d5801100361a1408f8339001200742d8943318ea1a3c34282d50cfe0b640dd82a1011a0b7a08fc009120e04dc4b58626811b0024483808d0b8e047c0288135044652d209aceab04de3fe208fc27b04c63a3410f8e96811b0024483811f05560024483808d025e3f0c028820b016a3a82028c0511b690236004890700ba0d6c05b8c2117ba0c547504059803a1a3c084868505b2189c085830280a309bc6f8404980ba25aa00dc009003a16c463a801b24e614e4a1982a103b2003c347868505aa18d402c86130a1e241c13f82d9259e0edc0f9837f2a160d9c0dd8659265e0be402482ab2801012605a8db51cfe082c280401b8012007416c92cf076e07cc1bf83bd0b620764007800d286631d434782d521da241c37081491316148c069804900224d8494480510036193c32284c90f91014613d82631b6603947174049877a002448381a7234a0124222864f05560024483801b833a006c1378ea91b6a039c718401b803637c2024c009120e0674013c0b5004e098c2958db2804f263c3908ea6803b002487689070ac616b43ed81d916d6003c02484a1003a0edc08480190686513a00ec0090ac616b40ec800f011a513c876804909422dac15e8c750fb606ec483810900a2237c479801d0a220a6c01381a7234a194c96581350012241c2958e0506260d6c9378af31756273c18f8db8826b002409a8906804f00242b185ad011a004400e86cf02ce0054013401d8ac616b4004808d120e43b43ed81d90092003ca2784a1021201441da80c118ea45740088647003a009c02e80150ca2032c76d8e491dae36f476f83f70f85009e00485ad18ea43b4483802706b62c343298651082e3e846084027801216b463a90ed146e194c32884171f4229e200ec3b501821284004890704de00747948f2d1e563c9437986b3004e)) (q (ReplayFast.packedGroup 6 0x2f43278477016e443476585910f56033e41087fd0e1d02f6004826b0cbd02e603383b6816f3a5c1b48ece80fb003401840739cfe098c741405980b23aba033c395006101661318ed280970c6c1a38ea48063012c15c804b00e20ed4323921b001205ec00d80710096191c05c83b500ce1bcc1c3839d0ca205a414585b70e12217c860803100b2157c30180d70bad00c6004854d002a00440398a3b00ae00c2039c20d2816088a033c0671d2209a473940598de61c3442e87fb0225012e0bd81d70037012c05b83b700e20164289804b016e06842a58009276e067c25f801b0a76085200dc0090572006c0a488f105c9016602580b70a9600243708059276e098451e821480b3012c05b83b68097002405a80590c1a012c27781bf02c61d7c148404b80b2023402c80090a720cf430681b500e201640d3861b1096012c160807d01b6266c5128a8114f6033c23080bd00e6066a06dc66f02522b5c1b0900101b504a633782f5140e061406dc68f021101f66278a8b05ea2ba202cc071035618340df82f1093a01640948bd280b301c40d5800900b2183424e810909aa06d400d92dd00fa0e0c05580a508f61a0402e8ab50c362f545cd82f501b62f1c1ef84590c8a0af202cc00900b2183403882b9276e194432383b50616194c133845502920c4c0d581bf05e202a4130817b0022053c0e786e103be0a0410186b71a3a07ba101cd0d1a16149a0efc0090626099c0ef82031cde1adc73b420380120c4c13384c304a2149c18382031965077e26182510a4e00c4653414f816a322471d8e3d1c5a38cc71b86f304322cda02cc60d036a05ec0048c9300220e0c05580a900b21b7c37080b50a4e047e64b8275192101661db838301560294004817b002201c40d582e5029a053c16e83430e320d1411c86c100b20d5408f41cf870a093c140849f0d661adc7e040b780120dfc1304071839e183403880a9015606d40bd80091a460ef41dc801b0ca20b0403e914d06860d241838797098623cc16e86270dc202dc6468526839f002413b817b039e00220e6d013056a40fa05cc0b9039a09bc1348e7a8387070c13a81df1bbd0d1e13d82631d21088e111821904d20d1a111c39f04de0e1c1118db0873f0d1c1118ddc870f0e1c75d423b9f723b7414090688453417c1398eba841b08a411d828104de0d1c1068f7884770e1c101823a8723417c1068fe2871341dc2248e1686073b94137902483e307c49d0803f03ed073e006806a832b065474b8287204d0656138826f1dd103e60e780f882d306540b4826f06050d1e7c38e8d0502401219ed17304c10a2e004828b0d6e0652145c00905160e22181c2691ced0a2e004828104de344207ac53906f9023604683bd00124bec07a828b1eca194408b428b81ea02341de828b0ca23d92145c08d077a03d400492fb24ee0ae43578f65265e169c181859c849f093c77586b31d81093e358890081eb02341de82b9001a023407a40d5872203520d2c5d31c01060e00492fb03ed03d6004922925f603d40bbc18303ad03d68cf87f50a720b04213824f07061b7c05488c881473a3475082631d750236046828b076e06940048177014603d4213814904c202a41a483358a7223243d240a382ee023400492fb0146075c00480ad04d7096c13640a380124bec04681d7015a096c145864302ee45c439e85ad076e06940d38049068e028c13180f11d29028e0eb825b00921cf40bf8e8912f23a8475483f50d6622e416a833d00a20cd40738e312a1a028c9cb83e5026a27ac2f2826a868f09ec4b84177811a0a2c1db800925f6154423a864f068e02b605680b502ed02b697d80b5015a3a841318e8c815b02b435b836984c63aaa1a3d2fb0a8a109c1308347016a326c35b8cb28517002497d82a10516196433086130aa249cc34b428b80124bec30585a7034a0a8407a842702fe1514145855106d2169c00480710d2e0c0c05485e5054d0a2e004865d121e184c12a93a90c810236145808c872b0ae4006439192061adc0e7c1cf1d860a047d340d592064e3c35b80d4815b1adc74b408d8572002497d81a70a8a14e4425800d058207dc04680ad070e0e2635b8e7704d23a5a1c3ce8d04d239ba056c00903de0a0413786b71f0d023604792fb0fce0654056808d271d0b0629c80090a8a0b04939806f04290a2e15c800925f6194429c800d0dd249cc14581f6870b3edc82e86b120c505a60b48e968707183403843818dc208521bec3130dd1093e0049273049e182a1b4c57706d10dd637383750ac50da62be8368819b186c066437b875a004218ec20d063901f603e8008836b06d4004407180e20022182c1c10cd2094a104c0a5060907b61048394825b07b409643798e060d641bbc4ef0f4a1a1477b81630ac64bec329817e86eb1b3c16f436985be0a6c374436195ae117456e43598016295a187c31f0c81070e4d98dde8047008c18781c286ab0aac5c343399856002c53d4105820a03d2025c475009503d623a80f50097002413382bd096a1e92023c0470006012c19c8dc6820b11d43d287f5096212d4924810508a614841338506820b14e42a2818d020a10c4a7043298016264a023c329008d0d3e22b8455096a4c2a151c2a306a5012e025879900050d3662d8c5d0a4d0d2e6b18d650a4d012e3cc804a867b0b6412d898e80c7) (q (ReplayFast.packedGroup 6 0x385c02d907520ee164c2db94f30ed21db4172873b0ffe17641f783f320e201042d783db24c605ac244813b01f60442002cfb3007a3ccc01a939f007200bc70b907503ee00ec01480fb000a41dc2c985b729e61da43b682e50e761ffc2ec83ef07e64974838813b0b5e0f6c2448110800b0a7c0318005046e1d8c0978068807b417c01c802f1c2e016c7d9803d00da41dc03c876301fe0a7c0318237011604bc205846e81ff00bc70b803d0072016c1e9816b1fc603ec07f905305d616a43b881292206506a03cc06d20ee00bc70b803d0072016c88a800507a605ac7f1803d20be00e403c82d720a6045438e940f046e410a002d105222a00e480b829f00c6375c11b8fe3025e001203cc05b11fe07f403c406d807200bc70b90751f6617442c985b702521db43ff85d70bb205cc036907e82533ecc0e381cb00660aec768407982d600a40fb406d87de0fcc24b907080d307147d9402f80723ecc034802f00da410c03c81291bae3f8c82f8847038a3ecc01c8763222a04c61248284825341d483b8593115501e683a807901da3b42091c063025d01e683a806d208604c40948039014a375c7f180531f660804017937120e2167c1fa905f024650e403c41299f6600e46eb8fe3040200bc80b81f7013604a49f887770e4e180c029807908ca11fa098cfb3005e41d483b85930b6e086c1fc84830bb101b6078907480733c4401c904300da039470b4129a0be048e09e81d91e65047e19d81b320ee0e4c838406d80da00e499f829e807301b47888fb3023e385c01d8123026e405c14c877f21c21dcc094907502623f8c3b593a720ee102482f859320e2086401c908a8263214c9ef412982463c440368137202e0a643c188010c06047c70b8441213241dc31883650b7a3f8a091d2fb00d9047e0368f111f664bec09b901705321dfc870833b20ee047c0d980d5a0e20e4c073907480db3c4430581230caa3ecc83b83011da201b483b85b71f663b44019860b01aa08ac031905f0b2604bc488922281ab3ecc83b8ed100663f8c9ef87710ef21d943ff922320be3ecc83b859301aa04c2091cf111da2038c83a411f842e417a08dc5291fc5043e10f905e81630bb482f409f85b241fa04ec21d20bd01ee1f783f707b241c2035c20704423f8ca2c907680cb00fc03d82270ade04d2031c00925f60f12028c06500c60a3c97d81af08864bfc035834102360142035c1bb037e01aa028d2ff035e4bec1a08247227e01442b184cb05b20552032c06309e214e43d293c925f61914329817f048d018e0318065030206a429c83fb0f0219149e4406580c6454c00586d923ea4574147866f035226945698abd22420c5c09291cf00c9018e0d88063013a0664236800b134a02c404f810b2126019204fc52f23fe20248bd84dd001614f40ae838b157a050c58e8ad2813b002c4e8886f0246057c058852f09ba02740bc92330a7a1d3c07392f8813b042c00586d9223a2eca000c2d90002075c0138c930701000637086df05b200040ec809f01390006a258000805300ec04d8028821b020c9ab860a80e314e403840dd8ca645c2046c08d15061c1c1d740db82e20c0c14382711d2902f605e8e1d21020fdc84240bd817a386c1fc9082817b0fd409f40b9817a02e206bc29f05420c2412c85b102ae02f4099824502e502e682380b9209d02f6823827d04c640a205cc2711ff902de7fb826f1d51012e05b897712f9006e18d801b009502ce25d84850641028e5da805714990236542800b186d01fe059853509a6466c1e680dc80fb06ec0df829e80f7089ca0c40238046035a039c045048101c60be86e880cf3f8c7888b4120ed016611d8059050e0a0c73940598f723eaa028c1af022d013e027805104e60a1c80240519d1a09c4114404fa0163b0c137905e804f009c12e827b0502341a014c05b005100c603d8028804f047c12e402392f2099413d9010803b0cbc028401b868e043200cc027003605ec0048623006206ec00e86470c0e191432180b70146016400c82d905a622e417988df0b1e008c332912d1072445433a90fd00e648849dc90ca8047014475a4019801200743038031001a191c321817b00e2006c1db8059021e07ec05680b70c8a06ec90f81090e7a006416a82cd0dbe18ec18f85c90c7a01cca868067009e01fc03d802301ae16447a640678546152202cc01d0c8e002400d817b0062003405181fb0c8602b41ce82e7002a1c3c42f879b06450076004817b0036019c02c8071006201f405181fb073a02e405e808d01b6193c05680b70b6e007402493b301ae16442eb88210f3a0cac09d81450355007600480a3073a01a40948051029e22e416c801d06561e843ff85dd07de0fdc88680d6829f163c3b78665102e2072094c009073a0b5445c876f10421e74169801d065501ce0398e7c81b700240bd801b00ce02e405e803100e201f49a5910d01ae197c2f2825b011a028c0fd80090376187c16f866301b622e42cd86b3073a011c0c981ab027619c42b5832a81b706ec166408d80ce00c403e81bb011a197c2f2861f0a72033e1668374811b02342a680bd00ce05ec00d800900b201f40fd8031073a193c23b80b7221a16dc06780d792f2098c74940cf8b22033a02cc0591d35033e06785d6817b019c0bd801b001201f40fd8031073a3b4c008854d011a) (ReplayFast.packedGroup 6 0x7e06580190012060c97d80d305120164007801f076a0e6c4618197006500e601b800d0182002400c810725f60ed408b4037a5ba00642b180091a460ae497d80c505420b640ea82550512196432e82350bee11e422c8145006d00d60058057186100ce347811c8063259c00588b0805f2214709402d82da00c2014c3332441001e74182731f8900160088029000e410c002907d005a385c07280eb1e223b442268716805b00b401d8029000e410c002907d0c9211dc83b92fb275e25ec13c8f11044e3f8c82f83b100c100b601480072086001483e8ed1054203841d58f108053001c821907501de3b440748f1101e203fa003c063000a41f401c8e170c9641dc002907d0c9a00f4788805b00523f8c2dc8035000a41f4029802f1da241d47b7889b20d201547d981f70066488c9e887630eda0cb488a86750ffe417c176831d005a001c83882bf0082414c165816a80ab08c40434035800a41f4014864b006900f60178ed1000a00f483e4053805e3b44002907d025e00e470b823103ee090c788803d81c6015201cc02f1da2001421a402f9ede00bc70b92fb00523f8c82f820b00a6001483e841b202e054c7d9803920ee00f4788889b20d20bb40f087710eca0cda01ec35d01a900e619d88250ec500be7b78029000a41f4325803920ee417c35b802e807308c4034402fa0ee0e4482f8fe30b7200ec7d9859300ce226c120906920be3ecc17693e703c500b62c983f30bb100a6002907d0c9a00a4002907d0aea385c2e4907501ce3c4427f912e8053001483e85751c2e193483a80ed25f63b42002c029034600bc70b802d005241d400280ed01ce3b440398f10805f00b40358004805b00a483a8039000a364c6ca803d1da2017c07780ed2086385c7b78141005e08c401f805b1136405ca07808b20be41a4301809509ea052c125802d0efe3f8c3b993ea80bf00f4768802920ea038c788403d805241d40028153208600f40748f10807b00140a980290c5200f470b865b000a00a411a806c807b00140a9805e805300a470b803d00bf410c0758ed101ca3c4404d911b000900a6002802900f2160a014c0291fc6019402d803d2086017c80b86030542001401f83d107420fbc204907720e2164403981ec805300140dd803d00be0a840328029007e364c6ca822703d24e8427a812a80cb00f402f9017000a00fc01c8f11012e01ec7f1822703d24e840d6813b07de102483b905f20e216449f0881b104244143ce93e500ca035c173832680f73c4482190170c0600e400281db0b7a534489587710ef2096c88187ff20ee417c198907f05b20b54799905305d603f416185610d6e019a02fc07900be01ec7f1405f800a059c768803f007a410c6c98d95044e017c0f493a109ea0384788812b02d501ee002807902ce3b4401e904300f60384788407b807a01e403d91150f0a410c82f803902b241a41d282b080f7410c2de905f007253649ef906902b23c4203cc03d000a096c5bc406b8462048a01ec005007a050444883c4807b00e40029017007a08c4119822520be385c83b8fe30936014c9f887770ef21c9c3ff806b20e216441fb85db294605cc04f8f3280d700e4002804d0b6601eca518f3305b242e483f403d9ede00442a9806b007a385a035c0051ede018c09781531da20254301803900d63f8c2de912b27ca3c443bf889b0ee641a405881e280d7001401f801108ee4e9a01ec0051ede018c09781531da2364c6ca806b01be3f8c788802d007a064406c406b807200140a9858b012a3b4201cc00500d607ec03c8063025e05040348ed100723c44071907503f61954008907708ee07c41c84079800a01ac0fd80391e2201a423e406ba08607ec0358e1720be087c102907728123f8a035c09d208500e60fd80391c2e01e4035904280f300e470b80791bae046a03cc389007307ec002805b007e022c01c80692086043c83b840f000a07ec01c80692086043c83b806d800a00fca07805b011613d420294ec80d3018c0978152807307ec0028d931b2a01a47688005007207ec83a803f00b6022c1c8907708161ce201cc1fb000a364c6ca803900d344bc09693da807300140fd805b007e022c2078035872241da002cfb30072001403680351c2e016c03c806903ed01e60fd83a1060241da01ac21b0426080401a406d80da03ec7f180390c1603fc97d807881ff4ebc70b40fb80da00e414f8005007a1f9203cc06d0c16410c0028fb3292e31fc08f406d9ede01b470b8039000a01e40fb802f01f603fc7f1805303e617f444d906903ca1de440085ab022641da07fc267051202946c98d95290608bc10491330aa20042017c5bd0b6e00ba07dc0791da200e47d980fb20ee375c7f180ff0ee21d949e040ffa0be00e40988fb281f701b470b80fb1f6501e60368e17000a00e47d98079023e04dc3b1901705fe3f8c6eb90770b6e03ee18c905e80f3018c0978655002208fc23a882280db01b40fb803900b6001401e935280db00e402d800500d30d7c01ec4750021001601c8fb320be0014108821903fe00d6821802fa0ee375c7f14005807200bc70b905f00b63ecc01e8f33006a0014036807929ea01a40e5907f0b3e41c420592310082022c24a8493046e043203cc02f1c2e00e41e98fe31f661d8c88a8249094d01b60028fb3007a3ccc01a8039005e)))) (q (q (ReplayFast.packedGroup 6 0x9e0eb8c93004e085201ac0450fb604d42b8868d2146097c05c400180020582011d2ff0069007603780528037041400d40198032002200dc01d003607dc23a80230bce14e43d286e9259612d43688453013602ec00982cc8047006c2b1401d8a7200740dd801b08ea158c28385b105ed0076011801d003611d4039805100ca08c489884750036007401180730012195c028836d08d6036a028c65b04860a82000c00100a101ee00081b880f30004351407780020b22036c00102b501ae00084c480d300040d7406780022282032c001025d018e00081b080c300040d4405f800229ba02ec001185d016e0008bb080b300045c940558002274201dc001149900de0008a1e80630004558402980022ee2011c4750036155425a85e708a5007623a9239234a00740118425005208d4119911b008d00a62d385fb0c56171422b402388ea48dc229401d88ea00742aa84f10ab2192c31e86390b4e006c2a2800106e206ec0d480d1031a0a9c9e8911b05410076082801d234a169c23a923900360a8411985fb0bce4b2a00ec47500361f8432e401b800211d4014864300620d3c00d819321920e5c49c86d30f4a0a4c25a84510a46511200dc53908ea00a43218471069e16842aa84b509e2492400d805b011e37fc2f2823505ca0c1416d401b8052190c23a8555096a114429185210962006c02983508037151423a80290aaa12c432184b508a214840f58471001245c41ea8651003600dc49c92fb04da467200dc00107aa24e446f92fb0046075c00d83a302720b5400e40298002432423a8055226200248b883d50052191c1a793b70062226c05e85390aaa48e417e84b509e20634228852106a200ea018c55b0ab212d444f40298a72000402a805900be11d432f913122e20f548648555096212d4030803100a601741cb839900520b3ca1d405d806211d42ac805f00aa064c12b80468053000423a865f0ab20bf436d90c908ea064c0c78029008d00c623a8055226245c41ea865f0aaa12d40188938805301748e0802880630bbc0184059837a06ec02c40618c7a181c031405f88ea197c31e860700aa44c48b883d5001202f402f85390aaa48e425a84f100c25254031c17504a60bbc2d6803080c3000423a8055226200248b890c900770c340fa84b30076274202fc53908ea197c2ac8555096a12e402f806126b6114a030c4850b0a15cc31e854506e2063414d8526807711ac01d405f800211d417e405d80020d4c1a882cf07310166417823d0079015e02483f7004501560bd893908ea188c02a80570c8e075c013805280af11d48b88623154200241a7865f276e11ac020405583760dbc32f86070c7a094c0dd86cf0a720b3437340538a8a24e429c8214808702b4015404182ee34fa01cc5f309e61a146bf92ff23aa030a01ac09314b900c6018841700110036006915b06e64bfc146402b86b200045db401590960022006c6cd0072002487a80150a0e46a4006802b00160d5c1568329006a22640538866806b0bec050903080570bec30d915f0cde1b3428391532a6202d468a802a801b005400682c4802b00d400a8032806b54c4000804100ae1abc004808d0e0e000402b88a1008618a431d86370c7e0b3401a80cd0ac5010e00080571142091c04c85628083000400484df21ea00e4196824d036e0b4434a804114e630d4008835b25fe24e452e866f0cfe24ac1a085df108a3e7458c84ff0cb2174435c82f903f101060008695049a0b4426f800b06222a0c97f801106ae24e452e866f0cfe24ac1a085df108a1ae47ce85d1007a13fc32c4039801200e4005801500820e3402182af24360a3c52e86290c7e10c43378a7f28c22a0a021c0390e0e0052020c0390016292a01cc00102a20fac00f4035800200d4537401f80022e8200cc0750079005600580090032005454390f5235229844cd915f0cde002c01c87410bbe1a3c4958a84802b00048a98aa9002a0c9200cc0010016002400c801f024e0e3490d86290c7e03da00fc00b00122aa444e80c9003e4a7c4ca8a5b0a5a11a403b803c803300641ac401f871e0a72004c01f0012010400f800b114a0b1453e4041803e0de4004801f80022eba004c0090e0e1c1400880410002002c4528a7d067229941ab801e8083000400487070e0a002c4528a7d06720cfc34e92ff054900260008009185100f600080868077042c03f4039824a062a01bd03f1bfa0fd481e40338002028a018c36b275a0fe40e18090804b182c12f829e803f24e419f85628033153400ac01106ae3bda006c0010d9a07040098025037600c49098685223a0b82004c00b14f1000600f8019002a49cc29d800d00124bec07c860b00020ae400a950b0d06005402e8bd315fa094418a8b9a803f006400485390dd20c4c00c800d0305000600a800d001223cc1db80010686006414f400185b60b74000860b0086020a006c00d017e0ae400c801f001203d4150401f8032003400a8395077a0adc0e881d303f6007c36993492a160cb4004839d24e6158c13f88dd05b2004401983630f5a06ac3cd813b0d020caa019c5630cde00548498109076e0d9c1de805d0356530c55a815f006648345cd40338eb2177c0ee401f85aa00642b14015802a292c00c85630d1e01745d44015807200dc006801100120d6c00c85630c6a031400f801514a9) (ReplayFast.packedGroup 5 0x442580870012006c0358003084e05240548215062600bc05a8052803b00744258000803b188c09a800f0032000c00480410d0a00f401582ab00ea069200cc1bb0c3e000c011864f003a1f6c023803305520a4c002801900910106002800300461b9c0be803d00ea0122019c5790cfe0dd2010c25b004d007630f85e5019d00462d3805104b1000e97d8065002208c411980370006007406d8001016a212c03f8020803b000c0328011046200141198653009e065435b800106ee00aa001c0230626000c32986e880070c4c00880370046000c37585b1003a0134a11401d80ca08cc02d8231000a00cc0108009050e01ba001c03700ca00441188003062608cc9db83b300bd004601b802300820c4c97d86e90ca60074022801080834bec020405f8066008400480df1675016e0f39088808b0524054831304ce008c0c4805b050232c410a4037806e11ac0044039866a000201bc00108b647a2019c065046208cc20b40238a720002010cee11b823b8c20b804480270de4000c0011dee4bec0008ef7253e01940bf82c70072023c032803d00c614ac414400d88d601d42e9884d08061f4c33787330c5a2972000c079001a204c034800106f6058405a92fb1cad00064098001007500360108013002200aca888707001a0d6c00f400d80224bfca88870700ce0b8c011915b001a01b2011c01125fe5444383806705c60d9ca9883af00be111c0198036804301c4009c02b0026002c37c401380f2004c019807a8027008c0108013037606fc0c340718d0626ec0e4807680df21b4843405b995e0a040c4402d810200b2029ccb307ee32b2017c00518de09ec1a6400794a2002c02d4005a5f6001400381f701ea0042003c02f000e01ba002c02f00de0014003c65300a5001600880f500de00bc00287cd000e001432a842b01b5001e0028071000e01cc0378819041e020a038c06f044a0192029c65100a500be00892fb00de01940fd8071005e004403880f4805f07dc112802e80e301bc046807107a9023606e801080df4bec037408b80d60a52038c84b002101be0ce806f05420294038801080df0674037829303ad01be0458073045a193c025801108ee0024886806f07ee16ea045c293033901be6fe806f2081021e958922b0ac5020e017801080ff03741ea402f805e00f427f823f25f601fc05a8ecf271e00ac5518009221a0fdc765407fa5f601ce05a8dba805f194432a864b0022001400d80731bd6386470985ff0566372438b802e80e7194432a9171007a13fc11985f70ac6002495992fb024203b41fa8eca80df0fdc81e4053882e024400440518bca094a022c3f70011)) (q (ReplayFast.packedGroup 4 0x2c00f40178006051a008c0090ac5003e0018ef68013000c49c4005a3520002001d2fb00320004002800900221834057800f002e000c42580888007008c00480110a8a007497d800306ee00ac0108025004e1b7c05a824e804f183405780a903aa0a541a5827b1965008601180050012004430680af0042155c1bb802b029a151400e92fb00060e1436f80f3052900960088009003a000c01186b7004e09ec6ae8025052d009e97d801100120074011824f1936009636f808a804313b427881008023004497d8003003a008c37380ad0d0a00aa008d2fb0006075c2d68005007e04d400e817f0da21b3c36f82e90085002600e800325f605fc00280230da6002401f80210022005c01282a305aa45ca012c16f00d616b401f8135044e05fc30680ab0a4e12f432280b28023001400192fb02fe00242d6803f026a00b40a4801d00064bec008950300850086012800325f600dc01040258da6052405480ab007100860e680b704f6098c74a401d80064bec0028023004100460318e52800b000c011800500fa007437493c90ac61b4436986cf0cde00940088001006a196400d830e803b001400cc00300460df41504005800a0026001802325f6009a002d2fb00320014001801d03a200044258009010e00bc02b804a805f00740e880190046) (q (ReplayFast.packedGroup 2 0xc4007802b0002002c003803d00ea1bc400d800d00b9001e2c1801700010016002800f000e1a3c00840078056001c00584b300aa016418b91cd0cde0042003c0050016015400e87130032059400090f500521b2c008866f0d1e006c2818535000e11ec04280c6803b000400581030216526c28140199496) (ReplayFast.packedGroup 1 0xa0004009800905f6000c52c40058076000e0018005002a0002002c001000e14dc27280050016046403085568017487c003c00b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33981 : (runProg 6 (evenMask 217) (s33981,get4 s33981 0) p33981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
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
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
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
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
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
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h8 h16 h23 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,Z7583,(R u1 Z3 1)⟩,⟨Z992,Z5024,Z992,Z992⟩,⟨Z1862,Z5706,Z1862,Z1862⟩,⟨(R u49 Z2688 49),Z6824,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z181,Z4098,Z7797,Z181⟩,⟨Z1112,(R Z5175 u78 78),Z1112,Z1112⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6010,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u126 Z2983 126),(R Z6949 u92 92),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z455,Z4350,Z455,Z455⟩,⟨Z1404,(R (R Z5339 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2301 45),Z6296,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3270 64),Z7103,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨Z724,Z4684,Z724,Z724⟩,⟨Z1602,Z5491,Z1602,Z1602⟩,⟨(R u113 Z2517 113),(R Z6554 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3524,Z7406,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3797,Z7610,(R u65 Z29 65)⟩,⟨Z1008,(R Z5067 u78 78),Z1008,Z1008⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5744,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u126 Z2769 126),Z6863,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4150 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1145 u94 94),Z5213,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2206,(R Z6066 u94 94),Z2206,Z2206⟩,⟨(R u107 Z3035 107),(R Z6972 u92 92),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4398 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1434 u26 26),Z5385,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2325 109),Z6336,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7206 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z809,(R (R Z4923 u23 23) u87 87),Z809,Z809⟩,⟨Z1627,(R (R Z5532 u23 23) u87 87),Z1627,Z1627⟩,⟨(R u113 Z2549 113),Z6618,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3587,Z7440,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3849,(R Z7655 u94 94),(R u65 Z65 65)⟩,⟨(R Z1040 u92 92),(R Z5091 u78 78),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2006,Z5802,Z2006,Z2006⟩,⟨(R Z2839 u87 87),Z6904,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4206,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1276 u26 26),Z5253,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2235 107),Z6112,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6996 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),Z4494,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1492,(R (R Z5424 u23 23) u87 87),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6406,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3433,(R (R Z7310 u16 16) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4956,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5556 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2602 113),Z6725,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3633,Z7481,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3890,(R (R Z7738 u92 92) u94 94),(R u65 Z118 65)⟩,⟨Z1096,(R Z5135 u78 78),Z1096,Z1096⟩,⟨(R u38 (R u8 Z2053 8) 38),Z5962,(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6927 u16 16),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u8 Z356 8),Z4276,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5300,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2251 43),Z6206,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u126 Z3201 126),Z7016,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u45 Z625 45),Z4568,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5459,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2492 49),(R Z6460 u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3467,(R (R Z7357 u16 16) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R Z957 u23 23),Z4993,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u43 Z1789 43),Z5662,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u120 Z2659 120),(R Z6784 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3680,(R Z7534 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R Z7590 u92 92),(R u1 Z12 1)⟩,⟨Z996,Z5041,Z996,Z996⟩,⟨Z1876,Z5712,Z1876,Z1876⟩,⟨(R u113 Z2712 113),(R Z6842 u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z189 u72 72),Z4110,Z7833,(R Z189 u72 72)⟩,⟨Z1122,(R Z5186 u78 78),Z1122,Z1122⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨(R u90 Z2988 90),Z6959,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z470,Z4366,Z470,Z470⟩,⟨(R Z1410 u92 92),Z5363,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2312 45),Z6304,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),(R Z7129 u92 92),(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4708,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1610,Z5498,Z1610,Z1610⟩,⟨(R u113 Z2521 113),(R Z6572 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3547,(R Z7414 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3811,Z7628,(R u65 Z34 65)⟩,⟨Z1019,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1019,Z1019⟩,⟨(R u38 Z1950 38),Z5756,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2787,Z6872,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z237 65),(R Z4166 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1212,Z5219,Z1212,Z1212⟩,⟨(R u43 Z2214 43),Z6072,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3044 107),Z6976,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u43 Z532 43),(R (R Z4410 u23 23) u87 87),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1438,Z5398,Z1438,Z1438⟩,⟨Z2329,(R Z6362 u92 92),Z2329,Z2329⟩,⟨Z3361,Z7219,Z3361,Z3361⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4934,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u64 Z1634 64),(R (R Z5537 u23 23) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2553 113),Z6666,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3598,(R Z7451 u92 92),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,Z7667,(R u65 Z69 65)⟩,⟨(R Z1064 u23 23),(R (R (R Z5103 u23 23) u78 78) u87 87),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2021,Z5815,Z2021,Z2021⟩,⟨(R u120 Z2872 120),Z6909,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u8 Z304 8),Z4216,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1284 90),Z5263,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2239 107),(R Z6134 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,(R Z7001 u94 94),Z3105,Z3105⟩⟩,⟨⟨(R Z591 u16 16),Z4512,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1507,(R (R Z5430 u23 23) u87 87),Z1507,Z1507⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6416 u94 94),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3439,(R Z7320 u16 16),Z3439,Z3439⟩⟩,⟨⟨Z906,Z4963,Z906,Z906⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5569 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2614 113),(R Z6739 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,Z7501,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,(R Z4052 u78 78),(R Z7772 u94 94),Z141⟩,⟨Z1100,(R Z5145 u78 78),Z1100,Z1100⟩,⟨(R u38 Z2060 38),Z5974,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u113 Z2928 113),Z6933,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4316 u23 23) u87 87),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1361,Z5311,Z1361,Z1361⟩,⟨(R u107 Z2271 107),Z6226,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),Z7027,(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4580,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z5466,Z1573,Z1573⟩,⟨(R u49 Z2499 49),(R Z6494 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3493,(R (R Z7363 u16 16) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z962 u23 23),Z5002,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u107 Z1827 107),Z5673,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,(R Z6796 u92 92),Z2663,Z2663⟩,⟨Z3688,Z7546,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3764,(R Z7598 u94 94),(R u65 Z21 65)⟩,⟨Z1000,Z5048,Z1000,Z1000⟩,⟨Z1883,Z5720,Z1883,Z1883⟩,⟨(R u113 Z2719 113),(R Z6849 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z4130 u78 78),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1128,Z5198,Z1128,Z1128⟩,⟨Z2178,Z6042,Z2178,Z2178⟩,⟨Z2999,Z6963,Z2999,Z2999⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4376 u23 23) u87 87),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1420,Z5372,Z1420,Z1420⟩,⟨(R u109 Z2316 109),(R Z6316 u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3317,(R Z7141 u94 94),Z3317,Z3317⟩⟩,⟨⟨Z755,(R (R (R Z4907 u23 23) u78 78) u87 87),Z755,Z755⟩,⟨(R Z1619 u87 87),(R (R Z5521 u23 23) u87 87),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u49 Z2525 49),(R Z6584 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3557,Z7420,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7643 u92 92) u94 94),(R u1 Z40 1)⟩,⟨Z1027,(R Z5079 u78 78),Z1027,Z1027⟩,⟨(R u38 Z1961 38),Z5769,(R u38 Z1961 38),(R u38 Z1961 38)⟩,⟨(R (R Z2810 u23 23) u56 56),Z6889,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u8 Z261 8),(R Z4178 u78 78),(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z5225 u23 23) u87 87),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u107 Z2226 107),Z6080,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3063 64),Z6980,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4419 u23 23) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1468,Z5407,Z1468,Z1468⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6374,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3395,(R (R Z7248 u92 92) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4943,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u64 Z1643 64),(R (R Z5544 u23 23) u87 87),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2557 113),Z6716,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3604,(R Z7456 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3875,(R Z7700 u94 94),(R u1 Z89 1)⟩,⟨Z1076,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1076,Z1076⟩,⟨Z2043,Z5854,Z2043,Z2043⟩,⟨(R u120 Z2879 120),(R Z6919 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z341,Z4234,Z341,Z341⟩,⟨Z1306,Z5272,Z1306,Z1306⟩,⟨(R u43 Z2243 43),Z6152,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7005 u94 94),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨Z609,Z4532,Z609,Z609⟩,⟨(R Z1516 u94 94),Z5447,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨Z2476,Z6430,Z2476,Z2476⟩,⟨Z3455,(R Z7328 u16 16),Z3455,Z3455⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4969 u23 23) u87 87),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u38 Z1749 38),(R (R Z5576 u23 23) u87 87),(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨Z2628,(R (R Z6769 u16 16) u92 92),Z2628,Z2628⟩,⟨Z3656,Z7507,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4062,(R Z7778 u94 94),(R u8 Z158 8)⟩,⟨Z1104,(R Z5151 u78 78),Z1104,Z1104⟩,⟨Z2080,Z5986,Z2080,Z2080⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6937 u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u8 Z372 8),Z4328,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1371,(R (R Z5328 u23 23) u87 87),Z1371,Z1371⟩,⟨(R u107 Z2275 107),(R Z6248 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3213 64),Z7070,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R Z665 u78 78),Z4604,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1579,Z5472,Z1579,Z1579⟩,⟨(R u113 Z2507 113),Z6522,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3500,(R (R Z7367 u16 16) u94 94),Z3500,Z3500⟩⟩,⟨⟨(R Z983 u87 87),Z5009,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1838,Z5679,Z1838,Z1838⟩,⟨Z2669,Z6806,Z2669,Z2669⟩,⟨Z3712,(R Z7569 u94 94),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R Z7602 u94 94),(R u65 Z25 65)⟩,⟨Z1004,(R Z5058 u78 78),Z1004,Z1004⟩,⟨Z1887,Z5735,Z1887,Z1887⟩,⟨Z2731,(R Z6853 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z218,(R Z4142 u78 78),Z218,Z218⟩,⟨Z1137,(R (R Z5208 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2202,Z6056,Z2202,Z2202⟩,⟨(R u43 Z3018 43),Z6967,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4382 u23 23) u87 87),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1430,Z5377,Z1430,Z1430⟩,⟨(R u109 Z2321 109),Z6328,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3322,(R Z7175 u16 16),Z3322,Z3322⟩⟩,⟨⟨Z773,(R Z4916 u78 78),Z773,Z773⟩,⟨(R Z1623 u87 87),(R (R Z5526 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2529 49),(R Z6592 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3582,Z7429,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3842,(R Z7650 u92 92),(R u1 Z45 1)⟩,⟨(R Z1036 u92 92),(R Z5085 u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u38 Z1966 38),Z5778,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u120 Z2816 120),Z6895,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4194,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u120 Z1245 120),(R (R Z5234 u23 23) u87 87),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2230 107),Z6092,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3076,Z6988,Z3076,Z3076⟩⟩,⟨⟨Z559,Z4476,Z559,Z559⟩,⟨Z1473,(R (R Z5419 u23 23) u87 87),Z1473,Z1473⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6390,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3415,(R (R Z7297 u16 16) u92 92),Z3415,Z3415⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4951,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R Z5550 u23 23) u87 87),(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6721 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3616,Z7464,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R (R Z7734 u92 92) u94 94),(R u1 Z104 1)⟩,⟨(R Z1091 u87 87),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2048,Z5953,Z2048,Z2048⟩,⟨(R (R u120 Z2888 120) u128 128),(R (R Z6923 u16 16) u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z4250,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u90 Z1353 90),Z5284,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2247 43),Z6190,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3147 109),Z7010,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z616 u92 92),Z4544,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1522,Z5453,Z1522,Z1522⟩,⟨(R Z2485 u128 128),Z6438,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3462,(R Z7335 u16 16),Z3462,Z3462⟩⟩,⟨⟨Z932,(R (R Z4974 u23 23) u87 87),Z932,Z932⟩,⟨(R Z1780 u102 102),Z5656,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2651 u56 56),(R Z6775 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3674,(R Z7526 u92 92),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z165,Z4080,(R Z7788 u94 94),Z165⟩,⟨Z1108,(R Z5160 u78 78),Z1108,Z1108⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z5996 u94 94),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 Z2973 126),Z6942,(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4345,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1397,(R (R Z5333 u23 23) u87 87),Z1397,Z1397⟩,⟨Z2294,(R (R Z6260 u16 16) u94 94),Z2294,Z2294⟩,⟨(R Z3260 u128 128),(R Z7086 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z693 u16 16),Z4620,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,Z5478,Z1588,Z1588⟩,⟨(R u113 Z2512 113),(R Z6542 u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3506,Z7398,Z3506,Z3506⟩⟩,⟨⟨(R Z988 u87 87),Z5016,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1856,Z5695,Z1856,Z1856⟩,⟨Z2674,Z6816,Z2674,Z2674⟩,⟨Z3721,Z7573,Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,Z7584,(R u1 Z4 1)⟩,⟨Z993,Z5028,Z993,Z993⟩,⟨Z1863,Z5708,Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z6830 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z182,Z4100,Z7798,Z182⟩,⟨Z1113,(R Z5178 u78 78),Z1113,Z1113⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6012,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u126 Z2984 126),(R Z6950 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z459,Z4352,Z459,Z459⟩,⟨(R Z1407 u92 92),Z5354,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2306 45),Z6298,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3271 64),(R Z7109 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4690,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1604,Z5493,Z1604,Z1604⟩,⟨(R u113 Z2518 113),(R Z6558 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3525,Z7411,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,Z7615,(R u65 Z30 65)⟩,⟨Z1009,(R Z5068 u78 78),Z1009,Z1009⟩,⟨(R u109 Z1930 109),Z5746,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6869,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4152 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1146 u94 94),Z5215,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u43 Z2210 43),(R Z6067 u94 94),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u107 Z3037 107),(R Z6973 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4400 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1435 u26 26),Z5387,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u109 Z2326 109),Z6340,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z7215,Z3339,Z3339⟩⟩,⟨⟨Z810,Z4926,Z810,Z810⟩,⟨(R u64 Z1629 64),(R (R Z5533 u23 23) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2550 113),Z6620,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3589,(R (R Z7444 u92 92) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7656 u94 94),(R u65 Z66 65)⟩,⟨(R Z1041 u92 92),(R Z5097 u78 78),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2017,Z5804,Z2017,Z2017⟩,⟨(R u120 Z2867 120),Z6905,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),Z4208,(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R Z1278 u26 26),Z5255,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2236 107),Z6118,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3102 u92 92),(R Z6997 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R Z588 u16 16),Z4496,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1503,(R (R Z5425 u23 23) u87 87),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6410 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3434,(R (R Z7311 u16 16) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z883,Z4957,Z883,Z883⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5558 u23 23) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2603 113),Z6726,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3637,Z7489,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3892,(R (R Z7739 u92 92) u94 94),(R u65 Z126 65)⟩,⟨Z1097,(R Z5137 u78 78),Z1097,Z1097⟩,⟨Z2054,(R Z5966 u16 16),Z2054,Z2054⟩,⟨Z2893,(R Z6928 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u8 Z357 8),Z4280,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5302,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2252 43),Z6210,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R u126 Z3205 126) u128 128),Z7022,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u45 Z627 45),Z4570,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1542 u26 26) u62 62),Z5461,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u49 Z2494 49),Z6474,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3488,(R (R Z7358 u16 16) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R Z958 u23 23),Z4995,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1807,Z5666,Z1807,Z1807⟩,⟨(R u120 Z2660 120),Z6787,(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3682,(R Z7535 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3761,(R Z7593 u92 92),(R u1 Z18 1)⟩,⟨Z997,Z5042,Z997,Z997⟩,⟨Z1879,Z5714,Z1879,Z1879⟩,⟨(R u113 Z2713 113),(R Z6843 u92 92),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u72 72),Z4112,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1124,(R Z5191 u78 78),Z1124,Z1124⟩,⟨Z2175,(R Z6037 u16 16),Z2175,Z2175⟩,⟨(R u126 Z2989 126),Z6960,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z472,Z4368,Z472,Z472⟩,⟨(R Z1411 u92 92),Z5367,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2313 109),(R Z6310 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 (R (R Z3288 u56 56) u62 62) 64),(R Z7138 u94 94),(R u64 (R (R Z3288 u56 56) u62 62) 64),(R u64 (R (R Z3288 u56 56) u62 62) 64)⟩⟩,⟨⟨Z750,Z4728,Z750,Z750⟩,⟨Z1611,Z5500,Z1611,Z1611⟩,⟨Z2522,(R Z6574 u94 94),Z2522,Z2522⟩,⟨Z3550,Z7417,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z7630,Z35⟩,⟨Z1021,(R Z5076 u78 78),Z1021,Z1021⟩,⟨(R u38 Z1955 38),Z5758,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2801,(R Z6885 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u65 Z239 65),(R Z4168 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u8 Z1213 8),Z5221,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2216 43),Z6073,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3045 107),Z6977,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4412 u23 23) u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1439 u26 26),Z5402,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2330 45),(R Z6364 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3392,Z7224,Z3392,Z3392⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z4938 u23 23) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1636,(R (R Z5539 u23 23) u87 87),Z1636,Z1636⟩,⟨(R u113 Z2554 113),Z6713,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3599,(R Z7453 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,Z7678,(R u65 Z70 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z5104 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2026,Z5840,Z2026,Z2026⟩,⟨(R u120 Z2873 120),Z6911,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u8 Z305 8),Z4220,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1286 90),Z5265,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2240 107),(R Z6136 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3121 45),(R Z7002 u94 94),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z596,Z4514,Z596,Z596⟩,⟨(R Z1513 u94 94),Z5443,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6418,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3451,(R (R Z7322 u16 16) u92 92),Z3451,Z3451⟩⟩,⟨⟨(R Z907 u26 26),Z4965,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1731,(R (R Z5571 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u113 Z2616 113),Z6742,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,(R Z7502 u92 92),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4054,(R Z7773 u94 94),(R u8 Z146 8)⟩,⟨Z1101,(R Z5147 u78 78),Z1101,Z1101⟩,⟨(R u38 (R u8 Z2062 8) 38),Z5978,(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,⟨(R u113 Z2934 113),Z6934,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u8 Z365 8),Z4322,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1362,(R (R Z5313 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u107 Z2272 107),(R Z6236 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7029,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨(R u109 Z660 109),Z4588,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1575,Z5467,Z1575,Z1575⟩,⟨(R u49 Z2502 49),(R Z6498 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3495,(R (R Z7364 u16 16) u94 94),Z3495,Z3495⟩⟩,⟨⟨Z970,Z5003,Z970,Z970⟩,⟨(R u107 Z1828 107),Z5674,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u120 Z2665 120),(R Z6797 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3707,Z7557,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,(R Z7599 u94 94),(R u65 Z22 65)⟩,⟨Z1001,Z5050,Z1001,Z1001⟩,⟨Z1884,Z5722,Z1884,Z1884⟩,⟨(R u113 Z2720 113),(R Z6850 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z194,(R Z4132 u78 78),Z194,Z194⟩,⟨Z1131,Z5199,Z1131,Z1131⟩,⟨Z2195,Z6044,Z2195,Z2195⟩,⟨(R u43 Z3005 43),Z6964,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4378 u23 23) u87 87),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1421,Z5373,Z1421,Z1421⟩,⟨(R u109 Z2317 109),Z6318,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3318,(R Z7142 u94 94),Z3318,Z3318⟩⟩,⟨⟨Z758,(R Z4909 u78 78),Z758,Z758⟩,⟨(R Z1620 u87 87),(R (R Z5522 u23 23) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u49 Z2526 49),(R Z6586 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3572,(R Z7424 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3824,(R Z7644 u92 92),(R u1 Z41 1)⟩,⟨Z1028,(R Z5081 u78 78),Z1028,Z1028⟩,⟨(R u38 Z1962 38),Z5773,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6891 u92 92),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R u38 (R u8 Z262 8) 38),(R Z4180 u78 78),(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨Z1238,(R (R Z5229 u23 23) u87 87),Z1238,Z1238⟩,⟨(R u107 Z2227 107),Z6082,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u64 Z3065 64),(R Z6982 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4420 u23 23) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1470,Z5409,Z1470,Z1470⟩,⟨(R u45 Z2336 45),Z6382,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3399,(R Z7261 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4946,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1646 u16 16),(R (R Z5545 u23 23) u87 87),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2558 113),Z6718,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,(R Z7457 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3880,(R Z7701 u94 94),(R u1 Z91 1)⟩,⟨Z1077,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1077,Z1077⟩,⟨Z2044,Z5856,Z2044,Z2044⟩,⟨(R u120 Z2882 120),(R Z6920 u16 16),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z4236,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1341 90),Z5274,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2244 43),Z6174,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R Z7006 u94 94),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z612 u92 92),Z4534,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1517 u94 94),Z5448,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2479,Z6432,Z2479,Z2479⟩,⟨Z3456,(R Z7330 u16 16),Z3456,Z3456⟩⟩,⟨⟨(R u90 Z924 90),(R (R Z4970 u23 23) u87 87),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1755,(R (R Z5578 u23 23) u87 87),Z1755,Z1755⟩,⟨Z2648,(R (R Z6770 u16 16) u94 94),Z2648,Z2648⟩,⟨Z3660,(R Z7512 u92 92),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4064,(R Z7782 u94 94),(R u8 Z159 8)⟩,⟨Z1105,(R Z5152 u78 78),Z1105,Z1105⟩,⟨(R u120 Z2081 120),(R Z5990 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R Z2970 u26 26),Z6938,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4330,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1383,(R (R Z5329 u23 23) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2276 107),(R (R Z6253 u16 16) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3220 64),(R Z7073 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z677,Z4609,Z677,Z677⟩,⟨Z1582,Z5474,Z1582,Z1582⟩,⟨(R u113 Z2508 113),(R (R Z6534 u92 92) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3501,(R (R Z7368 u16 16) u94 94),Z3501,Z3501⟩⟩,⟨⟨(R Z984 u87 87),Z5011,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1849,Z5687,Z1849,Z1849⟩,⟨(R u120 Z2671 120),(R Z6809 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3715,Z7570,Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3793,(R Z7603 u94 94),(R u65 Z26 65)⟩,⟨Z1005,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1005,Z1005⟩,⟨Z1888,Z5737,Z1888,Z1888⟩,⟨Z2734,Z6856,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z221 65),(R Z4144 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,Z5210,Z1140,Z1140⟩,⟨Z2203,(R Z6062 u92 92),Z2203,Z2203⟩,⟨(R u107 Z3028 107),Z6968,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4384 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1431,Z5379,Z1431,Z1431⟩,⟨(R u109 Z2322 109),Z6330,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3325,(R (R Z7178 u16 16) u92 92),Z3325,Z3325⟩⟩,⟨⟨Z774,(R Z4918 u78 78),Z774,Z774⟩,⟨(R Z1624 u87 87),(R (R Z5527 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2530 49),(R Z6594 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3583,Z7430,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3843,(R Z7652 u94 94),(R u65 Z62 65)⟩,⟨(R Z1037 u92 92),(R Z5087 u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u38 Z1967 38),Z5787,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u120 Z2818 120),Z6896,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4196,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1248 u72 72) u87 87),Z5247,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2232 107),Z6102,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3080,(R (R Z6992 u92 92) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z565,Z4480,Z565,Z565⟩,⟨Z1477,(R (R Z5420 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6394,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3417,(R (R Z7298 u16 16) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4952 u23 23) u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5552 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2587 49),(R Z6722 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3617,Z7468,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R (R Z7735 u92 92) u94 94),(R u65 Z115 65)⟩,⟨Z1093,(R Z5127 u78 78),Z1093,Z1093⟩,⟨Z2049,Z5954,Z2049,Z2049⟩,⟨(R u120 Z2889 120),(R Z6924 u16 16),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z4252,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5292,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2248 43),(R Z6194 u92 92),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3150 109),Z7011,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z617 u92 92),Z4550,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1527,Z5455,Z1527,Z1527⟩,⟨(R Z2486 u128 128),Z6442,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3463,(R (R Z7343 u16 16) u92 92),Z3463,Z3463⟩⟩,⟨⟨Z936,(R (R Z4976 u23 23) u87 87),Z936,Z936⟩,⟨Z1781,Z5657,Z1781,Z1781⟩,⟨Z2652,Z6779,Z2652,Z2652⟩,⟨Z3675,(R Z7531 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,Z4082,(R Z7789 u94 94),Z175⟩,⟨Z1109,(R Z5162 u78 78),Z1109,Z1109⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5998,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u90 Z2976 90),Z6943,(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z406,Z4346,Z406,Z406⟩,⟨Z1398,(R (R Z5334 u23 23) u87 87),Z1398,Z1398⟩,⟨(R u45 Z2298 45),(R Z6261 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3261 u128 128),Z7087,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z694 u16 16),Z4650,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1591,Z5480,Z1591,Z1591⟩,⟨(R u113 Z2513 113),(R Z6546 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3517,Z7399,Z3517,Z3517⟩⟩,⟨⟨Z989,Z5018,Z989,Z989⟩,⟨Z1858,Z5697,Z1858,Z1858⟩,⟨Z2678,(R Z6819 u92 92),Z2678,Z2678⟩,⟨Z3724,Z7574,Z3724,Z3724⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3758,(R (R Z7588 u92 92) u94 94),(R u1 Z8 1)⟩,⟨Z994,Z5036,Z994,Z994⟩,⟨Z1873,Z5710,Z1873,Z1873⟩,⟨(R u49 Z2700 49),Z6833,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z187,Z4102,Z7803,Z187⟩,⟨Z1114,(R Z5180 u78 78),Z1114,Z1114⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6014,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6951,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨Z460,Z4358,Z460,Z460⟩,⟨(R Z1408 u92 92),Z5358,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2310 45),Z6300,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 Z3274 64),Z7112,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4692,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1605,Z5494,Z1605,Z1605⟩,⟨(R u113 Z2519 113),(R Z6562 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3545,Z7412,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3800,Z7619,(R u65 Z31 65)⟩,⟨Z1016,(R Z5070 u78 78),Z1016,Z1016⟩,⟨(R u109 Z1931 109),Z5751,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6870,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4154 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1147 u94 94),Z5216,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u43 Z2212 43),(R Z6068 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u107 Z3041 107),Z6974,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4402 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1436 u26 26),Z5389,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2327 109),Z6350,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3351,(R Z7217 u92 92),Z3351,Z3351⟩⟩,⟨⟨Z813,Z4927,Z813,Z813⟩,⟨Z1630,(R (R Z5535 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2551 113),Z6622,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3591,(R Z7448 u92 92),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R Z7657 u94 94),(R u65 Z67 65)⟩,⟨Z1042,(R Z5099 u78 78),Z1042,Z1042⟩,⟨Z2018,Z5806,Z2018,Z2018⟩,⟨(R u120 Z2869 120),(R Z6907 u92 92),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z300,Z4210,Z300,Z300⟩,⟨(R u90 Z1281 90),Z5257,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2237 107),(R Z6130 u92 92),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6998 u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z589,Z4502,Z589,Z589⟩,⟨Z1504,(R (R Z5426 u23 23) u87 87),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6412 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3436,(R Z7315 u16 16),Z3436,Z3436⟩⟩,⟨⟨(R Z904 u26 26),Z4960,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5566 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2604 113),Z6728,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3639,(R Z7492 u94 94),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3962,(R Z7759 u92 92),(R u65 Z128 65)⟩,⟨Z1098,(R Z5139 u78 78),Z1098,Z1098⟩,⟨(R u8 Z2056 8),Z5970,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u49 Z2902 49),(R Z6930 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u8 Z359 8),Z4296,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5304,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2269 107),Z6214,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z7023,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4572,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1545 u26 26) u62 62),Z5463,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2495 49),Z6476,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3489,(R (R Z7360 u16 16) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R Z959 u23 23),Z4997,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1815 107),Z5667,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u120 Z2661 120),Z6788,(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3683,(R Z7536 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3762,(R Z7595 u92 92),(R u65 Z19 65)⟩,⟨Z998,Z5044,Z998,Z998⟩,⟨Z1881,Z5716,Z1881,Z1881⟩,⟨(R u113 Z2714 113),(R Z6846 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z191,Z4120,Z191,Z191⟩,⟨Z1125,(R (R Z5194 u23 23) u87 87),Z1125,Z1125⟩,⟨Z2176,(R Z6038 u16 16),Z2176,Z2176⟩,⟨(R u126 (R u90 Z2990 90) 126),(R Z6961 u92 92),(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨Z477,(R (R Z4374 u23 23) u87 87),Z477,Z477⟩,⟨Z1418,Z5368,Z1418,Z1418⟩,⟨(R u109 Z2314 109),(R Z6312 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 (R Z3289 u56 56) 64),(R Z7139 u94 94),(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨Z752,(R Z4905 u78 78),Z752,Z752⟩,⟨Z1614,Z5502,Z1614,Z1614⟩,⟨(R u49 Z2523 49),(R Z6578 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3553,Z7418,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3817,(R Z7634 u94 94),(R u1 Z37 1)⟩,⟨Z1022,(R Z5077 u78 78),Z1022,Z1022⟩,⟨(R u38 Z1956 38),Z5760,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2804,Z6886,Z2804,Z2804⟩⟩,⟨⟨Z244,(R Z4170 u78 78),Z244,Z244⟩,⟨(R u8 Z1215 8),(R (R Z5223 u23 23) u87 87),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2223 43),Z6074,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3047,Z6978,Z3047,Z3047⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4417 u23 23) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1466,Z5403,Z1466,Z1466⟩,⟨(R u45 (R u38 Z2331 38) 45),(R Z6366 u94 94),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3393,Z7225,Z3393,Z3393⟩⟩,⟨⟨(R Z826 u78 78),Z4940,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u64 Z1638 64),(R (R Z5541 u23 23) u87 87),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2555 113),Z6714,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3601,(R Z7454 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,Z7680,(R u65 Z71 65)⟩,⟨Z1067,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1067,Z1067⟩,⟨Z2032,Z5842,Z2032,Z2032⟩,⟨(R u120 Z2876 120),(R Z6917 u16 16),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u8 Z307 8),Z4230,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1287 90),Z5267,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2241 107),Z6140,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R Z7003 u94 94),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨Z602,Z4516,Z602,Z602⟩,⟨(R Z1514 u94 94),Z5444,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2435,Z6422,Z2435,Z2435⟩,⟨Z3452,(R (R Z7323 u16 16) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4967 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u38 Z1742 38),(R (R Z5572 u23 23) u87 87),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2617 113),Z6758,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,(R Z7503 u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z4056,(R Z7776 u94 94),(R u8 Z148 8)⟩,⟨Z1102,(R Z5148 u78 78),Z1102,Z1102⟩,⟨(R u38 (R u8 Z2064 8) 38),Z5980,(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,⟨Z2942,Z6935,Z2942,Z2942⟩⟩,⟨⟨(R u8 Z366 8),Z4324,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1365,Z5316,Z1365,Z1365⟩,⟨(R u107 Z2273 107),(R Z6242 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R Z7059 u16 16) u94 94),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4596,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1576,Z5468,Z1576,Z1576⟩,⟨(R u49 Z2505 49),Z6510,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3496,(R (R Z7365 u16 16) u94 94),Z3496,Z3496⟩⟩,⟨⟨Z971,Z5006,Z971,Z971⟩,⟨Z1833,Z5675,Z1833,Z1833⟩,⟨(R u120 Z2666 120),Z6800,(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3708,Z7567,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R Z7600 u94 94),(R u65 Z23 65)⟩,⟨Z1002,Z5055,Z1002,Z1002⟩,⟨Z1885,Z5724,Z1885,Z1885⟩,⟨(R u113 Z2725 113),(R Z6851 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1133,Z5202,Z1133,Z1133⟩,⟨Z2198,Z6050,Z2198,Z2198⟩,⟨(R u43 Z3009 43),Z6965,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4380 u23 23) u87 87),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1422,Z5375,Z1422,Z1422⟩,⟨(R u109 Z2319 109),Z6320,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3319,Z7152,Z3319,Z3319⟩⟩,⟨⟨Z764,(R Z4910 u78 78),Z764,Z764⟩,⟨Z1621,(R (R Z5523 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u49 Z2527 49),(R Z6588 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3575,(R Z7425 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R Z7647 u92 92),(R u1 Z43 1)⟩,⟨Z1031,(R Z5082 u78 78),Z1031,Z1031⟩,⟨(R u38 Z1964 38),Z5774,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R (R Z2812 u23 23) u56 56),(R Z6892 u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R u38 (R u8 Z263 8) 38),(R Z4188 u78 78),(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u120 Z1240 120),(R (R Z5230 u23 23) u87 87),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2228 107),Z6084,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,(R Z6983 u94 94),Z3067,Z3067⟩⟩,⟨⟨(R u107 Z556 107),Z4470,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6384,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3412,(R Z7293 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4947,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1659,(R (R Z5546 u23 23) u87 87),Z1659,Z1659⟩,⟨Z2575,Z6719,Z2575,Z2575⟩,⟨Z3614,(R Z7458 u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7707,(R u1 Z100 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z5110 u23 23) u78 78) u87 87),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2046,Z5861,Z2046,Z2046⟩,⟨(R u120 Z2885 120),(R Z6921 u16 16),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R Z348 u72 72),Z4242,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1342 90),Z5279,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2245 43),Z6178,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3143 109),(R Z7007 u94 94),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z614 u92 92),Z4536,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1518,Z5449,Z1518,Z1518⟩,⟨(R Z2482 u128 128),Z6434,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3458,(R (R Z7333 u16 16) u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4972 u23 23) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1778 u102 102),(R (R Z5580 u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R Z2649 u56 56),(R Z6772 u16 16),(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3671,(R Z7513 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4068 u23 23) u87 87),(R Z7783 u94 94),(R u8 Z160 8)⟩,⟨Z1106,(R Z5154 u78 78),Z1106,Z1106⟩,⟨(R u120 Z2083 120),(R Z5992 u92 92),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R (R Z2971 u26 26) u62 62),Z6940,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4332,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1384,(R (R Z5330 u23 23) u87 87),Z1384,Z1384⟩,⟨(R u107 Z2277 107),(R (R Z6256 u16 16) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3237,Z7076,Z3237,Z3237⟩⟩,⟨⟨Z688,Z4611,Z688,Z688⟩,⟨Z1584,Z5475,Z1584,Z1584⟩,⟨(R u113 Z2509 113),(R (R Z6536 u92 92) u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3503,(R Z7377 u16 16),Z3503,Z3503⟩⟩,⟨⟨(R Z985 u87 87),Z5012,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1850,Z5692,Z1850,Z1850⟩,⟨(R u120 Z2672 120),Z6811,(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3716,Z7571,Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3794,Z7605,(R u65 Z27 65)⟩,⟨Z1006,(R Z5061 u78 78),Z1006,Z1006⟩,⟨Z1889,Z5738,Z1889,Z1889⟩,⟨(R (R Z2756 u56 56) u62 62),Z6857,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4146 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1142 u94 94),Z5211,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2204,(R Z6064 u92 92),Z2204,Z2204⟩,⟨(R u107 Z3031 107),Z6969,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4388 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1432,Z5381,Z1432,Z1432⟩,⟨(R u109 Z2323 109),Z6332,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3326,(R (R Z7179 u16 16) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z775,(R Z4920 u78 78),Z775,Z775⟩,⟨Z1625,(R (R Z5529 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2531 49),Z6608,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3585,(R Z7435 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3845,(R Z7653 u94 94),(R u65 Z63 65)⟩,⟨Z1038,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1038,Z1038⟩,⟨(R u38 Z1969 38),Z5796,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u120 Z2819 120),Z6898,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4198 u23 23) u87 87),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1254,Z5248,Z1254,Z1254⟩,⟨(R u107 Z2233 107),(R Z6108 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u128 128),(R Z6993 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z579,Z4490,Z579,Z579⟩,⟨Z1489,(R (R Z5421 u23 23) u87 87),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6402,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3418,(R Z7302 u16 16),Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4954,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z5553 u23 23) u87 87),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2588 49),Z6723,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3618,Z7475,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3887,(R (R Z7736 u92 92) u94 94),(R u65 Z116 65)⟩,⟨(R Z1094 u87 87),(R Z5132 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u38 Z2050 38),Z5956,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6925 u16 16),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4258 u23 23) u87 87),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5295,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2249 43),(R Z6198 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3151 109),Z7012,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z618,Z4552,Z618,Z618⟩,⟨Z1533,Z5457,Z1533,Z1533⟩,⟨(R u49 Z2490 49),(R Z6454 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,(R (R (R Z7353 u16 16) u92 92) u94 94),Z3464,Z3464⟩⟩,⟨⟨Z944,(R (R Z4978 u23 23) u87 87),Z944,Z944⟩,⟨(R Z1782 u102 102),Z5658,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z2653 u56 56),Z6780,(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3677,(R Z7532 u94 94),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z176,Z4084,(R Z7791 u94 94),Z176⟩,⟨Z1110,(R Z5164 u78 78),Z1110,Z1110⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6002,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u126 Z2978 126),Z6946,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4347,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R (R Z5335 u23 23) u87 87),Z1399,Z1399⟩,⟨(R u45 Z2299 45),(R Z6280 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3262 u128 128),(R Z7098 u94 94),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z695 u16 16),Z4676,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1599,Z5488,Z1599,Z1599⟩,⟨(R u113 Z2515 113),(R Z6550 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,(R Z7401 u92 92),Z3519,Z3519⟩⟩,⟨⟨Z990,Z5020,Z990,Z990⟩,⟨Z1859,Z5699,Z1859,Z1859⟩,⟨Z2681,(R Z6820 u94 94),Z2681,Z2681⟩,⟨Z3733,Z7576,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3759,(R Z7589 u92 92),(R u1 Z9 1)⟩,⟨Z995,Z5039,Z995,Z995⟩,⟨Z1875,Z5711,Z1875,Z1875⟩,⟨(R u113 Z2708 113),(R (R Z6839 u92 92) u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u72 72),Z4104,Z7819,(R Z188 u72 72)⟩,⟨Z1115,(R Z5184 u78 78),Z1115,Z1115⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6018,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u90 Z2987 90),Z6955,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z466,Z4360,Z466,Z466⟩,⟨(R Z1409 u92 92),Z5362,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2311 45),Z6302,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3283 64),(R (R Z7128 u92 92) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4700,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1608,Z5496,Z1608,Z1608⟩,⟨(R u113 Z2520 113),(R Z6570 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3546,(R Z7413 u92 92),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3810,Z7623,(R u65 Z32 65)⟩,⟨Z1018,(R Z5072 u78 78),Z1018,Z1018⟩,⟨(R Z1939 u102 102),Z5755,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2778 126),Z6871,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4156 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1201,Z5217,Z1201,Z1201⟩,⟨(R u43 Z2213 43),Z6070,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3042 107),Z6975,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4404 u23 23) u87 87),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1437 u26 26),Z5397,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 Z2328 109),Z6358,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R Z7218 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z822,Z4931,Z822,Z822⟩,⟨(R u64 Z1632 64),(R (R Z5536 u23 23) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2552 113),Z6654,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3593,(R Z7449 u92 92),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R Z7658 u94 94),(R u65 Z68 65)⟩,⟨(R Z1063 u23 23),(R Z5101 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2020,Z5810,Z2020,Z2020⟩,⟨(R u120 Z2870 120),(R Z6908 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u8 Z302 8),Z4212,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1283 90),Z5262,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2238 107),(R Z6132 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6999 u92 92),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z590 u16 16),Z4510,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1506,(R (R Z5428 u23 23) u87 87),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3437,(R Z7316 u16 16),Z3437,Z3437⟩⟩,⟨⟨(R Z905 u26 26),Z4961,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5567 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2605 113),Z6736,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3645,Z7493,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4050 u78 78),(R Z7771 u94 94),(R u65 Z130 65)⟩,⟨Z1099,(R Z5143 u78 78),Z1099,Z1099⟩,⟨(R u8 Z2058 8),Z5972,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u113 Z2921 113),Z6932,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4314 u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1360,Z5306,Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z6222,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),Z7024,(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),Z4578,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1572,Z5464,Z1572,Z1572⟩,⟨(R u49 Z2496 49),Z6480,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3491,(R (R Z7362 u16 16) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z960,Z5001,Z960,Z960⟩,⟨(R u107 Z1818 107),Z5669,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,Z6794,Z2662,Z2662⟩,⟨Z3684,(R Z7537 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R Z7597 u94 94),(R u65 Z20 65)⟩,⟨Z999,Z5046,Z999,Z999⟩,⟨Z1882,Z5719,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z6848 u94 94),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z192 u72 72),(R Z4124 u78 78),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1127,Z5197,Z1127,Z1127⟩,⟨Z2177,(R Z6040 u16 16),Z2177,Z2177⟩,⟨(R u126 (R u90 Z2991 90) 126),(R Z6962 u94 94),(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4375 u23 23) u87 87),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1419,Z5370,Z1419,Z1419⟩,⟨(R u109 Z2315 109),(R Z6314 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),(R Z7140 u94 94),(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z753,(R Z4906 u78 78),Z753,Z753⟩,⟨Z1617,Z5507,Z1617,Z1617⟩,⟨(R u49 Z2524 49),(R Z6582 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3555,Z7419,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3818,Z7635,(R u1 Z38 1)⟩,⟨Z1025,(R Z5078 u78 78),Z1025,Z1025⟩,⟨(R u38 Z1959 38),Z5768,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R (R Z2809 u23 23) u56 56),Z6888,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z247,(R Z4172 u78 78),Z247,Z247⟩,⟨(R u8 Z1218 8),(R (R Z5224 u23 23) u87 87),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2225 43),Z6078,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3052,Z6979,Z3052,Z3052⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4418 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1467,Z5405,Z1467,Z1467⟩,⟨(R u45 Z2333 45),(R Z6368 u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3394,(R Z7229 u94 94),Z3394,Z3394⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4941,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u64 Z1640 64),(R (R Z5542 u23 23) u87 87),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2556 113),(R Z6715 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3602,(R Z7455 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3868,Z7683,Z88⟩,⟨(R Z1068 u23 23),(R (R (R Z5106 u23 23) u78 78) u87 87),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2038,Z5851,Z2038,Z2038⟩,⟨(R u120 Z2878 120),(R Z6918 u16 16),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u8 Z309 8),Z4232,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1293,Z5271,Z1293,Z1293⟩,⟨Z2242,Z6150,Z2242,Z2242⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z7004 u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨Z604,Z4530,Z604,Z604⟩,⟨(R Z1515 u94 94),Z5445,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2457 u16 16),Z6426,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3454,(R Z7325 u16 16),Z3454,Z3454⟩⟩,⟨⟨(R u90 Z920 90),(R (R Z4968 u23 23) u87 87),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u38 Z1748 38),(R (R Z5574 u23 23) u87 87),(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨Z2626,(R Z6767 u16 16),Z2626,Z2626⟩,⟨Z3654,Z7504,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4058,(R Z7777 u94 94),(R u8 Z152 8)⟩,⟨Z1103,(R Z5150 u78 78),Z1103,Z1103⟩,⟨(R u8 Z2067 8),Z5982,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2946,(R Z6936 u92 92),Z2946,Z2946⟩⟩,⟨⟨(R u8 Z369 8),Z4326,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1369,Z5317,Z1369,Z1369⟩,⟨(R u107 Z2274 107),(R Z6244 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3211,(R Z7062 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R u109 Z664 109),Z4600,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1578,Z5470,Z1578,Z1578⟩,⟨(R u113 Z2506 113),Z6514,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3498,(R (R Z7366 u16 16) u94 94),Z3498,Z3498⟩⟩,⟨⟨Z982,Z5007,Z982,Z982⟩,⟨Z1837,Z5677,Z1837,Z1837⟩,⟨(R u120 Z2667 120),Z6801,(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3710,(R Z7568 u92 92),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3773,(R Z7601 u94 94),(R u65 Z24 65)⟩,⟨Z1003,(R Z5057 u78 78),Z1003,Z1003⟩,⟨Z1886,Z5732,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z6852 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1134,Z5207,Z1134,Z1134⟩,⟨Z2201,Z6054,Z2201,Z2201⟩,⟨(R u43 Z3016 43),Z6966,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4381 u23 23) u87 87),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1423,Z5376,Z1423,Z1423⟩,⟨(R u109 Z2320 109),Z6326,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3320,Z7158,Z3320,Z3320⟩⟩,⟨⟨Z772,(R Z4915 u78 78),Z772,Z772⟩,⟨(R Z1622 u87 87),(R (R Z5525 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2528 49),(R Z6590 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3581,Z7428,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R Z7648 u92 92),(R u1 Z44 1)⟩,⟨Z1034,(R Z5083 u78 78),Z1034,Z1034⟩,⟨(R u38 Z1965 38),Z5776,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u120 Z2815 120),Z6893,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u38 Z267 38),Z4192,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u120 Z1242 120),(R (R Z5232 u23 23) u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u107 Z2229 107),Z6085,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u64 Z3070 64),Z6987,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u107 Z557 107),Z4472,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1472,Z5416,Z1472,Z1472⟩,⟨(R u109 Z2356 109),Z6386,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,(R Z7294 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4949,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R Z5548 u23 23) u87 87),(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R u49 Z2576 49),Z6720,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3615,(R Z7459 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3882,(R (R Z7733 u92 92) u94 94),(R u1 Z102 1)⟩,⟨(R Z1090 u87 87),(R (R (R Z5112 u23 23) u78 78) u87 87),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2047,Z5867,Z2047,Z2047⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6922 u16 16) u92 92),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4244,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u90 Z1343 90),Z5282,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2246 43),Z6182,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),Z7009,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z615 u92 92),Z4542,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1521,Z5451,Z1521,Z1521⟩,⟨(R Z2484 u128 128),Z6436,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3460,(R (R Z7334 u16 16) u94 94),Z3460,Z3460⟩⟩,⟨⟨(R u90 Z927 90),(R (R Z4973 u23 23) u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1779 u102 102),(R (R Z5585 u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R Z2650 u56 56),(R Z6773 u16 16),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3672,(R (R Z7522 u92 92) u94 94),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,Z4076,(R Z7787 u94 94),Z161⟩,⟨Z1107,(R Z5156 u78 78),Z1107,Z1107⟩,⟨(R u120 Z2092 120),(R Z5994 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R (R Z2972 u26 26) u62 62),Z6941,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4336,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1385,(R (R Z5331 u23 23) u87 87),Z1385,Z1385⟩,⟨(R u107 Z2278 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3258 u128 128),Z7078,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z692 u16 16),Z4612,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1585,Z5476,Z1585,Z1585⟩,⟨(R u113 Z2511 113),(R Z6538 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3505,(R Z7390 u16 16),Z3505,Z3505⟩⟩,⟨⟨Z986,Z5015,Z986,Z986⟩,⟨Z1853,Z5693,Z1853,Z1853⟩,⟨(R u120 Z2673 120),Z6812,(R u120 Z2673 120),(R u120 Z2673 120)⟩,⟨Z3719,Z7572,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3795,Z7608,(R u65 Z28 65)⟩,⟨Z1007,(R Z5063 u78 78),Z1007,Z1007⟩,⟨Z1890,Z5742,Z1890,Z1890⟩,⟨(R u126 (R u120 Z2762 120) 126),Z6858,(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4148 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1143 u94 94),Z5212,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2205,(R Z6065 u94 94),Z2205,Z2205⟩,⟨(R u107 Z3033 107),Z6971,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z512,(R (R Z4396 u23 23) u87 87),Z512,Z512⟩,⟨Z1433,Z5384,Z1433,Z1433⟩,⟨(R u109 Z2324 109),Z6334,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z7184 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z776,Z4922,Z776,Z776⟩,⟨Z1626,(R (R Z5531 u23 23) u87 87),Z1626,Z1626⟩,⟨(R u49 Z2532 49),Z6610,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3586,Z7436,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R Z7654 u94 94),(R u65 Z64 65)⟩,⟨(R Z1039 u92 92),(R Z5090 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1996,Z5801,Z1996,Z1996⟩,⟨(R u120 Z2821 120),(R Z6901 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4200 u23 23) u87 87),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R Z1275 u26 26),Z5252,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2234 107),Z6110,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6995 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1490,(R (R Z5422 u23 23) u87 87),Z1490,Z1490⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6404,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3432,(R Z7303 u16 16),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4955,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,(R (R Z5554 u23 23) u87 87),Z1678,Z1678⟩,⟨(R u49 Z2591 49),Z6724,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,Z7479,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3889,(R (R Z7737 u92 92) u94 94),(R u65 Z117 65)⟩,⟨Z1095,(R Z5133 u78 78),Z1095,Z1095⟩,⟨(R u38 Z2051 38),Z5960,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6926 u16 16),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R u8 Z354 8),Z4268,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5298,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2250 43),Z6202,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 Z3189 126),Z7014,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4556,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1540 u26 26),Z5458,(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2491 49),(R Z6458 u94 94),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3465,(R (R Z7354 u16 16) u92 92),Z3465,Z3465⟩⟩,⟨⟨Z945,Z4991,Z945,Z945⟩,⟨Z1784,Z5660,Z1784,Z1784⟩,⟨(R Z2654 u56 56),Z6781,(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3679,(R Z7533 u94 94),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z177,Z4088,(R Z7792 u94 94),Z177⟩,⟨Z1111,(R Z5173 u78 78),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6006,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u126 (R u90 Z2979 90) 126),Z6947,(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4348,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1403,(R (R Z5337 u23 23) u87 87),Z1403,Z1403⟩,⟨(R u45 Z2300 45),Z6294,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3263,Z7101,Z3263,Z3263⟩⟩,⟨⟨(R Z697 u16 16),Z4682,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1601,Z5489,Z1601,Z1601⟩,⟨(R u113 Z2516 113),(R Z6552 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,(R Z7402 u94 94),Z3521,Z3521⟩⟩,⟨⟨Z991,Z5023,Z991,Z991⟩,⟨Z1861,Z5701,Z1861,Z1861⟩,⟨(R u49 Z2682 49),Z6823,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3735,(R Z7579 u94 94),Z3735,Z3735⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33981 ok33981)
