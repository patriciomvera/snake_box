import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s35008 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375437) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964941) (lf 9372080983420424912926) (lf 59926403964941) (lf 59926403964941)) (node (lf 15772262603) (lf 1004393987374891044) (lf 15772262603) (lf 15772262603)) (node (lf 7315742763) (lf 16375775348) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489029) (lf 3441021) (lf 5167489029) (lf 5167489029)) (node (lf 62125695672361) (lf 8265060173910305767468) (lf 62125695672361) (lf 62125695672361)) (node (lf 12544200349672429731908) (lf 765699906710355976) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1974385) (lf 8560036937906308562980) (lf 1974385) (lf 1974385))) (node (node (lf 153937533927446) (lf 900827140743299136) (lf 153937533927446) (lf 153937533927446)) (node (lf 136351858475176) (lf 8265042170506912530496) (lf 136351858475176) (lf 136351858475176)) (node (lf 104576584825608356753915930) (lf 90169349013516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968363702) (lf 9002803834970951778346) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1035920284480454790) (lf 9150341752166807830558) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1441187618913452080) (lf 9150593983432754987092) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315726437) (lf 127554087452776) (lf 7315726437) (lf 7315726437)) (node (lf 9408965512754617893054) (lf 104466221613116) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 872488965) (lf 3359063) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 1135007172930797608) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906611405) (lf 1004399485335765034) (lf 15906611405) (lf 15906611405)) (node (lf 62129722466349) (lf 1098969579281874982) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 113810124955787) (lf 900827138461597726) (lf 113810124955787) (lf 113810124955787)) (node (lf 12282388627) (lf 9371954890327439704108) (lf 12282388627) (lf 12282388627)) (node (lf 974931) (lf 8707628889501600137224) (lf 974931) (lf 974931)) (node (lf 132507057856689) (lf 8707655926492527198244) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 156136825651226) (lf 1080973874818842696) (lf 156136825651226) (lf 156136825651226)) (node (lf 16845791403) (lf 9298086860234290741312) (lf 16845791403) (lf 16845791403)) (node (lf 6510321741) (lf 8560081960708442816524) (lf 6510321741) (lf 6510321741)) (node (lf 9187586568371679461560) (lf 8707908131370195288106) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 57727649128485) (lf 927841589400289310) (lf 57727649128485) (lf 57727649128485)) (node (lf 869298094524989600) (lf 9372063014101892137072) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16443547845) (lf 792727002838073386) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 134156257230956) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1006706695) (lf 1006706695)) (node (lf 8707655931444491223180) (lf 9298167911833444024360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893197967) (lf 1044957721445335096) (lf 13893197967) (lf 13893197967)) (node (lf 139104127590605) (lf 1098975076840013872) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1319053) (lf 1080971124227833896) (lf 1319053) (lf 1319053)) (node (lf 101717107957927) (lf 1008916279908368456) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827015) (lf 720654015100207116) (lf 1827015) (lf 1827015)) (node (lf 68727597867093) (lf 8707908128071660404772) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843072142) (lf 1008922877850550356) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389107757) (lf 9372081002112122585152) (lf 8389107757) (lf 8389107757)) (node (lf 794719) (lf 129751768203276) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 7231970450385677025328) (lf 2072701) (lf 2072701))) (node (node (lf 128104447402121) (lf 7822320294045380313118) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377247941) (lf 1004393985764278284) (lf 125908377247941) (lf 125908377247941)) (node (lf 15503777959) (lf 11812372528) (lf 15503777959) (lf 15503777959)) (lf 3408159))) (node (node (node (lf 900812293645844612) (lf 3506545) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7449436199) (lf 7527136367765052981292) (lf 7449436199) (lf 7449436199)) (node (lf 1679561) (lf 666609719791681544) (lf 1679561) (lf 1679561)) (node (lf 69826438324303) (lf 1098981673909780540) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 116558232961156) (lf 112163273752652) (lf 116558232961156) (lf 116558232961156)) (node (lf 532537) (lf 1117009268035223636) (lf 532537) (lf 532537)) (node (lf 991321) (lf 765699906978791436) (lf 991321) (lf 991321)) (node (lf 1135041812513980628) (lf 6789203551122010554406) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3020234789) (lf 1144037461594194016) (lf 3020234789) (lf 3020234789)) (node (lf 140200686117023) (lf 9371954907919625748556) (lf 140200686117023) (lf 140200686117023)) (node (lf 106994141370981130044981282) (lf 96766553096206) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1139548161054703804) (lf 104465550524466) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1400875) (lf 9298086841542593069086) (lf 1400875) (lf 1400875)) (node (lf 57729259970569) (lf 122608701046852) (lf 57729259970569) (lf 57729259970569)) (node (lf 136904835915945) (lf 1098981673104474172) (lf 136904835915945) (lf 136904835915945)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 7822194198753371848744) (lf 33538393350157) (lf 33538393350157)) (node (lf 59928551710733) (lf 1004403882979688484) (lf 59928551710733) (lf 59928551710733)) (node (lf 16846266603) (lf 801730904363253796) (lf 16846266603) (lf 16846266603))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 106114751766697) (lf 8265069181109560524844) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330671253) (lf 6125057697579801018376) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129722695729) (lf 6789167521225479897124) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269787) (lf 1008911880586788928) (lf 1269787) (lf 1269787)) (node (lf 12819341483) (lf 9371846814931498893376) (lf 12819341483) (lf 12819341483)) (node (lf 2056413) (lf 8560036924712169029644) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 97867943788586) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 26940786663461) (lf 7084324430306089467934) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691389105) (lf 9298239993616737894484) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 765702106538917924) (lf 7852630117) (lf 7852630117)) (node (lf 3326211) (lf 129754989428796) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 7600923341861002149928) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886822541) (lf 14966669354) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104396091627) (lf 846770199171924010) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879440525) (lf 1008895937332641822) (lf 11879440525) (lf 11879440525)) (node (lf 3825623077) (lf 9298276000423524368428) (lf 3825623077) (lf 3825623077)) (node (lf 974919) (lf 7010555456314998652936) (lf 974919) (lf 974919)) (node (lf 7852679219) (lf 8707664933691781955620) (lf 7852679219) (lf 7852679219))) (node (node (lf 1302559) (lf 927853686511222860) (lf 1302559) (lf 1302559)) (node (lf 1126004373065121946) (lf 9150539929242110165056) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389369941) (lf 97865930522636) (lf 8389369941) (lf 8389369941)) (node (lf 8523849851) (lf 130853293113386) (lf 8523849851) (lf 8523849851))) (node (node (lf 31339370061833) (lf 1116992773750194206) (lf 31339370061833) (lf 31339370061833)) (node (lf 1663171) (lf 1004392885984198664) (lf 1663171) (lf 1663171)) (node (lf 7449944167) (lf 1044928581971279914) (lf 7449944167) (lf 7449944167)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3178857) (lf 11208417415) (lf 11208417415)) (node (lf 3288686631) (lf 9372080988917983051816) (lf 3288686631) (lf 3288686631)) (node (lf 13893214409) (lf 1044951124644003900) (lf 13893214409) (lf 13893214409)) (node (lf 9298240007368016167116) (lf 1044932980823097394) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1450121) (lf 864785690951942188) (lf 1450121) (lf 1450121)) (node (lf 101717107859607) (lf 954875283403079756) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023575) (lf 765693309909024780) (lf 2023575) (lf 2023575)) (node (lf 8389566549) (lf 130852890460196) (lf 8389566549) (lf 8389566549))) (node (node (lf 123708011454623) (lf 1117009268907638868) (lf 123708011454623) (lf 123708011454623)) (node (lf 139101174472877) (lf 9371900862525073948744) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843423) (lf 1062930885450235918) (lf 1843423) (lf 1843423)) (node (lf 14020088513050675347516) (lf 103365904662576) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 101716168319113) (lf 9298059819944828796958) (lf 101716168319113) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 950362884863918092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642313) (lf 1098976175546335282) (lf 66528037642313) (lf 66528037642313)) (lf 3522847))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 4228177935) (lf 8855301941074556616748) (lf 4228177935) (lf 4228177935)) (node (lf 16175079625) (lf 6493884492663606050824) (lf 16175079625) (lf 16175079625)) (node (lf 7449927759) (lf 13154648132) (lf 7449927759) (lf 7449927759))) (node (node (lf 188435) (lf 116560447045699) (lf 188435) (lf 188435)) (node (lf 991289) (lf 1117015865104990304) (lf 991289) (lf 991289)) (node (lf 15101272265) (lf 1044923083876270092) (lf 15101272265) (lf 15101272265)) (node (lf 8523800691) (lf 9002839861568947552294) (lf 8523800691) (lf 8523800691))) (node (node (lf 774711505958748292) (lf 1144046259834699888) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 140200551833759) (lf 9372062994310682837068) (lf 140200551833759) (lf 140200551833759)) (node (lf 1876163) (lf 8781496933888400261134) (lf 1876163) (lf 1876163)) (node (lf 1139544861982818492) (lf 134152364916786) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 15772000427) (lf 9150539910550412492830) (lf 15772000427) (lf 15772000427)) (node (lf 12101532535098123534344) (lf 1728660) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 128108474212521) (lf 1062957274131955780) (lf 128108474212521) (lf 128108474212521)) (lf 3440961)))) (node (node (node (node (lf 1335431) (lf 3490127) (lf 1335431) (lf 1335431)) (node (lf 59927477723173) (lf 9297933724652820332584) (lf 59927477723173) (lf 59927477723173)) (node (lf 12249124504285601153036) (lf 1062965521542905892) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943819) (lf 1098968479770247204) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3506559) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 132504104607917) (lf 8265096202707324796972) (lf 132504104607917) (lf 132504104607917)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792662138928) (lf 8707628904894762926116) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10671579283) (lf 1116999922857476160) (lf 10671579283) (lf 10671579283)) (node (lf 12685041819) (lf 8855355995265201438784) (lf 12685041819) (lf 12685041819)) (node (lf 1728715) (lf 6936741460621285212172) (lf 1728715) (lf 1728715)) (node (lf 136905775554793) (lf 7231970447087142141994) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 31339370061863) (lf 8264916051025648255006) (lf 31339370061863) (lf 31339370061863)) (node (lf 106115557171361) (lf 9372081013107238862932) (lf 106115557171361) (lf 106115557171361)) (node (lf 6778560549) (lf 846766899831734308) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 127556503011396) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 103915728511117) (lf 9150449844055423057960) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028197556295) (lf 1004406082808283184) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 1098971778305130538) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1171593) (lf 1134996726899245086) (lf 1171593) (lf 1171593)) (node (lf 7852154917) (lf 918839889314283584) (lf 7852154917) (lf 7852154917)) (node (lf 1777875) (lf 8560117987306438590472) (lf 1777875) (lf 1777875)) (node (lf 16443662515) (lf 8707691955289546227748) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960982613777367054) (lf 1117004870861127756) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362575917) (lf 9150593972437638709312) (lf 4362575917) (lf 4362575917)) (node (lf 1024093) (lf 8560136003903971360780) (lf 1024093) (lf 1024093)) (node (lf 16980599027) (lf 9002812845468741419056) (lf 16980599027) (lf 16980599027))) (node (node (lf 97318121824421) (lf 7527136360068471586846) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734143692805) (lf 1044957718224109576) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040927463) (lf 828759098391986224) (lf 16040927463) (lf 16040927463)) (lf 3522841))) (node (node (node (lf 4899020807) (lf 3178861) (lf 4899020807) (lf 4899020807)) (node (lf 4228259879) (lf 927841590339813420) (lf 4228259879) (lf 4228259879)) (node (lf 15101190345) (lf 14966816828) (lf 15101190345) (lf 15101190345)) (node (lf 9298226494919463764140) (lf 855785095008075832) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10134659219) (lf 1080971124496269356) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 1144026467752984652) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973385289) (lf 846758103201841164) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028069) (lf 6936741474914936373286) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 319523) (lf 1080987063388209219) (lf 319523) (lf 319523)) (node (lf 8523358271) (lf 9371873843126332932172) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 792721504877281294) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 127555160834096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128105521225897) (lf 8855355976573503766558) (lf 128105521225897) (lf 128105521225897)) (node (lf 6912860231) (lf 1062965519932293132) (lf 6912860231) (lf 6912860231)) (node (lf 108807751488355205487820840) (lf 882806691967041592) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326245))) (node (node (node (lf 13624270987) (lf 3506553) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842870677880846) (lf 7527172396562072010796) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 696403) (lf 720654014831771656) (lf 696403) (lf 696403)) (node (lf 140203907735783) (lf 1099008062188847212) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12282159251) (lf 131953610481776) (lf 12282159251) (lf 12282159251)) (node (lf 8120639529) (lf 1135039059707527280) (lf 8120639529) (lf 8120639529)) (node (lf 761931) (lf 6272631652368769122316) (lf 761931) (lf 761931)) (node (lf 17114800375) (lf 104464745218086) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026915284114751620) (lf 6346436652957855711262) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 35738356260913) (lf 9371900865823608832078) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892547) (lf 90170692108324) (lf 1892547) (lf 1892547)) (node (lf 14093884496544902398014) (lf 104465953177656) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 33538393350187) (lf 9150593953745941037086) (lf 33538393350187) (lf 33538393350187)) (node (lf 15638012101) (lf 122607358967856) (lf 15638012101) (lf 15638012101)) (node (lf 9150666052579048063176) (lf 1062977065341255784) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3178821)))) (node (node (node (node (lf 1597579) (lf 3424597) (lf 1597579) (lf 1597579)) (node (lf 103915728511147) (lf 927841590071377960) (lf 103915728511147) (lf 103915728511147)) (node (lf 112713566560397) (lf 14966620196) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 801732003874881574) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 864777994168983582) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 9371900847131911159852) (lf 16174686377) (lf 16174686377)) (node (lf 729159) (lf 8560036922513145774088) (lf 729159) (lf 729159)) (node (lf 16175194345) (lf 6789194542823244169252) (lf 16175194345) (lf 16175194345))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1269899) (lf 1269899)) (node (lf 12819259563) (lf 7822347334334842257472) (lf 12819259563) (lf 12819259563)) (node (lf 2056347) (lf 93467883945996) (lf 2056347) (lf 2056347)) (node (lf 136905641107641) (lf 103365502009386) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 57728185999399) (lf 9371720695450234617886) (lf 57728185999399) (lf 57728185999399)) (node (lf 869299194305118384) (lf 9298276029010826690656) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15638241445) (lf 11007066148) (lf 15638241445) (lf 15638241445)) (node (lf 3178765) (lf 129757942218856) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 9150503887250951602216) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920488879339945998) (lf 14966718512) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057823917) (lf 846773497706807344) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805682313) (lf 100066833752104) (lf 10805682313) (lf 10805682313)) (node (lf 7852236837) (lf 1080969475899916352) (lf 7852236837) (lf 7852236837)) (node (lf 1777815) (lf 103363220307976) (lf 1777815) (lf 1777815)) (node (lf 2007157) (lf 8560136017098110894116) (lf 2007157) (lf 2007157))) (node (node (lf 105014032031895) (lf 1008919579315667022) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389140541) (lf 9298239982621621616704) (lf 8389140541) (lf 8389140541)) (node (lf 14832804045) (lf 107761535320076) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 8560118009296671146032) (lf 17114816747) (lf 17114816747))) (node (node (lf 97318121824393) (lf 8855301933377975222302) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 122606285062156) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577847527) (lf 1044931880506163248) (lf 16577847527) (lf 16577847527)) (lf 3473693))) (node (node (node (lf 13490004103) (lf 3375473) (lf 13490004103) (lf 13490004103)) (node (lf 7449600049) (lf 1116992774689718316) (lf 7449600049) (lf 7449600049)) (node (lf 1843407) (lf 15839518828) (lf 1843407) (lf 1843407)) (node (lf 62129856897103) (lf 12349341752) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 105565331415104) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1135020368009855054) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120967257) (lf 1098959682335047692) (lf 8120967257) (lf 8120967257)) (node (lf 9298276040563618513108) (lf 6936768496512700645414) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1368227) (lf 1135030259721961507) (lf 1368227) (lf 1368227)) (node (lf 12953575583) (lf 9298113888429124780108) (lf 12953575583) (lf 12953575583)) (node (lf 193520556818520) (lf 6936723447322287325198) (lf 193520556818520) (lf 193520556818520)) (node (lf 139104664527037) (lf 134152230699056) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8560081976655523119240) (lf 7822347315643144585246) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15503843527) (lf 14966423564) (lf 15503843527) (lf 15503843527)) (node (lf 108807751488355205353373736) (lf 12349243448) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3359023))) (node (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 7583703085) (lf 8855337969871575646252) (lf 7583703085) (lf 7583703085)) (node (lf 1990867) (lf 1062930885047582728) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 16375873652) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 819742003734659206) (lf 136352529563768) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184553) (lf 1144052856032051324) (lf 136902151184553) (lf 136902151184553)) (node (lf 1007699) (lf 6936714439023520940044) (lf 1007699) (lf 1007699)) (node (lf 16577880247) (lf 6936768498711723900970) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875314855) (lf 7527028273677414498334) (lf 127005875314855) (lf 127005875314855)) (node (lf 11806208975238779568176) (lf 9372026966613175435342) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 97867273502770) (lf 1990851) (lf 1990851)) (node (lf 1148555360443678942) (lf 9003074058645175894072) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 24741897609229) (lf 9298239963929923944478) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 116011094507580) (lf 1663051) (lf 1663051)) (node (lf 9150666052579047833768) (lf 1071986463619268716) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661))))) (node (node (node (node (node (lf 1106053) (lf 3391821) (lf 1106053) (lf 1106053)) (node (lf 33538393350181) (lf 819749701456068648) (lf 33538393350181) (lf 33538393350181)) (node (lf 15772278987) (lf 1004396186398179364) (lf 15772278987) (lf 15772278987)) (node (lf 8255299691) (lf 747687708834709540) (lf 8255299691) (lf 8255299691))) (node (node (lf 5167751181) (lf 3506557) (lf 5167751181) (lf 5167751181)) (node (lf 62126769446957) (lf 8855355984270085161004) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308438262711230546) (lf 792721504474628104) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 62129856946281) (lf 91270471270436) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1261056277933637640) (lf 918841539252813888) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1116998273120780456) (lf 8855337980866691924032) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1827037) (lf 6494001588452941152268) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 96768432144426) (lf 2039929) (lf 2039929))) (node (node (lf 8486322021408760414342) (lf 9297915704756752678942) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115691421881) (lf 9298167936022699835476) (lf 106115691421881) (lf 106115691421881)) (node (lf 7852597349) (lf 129753110708332) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 107764756545596) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3424599) (lf 2483101701) (lf 2483101701)) (node (lf 130303739125925) (lf 1144014372185554984) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480269) (lf 1004406082405629994) (lf 15906480269) (lf 15906480269)) (node (lf 68726792233005) (lf 11141382182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 927828394254614662) (lf 918841536971112478) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16308953267) (lf 9150666019036560490540) (lf 16308953267) (lf 16308953267)) (node (lf 679959) (lf 93467615510536) (lf 679959) (lf 679959)) (node (lf 16175177905) (lf 9002803831672416895012) (lf 16175177905) (lf 16175177905))) (node (node (lf 1279072875734843404) (lf 1117002671837872200) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 855787295240175770) (lf 9371873836529263165504) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 8389402717) (lf 8707655913298387664908) (lf 8389402717) (lf 8389402717)) (node (lf 1121531562716496056) (lf 127554758180906) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 31338833158153) (lf 954863187164561438) (lf 31338833158153) (lf 31338833158153)) (node (lf 565315) (lf 9372081028500401651824) (lf 565315) (lf 565315)) (node (lf 16443547813) (lf 828755799857102890) (lf 16443547813) (lf 16443547813)) (node (lf 3391763) (lf 134156391448686) (lf 3391763) (lf 3391763)))) (node (node (node (lf 2617319431) (lf 3260771) (lf 2617319431) (lf 2617319431)) (node (lf 8707709976289488486540) (lf 9371954888128416448552) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714383) (lf 1062972119954849848) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590573) (lf 11812470832) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1450125) (lf 100067102187564) (lf 1450125) (lf 1450125)) (node (lf 101717107957911) (lf 1080973873946427464) (lf 101717107957911) (lf 101717107957911)) (node (lf 2023647) (lf 78074720927756) (lf 2023647) (lf 2023647)) (node (lf 8389599349) (lf 127554355527716) (lf 8389599349) (lf 8389599349))) (node (node (lf 8191210140077751713934) (lf 1080980466318344227) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559213) (lf 7822338331533634011208) (lf 12953559213) (lf 12953559213)) (node (lf 778319) (lf 130851279847436) (lf 778319) (lf 778319)) (node (lf 68727732084797) (lf 8560136023695180660784) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 101716705222821) (lf 8265042151815214858270) (lf 101716705222821) (lf 101716705222821)) (node (lf 117111747289221) (lf 1004396184787566604) (lf 117111747289221) (lf 117111747289221)) (node (lf 9076870068535266164902) (lf 828760197903614002) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440927))) (node (node (node (lf 1006739467) (lf 3211639) (lf 1006739467) (lf 1006739467)) (node (lf 4228210703) (lf 7600923344060025405484) (lf 4228210703) (lf 4228210703)) (node (lf 16175079629) (lf 720652915320127496) (lf 16175079629) (lf 16175079629)) (node (lf 8523735147) (lf 12617777212) (lf 8523735147) (lf 8523735147))) (node (node (lf 116558232961156) (lf 113261912809550) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120705081) (lf 1135023666544738388) (lf 8120705081) (lf 8120705081)) (node (lf 15101272277) (lf 792721504743063564) (lf 15101272277) (lf 15101272277)) (node (lf 1135043461982748884) (lf 6936804525309719674918) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 88255274378863047984037892) (lf 1144037463741677664) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292319) (lf 9150666036628746534988) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 8781478919489890746382) (lf 1892581) (lf 1892581)) (node (lf 1139548161054572732) (lf 9003074055346641010738) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7181017131) (lf 9371873817837565493278) (lf 7181017131) (lf 7181017131)) (node (lf 12101532535098123534404) (lf 127558315311208) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 128108608430249) (lf 12617678908) (lf 128108608430249) (lf 128108608430249)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 1597573) (lf 1597573)) (node (lf 59927477755949) (lf 8264916056523206393896) (lf 59927477755949) (lf 59927477755949)) (node (lf 59928551661581) (lf 950362886474530852) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 828752502127525924) (lf 15906726091) (lf 15906726091))) (node (node (lf 11610988677) (lf 3408255) (lf 11610988677) (lf 11610988677)) (node (lf 11879686313) (lf 8855364991469339918380) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206549) (lf 6272631650169745866760) (lf 134705007206549) (lf 134705007206549)) (node (lf 1657386792662171752) (lf 6936741473815424745508) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 253979) (lf 1008913531800387648) (lf 253979) (lf 253979)) (node (lf 12819341467) (lf 7600977398250670227520) (lf 12819341467) (lf 12819341467)) (node (lf 1810587) (lf 91268860657676) (lf 1810587) (lf 1810587)) (node (lf 13872496543863466033208) (lf 8707691958588081111082) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833174565) (lf 7379472335485979164702) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389089) (lf 9372026969911710318676) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 792723704303190052) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 130854501072956) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511141) (lf 7822284270745919422504) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306960629901) (lf 1004400585250062384) (lf 130306960629901) (lf 130306960629901)) (node (lf 132507057873101) (lf 882798996190953514) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171597) (lf 1008913529518686238) (lf 1171597) (lf 1171597)) (node (lf 7852204083) (lf 9372062976718496792620) (lf 7852204083) (lf 7852204083)) (node (lf 581655) (lf 8560081958509419560968) (lf 581655) (lf 581655)) (node (lf 8255365235) (lf 97867541135396) (lf 8255365235) (lf 8255365235))) (node (node (lf 10551960965571011592206) (lf 954875284275494988) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126003272882405530) (lf 9298113881832055013440) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 761941) (lf 8707691942095406694412) (lf 761941) (lf 761941)) (node (lf 8523833451) (lf 134151828045866) (lf 8523833451) (lf 8523833451))) (node (node (lf 57728186064937) (lf 1135007172259708958) (lf 57728186064937) (lf 57728186064937)) (node (lf 1613893) (lf 1004399483054063624) (lf 1613893) (lf 1613893)) (node (lf 7047274535) (lf 1062942980480794666) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 13356032135) (lf 3211625) (lf 13356032135) (lf 13356032135)) (node (lf 4228259883) (lf 864791195556511788) (lf 4228259883) (lf 4228259883)) (node (lf 15101190349) (lf 1062965523153518652) (lf 15101190349) (lf 15101190349)) (node (lf 9298240007368016167084) (lf 1098976176351641650) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1450145) (lf 918841537910636588) (lf 1450145) (lf 1450145)) (node (lf 135802102669479) (lf 1008918478931624012) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002143725928598) (lf 792714907673296908) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028083) (lf 134151425392676) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 15101075617) (lf 1135023667417153620) (lf 15101075617) (lf 15101075617)) (node (lf 138551351550124) (lf 9298167929425630068808) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827023) (lf 9933275150) (lf 1827023) (lf 1827023)) (node (lf 14020088513050675216444) (lf 8781505959779352690736) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 128105521160357) (lf 9371846796239801221150) (lf 128105521160357) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 1004406080392364044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642281) (lf 11946590258) (lf 66528037642281) (lf 66528037642281)) (lf 3178789))) (node (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 7449600039) (lf 9150449846254446313516) (lf 7449600039) (lf 7449600039)) (node (lf 1843401) (lf 6789032397843495747592) (lf 1843401) (lf 1843401)) (node (lf 8523735119) (lf 1062977066146562152) (lf 8523735119) (lf 8523735119))) (node (node (lf 253975) (lf 116561320263764) (lf 253975) (lf 253975)) (node (lf 4362543145) (lf 1135030263614505056) (lf 4362543145) (lf 4362543145)) (node (lf 16711950553) (lf 1062937482385784844) (lf 16711950553) (lf 16711950553)) (node (lf 8523800679) (lf 101166210285606) (lf 8523800679) (lf 8523800679))) (node (node (lf 1026915284316102818) (lf 1135043458626453624) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 1144019871287656606) (lf 8855392031758801862734) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1876131) (lf 103363622961166) (lf 1876131) (lf 1876131)) (node (lf 2089087) (lf 8560136028093227171896) (lf 2089087) (lf 2089087))) (node (node (lf 1053936882281627786) (lf 9298113863140357341214) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12101532535098123517960) (lf 1826964) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 136905372803273) (lf 1071964473386713156) (lf 136905372803273) (lf 136905372803273)) (lf 3506497)))) (node (node (node (node (lf 1597575) (lf 3539279) (lf 1597575) (lf 1597575)) (node (lf 59926403915789) (lf 9371720700947792756776) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758980293) (lf 1062972118612672548) (lf 13758980293) (lf 13758980293)) (node (lf 16040943787) (lf 11007164452) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 3539327) (lf 1171471) (lf 1171471)) (node (lf 16174686381) (lf 8855392013067104190508) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 90169080578056) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 9002776810074652622884) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671579275) (lf 1135014321366990912) (lf 10671579275) (lf 10671579275)) (node (lf 16845873331) (lf 9150503900445091135552) (lf 16845873331) (lf 16845873331)) (node (lf 2056403) (lf 7231889365801174908940) (lf 2056403) (lf 2056403)) (node (lf 136905775554745) (lf 8560136020396645777450) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 26940786663433) (lf 8855211861385427648542) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 9150666047623862812768) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906709733) (lf 855774099086491684) (lf 15906709733) (lf 15906709733)) (node (lf 3227913) (lf 8781713136357328388164) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 130304812916909) (lf 9298023796645367906344) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028197523471) (lf 950363986791481392) (lf 61028197523471) (lf 61028197523471)) (node (lf 130307900154029) (lf 11409817642) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 11879587983) (lf 1135014319085289502) (lf 11879587983) (lf 11879587983)) (node (lf 4094107685) (lf 927847088569040960) (lf 4094107685) (lf 4094107685)) (node (lf 1827033) (lf 8707691939896383438856) (lf 1827033) (lf 1827033)) (node (lf 16577880243) (lf 9002839860469435924516) (lf 16577880243) (lf 16577880243))) (node (node (lf 86441664369572064459407374) (lf 1135019269370642508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 532541) (lf 9298167925027583557696) (lf 532541) (lf 532541)) (node (lf 15101305045) (lf 8707709956493916209164) (lf 15101305045) (lf 15101305045)) (node (lf 16980599019) (lf 97868346441776) (lf 16980599019) (lf 16980599019))) (node (node (lf 101716168335525) (lf 7600923336363444011038) (lf 101716168335525) (lf 101716168335525)) (node (lf 46734412128261) (lf 14966390792) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577798375) (lf 846773496901500976) (lf 16577798375) (lf 16577798375)) (lf 3375389))) (node (node (node (lf 4899282953) (lf 3244397) (lf 4899282953) (lf 4899282953)) (node (lf 3288653839) (lf 954863188104085548) (lf 3288653839) (lf 3288653839)) (node (lf 16174932169) (lf 14966833214) (lf 16174932169) (lf 16174932169)) (node (lf 9298240007367613317292) (lf 1044936279357980728) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403094675) (lf 1135001675037114412) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 954876382914707534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8120901717) (lf 882786900220870668) (lf 8120901717) (lf 8120901717)) (node (lf 139104933028053) (lf 8707628905994274553894) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 352291) (lf 1080987068958376032) (lf 352291) (lf 352291)) (node (lf 69823350956063) (lf 8265096220299510841420) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1062937482520002574) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067245757) (lf 9003074054247129382960) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 128105521160329) (lf 9150503881753393463326) (lf 128105521160329) (lf 128105521160329)) (node (lf 5302181895) (lf 1062972117002059788) (lf 5302181895) (lf 5302181895)) (node (lf 108807456308923179341512744) (lf 1062950677062189112) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162407))) (node (node (node (lf 11476885643) (lf 3539321) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 7600959372857044434988) (lf 1450033) (lf 1450033)) (node (lf 679955) (lf 765693309640589320) (lf 679955) (lf 679955)) (node (lf 140203907735759) (lf 15839002732) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10671546503) (lf 131953610063939) (lf 10671546503) (lf 10671546503)) (node (lf 106115288719529) (lf 1144046258962284656) (lf 106115288719529) (lf 106115288719529)) (node (lf 1007709) (lf 6493992581253686394892) (lf 1007709) (lf 1007709)) (node (lf 16712130791) (lf 129753513033766) (lf 16712130791) (lf 16712130791))) (node (node (lf 1368103) (lf 819747501761691678) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 9150593980134220103758) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 91270203736102) (lf 1990891) (lf 1990891)) (node (lf 14093884496544365527102) (lf 8707746009480191049784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 26941055131661) (lf 9298167906335885885470) (lf 26941055131661) (lf 26941055131661)) (node (lf 15638143177) (lf 97867272970290) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052579048063144) (lf 1071984264596013160) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3195205)))) (node (node (node (node (lf 1335443) (lf 3473749) (lf 1335443) (lf 1335443)) (node (lf 97318390292621) (lf 1008906383364194344) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 1004399485067329574) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722662989) (lf 828753601639153702) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10671480967) (lf 864780749256523806) (lf 10671480967) (lf 10671480967)) (node (lf 16174817457) (lf 8855446056262632734764) (lf 16174817457) (lf 16174817457)) (node (lf 974937) (lf 91268592222216) (lf 974937) (lf 974937)) (node (lf 132507192074417) (lf 6936768495413189017636) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4093861901) (lf 927851487487967304) (lf 4093861901) (lf 4093861901)) (node (lf 12819259547) (lf 8265069192104676802624) (lf 12819259547) (lf 12819259547)) (node (lf 9224371956932425629850) (lf 6789194529629104635916) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1121531563521933528) (lf 104465013653546) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112241161) (lf 864791194616987678) (lf 57727112241161) (lf 57727112241161)) (node (lf 869299194305118368) (lf 9372063005305799114848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443613413) (lf 846767999343362086) (lf 16443613413) (lf 16443613413)) (node (lf 3195149) (lf 130857453863016) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 130304812884109) (lf 9298113868637915480104) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339913230) (lf 1062972119552196658) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091597) (lf 855780696961564720) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11879424137) (lf 107214598897704) (lf 11879424137) (lf 11879424137)) (node (lf 1387141674337452068) (lf 1116998272918945856) (lf 1387141674337452068) (lf 1387141674337452068)) (node (lf 1728711) (lf 127552476479496) (lf 1728711) (lf 1728711)) (node (lf 66528306159701) (lf 8707709969688055742500) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8191075032088930599054) (lf 1117005970372755534) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 499757) (lf 9372026958916594040896) (lf 499757) (lf 499757)) (node (lf 16980353237) (lf 8707908114877520871436) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 8707691961886615994416) (lf 2089211) (lf 2089211))) (node (node (lf 128104984289447) (lf 9150449838557864919070) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 950349690724188172) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 1062946279015678000) (lf 16040911047) (lf 16040911047)) (lf 3490077))) (node (node (node (lf 11342520453) (lf 3441009) (lf 11342520453) (lf 11342520453)) (node (lf 7449485327) (lf 1135007173199233068) (lf 7449485327) (lf 7449485327)) (node (lf 1974479) (lf 15973736558) (lf 1974479) (lf 1974479)) (node (lf 69826572574799) (lf 882808891795603516) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10000416900) (lf 105565330628672) (lf 10000416900) (lf 10000416900)) (node (lf 9076653868811560468630) (lf 1144027567264612430) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794713) (lf 9933258764) (lf 794713) (lf 794713)) (node (lf 1135043461982863588) (lf 7010555472807673069606) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1400995) (lf 1135030262339436640) (lf 1400995) (lf 1400995)) (node (lf 17114341567) (lf 9371900864724097204300) (lf 17114341567) (lf 17114341567)) (node (lf 15101272225) (lf 91268994875406) (lf 15101272225) (lf 15101272225)) (node (lf 139104664395965) (lf 8707691962986127622194) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8560118005452542083208) (lf 8265069173412979130398) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8486430125394151096454) (lf 14161281172) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803303) (lf 855787293226025020) (lf 136905372803303) (lf 136905372803303)) (lf 3211569))) (node (node (node (lf 3020005387) (lf 3375485) (lf 3020005387) (lf 3020005387)) (node (lf 4362477609) (lf 9150485875051465343020) (lf 4362477609) (lf 4362477609)) (node (lf 1728659) (lf 9933225992) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374734) (lf 6494001601647080685604) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 3825393673) (lf 138550680248444) (lf 3825393673) (lf 3825393673)) (node (lf 105565532897448) (lf 7527172407557188288576) (lf 105565532897448) (lf 105565532897448)) (node (lf 1007691) (lf 8560027917512914272268) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 7231916403891613597738) (lf 17114783975) (lf 17114783975))) (node (node (lf 127005875298439) (lf 7822176178857304195102) (lf 127005875298439) (lf 127005875298439)) (node (lf 1441187619047702584) (lf 9372062995410194464846) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1990819) (lf 101165808386104) (lf 1990819) (lf 1990819)) (node (lf 1148555360443547838) (lf 129754720993336) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 59926403964965) (lf 9372026940224896368670) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 129757338665068) (lf 5302231115) (lf 5302231115)) (node (lf 9150666052578913616040) (lf 1099008061383540844) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408201))))) (node (node (node (node (node (lf 1138821) (lf 3457357) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 7084324435803647606824) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634004080183119200394) (lf 950356289404665892) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 765702107344224292) (lf 7449960491) (lf 7449960491))) (node (node (lf 9887797121270128132100) (lf 3539325) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 62126769446953) (lf 9298077842039919706156) (lf 62126769446953) (lf 62126769446953)) (node (lf 134704738771141) (lf 846764700003172360) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946225) (lf 6494019616045590200356) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1261056277933637640) (lf 927848738507571264) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 136352328261800) (lf 9150485886046581620800) (lf 136352328261800) (lf 136352328261800)) (node (lf 1810643) (lf 6936723446222775697420) (lf 1810643) (lf 1810643)) (node (lf 66528440393785) (lf 6789203553321033809962) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1035927981061849222) (lf 9371702681051725103134) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 106115691421873) (lf 9371954912317672259668) (lf 106115691421873) (lf 106115691421873)) (node (lf 7047258181) (lf 134151157219444) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 8707908141265799938108) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630585349) (lf 3539287) (lf 4630585349) (lf 4630585349)) (node (lf 103915460059277) (lf 7379562412976084877352) (lf 103915460059277) (lf 103915460059277)) (node (lf 130306960629957) (lf 1062972119015325738) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016382146554406048989228) (lf 792727003643379754) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9597722761) (lf 927848736225869854) (lf 9597722761) (lf 9597722761)) (node (lf 1089971177395601554) (lf 9298239971626505338924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778311) (lf 6789194527430081380360) (lf 778311) (lf 778311)) (node (lf 1085498367919587504) (lf 96768029491236) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1279072875734843404) (lf 1135017070347386952) (lf 1279072875734843404) (lf 1279072875734843404)) (node (lf 1126004373065187498) (lf 8265096213702441074752) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 794717) (lf 96766418878476) (lf 794717) (lf 794717)) (node (lf 1121530463204868280) (lf 9003074050948594499626) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 57728185999397) (lf 1008906382693105694) (lf 57728185999397) (lf 57728185999397)) (node (lf 1614019) (lf 9372081032898448162936) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 846770198366617642) (lf 15369543845) (lf 15369543845)) (lf 3424531))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 9298275998224501112872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405532717199) (lf 14966784056) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 828760198708920370) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11879587977) (lf 107214598930476) (lf 11879587977) (lf 11879587977)) (node (lf 105015777091751) (lf 1135017069474971720) (lf 105015777091751) (lf 105015777091751)) (node (lf 1826967) (lf 87970863480844) (lf 1826967) (lf 1826967)) (node (lf 8121131093) (lf 9003074047650059616292) (lf 8121131093) (lf 8121131093))) (node (node (lf 12953329823) (lf 1080980466318344259) (lf 12953329823) (lf 12953329823)) (node (lf 16980123837) (lf 9371864833728054919240) (lf 16980123837) (lf 16980123837)) (node (lf 1040479) (lf 134149814779916) (lf 1040479) (lf 1040479)) (node (lf 68727329366077) (lf 8707709976285125509168) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 97318121808009) (lf 8855337962174994251806) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670172896167502018) (lf 950356287794053132) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1908841) (lf 846774596413128754) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 2885787659) (lf 3252619) (lf 2885787659) (lf 2885787659)) (node (lf 7449600043) (lf 7822284272944942678060) (lf 7449600043) (lf 7449600043)) (node (lf 1843405) (lf 6124949611188743929864) (lf 1843405) (lf 1843405)) (node (lf 7449960527) (lf 12751994942) (lf 7449960527) (lf 7449960527))) (node (node (lf 14228299908) (lf 113262785380430) (lf 14228299908) (lf 14228299908)) (node (lf 466985) (lf 1144030865799495764) (lf 466985) (lf 466985)) (node (lf 14564368585) (lf 846764700271607820) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8560118003799113007142) (lf 2023543) (lf 2023543))) (node (node (lf 95119098552453) (lf 1117024662070427760) (lf 95119098552453) (lf 95119098552453)) (node (lf 17114325175) (lf 9372026965513663807564) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 7231970431693979353102) (lf 1925349) (lf 1925349)) (node (lf 1139548160517701820) (lf 129754318340146) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10994736873683535806474) (lf 8265096195010743402526) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 12101460469257547055112) (lf 129756533260396) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136905372803301) (lf 1062953975597072446) (lf 136905372803301) (lf 136905372803301)) (lf 3375425)))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 1138823) (lf 1138823)) (node (lf 59926672416781) (lf 8855211866882985787432) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285601153092) (lf 1004406082002976804) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 846766900637040676) (lf 15906726059) (lf 15906726059))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 132503030833321) (lf 9298086849239174463532) (lf 132503030833321) (lf 132503030833321)) (node (lf 134704470204565) (lf 6493992579054663139336) (lf 134704470204565) (lf 134704470204565)) (node (lf 13577312605488510992432) (lf 7231889378995314442276) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 221203) (lf 1080969474624847936) (lf 221203) (lf 221203)) (node (lf 16845889725) (lf 7822338327135587500096) (lf 16845889725) (lf 16845889725)) (node (lf 2056415) (lf 6494019602851450667020) (lf 2056415) (lf 2056415)) (node (lf 13872496543862660726840) (lf 9002839863767970807850) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 22542605918217) (lf 7600833264370896437278) (lf 22542605918217) (lf 22542605918217)) (node (lf 106115691323553) (lf 9298276022413756923988) (lf 106115691323553) (lf 106115691323553)) (node (lf 7315693605) (lf 801730903557947428) (lf 7315693605) (lf 7315693605)) (node (lf 3514795) (lf 134153036005436) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 8265006128515753967656) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854107422429315212) (lf 1004403883784994864) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 1044928582776586282) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10805698697) (lf 1080971123556745246) (lf 10805698697) (lf 10805698697)) (node (lf 4094058533) (lf 9372080991117006307372) (lf 4094058533) (lf 4094058533)) (node (lf 974871) (lf 96766150443016) (lf 974871) (lf 974871)) (node (lf 16577896691) (lf 6936804524210208047140) (lf 16577896691) (lf 16577896691))) (node (node (lf 10551960982613777399830) (lf 1008918479804039244) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1126004372394033306) (lf 9371900858127027437632) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 8389369933) (lf 9002839847275296391180) (lf 8389369933) (lf 8389369933)) (node (lf 13946306041455445950570) (lf 6789203556619568693296) (lf 13946306041455445950570) (lf 13946306041455445950570))) (node (node (lf 57727649128457) (lf 1144014371514466334) (lf 57727649128457) (lf 57727649128457)) (node (lf 46734412161093) (lf 1004403881100640264) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986864231) (lf 11409719338) (lf 7986864231) (lf 7986864231)) (lf 3473689))) (node (node (node (lf 7305658333200028598407) (lf 3309929) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3288686607) (lf 900819992575541292) (lf 3288686607) (lf 3288686607)) (node (lf 16174932173) (lf 1071979319478042684) (lf 16174932173) (lf 16174932173)) (node (lf 8855504637150434525356) (lf 11946688562) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 792721504878035080) (lf 1008900885470511148) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 105015642742935) (lf 1080976072969683020) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777753) (lf 801722106928054284) (lf 1777753) (lf 1777753)) (node (lf 136905641320661) (lf 6494019617145101828134) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 123158188531870) (lf 1144030866671910996) (lf 123158188531870) (lf 123158188531870)) (node (lf 1564735) (lf 9371954905720602493000) (lf 1564735) (lf 1564735)) (node (lf 2089183) (lf 747685508603494414) (lf 2089183) (lf 2089183)) (node (lf 14020088513050138345532) (lf 104465416306736) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 128104447385737) (lf 7822338308443889827870) (lf 128104447385737) (lf 128104447385737)) (node (lf 1630279) (lf 950363984375562252) (lf 1630279) (lf 1630279)) (node (lf 62129453998121) (lf 846777894948012088) (lf 62129453998121) (lf 62129453998121)) (lf 3195173))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (node (lf 7449403407) (lf 9298023798844391161900) (lf 7449403407) (lf 7449403407)) (node (lf 1974473) (lf 8559919828922833928200) (lf 1974473) (lf 1974473)) (node (lf 140203907735787) (lf 1099005863165591656) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 188423) (lf 123158390030432) (lf 188423) (lf 188423)) (node (lf 66524816023593) (lf 1144037462869262432) (lf 66524816023593) (lf 66524816023593)) (node (lf 16711885001) (lf 1071944681640542220) (lf 16711885001) (lf 16711885001)) (node (lf 13798732086666477846630) (lf 8560136018197622521894) (lf 13798732086666477846630) (lf 13798732086666477846630))) (node (node (lf 8412490009117514285188) (lf 1144050657881211000) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 9150539936938691559502) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 129751902421006) (lf 1925351) (lf 1925351)) (node (lf 69827243729007) (lf 8707709980683172020280) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1417261) (lf 9371900839435329765406) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 122606553661476) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 1098986071150985284) (lf 136905372803241) (lf 136905372803241)) (lf 3522881)))) (node (node (node (node (lf 1204363) (lf 3375445) (lf 1204363) (lf 1204363)) (node (lf 59927477723149) (lf 864791195288076328) (lf 59927477723149) (lf 59927477723149)) (node (lf 15906480331) (lf 1071979317867429924) (lf 15906480331) (lf 15906480331)) (node (lf 15772246187) (lf 765703206855852070) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301854223) (lf 100066498166814) (lf 5301854223) (lf 5301854223)) (node (lf 12953460905) (lf 9150539918246993887276) (lf 12953460905) (lf 12953460905)) (node (lf 9002984002601856041108) (lf 6494001586253917896712) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16175194349) (lf 93469494558756) (lf 16175194349) (lf 16175194349))) (node (node (lf 1302683) (lf 1144019869408149568) (lf 1302683) (lf 1302683)) (node (lf 12684976283) (lf 9298077853035035983936) (lf 12684976283) (lf 12684976283)) (node (lf 1728667) (lf 8560054939110678544396) (lf 1728667) (lf 1728667)) (node (lf 136905641238745) (lf 8707709972986590625834) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 57727649128487) (lf 9150359766565317345310) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115288670369) (lf 9298240000213807661152) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443580645) (lf 1062939681945911332) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 129755526299716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 9371810772940340330536) (lf 103915460010125) (lf 103915460010125)) (node (lf 12322920488879339946054) (lf 1044957720908464176) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091621) (lf 801737501433020464) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1319055) (lf 1144021518340046878) (lf 1319055) (lf 1319055)) (node (lf 7852236857) (lf 954868686333313088) (lf 7852236857) (lf 7852236857)) (node (lf 1777863) (lf 101164197019656) (lf 1777863) (lf 1777863)) (node (lf 16846315699) (lf 101166076067876) (lf 16846315699) (lf 16846315699))) (node (node (lf 105014166282391) (lf 1144026468625399884) (lf 105014166282391) (lf 105014166282391)) (node (lf 8389140541) (lf 9371954901322555981888) (lf 8389140541) (lf 8389140541)) (node (lf 15101305037) (lf 103363488743436) (lf 15101305037) (lf 15101305037)) (node (lf 2072827) (lf 6936804530807277813808) (lf 2072827) (lf 2072827))) (node (node (lf 92919941079177) (lf 7822284265248361283614) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 116008409989132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257863) (lf 855780696156258352) (lf 15638257863) (lf 15638257863)) (lf 3391773))) (node (node (node (lf 9740205152082650513412) (lf 3342701) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449485351) (lf 1008906383632629804) (lf 7449485351) (lf 7449485351)) (node (lf 1695945) (lf 14966882372) (lf 1695945) (lf 1695945)) (node (lf 1957999) (lf 1062950677867495480) (lf 1957999) (lf 1957999))) (node (node (lf 12013707411) (lf 1135014320024813612) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1080977172481310798) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 729173) (lf 1044916486806503436) (lf 729173) (lf 729173)) (node (lf 136905641205973) (lf 93469628776486) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 417827) (lf 1117015863829921888) (lf 417827) (lf 417827)) (node (lf 8523341855) (lf 8855392030659290234956) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 1071944681774759950) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139105067180221) (lf 129754184122416) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6789194545579406164104) (lf 9298077834343338311710) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13893181639) (lf 1071979316256817164) (lf 13893181639) (lf 13893181639)) (node (lf 108807751456828358694338600) (lf 1071957876316946488) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3162411))) (node (node (node (lf 13624500363) (lf 3187075) (lf 13624500363) (lf 13624500363)) (node (lf 3288703017) (lf 7822320301741961707564) (lf 3288703017) (lf 3288703017)) (node (lf 1745107) (lf 792714907404861448) (lf 1745107) (lf 1745107)) (node (lf 9372026984762366017742) (lf 1099009161700474990) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12282224791) (lf 131954483052656) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 1135043457754038392) (lf 136902151184567) (lf 136902151184567)) (node (lf 761883) (lf 6567779557548658819084) (lf 761883) (lf 761883)) (node (lf 16712130743) (lf 6567833617236861780010) (lf 16712130743) (lf 16712130743))) (node (node (lf 10847144904496058220550) (lf 7084306415907579953182) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 35738222010417) (lf 9298167932724164952142) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 93469226991658) (lf 1925315) (lf 1925315)) (node (lf 14093884494345342271550) (lf 107764488110136) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 59926672416811) (lf 9371954882630858309662) (lf 59926672416811) (lf 59926672416811)) (node (lf 15638012041) (lf 122607493185586) (lf 15638012041) (lf 15638012041)) (node (lf 8855486620552901755048) (lf 1099005862360285288) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3227973)))) (node (node (node (node (lf 1597587) (lf 3490133) (lf 1597587) (lf 1597587)) (node (lf 130304007577771) (lf 1080963977402253352) (lf 130304007577771) (lf 130304007577771)) (node (lf 15906480325) (lf 1004403883113906214) (lf 15906480325) (lf 15906480325)) (node (lf 68727060930637) (lf 846768000148668454) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13892706439) (lf 864777994370547742) (lf 13892706439) (lf 13892706439)) (node (lf 1080969475564863656) (lf 9150593961442522431532) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 729111) (lf 6494019600652427411464) (lf 729111) (lf 729111)) (node (lf 16175194289) (lf 7010555471708161441828) (lf 16175194289) (lf 16175194289))) (node (node (lf 156134677889036) (lf 954873085252239432) (lf 156134677889036) (lf 156134677889036)) (node (lf 12819194011) (lf 8855365002464456196160) (lf 12819194011) (lf 12819194011)) (node (lf 1810525) (lf 6936768482219049484300) (lf 1810525) (lf 1810525)) (node (lf 1121531563521933496) (lf 8707746001783609655338) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 31339370061861) (lf 900819991636017182) (lf 31339370061861) (lf 31339370061861)) (node (lf 869299194305052832) (lf 9372081019704308629600) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15906676933) (lf 1062940781457539110) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 134155988795496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 8855446054063609479208) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644899552838074382) (lf 14161428530) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091565) (lf 1044931881311469616) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155209) (lf 864783498371137576) (lf 1155209) (lf 1155209)) (node (lf 1387172460931514418) (lf 1135012671428460608) (lf 1387172460931514418) (lf 1387172460931514418)) (node (lf 2023635) (lf 129751499767816) (lf 2023635) (lf 2023635)) (node (lf 8121131123) (lf 103365099356196) (lf 8121131123) (lf 8121131123))) (node (node (lf 8191210140627843104918) (lf 1135020368882270286) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389107757) (lf 9298276011418640646208) (lf 8389107757) (lf 8389107757)) (node (lf 16980353229) (lf 127552744914956) (lf 16980353229) (lf 16980353229)) (node (lf 2056435) (lf 9002839867066505691184) (lf 2056435) (lf 2056435))) (node (node (lf 101716168335497) (lf 9298023791147809767454) (lf 101716168335497) (lf 101716168335497)) (node (lf 125908377215173) (lf 1004392886252634124) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911015) (lf 1071953478270435376) (lf 16040911015) (lf 16040911015)) (lf 3522845))) (node (node (node (lf 13490004101) (lf 3457393) (lf 13490004101) (lf 13490004101)) (node (lf 4228210727) (lf 1144014372453990444) (lf 4228210727) (lf 4228210727)) (node (lf 15101173961) (lf 16376291444) (lf 15101173961) (lf 15101173961)) (node (lf 8523751535) (lf 1044938478381236284) (lf 8523751535) (lf 8523751535))) (node (node (lf 116558232961156) (lf 107215270101056) (lf 116558232961156) (lf 116558232961156)) (node (lf 1515577) (lf 1008922876978135124) (lf 1515577) (lf 1515577)) (node (lf 8120901705) (lf 738678309214519308) (lf 8120901705) (lf 8120901705)) (node (lf 1135043461982863572) (lf 8560081975002093977638) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1466531) (lf 1135030259721961539) (lf 1466531) (lf 1466531)) (node (lf 106115691372703) (lf 8855446073854818779212) (lf 106115691372703) (lf 106115691372703)) (node (lf 1013431976714764448) (lf 6936741461720796839950) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 139104127525053) (lf 101167015591986) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 8560118009301034123400) (lf 8855364983772758523934) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1646665) (lf 14966587540) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 1044938477575929916) (lf 132506789404841) (lf 132506789404841)) (lf 3244337))) (node (node (node (lf 5167489035) (lf 3391869) (lf 5167489035) (lf 5167489035)) (node (lf 7583703081) (lf 9298059827641410191404) (lf 7583703081) (lf 7583703081)) (node (lf 1744981) (lf 738678308946083848) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341966) (lf 6789149506826970382372) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 153935386165256) (lf 138551552819324) (lf 153935386165256) (lf 153935386165256)) (node (lf 1116998273120780456) (lf 7600959383852160712768) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 614427) (lf 8707601870102859120652) (lf 614427) (lf 614427)) (node (lf 17114783927) (lf 8560081977201117233194) (lf 17114783927) (lf 17114783927))) (node (node (lf 819747502366670982) (lf 8264898036627138740254) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1441187619047702576) (lf 9372081009808703979598) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 8929278100447367282850) (lf 103364831641660) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1148555359906676926) (lf 130854232637496) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 33538124898317) (lf 9298275992726942973982) (lf 33538124898317) (lf 33538124898317)) (node (lf 7181295691) (lf 1310803) (lf 7181295691) (lf 7181295691)) (node (lf 7449976939) (lf 15838904428) (lf 7449976939) (lf 7449976939)) (lf 3424585))))) (node (node (node (node (node (lf 1204357) (lf 3539277) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 7600833269868454576168) (lf 59926672416805) (lf 59926672416805)) (node (lf 1679437) (lf 1004399484933111844) (lf 1679437) (lf 1679437)) (node (lf 16040960235) (lf 792723705108496420) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 3359103) (lf 11610988683) (lf 11610988683)) (node (lf 11216124835161333661736) (lf 9371864818334892130348) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 134704738771093) (lf 10738532360) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129856913457) (lf 6567806592340562624548) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 153937533927432) (lf 954870336271843392) (lf 153937533927432) (lf 153937533927432)) (node (lf 12819341491) (lf 9298059838636526469184) (lf 12819341491) (lf 12819341491)) (node (lf 1810635) (lf 7231871351402665394188) (lf 1810635) (lf 1810635)) (node (lf 66528306077753) (lf 8707664936990316838954) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1384489) (lf 819749700784979998) (lf 1384489) (lf 1384489)) (node (lf 106115691421857) (lf 9150666041026793046100) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047258149) (lf 1310868) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 127555966140476) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 7527136365566029725736) (lf 130304812884139) (lf 130304812884139)) (node (lf 121509793800333) (lf 14161362986) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824868412175078228012) (lf 828755800662409258) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10805698701) (lf 954870333990141982) (lf 10805698701) (lf 10805698701)) (node (lf 4094107699) (lf 9372026947921477763116) (lf 4094107699) (lf 4094107699)) (node (lf 778263) (lf 6936768480020026228744) (lf 778263) (lf 778263)) (node (lf 1990771) (lf 6789203550022498926628) (lf 1990771) (lf 1990771))) (node (node (lf 156136825651212) (lf 1144024269602144328) (lf 156136825651212) (lf 156136825651212)) (node (lf 1126004373065187482) (lf 8855392024062220468288) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 6241820749) (lf 8707664920497642422284) (lf 6241820749) (lf 6241820749)) (node (lf 2056315) (lf 129753781469226) (lf 2056315) (lf 2056315))) (node (node (lf 57727112224777) (lf 1080963976731164702) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630403) (lf 122605479723016) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 882798995385647146) (lf 1892455) (lf 1892455)) (lf 3375385))) (node (node (node (lf 11208351879) (lf 3342691) (lf 11208351879) (lf 11208351879)) (node (lf 8707709976289488437388) (lf 9372062974519473537064) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092016033906830) (lf 950367286131720252) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 846774597218435122) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1319049) (lf 864785690750451747) (lf 1319049) (lf 1319049)) (node (lf 105015777091735) (lf 1144024268729729096) (lf 105015777091735) (lf 105015777091735)) (node (lf 2023623) (lf 738671712144752652) (lf 2023623) (lf 2023623)) (node (lf 8389566565) (lf 129753378816036) (lf 8389566565) (lf 8389566565))) (node (node (lf 15100813471) (lf 1080980471888609364) (lf 15100813471) (lf 15100813471)) (node (lf 16980091053) (lf 8265096218100487585864) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 846758103336058894) (lf 778271) (lf 778271)) (node (lf 14020088513050675347548) (lf 8781496952580097933360) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289445) (lf 9150485867354883948574) (lf 128104984289445) (lf 128104984289445)) (node (lf 8412634141899923931268) (lf 1004399483322499084) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454227529) (lf 1062947378527305778) (lf 62129454227529) (lf 62129454227529)) (lf 3490079))) (node (node (node (lf 1812062219) (lf 3277175) (lf 1812062219) (lf 1812062219)) (node (lf 7449436175) (lf 8265006130714777223212) (lf 7449436175) (lf 7449436175)) (node (lf 1974477) (lf 6272523563778688778248) (lf 1974477) (lf 1974477)) (node (lf 8523735143) (lf 1062957274937262148) (lf 8523735143) (lf 8523735143))) (node (node (lf 1237015) (lf 116560447045667) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 1080987068085960800) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 855771899526365196) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 8707691956389057855526) (lf 8523817079) (lf 8523817079))) (node (node (lf 125905692598437) (lf 1135039060579942512) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325151) (lf 9298276018015710412876) (lf 17114325151) (lf 17114325151)) (node (lf 1990885) (lf 8560136005003482988558) (lf 1990885) (lf 1990885)) (node (lf 9335178535360133824700) (lf 130853829984306) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 11611234443) (lf 8855392005370522796062) (lf 11611234443) (lf 11611234443)) (node (lf 99135754527523827993837576) (lf 129757338566764) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 136904835899561) (lf 12751896638) (lf 136904835899561) (lf 136904835899561)) (lf 3408193)))) (node (node (node (node (lf 1204359) (lf 3457359) (lf 1204359) (lf 1204359)) (node (lf 33538124849165) (lf 9150359772062875484200) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249052438445024641036) (lf 1044957720103157796) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846282987) (lf 1062939682751217700) (lf 16846282987) (lf 16846282987))) (node (node (lf 13758734477) (lf 3473791) (lf 13758734477) (lf 13758734477)) (node (lf 12953460909) (lf 9371873825534146887724) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406084) (lf 6936714436824497684488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662171696) (lf 8560054952304818077732) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 221195) (lf 1080971125838446656) (lf 221195) (lf 221195)) (node (lf 12685041835) (lf 8265060184905422045248) (lf 12685041835) (lf 12685041835)) (node (lf 1826971) (lf 6789167508031340363788) (lf 1826971) (lf 1826971)) (node (lf 13872496542763149099064) (lf 101166478721066) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112241189) (lf 7822194193255813709854) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115557171377) (lf 9372062998708729348180) (lf 106115557171377) (lf 106115557171377)) (node (lf 7852564549) (lf 828752501322219556) (lf 7852564549) (lf 7852564549)) (node (lf 3547567) (lf 129755123646526) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 8855301938875533361192) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 950362887279837232) (lf 1695823) (lf 1695823)) (node (lf 139104127639757) (lf 1062942981286101034) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 11879440521) (lf 1116999920575774750) (lf 11879440521) (lf 11879440521)) (node (lf 7852236851) (lf 900825490804768832) (lf 7852236851) (lf 7852236851)) (node (lf 103367511432038938879508502) (lf 6936804508817045258248) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846332147) (lf 8560118002699601379364) (lf 16846332147) (lf 16846332147))) (node (node (lf 10551960982613777399822) (lf 1080976073842098252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1548349) (lf 8855446067257749012544) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 101164465455116) (lf 761933) (lf 761933)) (node (lf 17114833147) (lf 8707664940288851722288) (lf 17114833147) (lf 17114833147))) (node (node (lf 57728185999369) (lf 7379562407478526738462) (lf 57728185999369) (lf 57728185999369)) (node (lf 55530505183301) (lf 950362884595482632) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449927719) (lf 801737500627714096) (lf 7449927719) (lf 7449927719)) (lf 3490073))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 7449485355) (lf 918834391085056044) (lf 7449485355) (lf 7449485355)) (node (lf 1695949) (lf 14161510460) (lf 1695949) (lf 1695949)) (node (lf 9298240007368015970476) (lf 846777895753318456) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10109185075051814371347) (lf 1008913530458210348) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 135802505322663) (lf 1135019268498227276) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510288981) (lf 828743704692326412) (lf 6510288981) (lf 6510288981)) (node (lf 139104664576213) (lf 6789167522324991524902) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 303139) (lf 1080987063388209187) (lf 303139) (lf 303139)) (node (lf 4362592287) (lf 7822347340931912024140) (lf 4362592287) (lf 4362592287)) (node (lf 1826975) (lf 765699907113009166) (lf 1826975) (lf 1826975)) (node (lf 14020088509751603462204) (lf 107763951239216) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 101716705222793) (lf 8265060166213724373022) (lf 101716705222793) (lf 101716705222793)) (node (lf 5302198343) (lf 1004407179904008204) (lf 5302198343) (lf 5302198343)) (node (lf 66527500509225) (lf 855785094202769464) (lf 66527500509225) (lf 66527500509225)) (lf 3309861))) (node (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 7449600015) (lf 9371810775139363586092) (lf 7449600015) (lf 7449600015)) (node (lf 1974497) (lf 76974940848136) (lf 1974497) (lf 1974497)) (node (lf 132507192090831) (lf 15570567272) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10671546515) (lf 131953610063907) (lf 10671546515) (lf 10671546515)) (node (lf 8120705081) (lf 1117024661198012528) (lf 8120705081) (lf 8120705081)) (node (lf 1117015867454554312) (lf 10738565132) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 16712130803) (lf 103365233573926) (lf 16712130803) (lf 16712130803))) (node (node (lf 1026913085091496068) (lf 1144052856904466556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 35738356260921) (lf 9298113889528636407886) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990887) (lf 130851414065166) (lf 1990887) (lf 1990887)) (node (lf 14093884496544902529118) (lf 103366441533496) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 26941055131685) (lf 8855446048566051340318) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147913) (lf 116010289201200) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 13154549828) (lf 136904835670185) (lf 136904835670185)) (lf 3547567)))) (node (node (node (node (lf 1335435) (lf 3391829) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 900819992307105832) (lf 97318390292645) (lf 97318390292645)) (node (lf 130305886871749) (lf 14161313828) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 792724804620124198) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 107214598815774) (lf 10671480971) (lf 10671480971)) (node (lf 132504104607913) (lf 9298113870836938735660) (lf 132504104607913) (lf 132504104607913)) (node (lf 9003002017000365523092) (lf 6789149491433807593480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192107185) (lf 6567833613938326896676) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1269907) (lf 1144021520621748288) (lf 1269907) (lf 1269907)) (node (lf 16845873323) (lf 9371864829330008408128) (lf 16845873323) (lf 16845873323)) (node (lf 2056395) (lf 8707628891700623392780) (lf 2056395) (lf 2056395)) (node (lf 136905641238713) (lf 8781496949281563050026) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338833174537) (lf 9297933719155262193694) (lf 31338833174537) (lf 31338833174537)) (node (lf 7121298999747529801888) (lf 9372026976508780085344) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15638241477) (lf 1098968478964940836) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 130855037943876) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884133) (lf 7822338313941447966760) (lf 130304812884133) (lf 130304812884133)) (node (lf 12322848423038629232654) (lf 14161412144) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057823949) (lf 828759099197292592) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1450127) (lf 774711505823563816) (lf 1450127) (lf 1450127)) (node (lf 7852204069) (lf 1008911881861857344) (lf 7852204069) (lf 7852204069)) (node (lf 2023641) (lf 8560136001704948105224) (lf 2023641) (lf 2023641)) (node (lf 9224480056519836713138) (lf 7231970443788607258660) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282383) (lf 954876383787122766) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362575917) (lf 9150666030031676768320) (lf 4362575917) (lf 4362575917)) (node (lf 16980386013) (lf 104463000387596) (lf 16980386013) (lf 16980386013)) (node (lf 17114816755) (lf 7010591507102250238000) (lf 17114816755) (lf 17114816755))) (node (node (lf 128104447402149) (lf 8265006123018195828766) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 116009215295500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638257831) (lf 882802293920530480) (lf 15638257831) (lf 15638257831)) (lf 3440925))) (node (node (node (lf 11342520455) (lf 3285391) (lf 11342520455) (lf 11342520455)) (node (lf 4228259855) (lf 1080963977670688812) (lf 4228259855) (lf 4228259855)) (node (lf 16175079631) (lf 15571083368) (lf 16175079631) (lf 16175079631)) (node (lf 62129856929871) (lf 1098979474886524984) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 105565330604067) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 1117005969500340302) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288969) (lf 1062930885316018188) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461525) (lf 6789194543922755797030) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 12953575607) (lf 9150539935839179931724) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 10738581518) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 139104664527069) (lf 130853695766576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8560118009301034123428) (lf 9371864810638310735902) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15503794375) (lf 14161117196) (lf 15503794375) (lf 15503794375)) (node (lf 108807751488355205487591464) (lf 1098979474081218616) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3309867))) (node (node (node (lf 7453250302387237781643) (lf 3195259) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4362477613) (lf 8265042159511796252716) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 855765302188163080) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374758) (lf 15973220462) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 12282159239) (lf 136351656992888) (lf 12282159239) (lf 12282159239)) (node (lf 136901614297257) (lf 1144050657008795768) (lf 136901614297257) (lf 136901614297257)) (node (lf 680011) (lf 6789140486433576091660) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 6789194546121779052586) (lf 17114783987) (lf 17114783987))) (node (node (lf 100616656707719) (lf 7379454321087469649950) (lf 100616656707719) (lf 100616656707719)) (node (lf 11806208975238779568176) (lf 9371954909019137376334) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925283) (lf 96767761874992) (lf 1925283) (lf 1925283)) (node (lf 115457101795695841518534718) (lf 127555697705016) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 33538124898341) (lf 9150666011339979096094) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 122607895838776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 15570468968) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3293509)))) (node (node (node (node (lf 7158066364012550996100) (lf 3539285) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 1116992774421282856) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758931085) (lf 14966636582) (lf 13758931085) (lf 13758931085)) (node (lf 68727060930605) (lf 1062940782262845478) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892837519) (lf 878307491057238046) (lf 13892837519) (lf 13892837519)) (node (lf 1466419) (lf 9298167914032467279916) (lf 1466419) (lf 1466419)) (node (lf 680007) (lf 6789167505832317108232) (lf 680007) (lf 680007)) (node (lf 16175177961) (lf 8560081973902582349860) (lf 16175177961) (lf 16175177961))) (node (node (lf 156136825372684) (lf 1008916280780783688) (lf 156136825372684) (lf 156136825372684)) (node (lf 16845889707) (lf 9150512907644345892928) (lf 16845889707) (lf 16845889707)) (node (lf 6510321749) (lf 7231916387398939181068) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521802424) (lf 107763548586026) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 26940786647049) (lf 918834390145531934) (lf 26940786647049) (lf 26940786647049)) (node (lf 869299194036617376) (lf 9298276037806919712880) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15906676901) (lf 11141283878) (lf 15906676901) (lf 15906676901)) (node (lf 3293453) (lf 130857722298476) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 9150593959243499175976) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040714443) (lf 14966734898) (lf 16040714443) (lf 16040714443)) (node (lf 132507057627309) (lf 1062946279820984368) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11879587981) (lf 1080956280485314600) (lf 11879587981) (lf 11879587981)) (node (lf 1387172460931514404) (lf 1144019870683217984) (lf 1387172460931514404) (lf 1387172460931514404)) (node (lf 1728663) (lf 130851011411976) (lf 1728663) (lf 1728663)) (node (lf 8389566579) (lf 104464611000356) (lf 8389566579) (lf 8389566579))) (node (node (lf 8191210140627843104910) (lf 1144027568137027662) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1024061) (lf 9372062987713613070400) (lf 1024061) (lf 1024061)) (node (lf 1135030266232471756) (lf 8781713105571002810380) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2056427) (lf 101166881374256) (lf 2056427) (lf 2056427))) (node (node (lf 128105521160359) (lf 9371810767442782191646) (lf 128105521160359) (lf 128105521160359)) (node (lf 117111478853765) (lf 950350790235832332) (lf 117111478853765) (lf 117111478853765)) (node (lf 16577781927) (lf 1098975076034707504) (lf 16577781927) (lf 16577781927)) (lf 3359007))) (node (node (node (lf 13490266249) (lf 3482023) (lf 13490266249) (lf 13490266249)) (node (lf 2886000655) (lf 7379562415175108132908) (lf 2886000655) (lf 2886000655)) (node (lf 16174915785) (lf 16376389748) (lf 16174915785) (lf 16174915785)) (node (lf 7584211023) (lf 1062952876890751036) (lf 7584211023) (lf 7584211023))) (node (node (lf 14228299922) (lf 109964250497096) (lf 14228299922) (lf 14228299922)) (node (lf 4362543145) (lf 1080980471016194132) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 747685508469276684) (lf 729161) (lf 729161)) (node (lf 1117027414004498644) (lf 96768163708966) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1351717) (lf 1135030264486920288) (lf 1351717) (lf 1351717)) (node (lf 140200686117047) (lf 9298167931624653324364) (lf 140200686117047) (lf 140200686117047)) (node (lf 843877) (lf 93468018163726) (lf 843877) (lf 843877)) (node (lf 1139548161054703836) (lf 103366038880306) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8560118009301034107016) (lf 9150512888952648220702) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 57729259986953) (lf 116009483796516) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835915977) (lf 1071960075340202044) (lf 136904835915977) (lf 136904835915977)) (lf 3391797))) (node (node (node (lf 3020005381) (lf 3416479) (lf 3020005381) (lf 3020005381)) (node (lf 7583834161) (lf 9371846803936382615596) (lf 7583834161) (lf 7583834161)) (node (lf 102762974726248130400632900) (lf 747685508200841224) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144045712696983758) (lf 6936723459416915230756) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 153937533648904) (lf 139651064447102) (lf 153937533648904) (lf 153937533648904)) (node (lf 136352328261814) (lf 7822320312737077985344) (lf 136352328261814) (lf 136352328261814)) (node (lf 1007643) (lf 9002749775282748817420) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 8707655929791062081578) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035927981128999074) (lf 8855193846986918133790) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1441187619047669808) (lf 8855446078252865290324) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1876069) (lf 107762878152772) (lf 1876069) (lf 1876069)) (node (lf 1148553160883421374) (lf 134152767569976) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 59927477723179) (lf 9372062969021915398174) (lf 59927477723179) (lf 59927477723179)) (node (lf 13893214411) (lf 1826976) (lf 13893214411) (lf 13893214411)) (node (lf 7315742795) (lf 15973122158) (lf 7315742795) (lf 7315742795)) (lf 3457353))))))
set_option maxRecDepth 524288 in
private def p35008 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e439b86b68f8f1f1c86c837ca1f3153439d83670f0143de23a85390925394623a849287770eec2474e3b9ca20dd471d50f5853a38da879c27f070143c623a848ea1df20e441b50dd89b643742ab50ed820243ae09090e9a0e61ea2873c10b01d6417c0964fc99f920402872c5370ec541fe2f2907ea1c712742ab50e184fe0dfa84bd0972122284a843c471210d434633686710af9424e2a29092a17f222441750a98a9e0d7407a813ca127155c41788890f7e221c84950958a624252852c549217d426e26a84712135425e8688a05066642944b890d1140a42a484b8a08a1bf3ee486ec37b21b720dc86cc8390fd5434e27685eb0e45434685289712152282435c90d121a6282c2a49089210a0cfc50850d7905e43564448886a1a742a484f8a08a1a342a450486b902964284505509f8a5611c435c909ea19f1cd4866c53d0c761d92852d0c12152282435c90a4a1970ce483050c1a182153c7dd80f5140543264178fb8a1830d8c50150a98da628448548a0b0e52151435c833f218143161aa812ca183148c86050a98da6284435c90a9218a2812863c36301ea3eea862c33f0a62418443e887f0fce431284ac35321294316170835106f542a619f85310a921ca485f814912e2042c85450c38e5242a609090a90f7543063a5887d10fe20c42a950bf89ce42f6299855ca1771dc444388890fca0dea85cc65d0ee542de2a49088a16b09fc1be50b390fe21f2858c5d9090542be4408819090542b64188fb8a1572074854c83911061d2a842c52b08e2042c84284d509050fae1f590a7902e21fc3fd481990de206284bc353212d428629590a0a14b14ac85090a3828e282a850c471213f133c24185d91f7142762a2872920c21dc443e887f1115426e24181012133205c43f87a8a12f151429584710d72042c09087b50f6e21fc43787c1103204b424e8482a12b1514394906110fa21fc3e0888b212704b42568770a1231cec378854d0ef60d94501508f8e761bc4846c54d06b61dea845c81710fe1f02844c4eb20e1421e2419085903221bc3db8120a10716c43bc50818e96155c7e7cfcf10f941fe378854d0bb615f439c866d0ef141f635c874aa0f71b2c368857ca0f320e43e350778dea1c7a83acfd1024141ce43f87b4a0e314dc2ae506f89921c7a836c70b20d720dc41c8870a0d30dec833c7bf20cb22243f250638a9a1bc43bd50618e521d2a82fc12120bb1efc82dc8890f6541662db8180a0af139c38f5055879e0f920b1c02b02c5414e17784e10209414603586528b8317042df84caa09f184c33b50318e76408637e877a8e4b05642e0902085fb056417e82cb0996170481842fd82b205fc17e86f30e49413601a8090a09721c4824c8390f5d411e2d0848d0dc541162c985f2a08716542f950418b2619323c7c23b0f1d215642a87cca03b16dc80e503f8eb2166c328503d89da132a7f7c5bd0c263fbc0c2503b8b6e06ec80450398b6219da81bc533092540d637a903389da17bc390503180960602817c06f03d51e3e01a80910f1e0d2a20cc51b1f5a1064048502d82ba1ac415247f7905a1fda815c41b0856146a814c7590695409e06a9025806a036a811c5950be9408602581828e4b17042654611807a184238ec71d096e1c9280fc119022e007a80ec04703091e6e43c879aa0370d7c33b50198ae619da80bc04703d615b40c25015822e0c9a809c59f0c953ea62d486870ba11ec643288528f1f1d743aa8fac87970e9421483ca884b055c7d44417884a105c28d47698f1e1ec23b0c7610a121da2808c3a50795403e02584caa01b16c42fa500b82ae00dc11a8168a013011c0c0485590f21f6a3c5c78b10a91f4e43a87d2a00f055c01f85a502dd40162c483a30052102c1dc86c90c4d21464288624908f15843c58846a0071924800c6090c16146a0bdc57d003e05ec2be801f0dfe3ffe07b82d89ffb055c2d186b102e2001c1524ffb8d621b6a7f8c1b102ae3fe40b685630aca3fc27fcc003000a06042b681ea8fab18340f547998faa1e627fbc3a5007e16941e34ff5874a00fc2d283c88fab21d43ea4ff38c1a19327f8c1811fdf00340f54fed89720b623cfc82d0f3d3fae43287f49083055c01f85a502d91e163c288410ac13fa603786538c2607aa327c64f0aca194a7f3c8890f7d3f962ce875e9fc712bc3e1886f10453f8635886de938b3e747d086831f4525de0ee81d50b3217c22fdc5fb12ee271c2e589c49fbf217c3ff45fb8bf626042e4897e8bf717342e789f68bf317ec2b185f8992306540c48c909fbb1524275855c9fb7184c33c4fd98e7e1cf42be41138226007a308c3a5091a16841e5460f8c22183c28d45d99062175e43f88168abf17642af85d69faf14ac2408fd5823e206443787b69fa7149408f85551fa31ed47e7c87f1061204619982e306ed103e1fd840e8f1b1e3440844a7895a129c3b84fcd8e761df27e5c7350ecd19f664a8ca5033232aa33dc67d0ada19ea7e4c7bf11121e9a7e3c7711f8b1f1c41c8890864b185428d4323864a14641914fc381de04440a14fc18b2a17c27dfc62f0c8215f27dec6310c8615f27ddc11502793ee62a084cf0a3e155a7dbc2e115753ed62a08fb389b615627d8c5211f5f15042a9c4db0aa53eb6034806d0a353eae2bb85651f5300ec0b84fa781aa0a927d2c14f02c5) (ReplayFast.packedGroup 6 0xd3c502c54720d1280e5028a0d20b2283c17180a10a9245944b88a032062284c1a983051ee128365018365141a284a8b4c6e70e520d4462951678e1642f685e887ca2cb02840a382d2a2c342cc3f34a0b9406282c8b051598a62424487481009fd31cec1b281151fd2281a505c0a105a6282c0a4897101d6416450786e722b245945084fc78a8a3f1a8b2c2e90d8642728acca0b01420b4c0a489710a6e1cd43b1835522b14276270909ca2b31ae40759059141e1384373854521862224434914585d21c2a89cc4e10a6211c43608483217745143854c538a8a42ea506d059141e1b9c2a28a03069a0d8c4b884e105de03ac86188890f4e0402505d059141e281437382e31416284429886c3219621f443f886b09c21c2a505ca050666282c50283511f01282e39a80a10a6e416450782e30dce1514501834d06c645644b887e50fd2222443790c310da127489c48118d721d8a050c2d31406204405083871416314c5094a0b8142282c4089059141e0d1450640a19022280c0508a1321030d7c629c54d2061028682c8a0f14160284506ca1114131ca445b4a078a9e03d408a8142916f0cfc36190808143282c82c8a0f09b215042928557106e20e443880a10e6a2044501835720b2283c3738a0b09b222dc1aa89710a9e03d408a8143065201bc0f5860d05d21c2c83686b9141214ec3b340a19022280c1ab8c5320b2283c505854109b214942ab882f1112221c505854120b2283c3738775106e20e4438866b0cba281c5069165014225c28b2d059141e1b9c505854101d6430a050c8110e6a280c1ab8a0b20b2283c26c88b701ea04540a1832901420ba40f5870b0c521ae43b0516387fe146a8b0ca1322bb15348634811940645742a688112061457e367857ca0db13647dc86c520d945765098a0506a241645078a0b0a8228148add12f106e20e43f5915985c64556199837a9023280c4088365142520461a68a0306c62042861c7bf110e04b427f8770902325c482c8a0f0dce282c50285410a4a44bc08590e3105e22243df8887025e1dd412d8810903b14a440e509d8202412c38547b58a561b1484342d38f6a42745019059141e44544b8810b22aa284429882d3065e1b0c88490c3142544261ab8549206142f643f886a85a71ed42a491091412138c85e42d185a213241695109940644544b880eb22aa2844298909d06ae416450786c12212426a8abc7bb1072220a40ec7290dce11c426986c110394556501911512e242741ab87b50a9241c429b834509c643141cd8a090d720b748a9c52b01d6426a7e3cfc70259453637e91338a9a44ca3daca0b20b2283c26c85410a4a155c418887f0f6a280c88a8971021645348488a10a2a314242858326a29f11c43608482a29b282c84e8541140644544b880eb068a0d5c887910985ba0e6a863c3652061430629884e10d82421a84eca052182152484e90c712e2442450484e30ab9419e096906706fd4426075810b20b2283c17784e10a56040484d87a90d7221fc3da91090241431e8608549218e280a8a5c5c90c3a39aa8a4d06506f943065029059141e282c2a0912f105e22243df90c112e2042c075834f025944562a790c6a13b14745029059141e445484e85330a6e25c45048a110216134c3608339210d445682c8a0f14161504502912f106621bc3d584d905de040407380eb222a25c28a3c333024144562819115140520762418817103a21fc41c886b1116220c384876f0d061d1a8a2c5d710d5450e14d83a0a13b280c07a854f20b2283c285851d0a6614dc854813d14122844502834d06d20ce43608a130dce4272840c54109b2148c840514190d61c2a858c4710a3e3ee436290b0a27f4354434482191122084257513d8dee1bec2be513ba1b60dfa89cc7630d721c2a705c2ad1c151fb63f787eca26f223c407c85f101d44d6360909aa2671cbc3bd5131868a0e72897c4d90a4a155a896c61d0b923e627f4cfe9065144ae2a783671f7544a626e85c90e19444e2a283552171428e2db85f4a12f12a41f45059a146425c82c9112a20f1794891857ca18b0d148835091867e048282cd0911426151482c89711f6603ac085909114261514862512787d212ac07f50c5905e22243df90c4a24b12e488e51238c521ccc3af51218b3205aa82dc12120b6221a88ec54f2239155626b8554a23f130c264911d86b23eea249c53b0925438e3f287eb111220e43df883721c604b288dc3530a8a197413f837d0fca22243df8887025a12b43ba503788ea40da88cc55301d620ec09687c98fde1f2282cca030a9e425c851871d116e1bd407a811506c6050c16c809b20b1444e50584eb2225445e1a58e62a22b0d8c7dd51138e3e1bd4501511185723aaa851d0a305ea280a887c52509b6154c080910d9066442e43787aaa20b18747d051018de61bbc2be50a3940a0b748488a130a8a428c4b88353021603ac1999069a0d204b2851d101220a428a1f6c3ed099544261978339142214dc883c7350ec5441650282dd2122284c881c33321bb0d4486e5101940a424450990c112e20d4c16e810b0a8a03ac09687bf11121f941bd833914220cbc417909717fe422439a8763141614742a95065a0ca221a86ec5450a4a437287fc54d06c204f428c877aa17f42fc3df50fd8e721cdc2be50fb806a036c00a8090a1b3)) (q (ReplayFast.packedGroup 6 0x14c42a08557106221fc43e91968f5f42bc3a547aba14e0f8a247c5410aa620dc419883910de21c43d59188820b11d402984e105e2467c25684a9020a1eb43d7885f10721ffc43883e70e1e0eac35c848ea34718747c451a1812e026c00f514f89c214c48a7518989c20bc402985cf2311421e298833f210d46662a08556986730cc8cc519f89c20bc42e7870d10e220e43d780fca33b0d547e3519b820a412c3865199814229ac27082f105a629b48ca8a6ea32f0cfc3a551958dce1ca4298833f0d86459c3a551918a8e4642890c1572241464e39987310af91ff643787fca17318d485c47bd8fde1ef28c4d189020942e6314857c910f22242a288870ee1424e2a49070a0d741ac38650218a8a42e27d9d093093a280e24d8fc68f7f153c1b490208607023400f42ed88e21202169c0a10e6a0b4c08582ed0f7e0c0c237846b08ca0b7c501827b01d63ecc1a69063150e29fc199852f218f137c8764fb381d62a0e08590669407028416f810b06a646542a38a830a5e0ccc87343bd891e0eec1de864c89d30ccc8bf83808607464c05087bf05d60b4c17685370a92042c5019197233213a42fc8fb314f62aac55185cd218e0c0c14e8f389f67464c17682d30a6e1efc0858a03232e46642748549053a3eca8ccc5490142157406580c708d617e47d98a7b1546014c2e68caa9f6717e405082eb1f662a9c53c90c70b9e0c0c79c519784f60282501c0a105d60d4c5019195850a03ac8334a0394062a8a8c9c46f05d94646075812ca31f14ac8c6c6c52135462e295909aa0cf151c8335189895a1c328c2d0730fcd4226303913c9f67172c7a847bf85da0b4c05080eb08d611bc1728a5f14d2137c2e687bf151204023dfc46b08b2297c531805322f10bb6169810b0e6a02841769089230a0bac07591890f7e22243d387b30202133426f84d514ee2a44369853b07762a042978fb2a313042c2a3812d14aa0d4c8c3d15d1541124e2738492a30b0284169908909b60ccc16f85252303042c8b8c0eb21d945be35c86d3152245562959086a1871bc438f508985a6151c0508a670a4a03ac26d8553106621bc3d582e5020125c6157812085db25c41768a0b8a9a431c52a42ed81420b4c5058971153a0bb48448aa094070d4c37382ed0a8e03ac2708a03218542261a9810b066603ac5024787800220b43c3497192e24224555854d218e2962844c52505a6282c085854701420d4c8719088a233149408590f58a8e4462844c2df22a9194e0ad8652a0b303ac080497185a6282c05082ed069e25c27d9c53b0ec60cbc0904f4b986629ba654c2e70e1930ce2a690c71495282e5338a6b05a613642a380a101d60bc47d942d38142282c169898905be11bc22c846b132626344c583cf00a6137c2e680fd07d22a267ef87ac85a70b4c083c549020d2026444880885a70b4c05082df05a6051c88a830308de028413d90f4942315143738a108fab056c3ea42d38a920b4c5358107828e422207ec107093a03f2169c54901420b4c544916f14dd2a2654482d305e213842a486e70e1a21c441c87af0202039c0a38fba9513172c2e78a6908d2297a508c65d0d221dd486a885894170284508832f141626244c885410a4a0b7c26d8553106e20cc41c886f0fd61eac1c08107050a014c4c9846d1315283e38d90d920fd282e5089171141e04542a787350142282c467918120c62a8452a8a07222a03d437a809f013602cc0568a8904f60d443358ca918663d2c029867b20b213b453b518389fe13cc090518186c62952505c0a1141e0b7c1978a0aa2ff04048bed10b0fd1124e23a8492a2e328448b880f5222a0d8c5038a0f065e028416f9177119a0c14059827b1e6e0d4455086fd21f20b642de9008a2f711c426986c50a56120a1ddc475077545e61e783e8a063153c1b19030a2ef0b7c505c5410a4a282c2a95175907645ce3f68380a2e32844507832f0142295452c854105be45c28adc54122b545c68978a0b906e20e43f58a0a92e309ec4b84a0f8a9e283c1b3916fa062292a507c0a1141e29ba42ec85f10b941be25c906ea2db14f431d875ea2d7146c3af91230c7610128b2c6f30bb61c6a89dc53d0ebd416626585bb0cfe0f6c30785eb0eb61c6a508ca110a9a4164863898692e315044b85059a0b21cd41b38115064e05747f4913b0e6a418c52c513b8e6a0d9c831830301420bb408a827b1cb215343bd8f3f099202cc0a150598e6a04541b3832702ba3fa45254fb382021eac43788331f653fa637e8fe921f12846508899914ba284e1b18a07016a4452508c0a10a8a284450989910a4a0bac2a9883710721fac7fcc27b06a20dfa249c6d309253b6e1998e62942741645098735022a0ca4193815d140e0a847fc806f222a028405980ad03d615940b5827b06a232a476d818d1d393fe603780471ff240242b8801e9427295405082eb0142151413d8351142541661b1905914a941a626a8100a0b3028416f834d0a8a028413d8a13a2763eca508c0a11312283e1728a0e8cfb3b740d7867c941f0b4c5258a070126299c2a2809f14c619ac7d9910f105e12ac25688891012221c21e84fb0edd282e13d8380940722243f288690f4e0dfc38681ad020925c689d912e85a70d8c52540a181420b4c501814912e2042c0759059141e1384505834514220ba48ac4a0d81d6) (q (ReplayFast.packedGroup 6 0x119453083fb14da187432f91b1886a1a2c8d7c78d10c146b6415846f08ca29841f390b70c9e29a485b883714d9299e077801e94971b9c4c4c7290ee120ae1f391a314ce20ac4c483e7149546ae8c1874a90573ed44178fe7021620aa8d4c61d0d1d468e0758a4b1311131e27685ef098e0fda8cec04f01fd45062d083c69497445452546e38cbe10ea36ec6e30ace1b72897c4d50d8214a4241909b0bae12b48a048559f4a2154143510f87f610da886d1990bb2120a853d0a707c9439e2de8184904f183c33c43e787ce29ac174882690df281c0a64827816a0f9c53584e110de051c232846b08de11644c48a6114be29a4531810b01d60fec1e7882702021e9c7f38809025a10d41a686550cb629bc871c72f0ef9209e5348a6114da193c30e80951ad91e1e3c38826a197464483c8891215f19743ba44af8e0a12ba84ac6fd0ef542462cb83c6a1071a0c21a50179062175c8bd4fff89c2453c84c80fe82ef05dc7ff4fef80d60242619cc330e113f5e373872923393d2e35c8496992300fc2d28170986712a41f148c78cbe10d243bc3fb086915868398844898f131c39043e78ac20f9c4638a670a661194235846f14c229a443b88c90da629b4327834b067e468a464c4e70e3a43c472885e710e9231e2a8886f829a02d443748798e420eac2e283e290ef0f9c17b8a4a90eb00f41e347838cba1dba355c6d30e410fa61f480848ac3299429584d508e21c0c46488c70f06298443a919914ce051c235846f08b2262452f8a6914c6151c08580eb075a0f3c1fd82ed102a206c404882310423f7c21a86ab07c6171c2b0487594c2299429584d507ce20c42eb82ed09060eb435c8a5f206a292a415c12d06aa3d2a3c1c0b508ca21d232cc4150a35195e32d84348ac3196432d8657105615821f4c7830f390f9e1698a6d0a620f9c61984e7014221dc52f805309be21e422d846f14c6299c1e78faf1066292c3fe910b0dea0fa42e2872305ba03f243fc5330ab921e643c82d3014229b4298887714be014c5348c9110fd3f4e8868fb490f321dc52f80a100a60b4c53685311fa611bc43c4fd3818e21dc52f80a100a60b4c536853114d242bc648c46510f321e4533910b10663eba444c3c121e121de1698a6d10ee11b42308a6910ff420c530487985ca03f243bc0b508d621d60a6886f940e292a436c0f1003d0ef623a83bc89d30b8427448678a82443a432c54721cd218e2a090e290bf11c47eb48578a823f4a427c33921292116298909082c716440b148438a62432a41fc541225d20f60ad90169073056c7f747ef83263242097c547025d15662a0855883cb054c0f243b587460ed21dbc3a3076d0ee61d183b8886f150c21b448388e2120a23fc47108fd1dc62a287708267151c099412b8a8e04aa098c54702611dce2a287728edf15143b747778a8a1dda21ec543087910ee2a1843a886b150c21a44398a8610e23f0c7ef0fc11eee41c87ba8f0721943c1479390ca1e4a396c8790e59209643c88248fe721e43f947cd90f21f32402c85f10091e8e43787a2819f21bc067482d90de21b23d2c87f0f491e2643f8788900721fc40147df90fe1f7a411c88910451f6644487d88fc71f8c42747f98fc61fe23cac82d0f2920ae42b882a905321d4414472d90ee1cb2376c8630dd920ae43386ec8ac3210c2b04829907a1582413c8450ac1209641f85608a0320ac2804823904e14023d2c8290a0112be41284ae8f47208c25740cf8f4a033a3c4c7a3019d00063c480008f071e0c000417582a205d22aac5410aa904b62a3812ca34f1ac406b82c305490eee272853907751dd62a287748ff715343fd50718a9a41c280ec159203940be0ad902ea06b0bdc81a500982b24022828c15b20a13f862d18fe0a34b16f47ed4fcd8a9a3f320b8c15702e105be0ab816e878b0e941e243c9874a0f2235bc4790d6d05ae0ab816a82db055c0b6416982ae05a20c1c159030506160ac81848abb15242ae418182b206020bfc15902fd05f60ac817c892f11d424b449188ea124224ac475092910161d48404878f0e941e343db874e0f6a0f5c15b03d5111e2a584468f0315343c047798a9a1de23bec54d0ef90a960ae82a49f4f05747d341418a9e050209dc54f02753eee2a78fba827b153c09e413f8a9e04fa3bdc54d0ef51dfe2a6877e940f0d8c50350638e5e418a8cfc35f2299436637b90d8a077056481d4ff1842e3fc27e1c54f1f85441e38f871d22ca1bbc88351978cbe3d5a0a1c54f028546261a6919087af0f5c26550af94c2193c30e8cbca107193c41bc61d1ce5205e27685eb0e351ffe89f870a8ff71bec84147f58e5e1efa082c5cf02091ec62a583d509951ebe1b180f505a9155e36487ae87cf0f9c23582d314ca299c2678a6d0a6215042ab883110fe205c23888370905154e3d887f4890311c424043e794ca11c461982d314da14c452f84d107ce13ac53385410aa620c443f881709031b2424143e794ca297c268847118660b4c536853101421ffc02983e714d217343fd887f102e12041d6846514c11fee3fd87a9224d421e25583e887cf118c1f383ad14c10f9e02984d108e2120440b887f0ff61ea407e80ff05ba12ac52583e70dea1714391487d8d92421a3d7c4710a620cfc3d748378d9229b23ffcf4b05a629b452f86c905a629b43948a6709a2) (ReplayFast.packedGroup 6 0x14ac85191ed2331428e52b82f50a56264c07590a30d72462484d9285852a4942936d2010875461e0b983e724da461a940c6c10e1549b691d926d25022a7c52d928521622aa2942c2f50dea434c53e81450536265c943810b01d646241a686b9025a1c743e185ed25094a1e29589970536042c075918907321ae4197871d024217b43db92858142442c02980fea5070a6c1cc5281a476476a936d1db1549461e91d926d230e47d68ae8aaca30f47d48c3526da4da0f9a93fc5b703094626085852b0906455440a832f1fce46241cc526da4fe49b21aec29b06b949fe8478a5c86bb03ac2958fb92232219c418834d05ba41cc1ae527d81d6042c7eb417387ce052c0b9527b8dce49e61aa90caa4971cbc1a2835b2496431293bc2a30dc1496e275907785ea41da8f9c4d114bd120629b8480a11704b48458482890313ac92d417387ce48ec2408173152247cc54a8a53233e2a643738525233220cc4168735068a0d5c934898f022a0c9c15082e901be1c342e580a105e63762934d19f14da2a6292bc2e910cd47ce8478a9914a60bd437a8735068a0d5c8f980f5022a281c16a8329205e0a8430980df0cba37fa8f9ca9114da263a8b7c6e7239105ce1f3814507ce12048b7919f02e648ec8f9852b1f7220c483985d7090645ec4ca80eb24320ad443351f393222a7492b8aa0a2df05cc8b7483d80de20f28b7ca550fb33ee441885d722f62962346c35707310d76934921884e3164c3b0417387ce1204295923b0d1a467c17a86f522de0d7407a82d902e647b47dc8aa123e6120c40a87d90e6a0d1408a8a0707320ca4049827303c2197413851f381ea0bd437a835d24ee0b628f6c52b1062175c8f680f505ea1bd41ae91f305b149de35c91f38e3a0d741a28a0720760e628b7c3e70d1a0bd4295868123e6264408580eb21461ae48b7909b065e0b94050926f86ae49ba851c6f505ea428a8f9c52b1f7220c42eb84830dea0f9c17a86810d72428e38e871f097213b41a283570ec20e6416c8593052a428a346c14514aa261c7dc88310bae14ac8f6810b1f7220d442e883120e620bc7f3852b01d64464433921902560d3416e832f0e3a0e643b085c504e61864137868c890348ec24091f3152e2a4454a8531233220cc416910b0d86473a8f9d277153e2a748f986c110d61ea48e752779f7220c42eb91f322f62aa2935c5a91051120693583e7090249d60a2898e890349ac91d83e709022a7c84791db154112061f38fb5106205142eb8481132d49ae91d926b24e72a5c0858a9124e33ed42b08830a4df0a541cc526b821649ac075852b02163ed4433883120e6175c09082b50905404e3069012a4db29547da88310bae296c8a78a58a4d721f454f5269865e0e62933cfd11f6949968eb843aa0db1b9c174906ca4c701ac0f552618752146a8a2c6c32289497e17982970731497604a812aa4b71cbc37890630ef20e2c1c390c30e461d9436886cb0b62491a92cc4c90285495e37380eb2381495630a81eaa4a7185403a81eaa4a30b94050524f806e05c2926c6e70e1517a62b281ea8bc7178c2f4857ca4971d942cd913321121df2924c59b0dbd491e303857ca48b1cec193470f85e2172c38752438bde1c8a3c1c7290f0547d68fa8fb8a48305b40018180a47f067c79f523d81d605144c3523b89aa136c54852398ff21f4291bc59d078d20461978810a46b042c096523387b6132a918c6dd245f1b24916c33f1bc148ae8ff812aa45316547e092278ade1b6a912c5a10789488e90c92219fa2466290fd0ef2331487635786daa43720c48d5d073216646aa90cc10b0241485e1fd8822879300e42d083c8a42b0f3c43b52138a3e133c1d6882a813b027400f5211808e061272ac7071ca9483e8f2876690a320a4428520da17e4662905c72f24131bc43bc520785461ada902c5e70af91b8e1e786e2a40716948085201901e20d28ffc4ab086d47f6303864c90ff138c43f51fba0e6047a8fcc5351fb947de4198fb4a3eb20c48f9c5d7090147c62f6871ca3df0eb429383eb87d60bb285dd0bb090547b635c8482a3d700e41e351e9886a44dc3b751e7899204f21f2c7fd07c912062948480a3cb145c21651e38bde179c1e351e18e6a1d7a8e5c7290dce472a8efc36723b1477600780daa3b71ca42ab51d98e761dea8ebc80f0f8947568c9851aa3a71cd428d50b189b642c28e8c7290edd473e1748101239b12b438551cb8cb61dba84cd09901f9471e40490d5238d47268bd86c52175471e21a91c589f61dba8e1c4ff0ee1470617486c52139465627082e9232946fe39491bd8dce1dba8ddc01501b546e60378652a36f1b9c3b851b58cd61dd2222c60f088a10128d9d16523261d8a8d6c3cf086d20962e888251095468e2cd864a90db100428d40f781ee21b27ead079026129be2988fd5229d29b61aa911894d703ac085812a94d304540a145d98bb211fa3aac7550a35299629291990216298e4178fe70255298689b843494bf0eb4176840d100a206a415c2ed0bae20c48cc43e7a35a29ac17483e68f57149c3d543e787ce20ac2328a6108d6297c2378a6908b2298c26f91ad14d617245368a65234604023d5c3ad0f560bb2532c3cf07f61e9c3d688091fbe10d41f1865b075a29bc53284e320e129b641591ad08de29a42358a5f14d6172422c8a63079e)))) (q (q (ReplayFast.packedGroup 6 0x83c748534b9a2e07dc67e534986da0a3c0b953478c0e184c97787649deb001477a5345831e065474d53438032002c0485341a2a21d9299fc9570b92247a45dc8bb11ea41ac47c533d868a0a5c84d8398a4234844899533b9a6a07e478c53398b4605aa99bc2710be54cd61098e8aa66700dc0b45331a1360c02844c345226612dc397877d20c6420c3b28fe52111484625b872f0a763f9490853259e663cfc15582a91eb237049488ea49fcb14ec36b8fe521e14846992801924213b167e881229d273a4c76281f51d4533fe67f8ec5041a3a8a997c2b11c014cb67528d01041a3b1a995ce73040238ca994c2a91c254c9e78d8f4d03de07d40f98ebf1f1e08e469b53258a761cbc89e86d7264a1d7a991c19b1cf541ae26c85cb20d6466298ec1c502d13a1e743931d1e5e07bc754531d83ea07ec74b4ef5802a038a743cf071dea081c7435211896e4844991913d00264c726e1cdc31b1a0adc6e45325896e4bc4878859d26451ed626987b4a647006c00e913ca643167c0b5531f806a038a908c009001644f2093c5bd2421047608e84f5024d4c7606d801f074a124298dc4d923314c6629d86350dae1d7a98bc43909e2466298ac52123314c4e01d8496a62300ec01f8490a61f15c42ba8678a61b15ac004857b01b61b6c728530b8aca19e23c0c1850df616f43c05309828a4472983c0c11a494c161a69118a30f461c418530386460c9c08c81eaa603148c8cc52ff82ba056c19152fd89c2040297dc4fb08694be635892f78b361b6a978d0f125e2394297acfbd0ec94bce72890f101aa4bc601e80daa5df14242858328a27f1c2c89f876ea5db464c90e52eb8b820612974c60b08094b9e2b685f0a5cb00d401c849094c319ac1e783fb14c21dda8d0c5c91f35044e96a91a125aa050409f80f30225015e02d8057003d08e601b8238a11b1cec84652e3830a0762970c14525b94b7e08a813ea5bb0d641ce46618e5619843b752db8d8a39e296cc5730dbd4a263739288a5434a846bc52d5822203bc09e52cf8d924282886c51f22194a361ac813ea2df03bc88e50bd8e1642f43a7509ba5aa4b3c8b7909b05e60b7456e928d22a54b5e152801503d54b568b792d385ba4b42967d16f05ba4b3c968c0eb10cd4b3e17c909b05e62ba28b7c2f922de426c17982dd259e27c48f68866a59f0bcc17c909b22de0b745748145223a039c43352cd8c8e1d92965c5d325930154963c79510994b161c88d86a58720c47da52c187f610e295fc33b1bc549ce1528326a2df0bcc06f916f249345ec2eb886b103e1da4362922d89c2473a8b7c9a3028a361a84dc0df05f20bcc16e92af07220e2c0a4909b24e648b492489a3135a13848b7522d8dba268c4d586c5245949ce84d92732492042c27080eb22b2463c57152738216426c27080eb22b204043d485d722f62b8c9398537218a1ae484e51c989a6472295ec63d0ec94aee39a8326a573196c3ba52498a6e420a84dc149213614dc39a91ed0ec61ae48c58ae0a10744cc39786f70ec649243b24a6781e6299a32bc3fb079e195a52fc3fb2106297a95bc6c915e94ad632f8b70a1ff479c2ae87e1896e12e487f42bd8fc20af2959c2dd0201479e285850906c2479c958c3610ef54abe06f8d86a55b19543bc52ab82164642954c82d0e194a9e31e8760a54b1b9c89c52a3880a146a932c09524ca04ca950cd7d055a35c2855d0ab09051ce639c8780a53f188c3a6529d8dce2be294dc63d048d4a5694a929d25363be41078d0ca53b07bc10282031a214a6e0fb81f91a394a5694a8e9b19e607f47425295a52a33c41048e8aa53307bc10382031e294a5e0fb81fb1e894a560f981f119f14a4e06880f8a52300ec947c5a302e128462e48a10a51b1b1456e4fc981d63f248c85011807a40421f9d0d723310fb61f983ec8b6b16d42d984caa517147c241518989b62e028c3c803082109c62ca8270a22307dc1018f02a15b42b48c391111ebd461e15782b11d7942b676590ad1f1938467089187055e462211cc59f047205c2944c51f217538467308e111c95426e570909b15e94a1e3628527217549d61d682ec8fff1ca43ff8770a4e71b9c57252698dce2bb291ec4e1105a442c38684ad020148ee3588fa6a44300140f5509b8a521b2484d91ed81d626a2708c2ad1c21462615c8e08a30f391c1588e0ca1a708a43ea45e980d617a2866cc1918a20ab461f50ad855a3da253bc289048d23360f4857c8fc31f8443948c387c239a22f5c52509b248820b9c3e702e6052c93a8a9114a649a493943eb868a1a320b9c3e7029605ca1aed10b20d105ce8c3923b07ce05cc2f58345028a0d741f58a9d13220a6c46182dd0d19230e075918e87d748ec29582f50dea434c53b83eb0da2037c39a834506ae433492f8a81078a02841d682e51ba10fae46688cf0e3a17142f685db0bca02848c9805322da2a041d683ea81cb41cc85640df81ca001c06f435d828a0d7407588c3216226521aec14506b92316351876086bb230c433835d05d22652461c29b0fb30d1417a868c8bd729541f387d9028a47b414d85eb0d7246244c345eb8e3a17142f685eb0bb6179405088c3118a29348c9805322da47bc52751ed85ba48f48f650a3a14603f28f6c52b20d2428e8858833233105ce8c3923b02e60f9c54d90a321622a8a851ca9b14ae) (ReplayFast.packedGroup 6 0x3c067ba8f7b081634ba749ce931e02081c0f78f249e033d4c0fd8f00a7c74c840b585a30ebd186e23885270f490ebe30d83af08194f8632d8775226e4b0244ac895112e007a9efc8b11166007a9eec6fd0dee0a929e0c61d0b920fec1e791b0a50f138494352758a4e49d2944c4d925111c3e270870ea3df13448f747ab89a21eaa9d3c2f927814dae30693a6a52f06949b5521983de4a5a8c4c4e1231111ce2929218819f11cc067478988e61e22427c10b109d4d860249360a10701ac841531d80624c729edc4eb2185058e0a78162903b151440e53d9899e20ae28f882aa17f138c85f50ff829243fa89ac5312269120624090b6a7af196c97d8772a7ab1bec37b90fd21a21df29e9c3cf0869111628d80710889155e43e84ff0aad4f4608a854f0e6a14f428d52238a3e133c9114e3b9c760dbc1b88e36a79f136c26a894091ab232c46a89330c42259a855c6c50d86252a468c6c92155232e465861d0c462342465c92f0c3e232a9e6c4e30a6643c29e5cdc31bae0aa46cb53c98cee111a9e3c1c502d94f16049804f01994eae28c8764a67f197c335896899134cfc4a947ef99124eac3f78e81033e32629e1c4ad02594f0614b85ed03b94efe1a4828f07414ef6005801908ce02429ddc29707414ee60af933504224d2a9dbc31d0a354ed615493b3a7623c2c1038ef6a76307bc0fd8f3aa75f1cd43b2508b8a56422a8c3c52107f6461c7dc53ad9a3634ac0fa8d0ea75732246558e9f031a3b72762c51f1d8a3ee29d4c4e70921422e085908aa74f0874326524192060eb44835205926a249c1d6894ca36b0bbc97e50f5a6be1924304877894bf0f3c29784df075a0bb43d588151012297a85fc53309213ece2f092048e9f13548aa47498e9213cc3a74c3182163eca611cfaf217e04ba610c7c9112646d2606c4f309fe43d2601cc21181a308c1018c02981b07c46064c219862301c0fb8c2097532f2c5d443cb807216741e54c158b6e06c42cc924097ab2f541078c14a74b2cfc3358b1ea7472ab43358a8ca1a701ac8694bab8d6e15f25d4cba9175541962b681ea98af0dfc8328774983f09dc0504bb38142307c61c81890326065460c8bb3271e315a606c1ef18194e860048090984b16645fdc03702d92f4e5f68bfb040e2fc25e1cc25178607ec5e94c2583f2084c612539f977a300c1008c12a73b30a40fc8bd8a72f30b41068c42979716dc0bf4bc7a72e2f1c5e5820317794e5e9cb8c07041230329cdc1a1040a02829ccc00d03d54e5e102820f18614e562db82c502fd4e4e1098c58a72330e45ec81f318514e3e2cc81cd188300c40b64c0f838231025d8c56d0c992ea65d48bb1033e303a5d4c1a1175130d61fd8729269d2eae6038bab034e30d28cdc5b7030531062db804503053076075919a975306b45d44c1b968219ac5904c098b7a05fa600c04702f92eb66208c01175a30b40c581a3183530066208187180e30240c881a918024e245d44bad830e06240ce819f183a4e245d64c1b830e310460d938917554e360228180a71701140be5389808a4e1e2db8180a70b143428192bca7070a3c1cc4a2394460d544b95381a67a1dca9bfc4d715fd3ece3948fb2979f06e402285bd03012f065e08251179d05d60218174a6fb1b9c8e3537b8a96153433d53798d0e4dde2d485d2a6eb152c2a686930cf54dce319857ca6df184c9b753718216149408f536f8b7a19fa9b6c5bd201131069b68c41185a0684604536da6da30d40d28c06a6db06740d58c0ea6d706840d38ca4a6d313b40304fa58c1a087481747f9804e3e92019cff7078e00cc0ef47978ff21e5a9b3c2e510cd4d963358772a6c7197c21c536189921de43bd85bd059a06129afc6070c914d76273853b0da643c28eac53d23a94d6e2c9859b0e354d6626b9300a6af135c2ac51c789ae0f3c3358559238e20ba9a9c0470f014d4624c84ab233242fc096534f8cb64cf43b7849b095246649008434a67b223c448880f21de10d424c9198a423347474d82131e8944fe2f38720a11318342cf82230c99420e110803701213256373913e917744cc37b9063068a22ec3b08c95211215a439787650a761b7a45dd0830a7a14ec64a9089001615d400c8569068a1cbc3be836d269e22ec326809102e61a5c99e81eb02da4a5245dd0830a76325484485370a3a0d1489986e520c6467c31e921107320b7484d88bb11d94d3e8418c95211214f42ba8569068a1cbc3be839d0d2e1934908c21d25dd420e64a90890aea0d14831921121054b5e42e8834992b056c1a2815d064532362ce85a10ec1322664681a1032a06b46444c8d991a069c0c78c94a1134b5c844934ea6474d449a98f48991b4c8c6465355841e063c68153539d4a083c6925351a6a23af41028d34a6a3080c1048d00a69f0d141cc909b20c6467c1804e8f9d1e3c4c75c81ef1e853a3e9a781f104063a3a9a7ce9f03ee3bf29a3d3471d7234c41028f42a68f4d1c690820319f54d1e10782091d3d422629d9088a5af0a3c96b533b805e018296bd2d7068a4bbc84452d7a68e1cbc89983450aca4b5a981d3031d2a34641078f18a6074c0c0fe81f71a014c0e99d8ebca5af1bdc8cf92d726054d36677820f1c254d1e1a291330e5e1df49a3913ca66b4d3499a8d1103f633e299ac20126694d366998ebb03f23c529a5d34b03fa)) (q (ReplayFast.packedGroup 6 0x40e0818a8922f1204e96d885b29d22ccc23292db10b629bc59c94e916662c5408580eb08b22c84a3a809510261f240954a6f90b64b6ca74846f1665216ea788465021653c407592db1fae216c860913514de3ffc360914f06820bc403c804f102a0f9c7f3812b01260334145846b144e30cc512485b85d23f5ca7892db29ea2c3430e846b161a138422c8b190cbe216aa10c80928e93f5e0858fd701d64b6ca7a8b27218244d45378fff229e0d041788079009e20541f38a2f1fce0a2ca10812aa9eb21fca7854f3a1d24162a78d4e925b649f459a92db29d253be8ae8ab69faf11bc7eb94e925b62adaa75c53129d53f5e23792db29d2042c075915d1fae2cd2a75c3410c46534c8ab874ca9d34b6ca748abd1f6a20bc86a92db29d553b60859270a9d745743b88b40a9d31364980883120e6539e0858844a9cb0d5458454e3812a4b02a70c0cd0106537e14583e6a9bb17242e78a2ea9b715b432554d98c324eb4100820d1ded532e19e94caa9af14a4468528189a64a02a6ac6c11865534e2978083024553461b58e64a99f0d3c88c43c18782125aa62c65f298953361418380a997187c3a454958fd2438223fc3ad08fe4852206c40d292a1d1a3e3c7c7025952ce19c8a0d82162832a00c1eb06594b6e17192db2966500407593f710ce2e72a59d2db10fe50049fb94b3172153261778fc886ff096c1bf54c7a03e146a1f2c3e510654b6ea0092db22ba52d457554c58d2246bc21d54c38d8a2b8a833c34f04fe419a96dd40125b611948ae8acea8030d3c19a5173a2e621ca19ac3350d860b8c1bd87e9105a4734a0084f51409473624e91cca9830d3c09754a18a5a1d3427d840ca8ff390c643819f1c254b6e96d834f066a1b0c171947f06f61fa424e94a0a5b74b6ca5ac34f22b54b6e96d887f296952fe3de88128f1b1e343f554b595d64574a5a8b9ca8f712aca3d54bd82160d3c09654bb80a21e1a142c285070152d629794baa967134c36294b4a5b752cc96d852f15c652ec8ae8b90a9770ccc08582e306a60deca5cc7e7296f41cc09052db8e061b7496d54b582160ccc8aa54b38e061b743618e78a96319cca5554738b961724512447fa8e611faa57c3ad08fd30ce29383ad0b9230ca23fc4d30a4e11faa56c6ff07ad52ae37e83650efd52a62ce83c49867137461954a787f60f3c04a8436a94b1b0c3628b82a9471fbc050437984ee0de2619c47f1036175c7ef886b1865185630a8404a94320b48e6503789c640daa4fc4a910ed0f7e1ef87a2a93b0fec58c549b89c64b94a2b51b786aa46da9fcc6e727f1526632d92c11026203c3e4888f025613fc8de47b181ee516c3d8485b95fe2c642e483fb10b5470e17784e10dce0d4c8e154978c421042a4ac3ab29271ae49e6549187561032a47cb1d0b922bf2a46c1ef1d79522e2c985f0a9130d4c576548784fe09dc54d548584f609fc51e54838d821d2aa40c355149551fe2969400a8fb1b5c3218766a36f3f9c86a91b6a8f7202421e54798b921a42a3bc72f257951d604a93fea553025409991d727fd216e34591b110b612a49545473901e206aa38c443019951be01b9426a44f158c913546d8ad215e436d546b8b7a0772a23c563288d1c062b885790e024fa2a34c5690ae217c2a33c1d5203a077a9e4c571074e15d41d493c8a177134c85d5465a1360a241d05463a1aa1dd2901c03f2405518601d816ea8bf166c9b551c38e1621a47f390d5238646421fac3f50bf1517601d809ca8b71bfc37c8fbca8b305f40bf80490b81515e2719037228242faa2ac18100920b52a29c7350656434c3b24f3786aa3cdaa28c2031d8d513e0ab815b0479178e0ef85e32811513657582f3148150260ef81d50b6e3f022aec35b28121572848c3f12121512e06a8326a893193c73954478ada1922148c2910741511625b84b905a9510e075909ca87703aca1d54418aca15cc36d543fa8664bdaa1ec0eb05d250ee373909ca12b0d7c84a540383ae500c0ef4f779e7e3df43438f76a87312cc28d54378d62501aa1ac59b0b3a125aa19c5670ae61922a18cc090fdd2d1e26984dd168d50be2a5851aa67b0fec335933d0ee950b636191ce813b167c0b8409981320272a15c29b073d1dc637383550ee150a60f38328a84f168c0b7542585ba0e62a11c619048d508604980cca83f3c6478182031d2950761c58e62a8371cbc3b2541986b63f32a0bc1ef1c2550561488398a82718b42be4fed896e3fb2a08c1f11c65503e1ad8398a81b1b9c57951cf89b24664419882d2216473aa05c8f111ea007aa04c4b723b117661d685d92331501e2d186da8e73166c9af87390c914636174918ca80b0a241cb5403808a061296cc1611c2530362b292d8877b13941de4771981a1dc2a00c33506f628143f384ff21664a1e19a86c30e9545861bc91610e91463694384ad2319315e13f86e70cba0d4462b53ff8cbe4b029fed16106f94ab637292aca7f7475c21b53f781d64fdc9f8cfe721aa4fc29fcc353140a13fc629518d8a4e46329fbc7a723694fd6373835306fe419c3f284ff110d4fce30e8748a7e30d4c8dbd1b709fe464260ec4e118394fbe75092191dfd4fb63738abea7d71b0c3628b2aa7d30e9c23b84ca811718843474087810e022c00f53e79ea21a7c7aa53e59a8a0ac46944f539d6a3cfc7bb939b1a5d) (q (ReplayFast.packedGroup 6 0x3abc0ca8e7ca42355a49088203040a34ca908d5691a46083c90855698422084c1038d1c99f355a467c8cf3042a484267cc20b19f155a67508cfd04123aea919c5c12465559e39790e4aacb0db41718fb6a42f150c2909216aac714ec397875eaac3034c06d513788ea11e4370449f86da017a218c49f08621e927f1c43b087212a48e2413389fe13e47f181328eef04c409784ab095a13f427f843d226e1dda3bcc73b0ef155661629558aabf00842c0840b2abb0f841da555b84460272aacc1b302f9555e17c93baaaab37346eb82b91b1d554e29d86d321895546170837aaa7f1834817545585a215bc37c945499530d4c86a8fe72a7d12663e28ca9101e126421d48898daa139c444554fa6620bfaaa6c345219d4a2e267928aa40f1be49034b4789b22d1a93ac4d124e945ae930916aa24f137c893530d80364c329aac20326a9177e2ef871aaa97100430b55498da60eeaaa2c4e72a89551e35886e0aa8b1b4c83b55438b7a413aaa0c35315c954fe097813109fe129a27ac09509e954f62f68722910f221c3f2553b9fce43543b9877509fe4f0aa9cc5a30dc154de16e8720aa3f0bdc390433d867a547a67cc20d19f154d63798722a9971b24a654c4d905e3eba5eacbd518994b3639a92ccaa673ecc0ef55318b321092a97c59b0dc10f0694783c102e154b639a8328a6c713f49b1552b87520e9421655298e521d32a90c3552a41549e23d84790549425e32f9096aa4b025456a55238eea12a49eb50c38de2430c38d85ed05f5546e04a951aaa431ca49b28fd51122127487793009fab4d9444880951fa9547e30f874ca1ef139c87b551d86aa4d92a48c6192921436e86d8558a0971364825551b869e04c2a87c0eb20cd498623b9260aa1b07f47815463a8c620baa70ce951d8e080468054c38ad215e436f54998a464182a47c4790dbd50863238766a78b03ac8da4fcf9f9e1d3299ec6c32985458e2a59162a45720247f384ff09f648aa98bc3c3092146de1aa90aea1971fcc425506b85e241aa84bc4ab0875412e174905889eb1de43bd8655069a32a409784f509fa4664900843899531f147f3880f105e4c5a60ec7650ec618d436f4bfd89f64f4a1f2c3e50aa9216e1e7827d10b52fce335921487b30f6426549718b9e32a2439c5212679204619784728d173f4423944afa84220ba082c5c50d15017e02f846501d620440828813095d0416439805f102225c4a8b8b350dce04142338b2e92e303ac92b8b01166a0eec17486e72a19204e075881290e71c0c8ae82e929e9204e174918e895f495c59241038012006c06d405f80be11bc0858811095e040c58b927b1621040e408805f08de11ac257810312e221cc4098b2d14be1164591487389c22c9c4398b3a92e3042c5848b030dce2c24a7290ca8207017c257846f10222ff40818b171622204e373810589c20ba4825905882072ff402f84af0a8e2044409846f01d6138422c84e30a6e041484b846b0206523c59182e90dce41648db8c1c8207151c408881308de03ac270845909c614dc08290970a5e0f3c4b885c909c203ac081497189c203ac085854716761b9c1749059213a1e9c3d486b9104241cc979897117e5040e1749059020646de02794e0a12f28d45178a290dce54525fec05f08b212bc075846b08de20445848b0315f62bf404a9498895f1384075881308d611bc08588110a8e1cbc8388ac110fe2ff425b834d08b21de48c886550f821f0c3e287c90bae442c407909715f62c34585852b20d20f3c2578482a12f138484b921524ea2c6284bcb0328ea2bf2439c52f075a0bb48db881480bf017c270810b1022545c59a82e906aa3f223d6cfad0121017ea8784e101d6042c408805f0f5a545c5878b25075a49d442f8815103e01e40418fe70ed20f9c09580ff05164f123d6c4e101d6042c40888132a2e242c4848b0f05d241647e487ad0ed253841a68fdf10e6013ca8c8b2f0b92425c89455198e5e4c649ea405faa1e138407588112a2e2c3c580805f05d24164a70c52f02161e9c3d48fe720e604ac08f809300f25382a8bc0eb24ad545632b865b07f60f3c40691e909f21e8aa89ce51092e13947fb53d5a7aa1deaa88d23d1065543e381830505d23962a86c6b92885542e70981891c4538ee1b2828b1c7554266299507a3860deaa82c0d52a0700ec0715501875a24b21bac28b06e920461718811069e042c26e8fc8a9ff1feca458fc10ebd53f691e87e8a9f7084c71f504ba09644a21bace4306ea398a9f8c82f26ad450624891411ca1487e1e7935720a720bc404887690d3487c3f5470d807605a21efc2ef01d613742a386e727e20d4c7e388690f4e464427c870d20a60f7c3e14fbf9f7e1d9aa7cc25f1c6553de6438e13031a388a7fcc7ed1ff14fe60668093086d470e3f3907323052a0e96b869090232a0c409853708d61c0c07582ef0e6a53e4a7b91c310224fe2a7cd15d29e953de17784e10666042c82c87a920e61194090852f168953d617f8e58958341c425b91329507533c56082ef069e03ac2368a8304fe11845ae833329e314bc43254e982163f22a66c6cf240d53160859066a96b0cc4a6650e1869e4382560d4b527ee2b048ae8b4ca97b0d348a65179866e534a860c0eb29793f5e33d8e769867457455a4a8986aa04ba537c59d0b3643c242dc0952989) (ReplayFast.packedGroup 6 0x423c37890f915721954170886701ce12ac0a18877013e2b52028cae715e2014435fc3e315dd145ea9289a687c714c4a16405195ce2bc426d9301106241cc02894e7134d01462738ae715e2136c9808831216620bc86a880900a211d4298854f022a0f941f1851b0e4e1cec579833f0e961ae472890f12bf200f47e180da87c7139c1f143e586b20d9c55c8af3067255421f1c517022a136c9808831216641cc5668531067e04748c180830e96295c35c92f31ca243c401e80db002a03441f28615013e050c1a6835907c50f96195832d06860d341f1d5a11571014657384db15e214c447988ef2c1e0fe41ff8ad5067e3ed441788311066202483990b30ffa211408e9183021a043c45b8aef09ce1d2c3a686b90d8e1afc1dd90f115860eac1e793d307ca0f8c2fe8051004216a43c35267a4ce11cab09c1150a35584614792e0ac1f2bc419f8ae708ea113c2308fb515aa2b0c4178831101241cc4228473021213f44d393d30a9e146c39d960d8cd62bcaa02c52b0905292e19783411496295c1a69404ac170bbcb04d1cd236945f61c0917d01f9581e19c8380ac0b14ac08f50338de240cab01c2590edd58061708ab8abff14ec28d55fd8cf62b54afdc66b1ced57e6049809f15aa19ac7f155f78a7a191cacd55f582160d4c19c81230f663f9c86a9235095a2622af9c355246957c6171838087d309dc1f455ef86a221ca9fac0eb05de4fd2af6c4c714394e062909380abd70ccc91154258216464482c834d2849483e29e8647241d4c2698489a6abcb110c33d54618b465182aaec15d02b20b42870c5852ab9298632e8a6121c1578e7c58f1904c23bba889c355222650be7e29234a1330bac0299098a1771b1417490ba931b445c4c68990a22f052c43f4bf390122fca4c6d28507ce0ccc170898d132a578c1a690da931b445c94283e705c20ccc2a8814d0a4a20fc43390b1105e20c4419883b0956263c404907322161fb423a853b023a048407e838100f2042427e804f04e61cd49fc80cd131a1104a1755e3a50a445c1f382e10666418c86e8998a22f4a141f383330aa2053488b52858a4a4a144cb95e5285a2652942d5eb2bc64a12af5c4db05ba3ed44338833095a20b44c3919f05ea26644ca906d0e16263caf4c6b92bcd5796af1928505ea261aaf1c357130d4a1629295e32bca4a144ca91cf0d721b0c4cb95e78a764312942d5e32bca554caf18997067e4a141c9829501420b947b75285abc64a1472c55e586da037c0b992851af5578e1b695e302e60e7aaf1cfb5106241cc85989870732149419783452306265c45b874b132a1ae437a9056abc31b0c9164f6385523d8aaefc15d02b60cb2aeec6c916ad40f6855903cabb7576c4fe86c913d1576e36186c513d5536e1008e84a7d7158ca6d5219a7d62cf43648b28a07b2524364896a951719743358a8a9d770d4c08587290672314c2568a049d3717d42f986f520793a2e745929924323be2745ce9b1d7607d4745508b89aa03ac08588651f920ad484555d99ede3af40c58eee85bf1a6c16f55d79f1a1c1c7c355d5838e4482ae9cfa50ec122ee1ad88baa853007c80f9428aba314ac09055cfa1961752ae6c22b26390bf617e9458a51b0524946549f90124354a4f55cb85ea1bd416a4a938c46187454955c98676534aae3c5310679571606f8de2ab8706dc6ee55c186ae0e6aadfc34129a549961e79264ab7b16c433b85650be541d683a8fb4ab7756ec1c283831e7d56ee7b8838f1e9940863949020a70319ac1fd9380ab730d9c83155b790761fb4879486990d20df2aa8c3510a46136c8cc883b0fda5542adac34f2b650cd61a98334ab67042c19c87c694c354ec3f2454782160f7a099c547079e02540998a6090db21b42be4a1184fe2842ad8c2ef18ad56be0258180ab5b1bc48ef55ab8de21de216fd07f0e6e4822142c2df050956a632e953aab4f1d8c38e871f0b66464aad2c6e705de314aad1cf891d7a07ec78c55a185c2436e26d90db06f5567e29b959d8c7a566e39a83470ec90f9626b83cf07c94d2e2c9871c8eff1bc43bf4dc98b6e4022392c1ed0c990bf616482fc83cb019430081e483071c940c18049099536363509044857336349a582b9055a37226c6cd8d1b220abc6cb534b9b8a0ac46f05335a66a4d2c10a81ff19e156667318e65070a390a9fdc35310c904ee1b088ba8223044409d411b8c3a0fec298865b0e5215141e7865723d2202c250880321661e94208811b0e99426684c9274a6a302541a7812f26a24feaacbcdd90552372a0c6c18d033e3b7aacacde31b320ab46e5559399720f847c147118b2a1c4436d55918d0e1a247cf558f8216298c7d7558d930625fc30e8978ab1714bc2988b5eab1341cc4188fae97532ea4a2c558789b22992611c10b18454ace0a28359223a0e5c07392b2ab0b00c4ac1c59902dd560623d847501c51d563ae8754aaff093c79153199ea21c1c7ac515f8a764c648af875eaafb010492cc02100a948468bd881f0f7a047267cd21119f111162229258a10f1274843557b8f024d4c0798142aaf322143a54c3daa4e30f2443c72906a6042c19c87c706fa12b44435577901243547f155758a520ce443255738ce6482aab8d0d5101219aca4fd49f0edd55be329800d030155b637093a90db555ae0d087f8aad3018c0424eaf9d32))))) (q (q (q (ReplayFast.packedGroup 6 0x287470286190e0a1bb401b8e25251e38c42c48ab91902061c6ba84250b3216947168e2b07c21a2457387f7109a2b343d5855e95cf00941f083b721c211f42038adf81c600548264ad58b32493a566c1870366072c70a8e2d0b560f8434485d295732874702861915721c1471286ed158606d470a8253014a353a561c1ed158300c40b44ab9943a3814525c1ed263928760fd8e328fa707b494885a3249e331450e8d8282eb1f4c0ba4a1d840235d2507c6a12081269e01893c68fff1ffc479ce3303f2384a478d5d50e3923be2b986e08f2307b494884250afe167c3c847ff83da4cac2cf84251b0d1e460f695d5004200ec3c88169030e06c447782011cd61ffc70f85ab00864b242ea48ef9c5e38b47158e152abe0f842d595ce90471d64a2086509037070c38e47ff9cd60f84733479183da1ffc01d84250b32167c0b481c30f211ffe01d81ed040238c4212859902d238b40e187ab8e0e389a3c8ce711caa39aa3c3ccef1c8607cc719476da196157a396c5730ca11216212928f0dc255b424293108e0b1c1410682011c491c1671781f31c7d1bb66718ceb03ea33822e7c4e10b9e275c08586bf869e53222e7c5cf16c220fc4189073105e2024292833305de219c09084ab09fa2b445038093013e10dc5a845cf8d7e173c56846bf85de456c5b0846b08de2d145b285c9247a525235dc53106721aec83990b323064a1a35dc7a910d60b8c36196088cd31c9c83e466585c2219a330c8410929180e8e688668b9f0d3c4eb85ad828e44522a0c3532a75145e27686f505ee490a263c591076e129e91c816288671afc93a403f807e4c4a207c34925790f963788a0e87a71ae47e543d18d821b9c3ff43b38a620d0494f43798aaa19ac417880921aa47149e9436f866e0de2067c53b08ea124c369935d0ebe00f420b923680c7053402f405180a2018c5738537019e2ae40a58a0d08d6424c43f846515de2b0c2668adf08b22b342958ad524ea0eb41fd83cf102a206c3d588091fbe20142e7843720aa103c50e8093009e01e414a80cc819f01440318ae7019e2bcc1b789a70763051c1b38ac086df0d3c085806315ce11ac56182f189be0b847e440cf80c62b9c06789a708ca2b34297833327f5033e3b5806315ce11640a395fc80c7018c55c80cf15e60436170910282030d4c88c40cf819e018c7da883b0fda20cc88580510e6a2ae426d82e1066641640808381134e039c1b395b914d2436c17f935304a23b8a067c0631f6a20ec3f68ab900a20cbc1a38a5705c209dc1c0406380a2018c56f853b08ea136c47888f50e6a0d147da88332216033c4d3854f028a0d6408a92b302260ca428d828f000a4952067c06315be014429d88f511e2492c5368af280c73f4c8fb881900c62b5422a8ac324ea113c5664067a8c63ed2031c0631572019c07380eb2611019e1d88af300ce2b0c40c928b0a4a136c176858f07561ae4238854111e623bc83480ff009e00940678aef0d761c1498d82f10f4620bc1e883d321aa01543c886611051033e16e84c705ca2872031c3b115e6019c561852509b6206417683ab25161ae4031906901fe46d416e82eb009e57b457740639f6a20c4839882f21aa149426d881905da018c01280292146581408e84ff06de129a031c8192516149426d82ed158604342c78063019d0ec60338ac310324a2c35c852509b60bb47da883120e620bc40480510e5e0434217858f08e20ec456683b300c6219c16e83e508664b0428b8ab905de0bac57790331439145e028813b0a2d10ce29280510caa10cc905958f15de269c8da813b15710f962a08877255a1e8a031c83120e620bc40484ab01d203b443b843700c619921d8c0510e5e23c447a853d0ebe1d8c320862f065e44f423991df134d04361fd80cf88c22b32033c52509b6206417683ab25161ae40289275159a3ed4418907300ce13f4090811f065e01e4907833b14ad019e7da883120e620bc40483cf0a4a136c40c82ed07624a2c2c784710a8201443a093d3235a0f940318665021a03a4067882310ce1e8c354876d0c061c142d6872d0dd9018e03180672c09199632a805111e623bc33486650f0e1aec577920b2c190f9602080ed01fd0146578805115be1b240288adf09aa0f948868ae687cb014456f8af107ca2bbc360914f103e175c3b4886b2c162ae40a583e515de292c0288adf21fe204c4d34a4b95e2014456f914f1032220440a90d50d8214c4579940d108644e48308ab905ba0bc45258a1c87cb0f9429a8acd0a12014456f952515e611ac561845924ea2b545f98814aa4b482423586551586116493a8ad50d7f2054404921487cb014456f8af107ca2bbc5068ab92a4a051c4d386bf2aea2bccb00c34d2bf31bc48ec552587ca3f745774a0d82963f721f2c05115be2bc429886c1229e205440f85d7103243543b4886b110244bcb0582dd05e22ae450e814b0aba2bcc525906080a3014457883e50296051c55c89a701d6042c2358ac309be0b848ac46bf85c23aea1f2c0510a663f740288af107ca0ce488b8ab887cb0144577887f0296051c55c89a705de2832028caf115ce01441f28af10d7e2b9aa16c2511ddd39460a283a08d8f0a3c0a2839687cb14e4566850b09b64c044189073105e4354404833f08e6269c1f286c715e657e40a1813f01ce0514b0088668d8f) (ReplayFast.packedGroup 6 0x52c033827b1c0638841f3853705a6389452c846b08ca11645268a4f14a2137c52f8a5326ba1b4c24988c9007a0b74a7492372ac629fa712c2ef1531388613d846f00a1380e13d8986955742dc29b8a8f1cdd2a9eaa795651cb129fe1a98a5c84f7019c13d915d14fd2a3e39794fe950f0ccc8be4a7f95562a1c1f3846b14fe11bc5538a8f08ca173a547ce0308b22a3a54cc10b2a1d2a1e237814b08b22a9c2ae887f08ca2a3c54c8a5f150d2aae29b915d15562834710915d155613ac4cc86f507ce0b4c19982f70e3e1ae43699085153138863fa81071555387e885960a953f037c6ec4a8b879e196c97d91bc94f314ac85d4a1183163ce24cbc6e705c6265a2a3c10b0666446a13dc5ad1c0a09ecad8846b08de264c2a38a7884f7019c7028a1106a216b43b5827b08b2032c2378a8b14e319ec7ab427b84f609fc0508a7108de2a8a538ca9f132603ac530c2e114e1284685b85ad142226541a8846f15460b845304a118aba0d441b685ad00be11bc50889929c0b0f9c556c14b155321fc9574a9f89d629ee37a85ed05ee1c8a52dc3511421019e0338a7b153d265e199950880cf296c0338997223215447028aa9211e0d545564a5b80ce265c88c834f07cd234e0a2911480cf296c88a814514b6234c1f3834b05c23fa40334e1b829221fa70cc6f905460b5270bcfd10239385615095ca9c1715048644e05953e545c4cb4e03879e09fc32f9479235e21da546c25b2a75019e5568a7b153e04044cb8a07013e4e8c4338351095a019a53ec4eb2a7929ee53e8a7b07cd29f60a58a7c94f70b84546899701d629ec5384a8d828e445452d4a858cb6548a53dca7b14fb1194237846b10fe2a1422c8a8c94f7051c0a5899707ce0d4c8fa8a5a94e3042c1998a049317187439495290cb6527c43d455d88d615742378a788abb11ac2ae846514e11576235855d14fa1874340840728911576235855d07ce42dc53d82ef00be262c62b8a7f0e5e21fc3df8d81aa9e396256fd1490ee529d601a8ade94e70bbc897455d88d615744c5883714fa116453990ff14fe1194538846f14f2193c33d865b10fb18747cf4837a24a424a2aec55d14f642dc237846514fa29e4327883714e1157608584e10aba14dc2998a7d10fa29d22aec46f14f22a942ae8a7e954b042c93d4a978a56137c85382ec91931b4c9ae871d07e22322546caa5152e29f452f8a8c9aef0d3c5b2482190422054a574d75a6224a3a6b9c15902ae075a6a8d00f2465353e004810328ad353600e800b01b6515a096c10b08e641740964325864a0cb2676c1c1271133a67748e7d05623b82673c6f30bb61c8a3f9c53b08ea4d7436984930e3a415c1d28597007a040c26186f30dde55842be91930fe533867228e0b1c9d337e14d8145073d33161a295c0998314ec27386d3220d320e8749068990300948704c7f8026007407c93e898fb139c3914c719dca068476b4c63858a30225f9c02f01c12d9608584d51f912d469ae86d30a7632348d94b45a34e574a28cc531067e21920a0c141027e132428c92b095e715bc2fb4af1a6424ce43b0498d86da05cc0a4898c95df0d54a744ae78216456256ac14922292ae62958864943b042c0759158909319ac21947f3a0021d7a02ad09b071621fa020c04107c20154963855e8f230c2c186902a883f181c34b864c8833107c84841c5807210620baca1d1c2605d43d58e6882eb1e4410081f5143a07b455c8175038a384c3f98ce315aa38f23f9c1c32baa402c67441c5943a384c0ba8791040207b40e28ce91ca600dc9478e6d1b022bcc1558e48838b1e44100861903da06e4aea86ec837307b456a417595721e4410081f5143a05d41f081b90fe6381a0dcc1b919c602f464141b9ab9a030c631417595721e4410081f5143a05d40dc8e072016338a0dcc17515721e44578820103da402c0dc8ce7070a0a7405b8cc104ce1a7467641b984ba09941318cdf19da4db466041758f22080450e8175004a2b9c0dc8cdd017631f20dccae7037208040fa81c504be2122573c20103ea381c64181b515ce097c70b41758f2208040fa8a1d03da05d42d58aef1c0e338c70b803703664a3c71b8e41055635dc5798e3495df05d42d58791040207b457781c30362386c66f8037251e38841558d731c322bce06a80da95df28743c882010fe7030c66e4175830e162c3c8820103ea28740f68aef02ea2bcc7038ce315ce385c01b884903664a3c71b8e410e0e17543f98d7695e72bbc0ba879104022bc40d88cdf01523532578ca1d1c252bbe0c38791040207d450e825f15de21343ca8af10372010402a4af18f2207d47214aef830e162c0f685d515de381c6718e17006e06cc9478e370e0e3902577ce13038606c470d8cdf0e0e00dc9478e20837306e463f81b118f906e60dc81c51c052b9e67180a51aa105d60c38791040207d450e825f02ea212472181c51c2521266418c63015231c20bacae702ea2122573c58b0ba6188487081750fe12ae63c881ff1cc51f4e1dd80de8f5707b46484791943a38140f68791192238aa3c8c619143a381455c87ab15de061c0e181c71c5a16040d88e150b5632041f083ab1c4e07b43e98e311aea1c1c01d87910baa33843f9c84b0fe62b9a577ca1d1c0a07b43868d74959b14e401f47ab943a381430c81ed0e0a1bb401b816903da)) (q (ReplayFast.packedGroup 6 0x24ce09884d71206196c3b5835112663ebc470882f140e024cabb49338aa2147427985230a5224ca26bc145222a2382257c9311246135c49d84af02624524987893529562382257c9231262135c257910d261e52ac028510d826224ec257914912d112be0988521127612bc7d74c3581ba37fa49dc01d0016004c00c88950aea15c445681311146449444f8679295622d461a865b12763ee4417880922194496456813105ea0d5c84788b5186a22cc1a2839901960e6a26bc931124604c4892917d09ae56ac8d7c66b1169135e098892312624494ad5846d2366135c8d79315105e2024a5351afa29224d28bed1af236a135c90f914922f946d623695ab2367452449351af88da46ba892c46d0262195489291af9146487c450512588da449448c84d7026215d42b8917d0ed619fa8bec9350de21cec27a5125826215d42b89125211e19fa408c4db10225092892c655243e14841fd846d224a24028acd5ad122d0fde27683f6a2930254335835509321dda892c10b26a130d62908c34a21b21dc25495ee926324c44914669874a14e487886691c911d0e3a1918292cb0d3491a49318262154449b893112c943864178fe71291424604a8a8892cb25948709091220e136c2ab88a6a12322d409883a5001615d400e857111664d742338675115a038c8485107874a002c00e80db220714e49d450e18ae215d439d920908ce19e24b2c1310aea15c44b295ad0cfe4454afd88fe92cb15d42b8846712ca1bc433c90f892cb119c0a281310aea15c433a8965016a281c46e4965875211dc9e88965016a281c47e4965a1c21ca42a889371f5e0ce441890b30e9a186487083a908ee4f448818079014e281c4b2510380160074a9580b50a72281c06e909100a1438647f8d4d816a281a4b6c3392a5125967da883120e6047419c88fc9247248c233896d115e35340a2891102622594987827f0cbe432e0658f569a9b432c4b6c923026211944ab8525126325247f38c4c924704c449189571f6a20bc7f389311292432a498c1311246255c7da882f1fce24c40a288af129303ac085925c926324c4098892312ae3ed44178809029a23e45038093258219544b64923924611bc4b24923926211ac4918a5f1a9a2522865c8af222a23e2864c1152519298e075810b14c63ed24b6d4ab0cd625b2853c5250241424632d8dfea0fb51a46fb8dff0b92196c493505d8d8225026b7c0951add415627284918a760e94005801d01b61242820d295294540ce4a386c112cd403e36089249267257c499938112dd3f7ea8089409fa7051c232887f24093c167638d4103f23c9a738cf191e9207d47c44e53a17e4a449e645d9899e17626e1c36119bd363e9e58dc305560ac46c7493fa7724cd249ed20d246924ee1d2800b003a006400988a726ba4f7a49ccea71e5a07bc78249378a4a14c429587f4923725344b48a5f124d24160a5890291870e944a3935d12cd22964618e6e8feb0e944af935d12810dfe35c82dd27b504c6738891b120a0dfc3d387f5114a04c49e2893a82631fd44528131127a246c48283a526ba24dc494c3330a564fea3fac7f5026224f4472c5370a51150637a892886ff1fd4098893d0a6e0dfc45285298e6a39221bfcfe7123624140758353246904c63fa891b120a24fc7e989370a5221ec44088851fce20b43f6893911ca24ec37a84eb1252394c07388a506a615041bf81308a53246c48283391fa624dc294893f0fea246c48290610d8224ec2758ebb11ca39b44524fd39cd61fd249fc91b05c2241249cc2ef0dce4a023fac7f5127e246c482810d12711fd68078fd30fea23927e9c939127a3f7c7e9500f9fbe24ec49c951711493fa60a692da9fbf24e4ad688a51fbe24f498290629fbf53b44524f4ba2ba477c63f4e498a9e0454930491b923624ec724893d1e9614dc29d8939216224da7a5c91b1276392449e88bb127e3f7c49c86e7074a002c00e80db0a4a29e48e78f4b126d3f7e1a28735074a002c2bc801d0ad21d8c06d90bf0dbd3926724893912363f4e1f1893a9ce323948ae893e9c93246c49d88e515aa4424452927d127d246e4728e71123622948cf893f1c9224dc7e8c52b06aa422a494c54909d64fa248dcfd11ce2239437a8e49126e0ea423b8e53029213b449c891b27b20eb49e889289fa339c44728ee985ea3312770c1cd2b0939c64728e49126e24f42b485790dc2496c9678938919305144644e6d8dea394a724c4e711ca1bd472988a5074a4d7449e8e491cd70e94005801d1cab036c85f4e538a9e03d49f44e499272148c847893f18630d546184e418a2614342654d0f99ee343c0fd8d2a9c7b142c9d54e378e6a4d0271ac65f164538c627082e9143938b6a79811c9c5708ac99c4e278a7643c2710c3450686193a701c63928253606275871a9a370cfc90d8fb496a302b41d04b458392509a56fd4270e352aae68d8cf703de343a2d7c5af074a4d7253fd3010936262252dc5ed0d49295e32d8e768b5f139c5a8415182a216bc4234a4fa1de3ed2526c19d1dbd26360ea927f03bd232608a8735223a0d641a2813f07360c9c1948b4525c115762aa83cf24d90b4e13f8ade819f1cd4067427b85a609ec03388c907ce051c85b8a590aba0f742378a570b922aac52d8a5c91930b4c094827b00ce263485b8a5910fe0ba46c042d39552) (q (ReplayFast.packedGroup 6 0xf4409a84c9022a24ec232846b261e43e499f85411226240c48793c11201150608a87030af215a41ac85610db2150473a44d186ca10cc380811512761342380c43307a2156e26491de826b132408a893b026a156c8ec84d191fa23fc17784e1074a29cc268949311d50f4621983d1028e44aa1e8c43307a2156c88e88dc8ab7052446e43d186ca1c0c219854f0e02156c1b287030866153c38084e3099a045449d8fbb069a23f447588ff05de0f42334c80d111a2a2a21cc4330872051433447b5a8da036c24b4669a23e44541b287030ac219a4464954f21560d6409885750ae2477c66f867f267e3e8a334c5790ad2232436c4561a23a12e43fa851c8a8315e400e82a521561cd41a283268a3b0e94005801d01b651b424a443988660d94098851d0f6a10e448b87f51f6a20bc86a866b0a8110e628e83650f6a1fd408a81310ac225bc19c883f10761fb4177837b069a10e425c8fbb016a050a21cc83f0fea25bc19c82ef106242cc2918669126a0fec21c45618f6a1fd41b281310ac220bc41f4561a1aa284c2b088fc8feb14ec29447b58a3a0d9409887b50efa1fd4373883f105e435440ec66b06a21dd23fac13106ca14743da877d0af21c0c2b486d90aea15c448389130d8219fc3358fa28f6b0d9426c83a908ee4f443fa89030f6a241a3fac3a908ee4f4428e83650fea2074858892a903b0d9437395ef02611fd61d4847727a213644a689350f6b405c98a477d922e2534539896e8a831b9c8df877506a2244a29ad00f123914768ae85410e76392428e836509b2466429a813111d614e446e88e105de0fec47e843990761fb441788090672436cb03825904ae10e22a0c73b1c9214741b284d9233220c42eb853522ba453c47e45358e76392428e8367022a0d9426c813123be1df426486550286024c8cc882f10124b041d4847727a2457447044338a820d9421985350261158633591be8a6b002c00e8019002614d42b0846d114115869be88aa8a8310cc45583650e0604c445685610a822284a3485c91f6a20bc737880921aa053454588bb116915062b08131115a15d4005801d0ae2150445a86750cb6415461a4561826210cc45588ad06ca1364005801d0032004c4598523233220bc86a91cb0a6b14d445a44d7868a1d82219c43311660d9438184d71cd6530a2a0c00b003a00640098535a2ba225226bc93b02121cd429b83a5279a1d8c453832f0f6910ce1d2800b003a395421944d18dce459c421443386ca10cc44f8a73114d10ce2198e6b114d10ce219846309ae134445944d78866118c456847d06ca1c0c098800b0aea00742b888bb01ba117433a907c89a30d9445684d1103a22d2268c00b003a00640099109112910ce09888a309a210cc23588a089a31954a0c91ae86cb135c2688365026215d42b8846f0ac219d445a846f115a196c005801d1cd630d2268c92306ca13ac2a4854109a214d448b86f11e9514d61b289230c3611bc29a461b829642da29ac923211e13441b28a0d12de25a41d285750ad214cc29a89350c9218740a5846b240a399a280c0951aa913461b284d10ed604c42ba8571029611bc33a95fa89a315041b287f50a66241c238851d021604c42a1853712261ca429a890307f6140440c861b1116202c461890f08d2240492084d105d9230e32d8877095247423fac7f50a820d9409888c3120e11bc2358465121e240452f8902918739ac1b247f586ca2834491448389aa14ac3e087c30bae442c241837f20d115062a083650fea04c446186810ac2246c2328934923711ac73586811235230e8ae846f12d11506491836506a624cc2a0846f11861194497852f211515061b289230fea04c439483530a82039c7ea493382620d4c1b289230fea150407389332a3524ee2a483a908ee14dc8e949338f8a1f24407889315091fd6491836509d6135c098800b003a0064009846f2816158447f83530a9231fc07586e5285e4ae22b0c9230aea15c437884af8cf21de21b2c4af0ac2258c3fa836511d91fd625789230ac257e44b14561895e135c45587f502620254075810b025615843e047f5895e135c49187f5115624dc8458355115521f60ba8e3e89af12bc49184d710fa23464858115028a42a4476487d88ca21f44689159028e42dc2b4857508ca11bc3248131074a15c487f867512d225bc2358fd30cbe18747c948d1926a43fc481487d89d639b4232813111c2051c85b84eb08de39b423588f511fa046c46f44d7895e248c09884d710fa234449984eb1cda42dc23788f511fa14b419c898a92672344257893291a312bc0a388ed028e12bc098892309ae21f4203876b074a002c2ba801d0ae239b427384ed01b619fc48f866b1fbe37aa43ec3a908ee21f40a3892d220e24dc9e893cf1282257c394833911a121f643e8933a22a23b243ec4eb08ca39b447044d7895e248c26b887d12c624c449a435d86ba1fa2498c535028e3f7226bc4d710fb56b449144d7880e12bc49181310aea15c42b4896308de051c4b48675216e25bc324865f10f912be49184af09ae284cad688fe89af248c49884af09ae04c4290866b123257bc439834d1266024cabb8c4c9267281c96f814511b92466290849b0952414c8cc44d789ae56b449a44d7826224cc497846d123224ec26b890292774d5c417880921aa19ac1a88bfd26c9) (ReplayFast.packedGroup 6 0x252e3ac91a2928f0b146004941836a4e323ccc799010924f60e5958288ef16c423b44798d921b0c54a447788f211dc2c9924692771a5c3038678920b1d64482493588ea11ec5f9493388ea11ec98f44b1896250e2497c1f11a6524ae0f681f5084a3322493c927125634340ff8d1c925708541008ef8924f348c77f81fd1e892496a6c93ad03e63c2a491d4d91e7524864908205041a07cc7484921923e33f40f78d16923f07d41038cf0923b3fdca3090f092370adc7b149058b3644da47fc5630aca19da47acfbd2b3523beaaa88ef1b220adc6f048efaaaa0acc15a8d96863f0c7c9db48ed8ab2148c7e748eb955623ac74c81f31d1123ae10281f91ded238608a924487e70fcc8df43b787c20eda46fc16114791296295908a8863129421848d18a6225b20a0c3610281131e01584c685db13541764843840a55aa3b4c53d1085176629085d88b2316443b448cf8446404a41bc149106d230e3788d80915b1354a0248ab837e4e52388c6ad0e21229e292958a8df31cf437c48a3a792028a450c459014522560188b448c2b01d430a48898a722222448c45b0145223622580a28bc754cc2f1417baaba05ea42fc5452a29215e1a29452878314e41e04843868a4b32410c4dd12e1204627091448a4f149c8f9480d89b6416237cc6f92999201e299949a8efb00ec06d476980560ee2380c5630ade1bcc2f086bf98fa1b8233ec5251279198639e92068ac34ce43304543840e083466e45418a724c5a0cbc1970a8219f40d581a9193115060cb8c971dae06b47724197832e15040c98195196115060cb8ca503363ce20cbc1910332065c65545358a8214d4757819103323a7a2a0c54118e206740d28edc8a8339f473d81ab1d0114d60c4818f14211406306903e89a71594477447fa65e3662219c6c32bb90f7e6678cd9055633321b2ce431c46095473b433586b2027c96f4135869e268a098c3512041028e0988365026a028c08583df066a20fc4178fe708fe10cc489447f86ca04c409a83df066a20fc4178fe7021611fc21988dc88ff04c41b2813507be0cd441f882f1fce457423f9521122d11fe0858433812a530219ac365026a028c1ef810b066a244c27086be866b0f7c19a88dd02620d9409a83df12921f24449948122ba245a19ac365026a028c1ef843308fe457419a877c88ff0bbc89788ea88670d9409a83390a62028c1ef843302160e949e686b902421edc4168e1e886704a47f4890a87bf04c41b2813501460f7c219847f0e0614742728e3112be25bc9be8924886745740988365026a0f7c21988ec894741744af447fa156204c4a0894b08e3149468d43df81460d9438185790ad20f7c88b86d8886f1ca4208c0eb22250f7e235813501460d941d293cd0016007406e83df0a6a052c6c243df874a4f341ef90ab00160e949e6801d01ba0db4381841108e2118ca34843712ce17246fa447180160e949e6801d01ba24146c2443780160e949e6801d01ba1c0ca3480eb1ffe37b41f08df488230e949e687031256118c4a394690b923e721efc3a5279a0f7c2088e311295104600583a5279a007406e83ad1bd90f7e005801d01ba0e941ef83ad029635fa1efc4070e0615d42b4894b029611bc324903328d2452a1e8c4d308e2150c1e78820814710441ef83d101461cd409a83650262119c21b83451176128c4968963119e18f420787610a761ae44a0866b08da11fc48f44a382620d9409a80a307a20f7c21b852509b222ec233810b233220bc04a91492b0e48ac49a84a3242d10de233890b120613641fd9315105e202404a91ff2b0d10461ef83d1014604d41b2813108ce104449689030a4a0a6c98d882f106220cc7f3907322162042208c46d010607b49de810b08ce10dc14d85010a762d1c2b0841112823f7c42f4411810614bc1fd9315106241cc40194d30a8210422b0c083123e247476291870a83082c6924501868a020c29783fb0e6a1d9430c8411100e1ef4ae444378216242c26c885687bf11bc05143d1814611bc09a812906da018c1b240a3814622ec1e883df0269028e1e885750ae219d409a81290262006400980a3267e14021efc05f06c90f461b283d107be457447688f50e06002c00e846b28d2237c73580dd0b9237da1efc54107a2254c49d8109086e0d944b481350ac20f7c490456188d6254a2a0c5750ae219d421b83d1026a0d9409885410cb6258c23583650e060e94a3489270b923e442328e6b240915062a0896308d61c0ca3491a1124d150637383532572224483c80950eed10de1e8843706ca04c42ba8571121e242c26889170cea196c487870308d62404a3491a089a3457446e4439a2ba01421e8c439086e04d409884d122ba0f4446e44d1826204d41e88916887304d48a48130886f0d9409a843709b204c48708558886f15d42b888bb0cea10e421b814b12c510e60a58952886f04c432d8135016a35ba219c0eb012a561a1e8c525012a0d3c6114135887204d42198365075211dc1e893d10fea24b48c6894087a304d421c843306ca257c1e889410d82453c40f85d70ed221acb0588d087a304d421c88ed026a10e44af836508661c0c09885790ad2281c04984370db60f4221bc00b003a036a1e8c3a5092a125c2728539123e24b41e783fb086e2034416910b2bc104d621985ad08de134409883650866)))) (q (q (ReplayFast.packedGroup 6 0x36cc1028cd089af259415c829b09ae273c1a2876106da44641a68e37073a3ff40608cf902e5135e4e784d69b2700140398c710962450226bcd9309ad17de84d87170bed364e15c909f068a0a6c97089a292cb0ae414d863d06921d84970959f1176566c29d8d110ec21ae46c98ae512ca26b26c9c7610d7229b485089a292cb03ac8a988ad05ba20541cc8fe712c9344615c8aed134a1ae407595f30f82175c4568adc98db50c43524bb389c253a215cc29b05720faa4edc53b0e621b3c3b142b998da3fa41a2829b07160bcc4ed863d05720c8c1608bb29907320c76881ef1db1320e10181f71d992ece06080c70d3e410215cc2b90a763fa41a2838b0e6a276c314863d05e611d4636829b03d6046403583270e0a0b045e38bb294e731c400a80050a764bc47b184e5246d276e15c89cf8a7621261a293ae8fb3057453942b998da3fa41a2829b06da0ae40b980c125350ae614d87d91fd2052c4248c6d028a0d1414d8467139e1ae406f88ef05720e2c160833b1b66376c1288d9a939f33648cf89cf05ba0faa4e7c525139e276c19d8fd493b7037c4ed91cf13d1276e19d8dcd2512364417981611301273e4e789ff13ae27b419d80832421273e085833b22aa0cec5c78b5b010638b2424c45b18da3fa40a58345233e0a6c1b683eb2a9a0b7417a89cf253605cc42489db16a62e04041833b1c59276e5b289db01060d545b049cf85360fac17982dd2a9a0d5c6368fe9028a052c8cf80790172273c4248c7713b7042c07589da98ef0d545c249db99065812424d54d1fd205140a5919f13ca11b442449cf81be273c4be8d931b6a067c63b49cf939e2d942978b52939f4aac08591fb0f81270e00b93a09093276c4e789f51092270a684c5dd232531b614d8d110c7a0d143b08fe1202531966328195032631b2632cc65035a3422681cc691a06066c6904f159e2a36c2809c3571c6d3f861f5959b05ea14ec7f04f159b660a9c6d74d178d3251ac33f4d11868a0a6c57882f307d524be0f981f11a69249e4938d111a2e07cc4974d179a223c541048d169a23082c10681f51a21403e00a80070121301e6038d8a805b00b40484f3d83de3cf27f4c3571fd13ffe23a95fe9fd30a6c8984f5ba8fe0282796c0a11c86388c7538195224239ba753d50b1c853a66805816900620332730cf03040e3c9a675ce9519e63a92609cc1319d538be7968ea7040e3d6a675ce611d3129fe0ba8e2e8a8729fc2a18e0f040a33aa53fce0729f6338a490c92114fd3f7e018938f251e1c72713c53b192235d47134f638a76125a66bcdaf1b7e0aac6d84cc99b4208346644925924a07cc1008dba924b332c0fa8cd6924724944914e89a672448438e4d959aea43c2686c6f520de0b62679c1ef03ea3b1a621c1ef040a346261dcf631d4930b63038693207129fe53f8c2d0426536a616ccf303f63432609d3b31d1207d47584c079b1207d46ca4bbd980e304c5de4c2bab2e3662609cc13040e30ec1548c42982730b41548c2a980f4e5c7ef8c13041a301a7efc2a9042630ea7eac35510c93f4e1038dfc9f7717042da85349f47362c6d882a91b5d3e4e07593669ec73c0c0fc8d249ec33d547a5c2131a493d16035904c9e77340475281f31d293ce601780da9e63176c83d4ef7841a3ac2772ce011dbb376415b8d989daf47c48904ec58b46493a757d3251e1e07bc0fa81f31d6a3dec11c8d2e9d4706dc8904e9fa0de572a740c1fb1b7539869d88ef69b1336ac6d082071b1138b617484e11c59149e1fd85269caf09cc9968207040a3502725cc712ac24a8a723ce7307263d52722c35b0739382618a902a99c32d944c142b5822a0ca2157c2af19c2391c6bc82b3056a3824a308e4a99c30aa415582a71cc23834a308d7c855f393c7228ce1055e35eca308e569cfb15bc80c4e758e6a39b629e94209313220c3dd811c92d3260c1aa8a4890a325f41aa8a428f4b0d5452345ff930a38c452444a18a72139c878440986a6262437486eb09421ca42a285310216213c44389692bea1f0485987a511a217fc2c4820d081221424b4c10b12d1399e13f80509cab1cec9ea4c9589e63252691c523067929fe4908ea11dfe07e4691458ba1aa43bc53f45538b1636042a986269c9334a475581f91e11387e15482ab1d95127e24f89e48e0b07ac92981190a351bb638286ec9beb343c10082131d11111625e84449bdb37b46fa8f3105523a8a6fac2b705563a5a6f6cf3d1d320ac47964deb8a6246aa6f0d3cd10ea40da6ebc3911c8523861b388e09b03162c01483b49aff0d441a789ca9763158c5d84d6f91fe107a35bc6cb0d6d355689b871a9757056c18c8baa9a6705d46758e2f03f2383a68ec53922c533f61708d7a99e3167c11b842499bf1494ac4811c99b313548c44ccda5e2037a4aace3112a932c66d982591bbd32aeadd8ca59d7e0aa47b04c9989c64bc2015c02b10a9325e7a48d6b04a63bba63fc00323b9262ea30898a98fb05e416c40e581ca429a638c0052375313627385970daa1c6a61ac25d1c45308e988942697fb1354a6b4bf385d21b146eb4a9585ea2a5483b45978b2e16548784b4785d24bf25a2d3fd0e992aae0a68e62952b16543914a7382065652508c531296d262e80385a32ad925c601d958292db0d3ca78496986a64f0c4c449678d0a23424a6c2b52141) (ReplayFast.packedGroup 6 0x33ea65dc211042634c2659cd3b1d82083c7c242cf8c2a0c7a166c2cd059e354227bc4f723d1323e29984e32452165c6f0440d8cb61ca4296861d07f6527c400887b0819322e32e865f16f9320e18b8af3862a185428d491da6222474a139512942f138ca1f8a6f1bc116465638adb15a22b9452f8050894f129c2c846b58a9e0a94a9386b52c25265e04f8a0692cb00dcac1492f86a2265a0d3ccb91d7a069c7c3491b9a6a3e241008f18902f41ec3b047d9840232ca3d6c2e1142918a61838c2a8b7f064429a45b989b6428a2d7cdf51e16343c0fc8eb0866b051419a44b585d23eda15cc47525ca1eb209cc13901ba081c48d413985520aac67f40d781ae3d7475582b71ed1037667a8e97041a3aa206cc56715e5001e4b28345000d035e70f8eb505623dfa02dc6350c764d74880803d102e48da003c00700b600dc037c09d251e1d8202dc0d900b6001c14d80c11c0d016e00380bd01ba0a6c037800700b6035c74784b501b2322c0d6846709ae18d409c82b908da285a25ac0dd000e016c06b80d903e20304706413987ba47ac09c81f11d6e0f8405e8c8e82733a341f080bd1915036606e806f000e016c06b80d903de080c0608e2881b3037414d806f0572001c02d80d71d1e135c31a8467027202f406c846d23d612d41f08a16896b3d040fb8efa863b000c00680908637010c2d592ca82730a6c0c781a719064e2c06ccca703ee327206bc29b0142035c06c8f51034e02f465640d98342067c05e8cba81af0a6c7618ea5035a02f4649405b8572037402d909b13b6001c23390fb2b2a403c152405b853612d41d0400781ba01bc15c829b01ae4a5406c85bf13b616bc7d3831b0fb231c485686d7090e1244003875125da0c7435280d10b7a015e02b81d8800f035c037829b252a036415c80dd0b7e276c7d3831b219a42b4243849118e21f6429d847508ce1d94314845b21721014725851b0006001c02d81d90b8203e40a2813907390c763a892ed0d4a16ec2dc8e4086370ae406e80d700de0a6c94a831b0b7e16bc180431b85360e8425a80a1018e0c747618c93035a3a9206cc06f0536035c94a80dd057216fc4ed831b01b212d49288f52896b031c0ef40d98716565415280d92a590c6e06b806f05364a5415c80dd08ce12d42df89db0a7618a41ce959508da0a9418d8015000e1cd48a0845b080a12c22dfc36d02e60e8484d80a11c2639bc0d08e42896b01bc14d80d7252a037415c836d0ec21a9425a86d302e60e841ce955718c6334225ac9cf06da05cc99883a081af01bc15c80d71ffa12d471e832a896b035c2d1817100162bc40ab80dd053618a42df83a1213606cc34a89db1c4e15f425a84b70b8516fe14d80dd01ae168c0b8803115e2000c15c8ffd252201bc191838b03ba439c78a8dff049e36b206bcc910ec2517406b4503a6323cfa195c735065513be4978f492a1a3492020c0250081035e578846d0ec2037414d8f6321360e8438e814b028a13bc68280d70006027206bc06f057206142df845b0e6a431428185050a16354419580d701f1341614d876115e203740ee805b0139331e77e8d2103fa3d0a65acf411a3e07f477d4c6d83e60824789492f925e3c641048d188b5f1f642d74a4d979617dc7818edf04ba3d322fbc5f71de2092c76a45f78492094478d419183220c7460785f71e7e062477545f7831629320c8ceb51d4a06a40c88c93181e3a0a2eec31d1d6a3a940d48c92863b0c7465a819d19590c760d1923e82db507c0b6948d1e9105b688881f11d490376037829b0d3e037406080bd074205b418e8f5b09af3a2c26b85dd03e2082c74845dd9d4207fc74244d79d164a6410893ee863b037414d80c107421a7c22d80a308ce09c484d85dd0a761d944e1919282db072c61240dd8d3e1d8422d80a308da01bc15c829b124e03741d0871702da072c180416d8ec20e84138816d213617dc05085b71d4d05b63b0871704e214ec3b283010fb2342206ec29b0d3e01bc493836d139e05ca037c31d00de03741a2814b028a1d8445d88490a76344206ec0dd08de01bc18e896505720a6c1a288490ec2140c282853b2136553c50d8af10e2e1c646369459017a334206ec29b068a0e82037cecd0536052c18e8965057201bc23a853b1b2101be3148965053601bc0f5800501ba0ae4006863502e2031c4c640dd85360d14869896506da05cc31481eb000a18d426b406f92ca18a431a831d05720a6c1b690d303d60d1439a800d000a0054039806f02960e2c193902d0ec614ec84d817301ba05f40b68a1b198e1a7c9a34cc79a0a4d5466382091b1534169a28d051db2081473f4d91909218a439a834521a6364452a4ecd868a01ba016c06b005938de17c871c9b2748840b6406f85360e741d089650c7618a40f5807508da01bc84d853b14e61d446c94cd18a863cb218ec3450639135e0b69322863b135c31486350c76056c14d873508b61a7c05186151d9a440466883990e461c7418e87570961334626b863b0c5211b422d86151c6e259414d909b00de0e740608cd09d9b135c31d862908da116c30a8e3712ca0ae414d8ecc80df07ac869838b001a0014037806101993b361b6954f074207ac8698173000a02749914e378e6a259429d8d9303d536460f580050e0a02745e34cd186da0e641ce909b02e6037c990833b1b22)) (q (ReplayFast.packedGroup 6 0x19a21bc27d1ea10cf67f38df485130a242378289067a1da487f84590cf6217c56a90c9106e040405b80ab25c20d0c7108a53010610dc69f433d85120cf445d814b08b219ec73b885f90be19ac32e8b6a952311ac5a449c186ae0e7221bca930c422e22099c35502650cf6144833d0296116433d8e7710be19ac6848b6f086e2daa42fd2b517150cf6144814b211e442419e44f78cd2217c41687fd210e03ec89443e98de24d6c87a433d8dba2b8499e8e7885130a244648289000e13dc14488bb067a13dc3b48101051222ec1f482f511d30fac0658cc487d30fa44748a911f6a20cc885882d105e202492b904b05d21b9c2558d09225221dc4e0845513b10fa61f48b8a952329b44f44a6582f2413a27bcb7f13ca042c14488bb170a0d143b481010a5e31dc93c886509360ceca748add15220b741ab9382851313dc57184f705121da40808add1f6a20c41d98a53139b0d0cb0844f791a60a261448a6517060cf627b8ae485130d5c5328b831f6a20c4839833d139a0bd414443b3a16641ccadf84ff076529965c1915d1f6a20bc7f38ae314ca50643398df5934625245694a658ed22e0c8ae81011f6a20d442e84db1346014488c80eb1cea29925c1cadd13ca03ac0858b830ed204041ab8df51702423c17a8b850e5253ac54883432506444c5bf4df581d6042c5c1915d1be939d630e8e289ccf020ca4b4e2984ae09bc347476988ca1da270fc10b24f1216e2d887228ed34abc0a28407021e1da4aa6885a9beb2e1437387291c3d216e4f2810b170614c46fa8b850e5238a45c080df067e211442d87bd0d7255e2714c10b170a1ca407586e71c3f31dc7e34769880e043c5bf8e1f170a38a4203810f01be378c19d833f0ed22e0a71ec729222538a61a2834317062a4439495c711061eec42281450216279270fc407021e37d68ae8adc9b9b3d241c68f809b231b9c83546e3812a1b8a1f9d15d164e2ca45958b2d09b219741f94d8b866657c26a8c1fb1ea9348e1a38e749a1319744f34863869e218a682c33915c533f688d8b909593399c1be497ba6461d2e869816c821f25ec3a5810f02022b245038093013e119c67d8a0701263344a55865516b73ed441d87ed106241cc41788090a4a0b84199886707022d6c0904cd19f6a20c4839852519a213f48a34cfb9f6a20bc4048b2716522c6484b925699a33ed441d87ed105e20240868b8f16e20b84199915b24ae0e042558b4e997714945948b19165a0ba4335931b10ce51ec4174ac98e9625ec564810e99630b84618c33321e52b268ae8ac911d323a45c74b5b89fa12ac13f843d16d52d665c587a317212d5e9b1884496ab2114b0390db09562d4e27e8b4f84b210f24bdc74b12f6043a5a1c2e121e525ee509897a961b0b846e7497b8aa205348ae80df12f62b2467e8b2c95932b24536833313692b262928b0d05c22b224bdd15d09b6149416e82f712f62cb44f680eb02160ccc876497b85ba3ed4536883b136a3fe44bd4b0d8a4a4374564cfd5136928ee3359576941b20c42ac474b821e234c3a548e79962376a3a5c10f11ce1d2c7da883120e627348ae833c939b149453689eb2bb6346a3a5cfb5106241cc1ab908f05ea0a2419ecb9129ce27b2144c0df05120cbc1a18fb5106242cc839852514da460c4f5898f0e960cf435c885b13cd0a2606f928307d23ed441890b30a4a28344e68a6d13d61ca419f8d1b0e9a348c6ed86b9131e23bc51d82891b6528ee12886892b86366a506d36705ca03ac6e6833f13d527364bd83031475239e473810091d3545c4f648e781be0d1495f876986da1da40b98d8687d329b44f343038a4a30c2044c0890605043e06f83e90a4a3ed4418907321662b8c08783e3108a0cfc68d8ae109fe1ae442d8051067a294c1a18de290b7361c6f1839106861c7476b8ee487d3216c087cfb510761fb441890730a4a136c4748ab511ce0b8419988670702428c08e812101d203b4010810f07d1216e08088bb15ca13dc1a283590e6a0454193952727a21004194853d0ed24314816902f1f8513de53689a2820304045ab84f716a6136442d8559105e43544e6810116ae34145ad84f716a628345048b58941b28345868d0516b604045ab86e7000e46dc5aa410190b62b24586810113992b2642d8ac9139b32ec4e64ac9959213dc7da8b529593216c6828b5b105e2b241ab82f528562d5451bc3552b51216e42d8b0d141b0ccc17084f716a6436c682835116b5216e27b8b531a0a2d6c0a28a6d13991e8e170855b84fe581a27bc4f719a227322a2c55b225513e639d844489ef13dc51b846b168611bc5aa84590b9a216c5a744f79a122c3414a909b02960e7c1a684f70a322d6227bccfb139a342458684f7000e2d5227bccfb139a342458680eb1aa22d6c2a2853708b2052c506846b169e424c5ab8b430cb60f3c26686e70cd21e8c27c84f699f735445ad8837161a33ec5644d5191761cbc29b8b0d02022734222c1150a9e0d9c8ef84451f9904066848b531a0a04045ad4d1186660a12431c863066642d2687cfc508113426684846f16a934266848d0516b534265648cfb19ea2d62682d15d159133ee1a88cfb16ae041c23589cd16860bc608582f099ff137c7e44cfb88de2d5467d85ad139933ee13f93f499eb09fc4434cd1828e32ee88a8ac8996732cc65d8eb9042a) (q (ReplayFast.packedGroup 6 0x34fc1678d0504fe35dc5c18fb89aef0dbc4fa4d3f859e341423e80df1a7e3ee441d87ed196134fe576827f140e445404f80b30cf62ddc32f8dbc9a132e5caf589fa92cf1ca43d987bd12cd33ee26585c12b5d259e86a888512ce1dca619c71f20461c8a0eac15902ae0752494c5f50a6916464fc89d5130630cc4e441318aae04c42c885ad059e33ec49482cf026216442d6855719f627e4682c33319b309fc1a88cd923860df267dc36f1401155e26a85568b2304c42c8805108b22b642328acf14be11ac56245918262164419c872919b201422c8c2cf08fa1164232846b0b2133d63de888527e504c61678333026132a632e80508263209c1b6813108fa32a406f8d87029a0d8c67d4ca988fa33d49678ba31952280267ac9f5172e32a6503911504fe037c0598dc0826314ac654805119ea2bac3648deb02620142654caed259e2be2445c25b195104c6445813099eb133c67a4cfb86a2379a169c65d06a21ca41694cf584fe0d444344cd98cba0d441694cd1868e4a9a65dd15d15d131de3648b98986717348f746458c8a4dca5c8c337067209ea4e3c3ad138d2e3e7c083731edd2e3687495d0859f4574167836d05fe559423e8a9e970f27c48cc8b8385c20ccc8ba4b6f869e26a25b6c27f05c245d253ec34724a525967e182a48e9f02cc241d1df06ce1324534446986ce04541964463847e25941214435847e51bc12142cf859e2db423182dd2bf20d34241836d0e76482432a845709d61bc48ef915d21861ae419988ad23161d3c40a84ab134213f4404843488c757e41a6848308c61bc42348a7d0de2477c8ae8973133a42644cf448381d6120c9554b6d88fa037c378836d23be2d6e0a68d86968b4d6c29b86d10ebd19e62b7867895ab43f49044ac9a2ba2692553d2cf1355209e1a78ab88cf315cc33c42cfab5a0b3a175c5cd0d210b3e167882720c60d341f9846522ba0bac4cf4827859e0dbc413846522ba267a4ecc99d134224be32f93d2904f0dbc26a88271f6a20ec3f68333125e09fc2ab89f8925f0b841c048278aae27ca1b7c10b0a560ccc0908aa70f650b3e1b79063080e153423e83f3216e14dc22c80cb016a037c6a58dc117d209341678dac87e70db423e8375829a4aba175c36d02162ae48c88b6501d64464197833709060bac0a68a5506ea286a1b7c36f07e645744d543f3867214acafc915d069a0fcc8c18051088b09fc30e8b4487e741cc3f38ac886df0d3c1b7836d218235dc07583f315720b741758483066e29040a68aeb1c76019a1f9d6012ae90dbe29584cf0ab220bc41888331fce202483985d72216430445682ed07e61ae41d6836f13f227244d5865f206a21dc4c184ab05d641a21f9c4cf0ab220c42eb90730a5622b417683ad06de278422a89c886df0ce43a1811d081623b219ec74311d904d609a844515aa04d619e8827051204d40a6805f22ba268a19ec3f3104e0a2409a814d0762017c4f6835113da1b9c22d89e513da2764439810e826b0fcc41383b1125e115c177915d026a0cf45ad836f16d71d04acf827a96b70bbc19e8d0506f50cf619e87e4925f0bbc5ad87412b3e09ec19b827707021f947f390c1125e27b25adc2ef125e27b4a598b90904f2d6c41383b108de2e047da882f10122b845c0810f140e52ac049809f0caa4b045b64b5b904e2b561d883f308de2e040868b8e953312b424d84e8904f209c543c3670a8a477c26480b514d1209e1d883f308de24bc5c28ae5140e024c04f8cd08f87051c2a243f385122ca441383f3051226d40758b2d06aa4aac3e1910b168d209e1f98289104e2c940878ab5140e024c04f949d1975209e23783b08ab70b84a7444bd841a37f224fc2e1150d11168ae8ae087e70a2461943b18ab60ec45c383f3125e2e2a1f9c4bd07e6111424f44bd8ab60ec45c389e700a245749fb8b8a888b045439a85370a920d9c89984451f9a12f437d844b104d0ec624f83b115c216b42ad89e911a303ac17094c48763156c1f9849f11a216b41d895b115c923462ad82ef153223442ad4ad3a96a46148bc48d1a2ba56c41778ad4893f156c24f805116fe533c46889e6954f3f9c860449f8ab6127c5708b811f6a20bc7f388d1218227a254cca991345127e2ad849f1f6a20ec3f68a5384fe362a468ca070126027c5ad86552956217a24fcadd1426127a2adc289156a0a24593855b05122ca48ae8b6b1659156e1448b251652156c5038093013e33ea2adc28900c626d21f9c3f315c20fcc02883f315c6156c1f988d105de294c5698147154d2b4e5728ebb1345294e177827f2c0e1f947f388092182268c0a3845906ce4b7c569809308ca4ffc08048d187e6156c19c82ef15ba56dc7da455b87e60a2455a43f38512294c1f9855b17122e348ae95b11721156e529855119b20a2408783f30ab220c4859855b170e1874468915d171d156e529828907e60ce42ad915d2aa22e2a2adc55119b2156441d87ed05de156a1f9c52507e5294e1448a5316de2e0c5c68b87170233d42d689e897070a245298b6f170656c45c44b838512294c5b783390e520d44ad24b6f96522c9c5928b6b8dce387c2d689b494a7294c8ae8b8517162e3c17785ad15ab2a644f64a9381d609fcada4a53851245745964617a8ea475c4a4449f85122c945c0814d093d100e2018616906f0d0ca0a47698c42) (ReplayFast.packedGroup 6 0x1cd419982e10fd6436c4cc834d068e0c9a141c5470bca042c8ae8283172e0d4c19989e28507124c081935d074a00f463880f72ac21b4c29d84e725e60db40a685e522ba0a0c249935d007a1b4c29d84e708ea1be4195428382160ccc502833302162a8407582e113c60a0c2748ad309be2d84aa48b4c86570e9469183471f960cac91b8fbd043a40d4a56948517e1179619989ef22ba27622a3c5e5299e151a2f2c5470a4a279c1998faf10761fb48ae89ed06a242d22a3cb7f22ba2e142a389e488130d74008813108121794a678b0d0ab626b23f5c333296a1f9c3f5907321de04749ab8083139655244eb45e58ab62c34576455ba6ba0e9424986d30a76139c378906324161cbcab18c4d0e361d8c30387fb060e1adc081857c88132b7443189a287b7061c253401186ba0dd4008840881f3139c36a85e50e35004600880f9299e0f6c1a9833305c23aec432855b114e137c22f8b4a940b0d4c4f1c0eb05c228121edc34f13c503e6008833301f20f6c4348525130a136c17090a300a611b44e543db866600441ed40f98666004407c8a910d72284443485251a362802508c33307b7222c4fa40f981f2533c1ed49e38a322e721edd4890a322baa07cc9a5066626b4aa889aa802345741b695ab0ce219cc44886f10a9a139c23a90c30d9a1b548688011003603e4265846d07b5254633995aa90c7218c02845b58a72552c3228d7488130d741b6814d0b6a1024a67895113f23ed4170883b135639643f682f71a22260a4a8c33312a255444fd49519f6a20ec3f68831216641cc41790d51012136c199852505c2199442290a3230604741c084ab095a13f4027874d00f209cc34280cd27f239dc8e8844313c5102650880eb08122e744a7c35314c110261998a93129e25442048b9694230ccc4f789d999b227d22dac35d06ea2b24a6785b490c7042c29288628b6b2b2419985b513f22db47da45b5866614941b6814d0b6a0b8433284db1f6a428c255882f106220ec028804f101241cc3f694ab108a04741c084fd00f209cc9fc947113b916d68ae873b0b6a1e8e35c84708b6b0ccc292847509b63ed44178831101241cc57285b50f4614e41dd916314222762564cac918a623445ca4c53959245745064a1d85c2137c50e4a0d952601421bac35d06e904b6239812d20e61274506437586da0dd2204c5310216416c2044b83867237aa1e6c4931cd60f325bcc673241121b623a88890a723f6443648c7918e4b02508c4fd14212dc62dd84ca96b30efc24a4b0d9a0a0142476c6f509ce11d447682d495cb04240904a918dea0bdc82b435d86ba277e199888b85c20dee1a8950718a60dec256849b22fd21a61a895a086bb21a41ae885f828e21fa3c6c47514de400a1aec86902620d74ad68101020e11bc22c8b711522217c5ac878d242921a61ae81312b5a21a4445499389260f3608184930da614ec23a854f022a1cd41e687630ebe0d1c800805b077921a64ef8ae509261b4c29d84e708ea153c1b692f125e603444c98ad1066621a2572ca1315c9277e5c284930da614ec27384750a9e0db497892f301a22bb44c9c6f506c61ebc476c2db05ee0bf2445d5ad06ba284c44548c7a4023eba445cb8315a22be419c88699f6a20bc41d88090fda0b8433290db0702039c255834d04b229a443b809f15b516d619c85b48f4701445678fb510761fb43d145b58c3a460c476435d92620d721e6c54f022a033a1aec467026221a429e84070a9e56e408a87350a520d7423a86d309264d74aa484e711124f448b1841707f210047e5832f068e4bc49798103001e034488084cb24a60f341ed832d0b6a0d3439082dd06f61f943f5880921de3ed45cb88c716ed21a620381312b5a0d7423a844f09ce153c43486f501ea445450384cb012602cc1e6888b06663ed441d87ed106241cc417880916862e8c5bc82e1108a264c86d488b8cf62e5c5bb827f232d21a65768fb510761fb46588050904f4004325435d821e2e12141c28306e6219c5cb415182a21f42098c35d02610b3e1418dc082630ccc167813110d2209c4ff486982620b8423e80df10d20db40a385ad05fe35ea434c3331a7e352c7dc883120e620bc86a8351161a133c098852b10d209fc44589f723064d9422d89de9a972c3469f8131059e57ac4ff4b0d866634fc586835105c2437a586c2cf026234fc57b8a070126027c5868b7a9a7f04c4167835d1735222e4458e0a96a70c2418782d487e71bcc3778e02826304c45a9846f07e534269678a0096a704c423782cf02622d4c1ae8a1317063424909846d158d34265c1873515a2427c8b64b8394262bb25a9c2cf16a60d761a8835c96a7155c5ce8af9140e024c04f8b7d161b0b84199852b10ce3ee486f84ab105e20c441d880920e61fb4090899396a60e0219bc3370672019a1b7d0a110ce1ae4a9b4131859e04c41b790b708b219ec06580b508fa037c6e08d4b04b637fa1b7c36f059e04c45c18d091f7220c483984cf06a214ac23e836d00a2284c0a680df066621a46be847304ee0d1c4c9436f97062c341b789ee961b2e0c1678d0906a211f406f8051222a0d8c5038b0d01660bdca428db486bb0b84199950906f612b41ae4d099a120b841998b971f72437c4338115105e20c441d834d01ce12ac0a1880920e61fb4049809f214e0e045a98b789707)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c06084e30a66457417f8f6f00660d1c48e8f52869f04341a9834f05de12bc270910b247a41642e489ca86a70d3c199846508de10e44ef8352887311bc21c4353821a138417789fb0b9e042c1a9434f821a0bbc4118c5710460ccc1a744af900a04321a7c27f09c6051c838810d05de11bc3a085ad0fd612bc3f48347069d208e23785ad00a120163f48a528feb0ffc1ec91d48fd748f402885c9158d1f961c78dd68f8f083448f47b98dea2a521dbc585076d1586386856088d31cec234478f844a3d123a1c40b1b011ade37786b68a03089c28042ed8a560bb2367c0472ab11aee2c388428ce7456c086441980721062337c83f0219004638180108ccb19c43368673014615f22f1d20b0cda19c4ab980a320f507560ea85e28bcb24cc3c744858b4612122a3c59b104509fe13f887e895f1c0c1b682ff05c6393a13fc46f04fd11166b582531e910df637b84ae84ff09fc0a3846508d61164065810d0e0614cc6478a17026219ec1be89f927ee2e8a1becc8b1eae56447cd43779922394a13fc147021a4574028846506ee45740a380511526043417783390a62267c30e827f2c0e1f9c83990b327e61d0c3a643779c4a26aa1a7d4b504f50a1617785cb29fa0a12098c6bb021b04340988011069e2b82019c73b09c63f946f086cf0a6611d42a4803303be077472993610b8223d2086c37d069e00444d4834f0022042c1b6810d08de01448f68fb720cd0d3e0088131026a043423289df06ee00441a7833922ba2e921a7c34f06fb217c086434f86ee00441be89fd021617945cf827f069e03ac3e3437d802217941be8b631526274a1bec5e5088a0d3c1be87b8888b179400889f704fe00444fb861d0a62151c8c1874d110a1fb42224547a0e61f9c222c2e12c0d0df613f8531088a0df427f94b886ef0ddc232810c86ef0ccc086866508de19bc00885470f7209fc170801106ee1f947f392ab22ba27fa3dcc01116c625b44fb466f821a19bc44595f7172119be332833319b20434237801116c627dc29793fa8ccb16b408645e588de04322a3c34d069e45344ff44038cde07a420143d98a961bfc1ec445d8cd6231a1b9d2e526220902169c1150e760d9caef87f52a310a0e1268f18821b0a0c086837285070b4c141801113fe533c5cd42d385a6153c1418131002204d423a8115140e024c04f837308ba14ec39a851b07f204347da883b0fda20bc404801116f60ccc33282e10956436c5a7838088bb0a0c199886906663ed441d87ed106241cc417880900222e945bd866505c22d521b9c2830022277c5cd42d3850600441b682d31f6e0ccc86d835115ed0a0e8ae828286bb12ac09084fd08790a0e1ae801105062dbc22e4283850600441b683671f6e0bfc7b8428386ba0a0c008834d026204d447c88f72a322bd47da883b0fda0db41b98fb72c0d0dce008834d026204d447c88f72a322bd419c873b022a55ec292836d04ee09441b9824b14b20bfc68d8ee31d9e1ae4187821f19d113a688c89fc88bb004488c89a888131cec2348a7d11c10dee1548f3286bb004465d428385060dec29284db06ba533c008827f170d0dee1418011172623444f8435d8022533c4fb42d380222ba2141c28306f600441ae9115140e027c05982d3021a2e82169c2d304fe1974538437b8e761efc1aec28300a23ed441d87ed00220db47db8c3085a72dec13f865f14e10a0e0088b9315d24454503809f016609fc5b9865f22ba29c202dc6d300b5033e37880f90d9a0a0a008c01108de033a141d0d12b55033e1ae80110506033c169837582160ccc1a789e286a714bc8b842d385a61bd4299835313f2124c9ae846b189a119443a435385a60ce4170915d06f627ea169c2d306a61b4c1998cd922ba28021a9c6f5065714cc2358c4d08ca3782178cfd9064a15f2169c6f50a6611ac62684651bc21ae419c8b830fce2d0a167d01f10d9033e00882830a660db406782cf216e1b4c249935d08d61fcc0658c99007a0bec23280c7001e0f1c8f18ff70ac64b8a167c05105e20b3c075894f15f10b3e0858339059e0b4c35c884f15a233d442242d3a79a0eac19542cf859e1ae442782e101d62b9c26f82d2859f14c419c810b077604841678a1d158d0bc6afc846b069a28341788ac48657042c19c853102421ee43de82cf100a2214568861d29410b4e22e8ac6859f0d4c4b38886819f004414185330a920b3c369849308d6326406980ce859f0144141801106ba0b3c16989ac859f0b3c4d542d388ca14cc23583330de257e4626834d1bc21ae44d5899f05c2187413f9160859f11642358465133a268408d899e850700441ae8131050642dc169837508d6032c167915d06664fec0858b4901d60b8486342cf81be279c19982cf1bc60d1c4c742d382620d7400889a306ea0cacaa082d286575804169c33310c90a0e098835d05060ccc169810b22ba0d3c1958cfd17110cae195810b128a250c5c58d0f23210cae13f80eb2b650b4e4f389eb0672457416989ec850704c4195828286eb14bc232810086572834571428386ba04c44d1401180220a0c195837480b7139c8b2853b2246016c249432ba6ba0e9427386d322ca14ec89184930206016e02d873522bd0a0e008835d026210242a38283299e457419589df13f50cae249935d007a5584369853b09ce4bcc8ae833319b2) (ReplayFast.packedGroup 6 0xf644c88349134a571429d954513e2138417483491ede0bcc4f889f506ae5674acd90c50d7209fc14f8323043a27c44f7897d0b9627d413e865d1e8e56f47a143d9810e2324166435d849a35aa177c74104f60d2488b95c4859b00441f3808706ba26dc59a82cd0b2e0f6406f8b2506a62cc41a38363222a281c17780b3013e19ba1ecc2cd0b2e57dc1ec45978022242c17f834713265712166c011059a165c1728a2d156e0a2c364899716351b260088ab7166a2c941a98b3105ca28b406f866b068e0bbc1b186c88b2f2a7c166c54f002211d429d885f05ca0ba45168b31156e139c249935d0da61bd407a92f3206a0b5c89f82d5059a113c43a43d98a9e1cd408a834706c6281c7ff8329013e18521aec01107ce0d743df87e9137e0f6406f89b506a626ec85b82f708d6031c4ba89af00a631ea1ecc01108de0cac23589bb0dce26e4271847505ba14dc4d785c9225221c441690490cd20d1c4d98f8725fa165c07383d90be10cae37a86d306551fa600883e70b5a0d723f3c67b0d8e37fa3dfc01107ce0d741a383370b5a26ec1748f6e8d8f19743358b1c86bb00441ae899a879b1b4c06f435d86ba0bfc1a383cd2b890d761a38337096a3dba19bc7f32b89021e043833706ba1b1c4c887bf05ea26923dfc9a5051e1032364cddb1b66377c12582511b4a29946cd46c7939a051488a8a548ce70e4c72c466f8cf6239a24fcf6f08730e54731440985ca286a043c33706ba021c1bac9f313ea46544f84087810e27340334087810e46544e68a9c810f14c4550896112c62e6c27082e90d860a3c0a2834306b2445404383010d8d021e0a2834306b2447488a916f022603cc934808702ca508c85e435d86ba0dd4204911708de11ac232828913f227244ea845914be2782204c35d06ea10243948bfd06e110361a1868c881326641c0d117068657121bac149214a4aba1b8d11705110d761ae911701be1b74aed8e0086bb052470d92ae86a71b9c53c433780220cdc4db801114262ada19cc44f16350cde0088337137a26fc3948bfd136a11944d8846f1372103422c89b2866f004419c833716561164232846f16422c5459c8a5f08d62c1a19bc3370b5a1ca45fe835180222ad219cc3390b5a004455e43398b5a0cdc237846500a211ac008833915f611642068afc867311640088ab30022046c55843378b5a0432199c6c31bd621ac3d4922c85df004459283470c7a433c3b08de3161e1b448088f83075a11b458042d386920aeeaa995c4850b1b243628ba484ef14c483041db80222ada0a1cee1197104c63648b26821b004455f40fd933600461ba801080671bfc63e4011802204340ed813101fa00cc1b6814d100903f639d866f10761fb4419810d0a4a03f417780110ce60dc46c5834d0b7248f4084804f0b8a06b43df827306da0bfcabd81dd183d04c60ed81310cde20ec3f6810d01fa19cc6c5827706a22662098c1150a9e19bc41d87ed10621f7c8398833021a149407e82ef0022219c85883330ce604c46c580e7026a0d342dc923d023a09cc0a1804f0b8a0a141ae87351ffe494c196829f0576057c9cd81d90582077a142c273066604542a780fd021a0bbc008836d05fe222c39a8fff24a60cb414f82bb02be519c9cd41db866e457419b8033050a076c4d2428580220db417f810d05de2a7a0edc73b06ce0454abd88870a9a03f401982d31ffe521c204829f0666043417783810fce1f7c3f4801106da0bfc0198051093e0a1491e82bb009e286c2e2815f03b50cde0198a11021a004419b835302690cde19c8a07222a00cc059809f066e1cd41b181150a9e03f47ff92530872521c5388f4d04ca3c0a21cc339140e0cdc39a8115012e027c21c80fd006609dc4ef8aa0887314ec23a854f0666043427082ef153210e435c916a866f03f419b884f111503f646380fd00660d1c1b6814d1db50dc6337883120e614948a340fd81fa231c2a783470e6a0d8c08a8a07222a57dc194809f016618547ff80df1bc637041b88de6918f03f446888c711ea19bc4178fe722ba277c47048f581fa2344463835da2ba281c049809f0666043417790db06a20d72470d0c114010d76337883b0fda0434177838121b620c4839882f101214945be825906ba219a463c8c711a303f4427c033026245744ef8b9c81fb0ccc008836d05fe03f408682ef10bd0ce601989df15d903f619988870cde20bc7f3833921821cec008836d05fe20ec3f688332216043417790db07020d341399177109e219c09880e7135603f491e8a69009e17149a981dc909f04c4510481d86ce3dc219cc10d05de222c19c929d109e19bc41790d515f2315c40e805108b62b62445c10d05de222c86d88c706a22be2463c3e30219222e019810d05de2bb48b48aea910f00cc0988aea90d3059c1234863a5f230aa42fc3471edd213e19c803315d5210e1a3863d1f95208e0548d6a8e9f1ca4ae345458e9e15121f6c3ed0be120168ae836d05c653d23f5c52b0a5e04022e7d11500a10d3e2e4834e895f4894a54875e887345cc385435385c64724256918e806704340198011249204d21a7c65b0d22216440490d515150af639a8d351a021d646a081fb15e63462019c46b006509fe15e924c80670434177835318ae043419982ef08ca353c237827f1cd6138c299801106da0d3c8388a8f0196)) (q (ReplayFast.packedGroup 6 0x313c62881ed00222ccc59a8531232a1ca45988377165e187cae38f891106517432787bb1d7a14e4444864b104e18340848f1903f204921bbc0111bc60ddc06f84e714f62ada1bbc1ed145a05843868ebc859b037c13bc1ed06ee138c299887f08ca11bc06080cb04ed0af630f862316b906ee8b780da8137026c1a2809b03760e44554808703da0b3404d81bb0722445417982bd1b0e0a843868e4d1c2609fe158816104fd06ee04382cd01362ab40dd80df1bb20ba4172828903da0d5c2ab8d8714822e641c985171b822d2c3378c911fbe37bc63d83e11bee166475182d124ee34320ddc475010e026c1668aad03da0d5caae867305ca1d3437a84e70e3e1c8c3dc86b911a609fc53d84bd0726071c0dd8d8717fe0b443f4848b06220c3c4138d32897b139c37a871f08ea07b41ab955d097a1fa43db848b0fbe193c4a5873f0c1a10049c88c3b1e76146c1548205062234a213fca4112fa290c085827e897b139c37a871f03da37043378c910ac23b148818a7b19b6193c25e466f985619bc6cc47e7891640023a6c08701360b3423a8673155a1fb43f346738ce61d323f3c2e90fcd1d360f68dd91e7e31c43a68eb50efa3eac15081eb1d5d1fb604d88d305991fa6638835721f600d488380db01ee38523f3c34f13e2165c5cc47df83da248472b87bf861e4c92337c1ef061e36b2204ca6f104d0b3604d834501360b3414484d5155a2bb48ed8aea87031ca45fe42cd81360d14043809b155a07b416684e708120e0416e8aed15d62694394810b04fe53ac35c8acb0a72222487b92f3084a035a1c0c2cd09ce021c0f6847501362ab433782f90ac20e441c08e128cdf07b46ec87b71d6a1d3433747b7aa624a4438e474d988a07b4103820503de3dec6978f0f21f60c5c70446578a62081c10289890e99102604d8aad06b2195c16e8409028a1ea614a839e8caf021c04d814522de0af472c45f783263a0a1a9d19513e50d3e5cd89f51c622e72166c09b155a2bb4574919515d50af66c387e50efa036c7098035040a33ba13fc2cd1089026e04380110cae0af459a8a13136e026c7e88b248137021c32b82bd03da0d2c0088b3501362cc450987e9136d026e00884e105d20d4c592809b00c626da04dc53b0022242c484873503da153c88a8a0706c6045404b80b30136029c7ff9253065a0a7c150827f003e1ae401f88eb058217dc61d42bd83da0d2c15e84eb216e1bd41a782f70fe61c7c06f87591bfa03040658cdb041a37021a7d0b70a6e1cd40f693e30656030406580df19b637041028d98857b1ea415e82e9002216b44dd846f0f7e2cda15ec5ad00220af409a84d506a626ec0858b8d20b10af60f6834b0a6e152439a801108ea138c1bb846f08d6424c7f2846508b203046f082bd0eb2020c72b8b1315f62c441a78b0a8f53004459f85ad137e38b40418465162d195e0438011156e07b41a587a9020e004455f865713351ea60f6834b0e6a12d417f846b1bb2037c271837710fe3f942328eb508de032c0638de102c25024364472d840a3bda364c0111429112e5d68cfa84ef07b413b43d38ace1cb21c0c16114350cde6e68e6285a70d546109090857f0afc30f862116290afe59c862316210aee4138f88850b2c0c1d68b1084ef33e494a8a6f1fe504869488ebc810f021c0908277050a00441f382bf153a165c033834505750afe00883e7232a0d4ca1e80672bd20a22142c59704f509de00883e71542112c13d4121824209dc04382851fa20a22142c285010e09dc0908381057e0b4c57582f506860d5ca0a87bf17290afe142808704ee04841c082bf0a761cd4207833686e3417c53543378d921efc5c942bf8d922e62142c0870b2e048613b8087050a04841698b9d0242021c13b828502161464422834d0f663f9c5358aed05ea0afca0a825704c609a41378f8b051e3be4aa18ed8857f0d0c13b415fa5e64bc407895ca8243021c13b828501d6042c5cd82e90666204c7168b47173a0a2403c87a9069214ec83987df093e04842978b610c8e091c0af83d3057d0a1619b828524b61ae48428370850b445c1449085050a0d24ae2466f8ce63cfa19bc0eb0216112c88b82892ba21edc885906905ba19bc57c8349066d19be1748af68897155c1b84277810e04a4008866f089609dc0a6859716661f9c06f83471af91f9e043844b0cde09dc008859716661f9c3f4c011121624241aa87bf0fd22cbc16e8cc08fcf004459886c985d20d543f4427784ee037c008846f08b21f9a13bc6c9002211bc19582770f7e2ce23f4c0eb02162194a7484f314051efe0758355222613cc43242778d9214cc275854902161464422834d0f7a22143df82768d9311bc1aa80eb0216004443292ab09e61f247e388930dce1dcc32e8b36889719bc0438011166a1b2459f844b168211bc195846b08b2119459d8b2d16122c8c52f8b168897004408588450f663f9c3648b3f0aae2cb42378b3b0f7a22142998519069a13ac2a489491646112c3a487bf8d72326497980f111d9112e30e844b162d1b26075810b00220ba497e87a70f523f9c83981210a5e2c5c2258949164519be0438011021a2adc32bc10b002211bc235845900a22abc2328ab3156214bc32b94bf0241165e1aa851887b3138457743239ede50747c042ef82964efa166d15704ed021e04382cd05de) (q (ReplayFast.packedGroup 6 0x1d82098c143030e3e24777813104423d2438f85a51a6a09547c385810d12094c6b5874d0bd2104a12acf4904a635ac3a681cb073209547c585b106b61a64827474d9e92091c3de45a59e923bbc3a682531ad622fc7a48eef0b4a07623b4c1ed03d51d367a482530e9a35aa38fc22110e23d2219bc25d066d08860988295028504c60088eef1f12050c0c381311f0e16043f48f490d12088469a820d04a60f9c6b58247048602c4209cc51189e32e4010831b07ba564c7fa8ff70a72104c443422184421fa47a485a51ddd088609887e91e923bbc0a181d90eda088446841cd802207eca6f413180223bbc7c48143039a17b42f0871f1e9204c43428f8b110a34d410683e70ed2090a3ddc4070f75209e1418f4882631c7c7a48143039a179c2f085ed00223bbc7c4890f134624344138d35041a0f9c1238243039609547c589630c262ce47d9910112c204c423848bf84421ef68dc8a04839b00447778f890286061c38f8f49110a34d410683e7048609547c585b1039a1f7414386810ed10736008871f1e923bbc7c488851a6a08340a183e7048e073412a8f8b0b62072c3de869912ed221638f88279e923bbc1298797904e35aa3b6c8c71e911d3612a8f8b0d3227b238fc0111f12050c0e38ebd0e3e1d0e69a821329bd1c7e4118eef0e9a1c7a2f4c1c916a10fc61f0876d1901050e3f48eef1e92278c0a18f8711be0fc22d2c25311cd0fc67a481951f121a244608011145e22fc2c08cb907e217a405082551f161d0c69a82430042184c129831b1ad6564c2d295e5227a42323a1c19513d517a67a48f8903da39c41068d350bd22fea1f8cf891e921a2450141438fd23bbc1f88cb91dc20fc465c8f891e9227a40a180a1017a091a1f8c9e31e92050c7c4888504aa3e2c4b383dd07e23e0c5068d3500861e5c3a14a0d93d2050c4f5c9eb014122167c48f4913d2050c050823f04aa3e2c2d887698ed22212502c2551f1527b62d8876893c7278c46f8f4893c73d244f68f87032a3e242c086811972280c23684671fee3e0cac989e2940732e47c485811e92004475e82070047008c42a49ed9e92095434c8f8a93d7088446349e983da08341038d35184a3af24f2c031284d278e012831a8087010c92c49df81aa3ce24ecc9a7271e168c38e49cd82d605a42b29220939714248f249c7802228ba4d1c011165d26861c482f524e5264e0248e9a9313457460449678b3240320ccc8f52831062e4b381991ed6062c75c485f8006217a0ccc9670332063c756496d82fa05fc006906492cf3bb473f81a51dc5258e0ad8613102d25863669056929f1c0438e4945a2ba20e239bc6f505f51afe38e92090de21cdc35f41a9928a32dc0d48f6a928b06b40d58cae9287181c34b821d0e0a1cd439d88ff0c95247e78c891d84c63e0210bc2170c26364a3dec3dd1fd61d0c1f88f828e9b23d478c874d0f7923d6309821a91db09b46b58fa52bc5086e10d92628aaf40ec2ab426f84de3e02473c0a51ad52386110905085773e0418c82ba91bf02c444248d184aa3e2c8dc8884910f094444344438b7a184c221812722ba19fa463c2491e31222e7a48b8f07320f9a443c31f1f0121c64388f18910b094c6b54875816a398a1bbc35d26da0ddc7a4487184923bba435c69523f90b2e16584ca90bf158c0c048578d064dda427c59f045e269a41dc59d23d5209e0538e62903f0314731480584b63e2a3fac2671f151fb60618d348fd3032c73147df86ee3c623ddc0791f12091c20587ba8f7b097c6b547bb9fee3e0a3dcd4e5135d1ede05c93228ed3110c7ed474d8166398a09bc1371cc51c7e1368f8a8ce7564c7c3466f8a6e506a0a1c1950312064c7c381431d79195e4e989c713d1188e0598d6a8aaf099c6b5452d83f234d228bc52d2a5112f67b78ebd2bb2068c5e78cb8857b0af45ca876916bd0dde1278f8a857b0af454d861d15010d3e2b385730c950b36008852f0a622c52092cc071b1207bc74041218a56453c40f88190f7a220409284ff2905021e084809b010e378c06f8c710a760d3c090803501b6558406a8856824307b469a82cd02410d3e043809b1bc6037c0848277020631fc6388c4f18a207b40088b3512160d3c87d803501121184037956101a203545808ebd1ebe42b426f82a90562121c36986d71ede2cc417f924d0fea20b458d8669219e2cba1a7c1ed002234d40418b0f024251743178ebd03f207ac78c412183da3e243b0821302410b36a2e8ebd03f20dda15dc2a91ebd0a0606d9561289509fe0ba8e5e8377081470641098136313c628808703da378c06f82cd0212145c0dd827f1e920d3c75e9323040e43ec01a8f890a722224ab0882684ff31c406f8c4f18a207b414a84bd01b655840b480d51d7a42b40b088df0daa122c520861f057506ee28b8109010e026c6f182cd04fe3d240dd855717322e541748281289a3dba2abcde303da0ccc3948b930cae187c75e945d1f1109fe08480870136378c1668c7103da0a5425e80db02d203542ab8ebd04fe3d7a2abc0db028a45ba25ec1ed006a00ec25e8d348a2f0424043809b1bc607b414d834f2646119c87d434f98e207b4a2e8fab03d639c20ddc109010e026c6f182cd03da2e6c5ce834f0d8605147c681bb252200d499144bd9d7a084c0fc8f8906ef1f5478c4109810e026c6f182cd01be) (ReplayFast.packedGroup 6 0x49c7a4402385963e2c0cf818700261a047a48cb90022008419b80231f0d0b2e1fa8012833f004c7a48d6b024f0fd440240139e9209a465c80131f0e06b4093819f01264db41af8f8b0d0e28f40a28a6312fd049e134819f1972004c7c38f490042049c7c58687035a0044011c24f1e3254fc16581ed00463af2093c12705e60c7c1cc419f9e9235ac4028f491ad609a401086070b7a095c1db8676802709a42db8013033e402419bc269036e06fc1ae419f9f16067c6b5401398a2313c0108013037e0e641ad8c2c8027164c38f801284d30084777826908321a5c19b44199dde3d24502826907eb1a5401042699dde00841fa8269066f23b47c5426984e600841348fa5066e3c62134cd6b18a2313c010826904be3e0478c828f12860d6c2108d6e87eb3bbc7a48a051dde11147a482512bca0ede1ad8f8086ef06c4117932086bf0e844a3839c86bb1a34a33431f8c0e16f433b835f024d0b2e111953e850f158c14342c985920b2a009d19b002616dc82285930bea13b40ac860708ee4dd48808182850f15b4328426f8b7a406c604425b804a0eda110c011166d07360088b308383153418f40238b0e008a0d5c4e70d9a1c6a088c011121103be0778110826f183409b419d981630bc1028bc8826f1cd4382413180620882023c5ed05f2075a015c59b269500860988f89002207040158ff11e92011c0c381b7036a06cc7c38cb90d1204dc4708d35041a0a1c3ee87db0f261e6c2218d6b00420f9c3b6888a804300847a48f89041a55f4ab483dd0f7504de0158131008e07047f88f4903663e2c09b83a104b61f7a09bc02b0262011c0db8f871f163e240e08ff10d4a3d243448011165e07346b582591f0204b409b89b8808f04c40e0819d026200ac0e080471fe23d247c581ab1ad6300412c83571f0107367c581ab9fe2067e12d8f48808f011c0cec7bd0bd1011e7f88f4900223e246288c4f1f161a140238a2f11823e1c12c825b03563e046b586cf1edd011e7f88f491f161a946e4825b1ad500ae0e08131039a00ac0ce80470b7a067c827835b0e7645748468781001e31fc9ee9594833f3af40cf82470eda497c41c4047833a00ac0e68f49038204c47c5826f14ee096412d8f811ad60c6402380a70742519417c82f3139e061491390ac84df073409881c11e9206747c5825904b63e046b58357107906760158ebd1f1207347a482070382004409883e7048e06742de819f209e1d342418aaa833f061c7c48f49040e16340088681017a208a0cec1cd00223af47c48f49040e0f9c1238f8b04b61e5a015cebd1f1207347a482070b1a0704098826f1f1600ac0ce80a1048e096412d8f811ad6300405382c5074106760158ebd1e9206740cf81a11ede32e47c388ab018e0e72015cebd1f1216347a4820704de00441f3802b048d09be00885bd0bd24e343408cb9033e008a015cf891e92081c2c680111f161a141378a2f0d4a10640158f8284df3d240cf81a10c45073675e81cd052a3e2400880c30e85073609881c1039a1a742f441cd9d7a3e240e6849f018634d4109869a84ab084c69a41cd9f1604c475e80111f12073412a86830cba3e1c51a915d179509567c48011145e095414983e684ab084c3f641cd82623af41ae8f6f1f16073440f81a6839b40ec455826f1ad507067c48c51189e04c40e08681039a1fa47a486891f0e06dc46041cd83821a0478c80111f1204c475e81fb039a3d2411f86890d0a0f9c7c38f8b04aa06fc1cc88271ad640741af95e484ab00441f380a1033a067c7b78cb9181e0bd41fa41cd84aa0a5475e82551e3207347c442559e323e2475e81fb06ee095434d449f9d7a127c09843779e323e2475e81fb00220f9c061824484ab3c6409882551f164db425e88851ad5095678c8f89038204c434185571f0d0706098825506ee07040d881b30742209c3efc0b51ad507061bb82551e3204c475e82951e92093c7c581c10fbe01140de839906ae439a0e0c0111e32061c7c481fb0b1a3d240e08823804632e23efc1df104e0bcc0938d6a86ef1f7c78c813106ee3d223efc7df04aa04c441185bd0302000c1478168904704c412a87df0536208c34d8439051e221a460c599117f1c7c5e548879ede30547c381af1972269c4ec85a32bae2a8a411cf8b1f123c6410088231a691f7e7c48f1902623af40fd87df1e9208fc050819f034232e46768f868fbf3c6475e82551f1207ec098849f0d370a3c050449f893e0d760d181a50c450956008813104aa0d740d88e7107ce209c3cb824286bb09547c48f1900223af40fd83e7051608fa12acf19026209547a4869b26da0d7234dc2550fbe3d22311cf87271232e212ac69b1e3204c431185bd179e4db40c0817f1ad6012c02482551ede2216631891c84ab32e40088c51189e1a7451782551109188e3118f18910b06bc7c346239f16398c13386228d373e2478c801102623af40fd83e7047e22142de869b22ba05fa442c0111e323e2475e81fb07ce08fc44282448d3700446288c4f0b7a2f3c0bf8887034e1a6c47f871e910f0f9c1498a2e910b3e2c411c267104521c62db9336835306a47a18f35035e329a3dec98908b64dba3b6c35710711d368ae81268e3f16dc9c3804b132517a62de8989209d16962de956e8827158c2b29399030109562cc8e9a84434da456f41438e32)))) (q (q (ReplayFast.packedGroup 6 0x4363f2843881e74ca472640ed98de34bc0d78d3c81d31bcc1eb4097852e0e7a045c94d1bb101fe0b3857c80f711d468e405b89ce1d0c673886c80af12bc16c400180ae000439d85250022016c03d84b505fe3ed443385b91066039c55d804f225604541b3923d2af629a42e280b3032e077450a407bab5a000202bc00106c257e402b805b02760d840a28fb5105e20c4895833525be202483980e70126495c0288af516ae2b5a02bc3612bf2051496a813b0e76224414d8dc323ce425495881410fc20c04aa786f7012e4d4c978930d280e1c4402b405ba06200060898a1301e6022c00884db1f6a20bc418883321aa41cc416810d11ae236c02d84b51576219c9f6906d247a1c2c07480ed156a160c35c86bd0a76210c1f3833b230604743b7807b00fe000202dca1301e6004446c88dd0226022c02d8ab508ce11b43b68ab08227284c079808b0022136c7da882f10622024839810d157a476c23888450e522ad435c84fd08b62acc08995711561044e1dd8aaf0cd64f4a000c0010cc6199c42340f3811605141ac911d01ce219c16e942a811703cc509810d00a2284c7da883301e6004432e8113157a022c25a8abb05fe48f47be82cd027f115433d408b8e6a004408a8fb5106a217441885d71006153c292813f1566113c558808b07ce0d1c1b78ab50a763ffc369935d1f960fe4a48436f802249d422a8aae827f19747da883510ba20bc86a8809002228ec542809304ae0d343488a690b8a12e407384c910ce0dbc16e86ab1569044e7da8831216641cc2928011108a0cfc39481a709fa2ac49a7844f156503ce4648145022a0d644698335223a04fc07380f301263ed4419910b106242cc839882f1012136c028886726ce03fc16e804f02262be45ab8ada8227028c0a28a3b15b2238c50c874f02260a544c6816514a11db69098aae811709e455f8ab10cba022a3a6cd3d1a5e1c1c6a2473fabae3dba21cc4391e910876340821c863f0ba418f46ef8bc2253a363c20d0d8d09de07e82768b03160442b44038e7e100a148c0fd05210aee14482ba83571bbc0d547438dde2582398c42910751ade39886b68e3f03f4ab345b58ada16d2380d5811c951b3e3098baa8a4307b4757413984e604e222ec52108b90c6e0cd831a864b1cfc19246c792561f1a35dc4eb16891a6e6328d028aa7102c2a9468d85ea3a7a33bc701244d18961a08e628c4700444854427802226fa0e2c4270389183e9968e571e96391a2face571ec24cb22f4cc3b18863cea2c5c87b0b16220a2c6cd1904263a522adc011136d155e0088b408a570534732451f899e4dfa096c12d133513b628f861f1f9e3ee225ec0530b9a449a257c47509ce33ea222c4e70e3510ce273887909410eb68ae8aba80c704a4031437f89ca2d621bbc3931cf10d460ba8e7284c7095c1318f0285973d546798f26857307cc79341bf9a5e3cfc1068f7a81fb03f41bb908f01fa0d1416580fd06ee1cec84a9117051243fc237832f06a20ae40df89fc86a306fc4fb42b986ee03f41978465057218741a180fd222e037c232846f0296193c6c142cb86ee03f439d9095222e1b7427682888573445c14490ff05722d9c4e9843321090ae639d9095222e14aa0dfc8130aad03f6237837708ca0cbc07e82b9020e11ac22c855b2bf20d343f581bf10ca00444dc82bb1366297c14141bf802226c40df8100857303f41bb846f08ca0cbc165915d096a0bfc15c42cb8a6e11ac39d83b101be1f0c2c6844505960eb48ae84b505fe12bc6e842cb80220b2c4d842cd80a22abc2e48aba81fb0ddc2378465065e0d2c8ae87c3059a57e418583090e76482427583e9097a03f40df8350859b1f0c8ae8011096a0dfc55d82cd09c246021bfc01113760ccc1c041bf837e0dfc84242cb80220b2c55c452b85121c0c295458d802226ec2529085037e0d3490c914d1f6d155e95b90848a5711f436e84ed81be553c5f942cba97a2ac215cc347059614dc1bb873b08ca152423a887f09c6389c15c84590196320c47544bd8a9211d443f853308d61164065860f06e6392c8a042cb8e820b2a23bcd2508ee3d521b8c10b06e1127e50389648907069c028447788163d3a222c8130505110e71889d6887f138417494e8883345744cd440980222cf21fac01116410ede0088b38870300444de43778aa20d7e197808686bb0e044f343378702263a18fc4e10dce42ec3628c9485970d1c13d42bb802226d2141c011135d09be1748b3684d31594973421d8d8e38d20e0c475081106fe075810b0a5643ac83441a78c3a145a0cfc5ad1575049e63587d9193d008e300862480431fa443a80231e92004c65c80111ad6325c0108f87035a28bc3438f8b0bd20a0a010c0230042164c64b8c4f18a222fa011c8751e9235ac4028c9700463e1c7a48cb91ad6061c6278021104e550c8d290d3128a10fc69a82231d7a077c12b86bb1f021f3c16281c10f2a439c210957d0006115491b9592804735ac2228eef036e06fc7b78ebd1e92209c12b82ba8027008400986a3002609a46288c4f0042008c0cf8f19024e40ec1bb8ebd034e02a41478d3503f20282093c021189e314413480130046067c0938f18833f183410e841326d6192c29e8136824f35ac3fa802304d2008430385e904de247a011c2950027008c13480131ad602d41af40138026) (ReplayFast.packedGroup 6 0x1660a5839c801b0d0c02a805311760a3c0038099064e234c1ab82f505ba1ae418f839d25fe06bc29d959b28b61cd4006832900b20dd409d838a80b314ec2fc805909ca308a1c5cb9728762e4a09dc13b1736387c1aa849b29d10ca602988bb000e026419388d305ea0b7435c831f0a76566c0298327000e22ec30c82f511a6026435c82dd09b63ed44198835105a2174969832913ee49344fd43298e1e27fc32e827d0d1d016697f887100b217e218fc2890116454c18f432781321ae402982dd0652186caa982891192022c8a989a48133014c04c838b218a05f629d92ae81330d0c0298735001a4bfc003828f1176015416e8327028a052c0d790c50ec214ec8a892ef0446026417a945b058205f40c6840282fb0bd402c85f9018e1fba02cc059029102660298327218a14ec0a581451176015416e809900aa0d0c02990c522a205f429d80df0ec24bbc111828f1b8236640c48d9e863f27d44f7831f13e10d4e29285b8831b0a24045881312f905262a984bd031a17da04cc289011625f44288b6480a70a3c029835302920262029c35300aa0d0c16e828f222e052c1448e4500a6164417a8a2319c213545b291db1309164688b828905ba172c4c1896916c9160e2a8828080a70d0c1a9828f0296445c144854900aa0b7432b82f509d611bc8fc846b01be0e742c1834d16ca198c4e480530b21198e19f922f1b66366c38b81951bb9195e1a18353051e052c4e08656863f197418f465786a6445c1448343051e052c72282dd0cae2be433189aa8caf195c33192a51351198e1aa8b648caf26b4075913515ed175e71887a50a31172e14480df2461160e0bf8bcb28b2158c3798d548aa712f46498189193512f6656818d1d49101689e91d886eb27c409d89ee82fb05fc0be856f001e0a921b7d2d723510d4e1ba836f080a0d4c4698328895f0cfc0434439895e021a1bac00106a70dbc1ba8353080b0bd4207437586de01541a1837505ea10145119119130a10e44c1440586ea0bd41b78343080a12f4247ca6d1355101621c8f9313590dd61b7805506ea14941b78343080a12f453689fd1b22123c4fc84ed88da272225ecf931401101620284399f6a20bc86a872905ba219c19f84ad0872580c19144059f2610121a9c2dd021212bc25e835313e112f619f83d9173112be19f8b9c86eb0b74201883f21ae0dd2225d0d504b24742202c9ff086e28021bac3751c621dc45244281867e042207bd38b17510176017828080b3017402c80f7003e0a8416d4403947e4b444c042ed811628fa006c019001a001400a82ec86df45741b7437593060f8c4be436fa11e0ca602a8300864f0a3c1a1839c81330d0c96e4055a136445c201809905e601541ac89a480ab015404c909b0e6a100c1798343134a153c08a8fff064e0ca40f381e906de57dc816840508823f0a02ac40301320be4225835906b601541ba444ba136445c04c82f3081e100c04c83430e760bcc17c82dd089627c45cc81152af60cfc21c942d0645112e5758437867e0cca201d09b222e100c45d809905e60be416e836f0d722ba49349442881f021c19f8aea8807026484d82f305f2445c57483f99c622baa04cc09905e60be416e92d307af136c0008525233220cc4168867095a47b440889aa81330bcc17c809906de1ae41cbc0010a4a473c4d4436fabce426a1b0d2f3202a4bc204cd09b0a761cd420788bb05e60be426d8559105e545c04c435d86860e62151c2a328a90756a1b86b103a90cde97f8243048e079c0f481650afa03dc01940578dea015a19ac30315ed0bb697f9428859b0c0c52e41af816a228a0afc4e702bd05065d6844b1f7624a209fca832331041635c8745020a1c82072c53d1f7d02660a08af68117022c1449223129a4b42045c2890002022c072800701310396144808b01ca000485086c51351039604582890002039445d813f216227fa09fc289011603941a28001027e426c85086c513ee260416e84cf0a4a4664419910b20d212b43fe84bd1062175c176883510ba41cc41790d50e82197413e876f087213fc395833b2c0a154c347413f8512022c06f80e5068a1cd445d8357099e000429281af2332428441886b90d8a175c73689f705da195c32e82cd129a04fc6ea42cd827e377a0d7c28901be06bc14a90a10d722bc447741af85120004008839702e6428419d86c51b6609e44fb40e58512000404cd5db2141022e144808b000e0394045829b0512133c292801106ae1bd417a942b0732037c1978343233205cc41890a120e6370435c811d03e641bc5a98dac8117037c0d78099068a0a24ae2833b01160be40008051130e25cc147827d1b8106be04c83450aa20bd41f58cc5269203140b3c33b00410266144809901cb00045534099a11e0a2404c80011a1102660b38289211e037c17a835721421ae496788ef01320a3c4784099800227e432e80df21421ae447788b32aba1bd40d7894d05560b946ef8ddb01ca36cc6e289830cf6095c15081650132351a0d7c8671b9e36c46ea80e704960b64aa18da282cf0a242678525211e466441890b300020cbc1a180e513f62804a65899881cb133c2929199106241cc00080e52306047427e816713f2019c9a7808313c2113c4ea416786ba13b419b4141946e014209dc5cb086d01fe701840300fd044ea3994dd1605)) (q (ReplayFast.packedGroup 6 0x38cc710842b062a0702082d0810209047e18785a505a104161ab8033001a0e6c1cf8e59023e12dc25c84e516a604141a88141a642384a08fc5610e823964709810508c2193c1a8807f00d6086c87d809128820dfa082c5f91cde17ec0d285d682070034a7689951412266207fc0d50ef903c615b8e788133183c1cc407f9c2639cc1098cee80af0adc70940338dea0bd43d19056801b0a3c19a8033001a03c402b800715d500360198057000e0a3c0068343281e0a02019c09900ae001c147800d020600cc2f686ef020a0cd46b9808b0e8623f4701403380ae001c1a19611001a0a3ca07811f028222cc45889fd1f6a0ba4373925707ae0d4c419923d01ce0d5c07f804f0b8a386401989c903be01fc8e389e082830d0c006828f281e5844536811f80ae001c5d295171401040e1a19611001a0a3c02b940f0132001c08185ed23e21bbc41b8d730d720d340828619023e022ca768743116a380a08fc5230e52162c3a34105801a015c1a191430bda0a3ca0780c10d4a031c22d824326de4e9a081c52306865844006828f00ae503c04c80f1000e0cfca76832902060d5c50485df08e23ed435c88310cc241cc859811d2a5201e4219410386865844a76833f066626a207fc46d00ad026614783350132015c078800715d60d7425780998132015c003828f066a288404c8057051e001c19a800d106e0d3400084db05ca53a44d5409980ae0034a7680ff051e0cd404584e719ce05fc1a1800101e20cfc04c897281ff03c402b800701fe0d740818b99173a0ba4270810515de234c4f9410580ae001c07883f9068658444f9410386ba12bc07fc057000e0a3c00680010686503c07f8357020604145d284e906aa27f2082c83f1066442c416882f00ae001c1a1800d051e503c00085cb05ce0414373882109da042c1934105800220345004103851e00341a1940f000253b421b898113fe0cfc7da82e510ce0c8c79a882f095a112a07fc057000e0d0c006828f281e00041eb819481e3015c006814b0521015e0068057051e0fac02b8103001a1fcc14493bf028a03fc07889a5051e015c1a4800d07320d34252410380ae0a3c00683eb00ae03fc0788ae901e2015c07f83492c2226940788057117603fc93480511c3e2bb207fc00d05dd03c602b808b0a760d24147800d2aa60e6486283eb069a1ae488c8396811f14948e74081a5e24bcc07882d480af0d0c147800d1ca2015a03ec27d05d5015e02b81930296040c1d0908f173a2e540478b5f13e6229c08480eb021625744ac8355146e387c208861725561e9c3d9880109361bac37484fb0e562dd43e080ff023e53a4040807d054e1e2422a8b4b075e52ea081c3a100ae423c140405780ae041408189aa820b29b41d0908f00ae2e8c0458fb5105e3f9c5008a6b0bee0d344b7883510ba20c4839828f001a3e4c21c9371149238a403c8619066e1b3433040579f6a20c48599073105e0e84847800d032653b404584e7011e052c453828f035e05041ab815f0e5204144e8833f08e255c428b86b9023a277430c866100f2152c19b958d0bfe015a082c7290dea3ed441a885d106242cc0828fb5106242cc839882f21aa197419f847123a254a435c811d095a1864330807926ce0cdc4bc415f9f6a20c483984db29da11c44eb89fb0312187419e41419f6a20c485994ed06ea267c19f8482820b187432e8105034d040e1478334811f050414781930296023c140833515d5023e0a08103051e023ca2783a1001a022c883853909b63ed4419910b081e10e41ab815f0d9a0cdc322803302f2039c8ce85908873123c57c440f87420504045853908c2103c1ab87a302bd10ce30c8336881f0dd400694ed1f6a20cc3fe882f21aa136c04580510cba26748e884710dca12a435c8432854728dc9f84141a11e0e82081c3a1211e040c44485390326139c23a814b001a103c37a83570546057c35c898b08c2050421c828113e629045a5810b06aa0b9467f4141851e003423881410c0729245368982828305042ffc0e726cd16e65278882881f0e8484781930296103c147800d0b723ed44178fe707320d3495589aa8b730e84847828f001a0dd43948fb5105e43541cc834d0b7114d607b853482070a240c9814b0742423c045843905023f440814193851e064a2fbd119140116e6654877287430a3c0068399069a0e840a585b906ba17dc2748b988bef0a3c0068399050253b41ab89a88b730a3c00683990742052c2fb83570b7117de1ab83d686bb0a3c1ae45df92d6255ca7688ae8b97545c4c145b9886e0fe44f943d785d2545c1eb45918bc207722a9c6f310b513568c992f4897b4c4497282468923139c53d4105820a1d1a206d4a518ee2e020ead44103a90f6617483d887171784a9a4375a9da26b219bc869066d0d761ad800d06b90cd6006840c865310dc4ff43279e6e0c7e7f38355151a2a220cac9a9066a2bd20c9c00d0741062619f8a008277388ca7c8d568207022c4f940e98c623ef488085de81333d240098eef0312065475e8ee11f0d01662ff8a4680ab11d4273853b0da64d7424989db09221d8c3b092f1020600f47de850d0c8e48dc06880e880a7061c7218e231d4e064c4f28c86801b0b7402a832705ea234c1a18053051e0d5c02c800d1176100c04c86b9027621445d9897c827720fc419882d0c05) (q (ReplayFast.packedGroup 6 0x15a40b88920811f023c13f424380222372114d52b089a192a0eac575003207ac0d441af924e090c0334195832a39c478181ff1ea906b61148fee8353091449f806682e71cd4369935d0ece40d491b406780ce06bc0d4801107ce0754aa9817280cf00441f38001250a00441f381a90116554c033908f005a0b320b9c1ad02e63ba20d6c1ad00220f9c0458a5483ab0a0403341af80220f9c84781a8835b004470241a9835a06a40338281035200441f381af222e004403381730dba11e473c41af835a282a0d4c01107ce22ec0d6874104f62a7455083d9035a00441f381af0e8209ec52a899101ea06a488e41af835a019c140801107ce1cec0d79095130d06be0d6801107ce43fc8408a54835b00441f38001005a261ca8b801107ce00b452c41a9802205141f341a7829a39620d2d51d1f8a1dda0cace7103e2082c7934193ab46064c76381ff1d29064e0fb82111e4d06360088b0e82f314eca3e404b80960b220bbc0111179059e0ad88cc829300444ba4141844a498a08fc6ff05b20c1c16b411d8002021a08bcbc3273d040e2f594d281434e7460c409998324e4c5ec408f90fa07c453f405d9c2656640f78e32805b420401f82f3005a0d14937403f807e0d5c0168345001a4ce49908fcb139a4bba01fc00d0132028404782f5005a1cd41a2835706da01740b9853b007e1d8a02ece131cc6361c156805d1c9a0b04a7b4099811e0bd4016834511a6154404c8395264605b405c811701be040caca82c10291045e29d90d31091040e0c682ec81db03b410182111c7d03b6703820b1c1d026619d82dd0aa2047c0868e0d0806081470b883e811f23a4016403f8d72028404780ec805b00fc14a82f3005a234c006806706ae0e6419780991f6a20c48398473023a020c23389d48133003401f82f306ae0a54016806707320cbc469808b0a4a136c7da882f106243548398473230627e450082790cba1dbc04c86e713f9026637a84e70e46171409f403f805a00fc14d800d00ce154404c9321139a0cec0bc8350813300b4469803f06ae154414d800d00ce0cec0bc8e651c2605844b4403f805a003403385510132045c17a810302822b040b49321224200dc01f89270d4a004c2d2869b0412057e10a8f54828300b408b82f50282040a08fc33b02c2383208bc099005a003403383570732057c99c93212242402c352871d023e045c081415f805a234c3018357073e031c2ee4099805a0034033855101320bd4081815f158244840b3803f872200fa0afc02d0283003403392d9072203049914099805a0034033835702820e64081808b01324c848058561096e12e45a9811785ca248a04cc35707320e7caae800d0132177408b80b9096e12e45a985e88283003474486f506ae00b4469808b07320cbc0a084e7001a019c04c864f27d611846194141a4ce260a081c0011306545c52240ed80023e4c4ca408999c633941018cdc806709d474e8e8504ba39ea016c02d259e0a22016c033210200b40008102807f1f9464381ad1cdd00b6000808906ae42040198741001a0d040168467034a1334980883120e60ecc0bb8a0908e6274a016c03f06ae00b41798089052e420401981930a46186423392c3068203b2082c4750a720234a6340eda1660ecca948176812f05ac2f4403f86ae00b41798097011100b61ab9081006603b4006855106820434139802d07220504009402d8682043423a8523001a00b42b081692672133401b803f260214e441890b3076605dca948059841a33ba016c341021a09cc006839d17fe384c0f78207040a38cc739805919de0c5418b947f205600b2076c08905360d5c84080330a4600341a081050ac22b040b49121099a511401b930108ce20c485983b302ee54a40af81a9061e03b4106818984023c0a0afc3e314710416044829b06ae04141cc40598a461d0402c85b92a510416044829b06ae00cc006818902be1d042a381050bd243ec772418988ce02220b5c30f01ad0416187860d05a2104c32840898002022204cc39f013202e42ee4089806600340448fb5106241cc19f8473230622dc4ca4089820a0bcc3a08357006605ac0ca84cd288a4c04150883121660ecc0449437001a32441a0877d2102125c29c81770e9e52643618b6282ef110c5b4408985e60d5c3a08195288a0a8425c84b7052a0e64179835702ee557414a8741001a2d4c84085e9035e02e404490fb031106561ab800d032a069664881230a12142c0d2849518e21df47d580d528010696a209437251e48841964195801a0d5c179955d022e0a540c9c0c10131062677281d5185505ae082835705e61ea2091cc911b29041601981052102040a082c00d0aa20d04082812307220e54010814195821eda08bc64f0a72045a091c10506820d5c291800d0aa205e41cc8141096e12e42668fed16a64c0441890732166048c0b4885f02d5048e1a085e900f202e409185dd09fe042cae3897e82f303141c98020828300342b0874106ae0504327815f813243ec76e8470828300342b0874100660d5caae83410a72045c04c807919bd045e28e834f27d64bdc53792f325e215f47ec81170c1a0cb2082c0330682041408683410e82148c0068e6302be133427293010bf220c473790730bf6042c091820d27360504739415f97fe00342b08e13040a081c0f78cef1ce6) (ReplayFast.packedGroup 6 0x37046d681f319b50b266138c3703e62f5a02bc39300ae33c46c342bd986a399202bc00d069e015ca9780df1dc9070676581f91a89015e006834f015214e415e8057286a0b243258c910c1a0b3202bc2bd015214e4006806719e20b3c0e084870726396402b8376838329bc0e0864b0c1a0282167ccf1057a0c54166c393001a044403342cb9a7a3b0c0fc8f22859314e488192f7092d0af611c80a9085214e4006834f057a4bdc24b8035806a036c06a80d6857b02a42148539072600349f5834f27522ffc0058035001231fc16742b5a0ae037a156cd7f0f710a3e0058ce71c0501761a6800d00ba019a0fbc28f03ee14b2147cebd03fa340212ac2551d7a340410a8ec684ab0a3c12a8f88851f0844147405d80ba0a4670981f71c650a3e1078d40851333240fa82011995091649286c71b4106666d8820d199d02a600680a901fa019c1a2824480b300340338e59071e016472140a98152388473940a981523884197800d07220d140cc8f7b1bfa4a442128fa10ace0aac7b28fa722ba00b40844199868a003407e82bd0332019a13dc00d00ce080410687bf1e0509764928daa842737ec6e382ab1ba5037606e8f2f040a349a054ce2101fa003403383450152084c122c2bd033300b40cc4213801a019c76385f51eaa07bc793878f0425066602886210c3e2b3a054ce21048a0a541c9838501fa0034033812101524b7c96c800d00ce00fc0cc8350848b0e14139800d00ce3e3c6558ebf03f60c3c78d403f944600fc4284243891614fa11fc00d00ce097449042299d0e4ed467542139fa637020bdc3910a8505761c780d6827337b409c8e2f0e5a34b41588cf682b303f487240479e1e3dec1008d2e803707e475a40178c7a019a004c0170022011c2a88157003600240ae84db01b60004292889b029a4a846bc8d71065e0aa48c041119c66384c0fc8cee8147384c72682b11cf1011e023815702ba002400d80db01fa5652023c017022100ce11f84d700cd005e0518345008e028c0198383002e055c0ac817b0b7e22e20bdc3570065011e019835702ae028c0198383002e05640eb800d00ce15dc2b582430bda192c0bd4033802e0034033815702b2084c1148033008e090e47d857b0ad61b6c12188f680670034033815b02ae056445c8161006508a6051955d05ea0e44114424382b6055c3618f591e5607bc765422981fa00b488a895b12aa22a2109c017001a019c2bb815b02ae006c004856b0c96036c092417b82b6055c47d80510c3e0b2a00bc00b01460034033857b0aee055c00d8009002e15ac0ae8385071e05ec47d829b0c96014430f8f651ef60aa476340a3a5fe056c0ab815d04520e2410980a305660a9c7554229801a019c0ad815702d9084e006806702b6055c0ae8ebd1ebe05b415483891edd07ae691806683ab158c98541359e7e3c3c0fa8f7a81c74c840b48037035d028e00680671d6a3dbc0fb8f0e813f00b4028401980161d84015853709d6569a005c00b0002006401688970016545c071400b8016006445d8093801a019c00ec33b010d006600c800b0a7600740088529113d007607180191cd6018a005c00b003a028c04994b10485024e049800b0c46004404f409384f60076148800b01c6024c2ba85710ad2192400e85f1002224044898903225a243a00ec4550145002e006801901260e94005801d026a4d0c29c87b4826b003400c80a30aea15a409a8539045104d6006800b0aea15a43288171001a0754090c00d00ce0ab41c9807e81c7024c07188a112ad038e0498213005a23e200cc01101c6028c22b81350032244c00680e30aea15a4325888d11aa048209ac0e303d603f404981350d8224440068067029618920f5c0e30146115c12281eb0af2024c2b480190db215d448186490511091644680e283d7101c0f580e301460a3c2288244851f15a400c85750c9215e404986d9051300344658fa0848b024c48889071202535448741eb8146115c071c0190126028c07181eb052200444898911120e240c36085d91202114c00c80e30022244c0498911120e1b0414889030af215a436c85750c92441448742138126004448841eb81c6188a090c579012615a400c86d9207a3e82071c00d00ce0064045895f0682024c4ab84a3051215e42b486d900160074071817122f620646cb81211102084c3a4401981262284008801912ae022c48840198022228400c824503d6188c44f8917107e20bc51b8891121d07ae450800d00ce022c00389530126028c2ba85710ad2113c22a892d0c9a4d0c2f88c890c42020c69d4019851e003400c8575068a1cd40f5428f8002239431142459176004426841eb83d60d6415a40938126003400c88910aea15a4148864d26860a3c12242ad801a183c033428f851e423c0494291889e028a049c0a3089e0e94049935d1142188c4488011121e241c0008fb9113e20bc7f38291146e245a148c001113e418c1a692aa851f224405b88a2813f245c48980010606227a049c28f1142188c49b8891014611541488093013e0044531889e8523188c05183a9074e111c32a829104e6004448789031202244c1b78554852315a42ba86490022243c48189011226187426f80011c7e354c44f825701d619f2147c8a10c4600040a6427b88ae028a13ac2111d4909761c98d32848b07ac00680670016))))) (q (q (q (ReplayFast.packedGroup 6 0x8ae1158066847708ec0334235846a019a1a3c34700cd08961128066845b08b403342318462019a113c22700cd088e1118066843f087c03341e983d2019a10cc21900cd05a60f68168853b07b414e43f38c5a019a149c29300cd0a36146806687d718fc03343e783da193a1e8c1ed0ca102460f68090848f091c03342418482019a1dec64300cd0ec631c8066847b08f403343af83da192a1a5c1ed06950a2e145806683cf079c03342858c8e019a137c01d01f757dc03340e98a66138c07e84930da64d744ed80fb02b21d8401e8733083a48dc07483bc84430ebc03340fb81fa323436b93cc80bf0044593405580be004404983e701fa021c00e833f00ce2ce429b846b08ca0154acd845916062c4459386190a4e2c7202fc0fb01260f9c02f80110442051c29b89b916761b9c39a80eb0442138407e826f238253a484e83b1069a1ae4271836080bf024c008822100be173c4dc40fb81260f9c1db822101f604ce0088b3a81f71b9c099846b08ca0fac360845900222c441428b03163a44e41e883cf01f62a5a1f5c87f076104ce27086e7028e11942358459002226e45888b03163a03ac09943e793460034033805122ba00721f2c0110676488c59343e38a6e1d9a1ebc3d7041207c463343d798d207f464e43b3801a0d14578432390824c84999832286e3001c05440ed81da397c70682071c710d0663f933a866b0ca419a800d00ce2ab45ce83410a620dc404a844f16ed0cd61948aad06aa165c5ca833509e6104219ac00d00ce0cec4324329955a0ca44f988d315d50ca6006832900cd041619a80928017002c08243af801613520b3c00b02cd03a600580e881cb002c07243a98016101202dc00b00b50e9e0058ad485e3002c17840cf8016033a1d2c00b07e50e860058816873b002c7984399801644021cbc00b0d9d0e160058e5486ff002c701437d801642e21bdc00b14cd0dde00583e485bf002c16f43758016457a1b7c00b0f610db6005848086bb002c80f43598016464a1a4c00b20fd0d0e005913c867b002c7ec4337801615f200fc00b003d015e14d838f00ad07ee78294e103f6163219ac703005a0f5a194c341010d0c9e061842c8647272c9f1430b801a4c8c03342f585ca1eb2176c5730ace00344ed865085d700444d8407b85d601ec27382f480f70bb403d803f069608dc43142f580160bb42cd82eb00121b3417a86070aa615f217ac07b007e0d2c11b86290efe00fc03d80fd065e04745ad42ef9af235ec1548d7085db01ec01f834b046e3b92175c07b007e0d2c11b8ee518560b9e2cd954680f701ec06f42b581fa0cbc00882ed145906ae2a6873906161e3204dc1870a6901ee00582b509ce01ec01f834b046e089c11980090e3a06ac015872309861bd48808fa70c0e026c17342b580f600fc1a5823704660ad4a19943f01ae3e9c8ae82eb11fe4d7a175c2eb1eee3dfc1db86c304410bae06b82a101b7036c172802f03be0b8617482e114610b3e0ef8180856b002c01f834b046e002415a864525ee035c183831106263e9c37f85390102105425842b5807e0d2c319856f089e0df42b7803f069618cc11b80fd089e19d429c82270466105420e82b50cc2035c17580d50d6a069a15ac73d08ea1ac416c851b01370bcc18582ee80f7002c04d85b10c0e01ec00485931cfa15f203dc00b013616c400485930c0e15f47ec935f0dee0ad43bd867906160c1c03d86dd21b10ad6005809b0b6200242c986070afa1bdc15a800b013616c400485930c0e15f408fc6cd01bd026e16787110ef20cbc08e803f023e50cc16782f5080e15bc04d832308c23f02191c32f0e8617bc0848011021e488c28f89bd23b6109a04dc03f2866101c2b7832f208a1d0c176809a85eb15bc0c390450e86037a179cea506f63cfa177c2ef1ee2092c78742ef83c20aa47b3824f1e110b3e08f94330ade00fc1a5823701ae1acc15a87d32915078674a824f1d91047e01f834b046e047c7d381e1059e035a176c011021e488c4ba42cf801600fc1a580090c8a16cc1138233120a54bc24586770ef22934186830b06d6153c32c41e18016047c7d38593007e0d2c11b82270012511c7ec81e1065a142c08a80d725ee54bc38a803f01fa053416742eba1e2139c25a41e1823e3e9c01f834b046e0c2c0f042e7920a1f9ca9741e181ae4bdca97871509160b9a08fc03f069608dc0f0830d06160c1c06b92f72a5e1c54245811f05cf1e3416ccc4518320aa461f411f80160d2c11b80d72a5e122c48280090c8a16dc08f84c50cb107860f0803f01fa52ac0a68243865e04720f0c03f069608dc0f080f1048654ba078ce5901e2384a121c0fd287e1c5412182cf807e0d2c11b8bff1cb2384c3c682a9062239320f0c00b046e08cc0f68009080e19142db811f05a23fb425f84c506220c4c20b80df08fa14e49798e691c26014c253409781fa103201fc00b00ae00341a780a900ce002401f92f7129654bc27386070c1218342da84230bd100fe05482cf007e025c06b8ee506220c4c1878933185240aa04bc2cf00ae003404b8066828b30645ec8205187100fe05482cf001a019c02b81e10bd210a421593eb01fa0b6449980df077643c425084b3096e522c3c8908d073e4c9c0a280b903be177401f42d9801a019c6e081ef1b310b3e02b800d00ce233c11c8cf1059b) (ReplayFast.packedGroup 6 0xa14295404b808a01ec1d88009065e0e1408e4045860e01ec34a804b008a089c11b81e08097011411b82331d4901160258045046e08cc069404b8096011411d93e480cf06f417e404b861a06842c3807b0d02009c0088854808b019c03d809307d618441868587029e005c113823b0466011407b87cb0fa21f8c08f92f70d4e012c7818f4f1eae18141d1926a80971a5403d404580f6011404983eb0c22089c02586951f2d012e1278f1e808b036c033807b061a161c0a78017044e0e8c0b187d10fc601142d48fa926f21c0c1f0922725ee1a9c423860519463c249c682a9037a3c3a022c06702c61f3c3fb80db00f6024c482830d0b8a0fcc00b82370466063c38192270dba012c23e804504b605420c7c06702c61f443f180db00f6024c482830d0b0e17141f98681046e08cc2e8855f0b4e0f84025804502a31a547b38cbf055206f47be404b8a9a152c33f8c5a808b06040bf83630096011206dc06700f6024c1f58611061a161c113823b0466063c08f807b002e4bdc3538237061a171411982b103ae003403381df01260fac3088587044e1a5406d82f51dd63dd47878f7d0746058c302815081b708dc119809301fa003416b80d101ea036c0d342b180f608cc16280170762487400682ff044e0ac2162c093061a08cc11d822700f60fac3088067031e161c08f418f8b0e212c3e681630ff203dc68382491a25047e381807b0d0200242e885a7023e0dfa07bc1630ff2347a033c07b012624141868227046e08cc0d0818f1dbe061c00b800d00ce0ef417e80f70a1a143c162832c80cf061c2e28bad252e011400b8009005e4e342b7922726d2019a0efc01700120e942b840458012012402281df06c6170467d86ad06fd0d8e0078003090e0382186c30d06c50ef638c84870db90d8e03d82270466186434a93e72afe3e6a158c2b1022a0d8c196430d8d3e01ea049c30d01260d96ad68242861b024c186807b0762005c1138237001a487408a832d06c60bfc615435d81fa00340a6430d846e11fa03dc07b061a089c197846902390cf63ac847e80f70c1c03d8227046637046f3824b1b590c3603d809381fa00345ad407b812601ec1138233065e0034158903102390ac607e814d1c66390c0a682490496388c162852a850b38cc1258e42835715d461e40d39d4a3d641588f32812701ec004800d01be0bfc17d84e701261d6414283bd08064d741cc803d23c61c6a049c07b01be003417f84e7035631fc00480930a16034c1ae8ccd005e0c320d5c0df24763e9c97985392865024e006807b05fe03f41978093035608dc051830d801a01ec17d818701be0bfc273847508fa31fc11b8233065e1c4c246871703b20614a2385bd080e1de42b592eb023a4a4a049c07b001a0bfc07e832f012606ae0a695ad0239024e11b80a300f6003417d8c7118fe0024017801f01a206f406f82ff09ce11d42cd8713091a122c19e830d0356153c2b080928357003403d82ff0e260bec0c384e708fa08dc1b58e131cd206ac20384a6867b089c1198009065a0cf472085bb06c915d660b82b118b90af615e8e3280f70d1c03d45718d5a4bda2b5cc19094e31522b4cc3f18320ac462f45618842196227ec6b12ad9136e07e814c80e301c497442db8dfa0b6a23fc47f1b950f9607e83d3802228b2087c32f2446043a1b0cbed17e208145dc434985163d5a19cc7ab08590ca67158325895e1c7207cc6f1001203e436683850cca0d241c186be86370c94276426f889e09bc233867a84df0c6c232846700aa00440008b3506520d7c137833f1f150ca632d833884df1194137831b025d09be000826e86472f5c1048c3686372324094800106510a261448dba8267004410e412f8022000459941099cc65044721409f8b0a0f8418d409389ce1e32040c4fd025d015602a809f01250156008805516720cfc084801100aa2ce40998001060626e202ac0510022020459b80550002545c4dc4081802201540008081260a26e2040c6f500221cd42a885250002136c0a689b9064614ec36984e701020d8416e832f23010c8e0758b2701be0f941a38d7d129a219a0f6c1ed06450a3e0f683d280cf0a3c03340e383da038a0bcc17900cd12f625e806682cf059c033412383da048a006c00d00cd0a1e0f68286838b07b40e2454783da4faa2a1c1ed139904de0f681368a7f07b4620453583da25b21a7c1ed069d10960f684248a6307b4435437386e6019a1d2c3a500cd14b666880668a5307b43ea446388c6019a21ac43500cd01be0f6806e8a4f07b453a452383da403a28fc1ed13850c760f6831c8a3b07b474c451783da2ec227fc1ed2a6113ce0f68ec489db07b438244e983da389a272c1ed12950dfe1bf806689c707b438644df83da4482242c1ed0909135e0f68a0e89ab07b48fe44d183da40a2262c1ed0a8d12e60f6903e883f07b420f44af83da5752251c1ed267112560f6924e891f566c033448383da494a1e0c1ed078112060f6928e86df0dbc0334479a8ee019a04ec1ed0139114e0f6945c88a307b49f1444d83da4e3a225d38500cd110e0f691b8887307b4329443383da4c9220bc1ed2641104e0f69290882307b487d440f83da40ba206c1ed209910160f68840880718c403343f983da3eaa11bc23700cd08be117806682cb0594033417183da05c2119c23300cd)) (q (ReplayFast.packedGroup 6 0x342f4800d0b3e001c07c805d03ef0e4c0fb423d97ae04da101cc171832146a100cbc504062eea0bec7071d85001e306817d001a1c9400383d082fb05f407c83450b3e0174065830a82fb167c07c805d001a0f9c14d817d07224c8a0bec29b0b36167c006816d82d64c8a07cc0f90c1a00340b683d10b36167c0be8181861e028a0bec0f90c1a00340b683d107ce0174351859f030105b60be80f902da003430687250b3643120c0c041001905b607c860d040201d40398181068a08f4002863502da0a7c152828f06423842152c0f90c1a080477a8d86853f03e4306820100ea01cc0c08345047a001431a816d002a01740068751051e4c8c3ab875107124aec35881e118390a3e0ad805d001a0bb47ff837d098613045e386970d420e242e192bb058214d211ec0050c6a05b402e800d052e426c5e38a730ea23ffa0c0c34501f24eec1cd8319055d05b60b8800c81f3003402e87ff19dd017611c90d3001a05b407c80bf00ba434c0068181053608e40b6c0f902d906060c0800d047203e43a54181801a145c18e8389072a0a5486981810579017602e839a81f308e40228411067203e418785011b1d03e619c8045082208e477280a9008a0dc41478339082208e411e859b0c1211b4398956d0a1603e4196838705dd03e60228371051e10442cd80a90536148c11e944108da1cc4ab6850b2a5e03e435c8239053e0dcc1524339872201142088d86854b181c304832f28320ce41c1832d06be0a9219cc045065e0ce41b1893886e70b7419784110a463b946158363a05a0d7e016808686733c3479e8eb282eb05d46c1433389060b1419c404d897e12ec23d804c861b312c5e8820f18210bd607e8537275d0b8e002876885c307c469041ff83fe35020fbc1f71a310b5e306820085630ac40b642c58a520014aad42b98b3610a427e415f9e92057c69242918522398a158c195047213ba143ce631ce608447094285802e0a3452d425d90b2218440490ef125e13c42aa410d940e02b488a409f821a3962012c025013d08fe11f81a8848f03f41f14057868a015a122c921048108f625c804484031da400641e1871e26820eec4ef0479069604a866b034906ee67c8246836f14cc07e90bf100e515c7fb8cf9097906660088afc81130a042ab407b80222c12026c04d003d01468ae8abc808301040448209037501060448e39041e381a001c4130b46120425184f30f5600c41008237048a44dc03d80032a721abc028804118f22e9c15c82b080a31c0c0c38dbb03c20a3c34085ed080e06da020c4130402091400195390ae6120400284f3008213941424041848a000ca9c8573046e1c0c10084a3030e1eac27984130d0217b40288407051e09746f48df1081e01046a44051846e128c2f686810e0608040c387ab082601446f483f11be1014611b84a30bda1a0412280032a721abc03d85a3226e1c0c0c387ab09e6104c02883f117c2334c0f982b91b4d014612280032a721abc03d85a3226e13cc209828717c60ae2001c245046e1eac2099103069602a411b87ab08264ea400184e70402066416e84810062001427984a30bda077453d805104b90ae618a80030a3501ee1228507090a01ec20a828e856331cc0f98c60850f36a40f98cd4836f36e463a83f11b6d01ee209820109e60a1a028c1b708721a9403d8050848b080427984130eb20914143c48304b909163ad87530eb20804279841304ba2f9418a8be70a3508de100819905ba13cc24084130d7208dca1b86dd28820d2c14384c50a8209141ab9444848b0ba41224287800a0a163b4825c846f08040cc84f308261d6412e8285068a12d2100c201046d0a162408005061e0b7418494450ed213a4606426380a2457402a424581fa2bd42388ae8846f186427984130b460912119c4db1b0d089e0008b3084030c3c0cc84f3082608041068cda84030b742194199846e0d2c11984f30946089c0cc81b30ea61d6c1318f5509e608cc2518227033206cc3a9875b04c634941008f0309e6128c1138233033206cc3a9875b04c630e461b84830a35098e131830f04c60c241428f8f04a23bca142c285063608345df825117990a161068bc084c708ec10682b8847734640fa8d40846f06641c884f3046606fe6778e73041a390a0ccc4f3046606fa0c2c1991ba5000e20987ab03c212040188003030a128a119c4130f56078424080310006128c0c2823283c31d640f083e7069e440ca97418588421d6426284d1051e0a1c9d3952f09220612119c759044e104c1a58481090a1abc2d187ab09fa001429482330659089e28582270eb212141478467069d08ce1c18520844f089c18a84f312460e44376422789e6045407e814d062a1bb20f0c759288213920efc1c91585075e17181a780022ada0d0c2e505c1063e18a831a82c70a6c05441518ebe44ec29d8526829f0034000814f023e26ea0a7c32f0665047e0858525065e41d207bcca51ee103ce00886b901fa0cbc00680f30ab6421459286d3166614641a695f906bd03ce006835d0d7203cc1e68d8681e70cbc2388fb50d160e0206dcbed17ee0aa45fa40d3808a002406f8c7118fe0c3c06a848b06e6007a049c0f31cb101ee03d8dbb1b7a1a0c6dc407b80f61a143448df280f737c43438df88097098c6af824b1ac1011600680fd0096053402282270466) (q (ReplayFast.packedGroup 6 0xd5ca2282d505a21c8c0249386851f0c1cafc81a3068a50ac0b1802d0669068e14781a28543123424492f301450a3e194822a8347445407e82291c2639646c381030542068c79c8c86851b3e543448f9085173d546928f4f1e0600a403281e508161e62144c75d200109ee0e4853e84b70a3c6368cc6849f037c1dd834084772edc5f7820917f108361048bf0832300c404e416b9af636141558d7882d3139ca8f41498696087a081c3e5023e0522080c32f002200740b48103020104660e184e2822f2ef41878116821f02fc1a8407582323eb428d807503f5036623a948e815702ac06b830f02d6011406c8fa7021e409c120410f8ade159c149828b0be50366055866101ae05ac02280d906ba03c206cc307222a127c0598154815705ac2e28595208e1b743888ffb0db6093c05587af001a00440878204815711f40b5800d032203640c3828d05e612d40228eb51eea129c2038f010f1e3c3c34c80ab0419064600683dd096a08ec1498190849f16547fd816b0dba122c3889227226e48a482182d902d6011422a828b08c20fb464180d1204a090211dceb5098e3dd2114c14d0125084e06a830727ba1dea0b5cee50b2a01146158ffb0eb6123a07ac36901e9043e07e806302d5040e087810b020505a60b48b28841b09341278d62840b03f4598814f0811061610983df041a335a06ec0dd1f4505ae00880fd136e20fc174951082d3004407e832f044e0bb44dd40f581ea0b6a0aac30f204e0912096c0fd065e00440968ab6824f31c43b440e1807624f422280e0824b395c012823b1a8204941058d431a6a110c1848cc304ae34da012c20d004a00ec6fe4025841a08247c487ab1f2a09cc0018fa103e63c9c0b881690b320c3c7cc8f6505563dec0ef81b3197a009477941259cae09cc11d8d410d0a17f41058d3500061eac6a28d390b120e8c0928187024e05c42cc830f1a7a34a42d4815505561aa469788251052072436287f104b631ba093c03b19b504962718cda824304841a540dd81ba3662090c125012e0c740938391185608a418e8097024a0e440908317015224cc06f82d90a72063a06ec205040e34ac15480dc824b025c18e8127061e0914813812481ff025c1a5839102d60d2c1c88097063a049c7498c13056e33aa04bc31d024e000c1a5839101820cdc04b818501fe08341878212812f049c18e834b01820cdc04b8391000613fc38e827a830b0a2418781851b7e0aac6d7427b811609ec7d0409781820cdc3d5831d069602a44e583870722049c0018539068610b424b84b707fe100421284ff0ef6158c33a805504f6391cac88f988117022c04b43438a72048a19cd419138a015219bc127063a0cdc11d8d24866f0d2c1c8812700060c3c6a28d2f055634a2196cdbb042606cc6f282511b39072e0e584de81ff07cc10680fe863b0d2c185c391007d09e65f4851a820303f44db89bb21620aea07fcf251b561eac78e858f09c613fc790827902020aac07f8f0684f31eac78e81df1942061c0e581b303863c847698eff07c216ac02182790ba50bb69118b308583316461c82071831013e027835284ef1cd40c7c309061e063a110c61302ce0e645b840198a6e13ac07e838b00321b2c110426b88ca1c920adc15702b600ca132c42307cd07060e08f2a8447339c19b41f18c0e0d0a0d2c3550349078e13281f083a31bd42758722836f0004516419da43a0cb20a9cec91e5207e46a1412787260d2a080c9230b5e3c2c69581fd1eda573409381011ef2104c6e9410183fa3db41358f730b0a04042718dd282030f841d18153030e06c477385ab0086175436286bd04b61fc40f1882880870f8442687950085039e0358090816b07f4719405f81fa19ba02ec05d033a08241078c04809b017c275846f08ca01341f4830b01fa1534299846b016a116439d8277036e06bc90484bd0c261c0205ac0c11fb9017e22c873b08de01340e8831d2411013618584eb08ca074435c800908de1bc407e854d0e5e14dc85b836d0d7603a4831920b0d96041ca0d834d09aa031c06080b508b208843fd85bd0aa616ec16e82c103b20594111804d0996039c008805f0022462c08082ed05750c2e275846508de0c2c1f480cb216d0c2e07e866f03a211bc22c80cb1fba1424904867910fe0c2a18ec6790617075437042ed96ca185c58c42e1901e10f202fc9b916ca017a0e8c8c3001203f4275846f0e3e11941f48aad27b60744160d15d05f5074637881cb03a217842f3873b2bf200cc1cb83a6857b20bc7d842af8c261a9203bc1c70539013628a851100ee0132116c4f304590a9605f8d868297144c28285a3029509ae3d5822a84031a7c84441f788ea11eca8180cb17b5052e3b29136804b09e401240f98412140a02ec2010339001e07c814b054a003400386a307cd001e07c82a5071a07dc006805d000e0e4c15781fd26063c6c2cf83b3083e06c4794826b1da90abe0068013109e4c0a152c00700ba00342f4800703ee00342298dc103e636b214fc417000647c2132ccb503e6082478841f783ee0994678805d19b50996006805d000e099427741f1996a07c4689428f9a2a0b8469842658d460034054800701f20174132838d09dd0996006828f09aa001c02e8d191a86099469b41f7800e03e402e800d03ee017400385e900190a3e2cf800700ba) (ReplayFast.packedGroup 6 0xa423b809b051900a60088065008a003407e80a9051a00a4042879d0f423fac3c583b5077211f40558f990b9a06dc15a40ab8c021a248028f9c8153011403c800b0515008eae68075200e031c7218e69013200c403a816f0afe158c03c95cd012e011401480230137102c0638e728047019404287a10f1609249c680231de50266018807502de158cae6800b1e0602c46af825312823b5203ad5cd001606d403a8f031daa094c6af80ad1c6501d6ae681b500ea3b7c12f8d61015a390a04bc09d004901d612481b5049a356c0568e2280b3002c6758cf31aa1009600581251eaa0624692400b80160d1c005800d01fa00945ad800b001a0c24081821f061e00946158a1305fd0096005800d004a0c2408186dd091a01d402c80971a9a0bfa04bc00b001a009418481030dba123403a8c7f244e0c3c10f82190156025c08682cf05a1025e0058309001a040c10f80ab004a1b74243848d08ea11f40228225043212d404d8eb51e02129c7ba405980160034012830902061b742468075090e0c5409e911509920bfc02c407580160034012830902061b7423e830f043e011411280fd029a08a47398e1319de39a4182840b07b50166005800d004a0c2408186dd08ea489c187821f043202ac07b82f305b2500c25a818304a23baa005c05900161344012400b80b2002c1c782c500ea0c3c1a28d8f012e00fa03ac05918e214a202cc00b061e01d4012805902b901d60548317062a0c2424180750902168c00284390ed23f342b980f30db61b7c3ad84b1024501d624180a9062e0c54184830f0016002406e875b020612c403a806b043615942b68573181a036417892e501220c9c05f848d17b901d618480a901ba040c3ad8483062e0c5404c8fff181a1da477a8beb17d201d206ec34b0153025c054834500160e4c1c7830f0126002c1168333090214e406dc0050345025e187800b071e0e4c14b84a3012e1da463882ee812f0d142b2913709a6002c14b84a307260e3c18b830f01b60bbc245818e8017037400584d101ba000c04b85f481bb002c01240978016009404b800b0612040c6068140812f11d404b80dd0eb6045c97284b304ed045e035846701210376005834a812f025c06e81211b0d037623a80030eb21d6c1608276812f11d4001831700160d2c187848b0eb20c2418a82c10635002e00590d30016049c06e8117029205540018097011638020aac11701ba0c3c6154149801600fc187829f185504e6004814881bb045c00580070c1a002409c803f01ba18dc06f81498e86139c11141398016049e3ae875921890376005812708a6051406e41278016114c08b86dd02d9045e96280df00164b14229839106c2037600580070a7211d418b860d09d9025e005800700062b34aad400b8016025c001817b012e000c005812700120d141878309062a045c06e839f01be048423a87430916139c36a8ce705e1002e18481270292002c060839e8017000c035831700120e446c3840d01be31fc2418bd30015049e04b82370bea025c1a29441028101860e98060812f016418780970722030409c4097830201660a48025001a025c0e5838f024e0554221805882ab0d1400686a5067202a40458acd07810166012809707220e3c006851d024e009404b8391071e003416e87ab061e0c2484d84970a72420c02c832c812f00940068345061e0c240aa839f012e03040c284ff0d4a0034638843882ab0094187839302d6049e012812700190526012800d029205541c7832482ab00940a48155001a0c3c0d5871d09fe06120d5c0250292003417c854282ab003480581b91c6d05260128309061e1a340068317062a057423f8569035617d406f878f038a1282012c3090206055410f834b004a055410f8317058a44ea012c155043e0b140a4830f004a05ac0aa8127043d00960d98155043e05240e88119004a390a0e8c155043e00946e081c3060906ce0aa908319de05260aa821f0292049e1fc81268293055410f82c5029200940658dc0830f14f4199414982aa0c5c0a48187227608e466d4149829205520c3c1552106336a0aac30f02aa284c051c0fd029a028a0aac30f05fe035a081d5f901e7090c029c0fd029a014c95740f181fa05346c380fd029a384c0c384e708fa0a84734935d0696011407984a71ce6028c205902719dd014e273847d01fa0534197823300a6061c04380f11c260a84734935d069601142538e730816337a078c0fd029a1df401d80d51c9a03c424080f281e339e402482ab1c86396417b81b31c460944a6840538466009c4b894610e3a1cdc222402781fa05340e8834b008a2ffc08184e708ea03c40aa822905f60bf4013805282ab48ec01380d281e303f40a680f101460bec013815483a3139c369853b26ba4bcc80380a280ef01dc117401981fa0bdc0e882710031074617b81d084d70bd4147846f0c1a0abc368826a855f1cd40ac428fa16e032c07e82b084570abc0d741618b3605820f2c423000d068e269876882c318341d7415f88d611941e3411f824a057a024c1c71035009e024838f0346457488a8027071e040c0b08e1309c6361a013c32f008a0d1c1498231043208ac02a8e131ce638cc677802700ca07943eb879f010a1874043811f0701068e024838f01fa02cc437404981fa0124059839310dd012637a828f0346)))) (q (q (ReplayFast.packedGroup 6 0x2861058274801f000c007891a813f000c148409b80022c0204cc00301f6026421193028133000c0c980fa812f000c084402180060082049c0bf011f000c981408b80061c5c3b04087800625ea042c00326060c840b090ac8107000c981852900e6120c29e87350406083c5ec823c80eb34e40fe8f1e8027000c0094071800632e2033c0031e9101960018eee80c3000c75e405b80063e2202cc0032645015e001853b1ffe12c40918c0280a728fc0168a1e8097000c0a140478006397201fc003011d00d60018194805f000c3b0402980060c3410882151775009e0018286804b000c0c94023800603b200dc00304a9003e0078f27042a3462007c1fd03fd002e08f8003801e000c006800b01fa0cbc008811d0e7640c400d822703ae00946ec8023069a1dec37b8fa708d1009600790310006003417f40238006003400780fd065e047481880110036089c0eb881c80370d94007c003001a003c0298103069a4574096400f8006003407e8011001e0cbca778086801f0044001800d029e003c1a38380801f003c001800d01fa018a007c003002200341a382048007002c001834b005e00d40078023003600943ac8453004e028401480d7056e0c441838c171a020a2408184d702fa00440418b12804b003c01a800306961cd400581fb08261d7c29d80de8047003c01a800b0046000c07e800f004a053401a800b08a60442012c00f005e000c1a5832f01be14ec27c811c804707ec08c80248037002c0238d2f1e1e114c00d400f809600fc025800300460c4401a802f0696002c00786a300ae182c392859f0221015e001802306960c443ae873500ad003e007800b05924e440668755088201c2025c00300460c4401a802f0696002c02580cb05924e442f482890eaa025c2cf80050e4a116c974404b806a032c0124023806a012c0658022809700d4001834b0e6a00fc3ae8759067a114401181c302d500fe0058350806b00d401f804b054a37040fa8dfc809700fc0058dac807f00bc2084035805e000c07e80350bca153c0a68bfe806b000c1a5823900160cf41838de71b0e029c05f804a805f000c1a587350a7a00d40178239083600fc19e831100af2fac13c403f806a00bc001834b0eb208e404687351266409cab08569205500be01a800306961cd4005913b09e6043c017403580060d2c01f844f001600d40fd863b00060d2c00581fb0eb2009c39a80570a8a084c05140578006002c02a867b0266054a01fc03500060d2c00581fb014214f439a833d0622105413c403580060d2c0058035007e1d64024c0cb06a100fe0018059069614f40f681c30f561cd4024875f0c8218bc2298f6300ae0c1c01f40598a8a09ba02bc0fd029a05aa01fc00300120ea41378100806b0094229802380160b32001c3450006058c0038025082203046c34003800600fc11c805700b618dc315803500b2008c09c80de806b016c01f86370006015c11c808d001601841c38391004600d481395610339016e001803f00ae08e41858060807f002c0338003001613cc23380ff06a1000e005800300ca0092001c00b00ae17a404b800308a6105c566805b007e37046d6829f03e6022c6a2405b800e2b3484d40318e6a44ea011c02f1dca30ac21582b8801f003c011803100b602e4813809280b7008c02d82311b82002c6d68031001e30ac183824b1bcd016e0188023017602e403040318046003c00582352b9a08e409a8023046a3b84005808500b600c40fa8f2280b7008c11c95cd046a13cc02d800f1b8201d42194085804608d411c95cd09e60214155805b1bfa3d9403ac34b06260542018c023046a08e4ae684f3010a0aac24a85650ac6016c005800903ea1a246d68f0906960c4ca82956306ea0152011c05b001e008c0058d191a5e01d4ae680311dc234941248d0b036a509c38e81a080eb008c0078d2f1a020aa466d89df1a51016e007802300160024006807517b234bc04c8d01047e0adc15480071a8a39243ac831125f20b9c02d803e813301d400695cd0062025a03ac075001a08e400580b906a102160058f2b1f4207d47ac407583ca002c0068067805e01961c98350806b00d4772405987220182017c00b19d60164730400f805e003c05c8d8680c3002c022ce331c2607bc721402f8046003c66d40278016019a007c00b001e009c0328305001a0e3c0ef85e8804f02e40139025014a03ba013c00f004e0c140de800b014a136c09d402785ba002c197800d0722077c7199417013d003e0058027001e00341c782f9158617a41278410801f009c49a802f008a003c8128c7f01be03cc06884e70de21c6c26583ef00c1003e011802700ca0bec37a89df27ca34047708131001e0382032c00b039e07240334027912a009c17c806480cf17a403a406581be03cc081836701e1009e44a800b004e00341c785e9082211841a040278e32225449a800b05f601140338027018a136c05c85e901a603d407940278046225467780a5204a037c0778026808b1534079402980160702011c065004601e400580290bd207e40628e1280530194014802300f2002c0228241015e35b41338f9f179e097c7794075808a0902032c029004601e40058f27008a17a406281108053008c03c800b0c3203241224023813200c403a816f0afe401ca1380792b9a025c0228ee10046) (q (ReplayFast.packedGroup 6 0x11c1f080fe82fb02c4038819b00c9040e1ee815308ce3fda069c0d307c2040a059c0b30151051634f8152823311b4006405d8232051402e813680f71c2430c807a821f0044087417b90120254a71910f245610c20bcd119003a0d3483180a480bf017c38f859b226607c48714077817e058a003c00700ed0146003805082ef001c20c4173800e155a044c007011105be00382ea82d7001c2ad4169800e109a0b3c007076d059600383f482c7001c1c0415d800e12d20acc0070439055600382be829f001c9f6414d800e22720a5c0071131050e003889a8277001c4844133800e0532097c007157d04b600388d88257001c58b4121800e2ac208bc007161d044e0038b188223001c591410f800e26ca082c007156503e60038b1a81e3001c59640ed800e2c92074c007166503960038b1481c7001c48a40df800e26da06dc00713710356003899a819f001c59a40b58fde0764041409387ae0f840ae408b816a33ba025c74d01f2050a00fc017005e0a4c096804b13ca0724063801e8097001c00b8293026204b4017800908b61b440018121011617b41428165012605ac0998d170b76012c17b814b0996469c24781e7022e0dec1b5408b802e0a4c0988009005e1b4436580830116033c2ed8166819f05ac35281970b7a04ca045c007002e04c4096802f0da21b2c00481210096022c17d814b0d4a123c11082c3058e045a056c007034d00ee00380011669007e72c80a9003e0acc709401f815200246c38c7f18e200ec00f80d5054e3932052c011000e02944dd819f044d02ae0858525093204ac24e84ab24da4662052c007014a02b49d28b3f015602fe0858095034a424416984fb0f8a12a417040a5800e02fc4dd80ad167e0d5488c8459014902fe0038459044d02b600383ac8157001c0088b1e814b001c0e640a38146032c98340a39c86030c67740a18e6a03ea03dc6b9048d00360088007001a01ec05289ae80f7001c03d8b0308de003203dc00701d60284583800d1c7a2c240268e3100f50286003800d01462bfc232887f15f6051c237845905062c0c30b80a08147001c006873502b21ae445688151fce02ac14180a3255502ae003800d014b16b455740a3955e4574156400d800e2abc003915d1612001c051800d14da0a0a051c00700222c02050c0070331026e39a849326ba00f4369853b0dea1be40b4814f0bc20392041c011000e026c0db897507a644641aa80828137001c008809b08de28ba04dc0070022119451380a102ee1a0404d8a3101d211ac22c8a2b144a297c514409b800e026c00880a3154a25d2051c0070022119451380a10136041c237845908d628c44e38a29144a044c37384e109ed02862328007002228cc513800701360044235845908de2894514811b138d026e0038011010728d48ae80828067001c097400d800e026a001d5f92b56028400186f10012003438d83770bda1a4c18c803301c604ea006c009019e57e402680df001a361a050d15d000e000c378800905be1c8c14c82fa80070044001409f800e058a001c4e7099a1bc4026915d2b5a1cec5bc80030142027c04b40a1800e2ada04fc0070e764b3c58c84f51369025e0038abc8007001c37887790cda19c48ec95ad009a00242f1852d02660534001837d012e0c6435b4093874a05ac1cc4085800e0a72041c0070d9101ce00380010319018e0038c1a80a7032c088402b800e076a00ec00700c5004e0098058802b0c8c07640138156004c29c8332802702ac0c380db0901003600383670299001e55680070026001c006801500d61da42b28494802b00340f2810f03ca028a003c083002a0d6c8ec8fcd0df6030c00e80f3000e113c49d401d853600347ed80cb089e001c03f4015801a005400e8007013214f48698066804f2ed41078bde803b020c061816e802b020c0068053002a009c05f801a802b020c006829b069e007430690d30a5200ac042801500e60782029c00d005b024c04f401d820a2ab4041829b001a151c14a8d8d00a60074016817f060202940aa4083801a0186043806080cf019c04180f080cf026409b808301d9018603380a1015a0182050c0a128a1019e03380a11ea900ae01583ae82df006c0064125824a349204ec10b05a5004e04e800d14960cec0094003800623120b6c003047505ae001822a82c7000c555414b8006052a0b0c00304b5056e001815a80bb000c02e415d8006078a0aac00303150106001804080df000c0374153800619ca0a8c00308f1053e001817281c7000c0714149800605e2072c00301c9050e001873e8283000c13f413d800613ba09dc00308c504e60018434826b000c659413380060e82098c003035d04b600181ba824f000c867412380062f52090c0030895047e0018c8c823b000c74741198006077208bc00322a104360018c488213000c3b1410380063592080c0031f0503fe0018e5a81fb000c62340fb80061d9207bc0031f1503d60018d6881e7000c0d44033800600ca078c00318a103be0018bae81db000c62740e18006339206ec0031ab103660018e1c81af000c64240d38006359a068c0031e2d03360018d5c8173000c69a40b180063e1a057c0031ad5029619d800c813b000c00680a5013a001416b82b0815b081c02d40ab80060ac2054c0031cc50296001811f0019028e00181950019) (ReplayFast.packedGroup 6 0x56012800b002a44640154015801a002c012810b005e004422c81050cbe1b8c9328015101e12b4052888f0f060134097401b887e029200ac65f2782004e2328120801700bc0058011004a0d54097804d086e0292005c011004a0d54097834d005e00ac7e680070caa04147da8a63106a095c42e91a9089e0482003c65f012a02aa002c01b000e1a7c01b8005027a005400280370036002c84480130e6a042200ac005010e006a003c02101820014003800b00ba006a003c0070036001409e846108da4222003c01508de008c00a801b000a1194844800702c1008e0638020802b006c01081330a9e0052003c007001a3fdc844809280430014013803f004e008401480052106008a014c021000a023401380310902008a013c021000a434c11c8044804300140df8021000a002c013878702da04da00ac0050016005409b813c804f00140c88007041a2ee2010c041000b001400587350d4603ea002c021000a0122010c0cb0042213c0038239000a022a010c02d000b0014005873521a603ea002c00b003600141999088800b002c39a801b0192001c29480050c1a098c0108035005213b40039581004d00a62a6812306620562010c00b11ea184c9bd873509da07dc01c8029004100e69bd800b0e6a184c27681f7006a075447a806726d500d6005854b006a1cd4061844f0192001c01c861309da07dc014945f021100e605b80350e6a120c2a5800b088e12ec09b80fa806b030c0428035038e014a01ac08f0192115400680cb089e3fdc01a401b8142002e01c80790086006c00580cb0072002c5258007042a010c739400b8072010c03c800a808700e403c853d0eae011c0218051109e167c226813d0a7e09ec84491f100960292028c0c900b1011e01c80790a7614f4901811f00b2023c351936a808700e4003807900860164065934c808700e4003820900f214f40238043040212bc09e404780ea3d3c3519088808700e4003820900f214f4021813d195a3d4484483e10231010e2cf8039000e01e429e86a326d6032c0454039807200de0618061006e01ba01cc039024a14ec29e8757027a016410092032112167c69e8d39000611b4052800d0e9a0f8413d8c6e807309cc0514033801a00bc9ac882f1fce202422d800f025215440998e43003e02541e7843b235a0964040402f802200bc0b9803901d200cc5368162807300e422c8164807311bc0b380110072039404b85ad0c2e058a01cc46f02ce00bc0b9865b007224c403b4039802200bc0b980a50dce00e4074804300aa115c0b28047013a058a023c011007203a42d68096808700bc3408011007203a405281730cba2a940b1814708b23f5a01cc02f02e6029437380010a4a058c98d810b105e00e41aa8a37063e01540078f4c80734354008802f02e600040b1834d0eea018c51b845b00a900be0088050803f53b40b24003801e010c00f8039005e1b4c236800d0792000c2f680c1017a00d2001c01f000604e2021c039005e003c03084f3001500be0178039802e003c0308239058a04f2001c00f02b6116c001802f024e07a4841839d0d4a02f49b780b4806b2294643402580220352010c007018a02a2007c6a3001e0a4c05d8020801f0a4c00d82930532150c00740218676001e01a80c3000e010c0108038800f00940038035019623ca012c0250069010e003806d0069009606580e08043001c034801a800f00d401086a3006a01c402b80210086001c0128035008e02dc06940478b3e003405b846101ba4dac29880cd04c203d2021c0210b3e015c01a804300b6032c023800d08c214c406c826d04be034202dc021000e00d2021c0210b3e00d4467936b01fa0cca010c043004204740358047804a00d406580468087009403580350d3a016c02b807102fa040c08080b10172019407b80430b0101ae0078057006a16640e3821700ca03dc13680b3015d015e01a8ff100ae032c0a04057806a06c43518084807300d4010846507ce517c157402580ae00d403584670532101403f803901ce009203fc03500d60a642028057003501ae01a80c300ae01ac017805700fe016a035c05700b601ac03fc0ff021901ae3d5806a80db032c03f406b80ae1684131802104d60294079806b08d6057c13482e280d704d42e4811c80af1eac2ce806901321c94048806d00d6015c13180d7007a0efc249800d04d202942e482ca81af01a404c8153246d0266048806d00d616741e1817101310246034841d07cd01b62ce803500d210749b5406b8b3a01ac20e83c480d7054c034c6a30069015e01a87310d46054a01ac0d7006a01ac01c84290b3a0f2c28f8091035a01a403680ef07ce145c1ac805681df035c01a806b08da1cc2035c06b01de008207cc01101f10476235800c81df03bc0358263006a035c060842308d6099485b8517001a0294a4585c921a60472077c54900d600d406b8157006e167c060842308d6099485b85170e4a024400680fd06b209a40778fac80d700d40a28118806b01ac23380d700c2420c01a406b81ae03040aa80ff012231c4048806b02e9055606b80370045035e06b800a821b00440aa40fd8a6e008206bc0d7027903be07780fd07c2043206bc0d700421194844805881af11b406b800d00c23fdc0a2415388d6008207fc4650041035e20e869f08be054c006404781ae))) (q (ReplayFast.packedGroup 5 0x29b4418907324e24b447c98473005e2534041809b01e1003e005915d000e004400784590221003e0058023002e0cac05283d9001d005e0078355000e004422c84a50225003e000800708b2043a000c01b000e000407c89970015001e007801f04c600640038001002d007e00c8001001e098c003865f085e19ec0b4801f001a11840b7845d123221cc12b90cb14ad007e00782630032001c0008169085e19ec008814d0296149432f921f079e15542ae825d06f220bc418807d0dd61ba440490d52166020c9e993d707fa095c71486910b8e1e14429801f005e1d3c1a4401f8e82001431340198016457400c800b0022033c00f8a1302d5005e0088176801f004c236800f0002005c015803302d1005e007852508da003400c8555105e435440483cf0cd63f8c43b8095004d003e00c8011019e00a400c8011019e003c0168116801f006400880cf001e10bc0058407140e44540538021022a153c00880050006005c39a80a502621b9c53c86151ffe03b2016c26f005100ae00c8003014a004401d80cf02d2149426c810b0ab220bc418817b08ce04aa014c01f01bd009e233802580e605ba00cc0190047004c2c1802e8033001400c802316d60152011c537000a0544131401980164574011800b0032185c2d6816880330064011865f014a0fec08e86e7079e172426e866923d246c4416872700f5006601183fb0a5e002c012865f08d6003490a880b1012200c42c8e6700fa020c013811b005e002400c40278016008c012846b001a013432f92151012216403e80830a5e0fec40588031cce154400880e300320222012c04d08de0152011c46500164574008812b0036007c0b7401b8b5a002a009d15d0017004c543800b002204ba005c00b0ed6015400980010056006c010c281005d006e0028b6a8027002c009801b009a015422b8025002204bc082801f8cd602fa00dc01300160054015802f001600447da882f1fce098c01283031292007c4a8812e802b000c1314013814a004c00e80248027002c237826280170044005812f002600ac0568015004a048451b82bc802711ac009400b802611ac0058011005602b40bc8024802b004401580ad004a001c082844900270054009802500160044096802100be01341a6801a804300540098025001605e40154015802600940068011025e0054151802a802b004409783550216119422c8121020a4aa404a84ad27c1004e008800b150e04bc056800d020e11640528105029e19a4416815d2251002e008802f001602b422c81050042005400940218022002c23580ac802b00440068a87023604ba005c0150016009488c846b0055) (q (ReplayFast.packedGroup 3 0x29491686b9021100160028735029214ec23a935d0926139c3698c71007a07ac8f0836f078d000e0048001057600340028002801b004400480010576003c06f92cf005d000e00180110012000400780df21421ae40f5400380220024000800f01be133c2928007021e002c0129213259e3ee441590a1001a00bc41a83ab0d721b141ea885d014a000c81a80db0106457413e81690cba1a3c09f840b0b8a337c1fb894d009d002600480a5001e0072004c01300120084007801100260024067835501d648d43e48893002a42bc24d8355001e004409d800b094a2bbc07682e50136020a004c0130216002c00880091f6a) (ReplayFast.packedGroup 1 0x40078003005e0cfc04f4003800614ec00880090002050c00780df000e043c00587351f6a20cc416910b000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35008 : (runProg 6 (evenMask 217) (s35008,get4 s35008 0) p35008).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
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
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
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
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h26 h27 h64 h72 h76 h78 h87 h90 h93 h104 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u26 (R u14 (R u12 Z471 12) 14) 26)
  have u29 := (R u93 Z1466 93)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35008 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1105,Z5312,Z1105,Z1105⟩,⟨(R u109 Z1924 109),Z6296,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2688 49),(R (R (R Z7292 u10 10) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3876,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1214,Z5483,Z1214,Z1214⟩,⟨(R Z2177 u10 10),(R Z6766 u16 16),(R Z2177 u10 10),(R Z2177 u10 10)⟩,⟨Z2840,Z7406,Z2840,Z2840⟩⟩,⟨⟨(R (R u12 (R Z588 u10 10) 12) u16 16),Z4556,(R (R u12 (R Z588 u10 10) 12) u16 16),(R (R u12 (R Z588 u10 10) 12) u16 16)⟩,⟨(R (R Z1463 u76 76) u90 90),Z5756,(R (R Z1463 u76 76) u90 90),(R (R Z1463 u76 76) u90 90)⟩,⟨(R u45 Z2312 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3047,Z7576,Z3047,Z3047⟩⟩,⟨⟨(R Z985 u87 87),Z5205,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R (R Z1651 u16 16) u64 64),Z5854,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7183 u10 10) u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3263,(R (R Z7775 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,(R Z5361 u27 27),Z1127,Z1127⟩,⟨(R u104 Z1983 104),Z6404,(R u104 Z1983 104),(R u104 Z1983 104)⟩,⟨Z2750,(R Z7318 u16 16),Z2750,Z2750⟩⟩,⟨⟨Z341,Z4220,Z341,Z341⟩,⟨(R u93 Z1292 93),Z5502,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2217 43),Z6814,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2879,Z7430,Z2879,Z2879⟩⟩,⟨⟨(R (R u14 (R Z694 u10 10) 14) u16 16),Z4608,(R (R u14 (R Z694 u10 10) 14) u16 16),(R (R u14 (R Z694 u10 10) 14) u16 16)⟩,⟨(R u93 Z1510 93),Z5772,(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u45 Z2331 45),Z6977,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3102,Z7623,Z3102,Z3102⟩⟩,⟨⟨Z1002,(R Z5251 u27 27),Z1002,Z1002⟩,⟨(R Z1677 u128 128),Z5870,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2556 113),(R Z7215 u10 10),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3380,(R (R Z7851 u64 64) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1144,Z5410,Z1144,Z1144⟩,⟨(R u104 Z2026 104),Z6552,(R u104 Z2026 104),(R u104 Z2026 104)⟩,⟨Z2777,(R Z7341 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u104 (R u72 Z394 72) 104),Z4300,(R u104 (R u72 Z394 72) 104),(R u104 (R u72 Z394 72) 104)⟩,⟨Z1388,(R Z5675 u27 27),Z1388,Z1388⟩,⟨(R u107 Z2235 107),(R Z6885 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2958,Z7479,Z2958,Z2958⟩⟩,⟨⟨Z775,Z4676,Z775,Z775⟩,⟨(R u14 Z1539 14),Z5788,(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7033 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3158,Z7653,Z3158,Z3158⟩⟩,⟨⟨Z1025,Z5279,Z1025,Z1025⟩,⟨Z1774,Z6048,Z1774,Z1774⟩,⟨(R u113 Z2617 113),(R (R (R Z7237 u10 10) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3831,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u23 Z1161 23),Z5465,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u104 (R u72 Z2088 72) 104),(R Z6714 u10 10),(R u104 (R u72 Z2088 72) 104),(R u104 (R u72 Z2088 72) 104)⟩,⟨Z2801,(R Z7368 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4484 u27 27),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u26 (R u12 Z1425 12) 26),(R Z5695 u27 27),(R u26 (R u12 Z1425 12) 26),(R u26 (R u12 Z1425 12) 26)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6919 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R Z2997 u90 90),Z7512,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R u26 Z894 26),Z4706,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1608,Z5831,Z1608,Z1608⟩,⟨(R u49 Z2505 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3206 u128 128),(R (R Z7711 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z1042,Z5296,Z1042,Z1042⟩,⟨Z1853,(R Z6208 u10 10),Z1853,Z1853⟩,⟨Z2663,(R Z7263 u10 10),Z2663,Z2663⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1109,Z5321,Z1109,Z1109⟩,⟨Z1953,Z6312,Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R Z7296 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1238,Z5489,Z1238,Z1238⟩,⟨Z2199,Z6779,Z2199,Z2199⟩,⟨Z2853,Z7413,Z2853,Z2853⟩⟩,⟨⟨Z618,Z4570,Z618,Z618⟩,⟨(R u93 Z1494 93),Z5760,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2316 109),Z6954,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R (R Z7587 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z990,Z5212,Z990,Z990⟩,⟨Z1656,Z5858,Z1656,Z1656⟩,⟨(R u49 Z2527 49),(R Z7189 u10 10),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3327,(R (R Z7793 u64 64) u128 128),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,Z5375,Z1131,Z1131⟩,⟨Z1988,(R (R Z6448 u64 64) u128 128),Z1988,Z1988⟩,⟨Z2762,(R Z7323 u16 16),Z2762,Z2762⟩⟩,⟨⟨(R u72 Z382 72),Z4234,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u26 Z1309 26),Z5506,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2222 43),Z6821,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u49 Z2902 49),Z7440,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z724,Z4624,Z724,Z724⟩,⟨(R u93 Z1516 93),Z5776,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2335 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u45 Z3108 45),(R (R Z7631 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1006,(R Z5255 u27 27),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5972,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2576 49),(R Z7222 u10 10),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1149 23),Z5417,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u104 Z2076 104),Z6582,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2781,(R Z7348 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u104 (R u72 Z398 72) 104),Z4331,(R u104 (R u72 Z398 72) 104),(R u104 (R u72 Z398 72) 104)⟩,⟨Z1394,(R Z5681 u27 27),Z1394,Z1394⟩,⟨(R u107 Z2240 107),(R Z6904 u10 10),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u26 Z2965 26),(R (R Z7487 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z813,Z4684,Z813,Z813⟩,⟨Z1560,Z5806,Z1560,Z1560⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7049 u10 10),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3180 u64 64),(R (R Z7659 u64 64) u128 128),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z1029,Z5283,Z1029,Z1029⟩,⟨Z1781,Z6066,Z1781,Z1781⟩,⟨Z2645,(R Z7246 u10 10),Z2645,Z2645⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u23 Z1165 23),Z5469,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u104 Z2092 104),Z6719,(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u23 Z2806 23),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),(R Z4491 u27 27),(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u26 (R u12 Z1429 12) 26),(R Z5699 u27 27),(R u26 (R u12 Z1429 12) 26),(R u26 (R u12 Z1429 12) 26)⟩,⟨(R u107 Z2273 107),(R Z6927 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3011 43),Z7529,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z930 u90 90),Z4720,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1617,Z5836,Z1617,Z1617⟩,⟨(R u113 Z2509 113),Z7142,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3210 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u93 Z1077 93),Z5300,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1862 u40 40),(R (R (R Z6230 u10 10) u64 64) u128 128),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2670,(R Z7274 u10 10),Z2670,Z2670⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3686,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1113,Z5325,Z1113,Z1113⟩,⟨(R Z1967 u40 40),Z6334,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2719 113),(R Z7305 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3885,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1242,Z5494,Z1242,Z1242⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,⟨(R (R Z2865 u40 40) u64 64),Z7419,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4580,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u93 Z1498 93),Z5764,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2322 109),Z6962,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3080,Z7598,Z3080,Z3080⟩⟩,⟨⟨Z994,Z5217,Z994,Z994⟩,⟨Z1663,Z5862,Z1663,Z1663⟩,⟨(R u49 Z2532 49),(R Z7193 u10 10),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3351,(R (R Z7826 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1135,Z5379,Z1135,Z1135⟩,⟨Z2008,Z6460,Z2008,Z2008⟩,⟨Z2769,(R Z7330 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z4246,(R u104 (R u72 Z386 72) 104),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u26 Z1316 26),(R Z5664 u27 27),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2226 107),Z6843,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2928 113),Z7449,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z749 u16 16),Z4640,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1530 26),Z5780,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z7004,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3137 109),Z7641,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1016,Z5269,Z1016,Z1016⟩,⟨Z1746,Z6012,Z1746,Z1746⟩,⟨(R u113 Z2602 113),(R Z7228 u10 10),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3810,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u23 Z1153 23),(R Z5447 u27 27),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u104 Z2080 104),(R (R Z6600 u64 64) u128 128),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2785,(R Z7354 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u65 Z434 65),Z4356,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1407,(R Z5686 u27 27),Z1407,Z1407⟩,⟨(R u43 Z2244 43),(R Z6908 u10 10),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2983,Z7492,Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4695,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u23 Z1581 23),Z5822,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨Z2435,(R Z7056 u16 16),Z2435,Z2435⟩,⟨Z3189,(R (R Z7681 u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z1033,Z5288,Z1033,Z1033⟩,⟨(R u43 Z1801 43),Z6086,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2650,(R Z7250 u10 10),Z2650,Z2650⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3863,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1171 23),Z5473,(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2818,(R Z7393 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u107 Z554 107),(R Z4498 u27 27),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u12 Z1433 12),(R Z5703 u27 27),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2299 45),Z6933,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3031 107),(R (R Z7545 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z934 u90 90),Z5193,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1627,Z5842,Z1627,Z1627⟩,⟨(R u113 Z2513 113),(R (R Z7173 u10 10) u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3234 u64 64),(R (R Z7747 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1097,Z5304,Z1097,Z1097⟩,⟨(R u104 Z1875 104),(R Z6248 u16 16),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2675,(R Z7283 u10 10),Z2675,Z2675⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3710,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1123,(R Z5356 u27 27),Z1123,Z1123⟩,⟨Z1976,(R (R Z6348 u64 64) u128 128),Z1976,Z1976⟩,⟨Z2734,(R Z7309 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z330 72),Z4213,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u72 Z1246 72),Z5498,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u43 Z2212 43),Z6801,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u104 Z2872 104),Z7424,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4592,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1503 93),Z5768,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2327 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3094,(R (R Z7604 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨Z998,Z5221,Z998,Z998⟩,⟨(R Z1673 u128 128),Z5866,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2552 113),(R (R (R Z7201 u10 10) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3372,(R (R Z7845 u64 64) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1140,Z5394,Z1140,Z1140⟩,⟨(R Z2020 u40 40),(R (R Z6492 u64 64) u128 128),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2773,(R Z7334 u16 16),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z390 72),(R Z4266 u27 27),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u26 Z1325 26),(R Z5668 u27 27),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u107 Z2230 107),(R (R Z6855 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2946,Z7456,Z2946,Z2946⟩⟩,⟨⟨Z762,Z4656,Z762,Z762⟩,⟨(R u14 Z1535 14),Z5784,(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨(R u109 Z2360 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),Z7647,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1021,Z5273,Z1021,Z1021⟩,⟨Z1756,(R Z6040 u16 16),Z1756,Z1756⟩,⟨(R u113 Z2612 113),(R Z7233 u10 10),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3826,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u23 Z1157 23),(R Z5451 u27 27),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u104 (R u72 Z2084 72) 104),(R (R Z6700 u64 64) u128 128),(R u104 (R u72 Z2084 72) 104),(R u104 (R u72 Z2084 72) 104)⟩,⟨Z2793,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2793,Z2793⟩⟩,⟨⟨(R u65 Z449 65),(R Z4474 u27 27),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z5691 u27 27),Z1411,Z1411⟩,⟨(R u43 Z2248 43),(R Z6915 u10 10),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2993,Z7503,Z2993,Z2993⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4701,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1601 93),Z5826,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z7086,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3202,(R (R Z7687 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z1038,Z5292,Z1038,Z1038⟩,⟨(R u107 Z1827 107),(R (R Z6100 u64 64) u128 128),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2654,(R (R (R Z7256 u10 10) u64 64) u128 128),Z2654,Z2654⟩,Z3536⟩⟩,⟨⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u23 Z1205 23),Z5477,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6760 u10 10),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),(R (R (R Z7397 u16 16) u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z559 u76 76),(R Z4504 u27 27),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1457,(R Z5707 u27 27),Z1457,Z1457⟩,⟨(R u45 Z2307 45),Z6937,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3041 107),Z7569,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z971,Z5200,Z971,Z971⟩,⟨(R Z1647 u64 64),Z5849,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2518 113),(R (R Z7177 u10 10) u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3258 u128 128),Z7764,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z1101,Z5308,Z1101,Z1101⟩,⟨Z1890,(R Z6258 u16 16),Z1890,Z1890⟩,⟨Z2679,(R Z7287 u10 10),Z2679,Z2679⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1106,(R Z5315 u27 27),Z1106,Z1106⟩,⟨(R u109 Z1930 109),Z6300,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2692 49),(R Z7293 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3878,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1216,Z5484,Z1216,Z1216⟩,⟨(R Z2178 u10 10),(R Z6767 u16 16),(R Z2178 u10 10),(R Z2178 u10 10)⟩,⟨Z2841,(R (R Z7410 u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R u12 (R Z589 u10 10) 12),Z4560,(R u12 (R Z589 u10 10) 12),(R u12 (R Z589 u10 10) 12)⟩,⟨(R Z1464 u76 76),Z5757,(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u109 Z2313 109),Z6947,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R (R Z7577 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z986,Z5206,Z986,Z986⟩,⟨Z1652,Z5855,Z1652,Z1652⟩,⟨(R u49 Z2524 49),(R (R Z7184 u10 10) u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3321,(R (R Z7781 u64 64) u128 128),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3719,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z5362 u27 27),Z1128,Z1128⟩,⟨(R u104 Z1985 104),Z6416,(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2754,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R Z352 u87 87),Z4224,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u93 Z1293 93),Z5503,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2218 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u104 Z2882 104),Z7432,(R u104 Z2882 104),(R u104 Z2882 104)⟩⟩,⟨⟨(R (R u14 Z695 14) u16 16),Z4612,(R (R u14 Z695 14) u16 16),(R (R u14 Z695 14) u16 16)⟩,⟨(R u93 Z1513 93),Z5773,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R u45 Z2332 45),Z6978,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3103 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1003,(R Z5252 u27 27),Z1003,Z1003⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5871,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2557 113),(R Z7217 u10 10),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3403,(R (R Z7852 u64 64) u128 128),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3771,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1145,Z5411,Z1145,Z1145⟩,⟨(R u104 Z2032 104),Z6556,(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2778,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u104 (R u72 Z395 72) 104),(R Z4322 u27 27),(R u104 (R u72 Z395 72) 104),(R u104 (R u72 Z395 72) 104)⟩,⟨Z1389,(R Z5676 u27 27),Z1389,Z1389⟩,⟨(R u107 Z2236 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u26 Z2959 26),(R (R Z7482 u64 64) u128 128),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨Z776,Z4677,Z776,Z776⟩,⟨(R u93 Z1547 93),Z5790,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7035 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3165,Z7655,Z3165,Z3165⟩⟩,⟨⟨Z1026,Z5280,Z1026,Z1026⟩,⟨Z1775,Z6052,Z1775,Z1775⟩,⟨Z2626,(R Z7238 u10 10),Z2626,Z2626⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3852,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u23 Z1162 23),Z5466,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u104 Z2089 104),(R Z6715 u16 16),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R u23 Z2802 23),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4486 u27 27),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u26 Z1426 26),(R Z5696 u27 27),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨(R u107 Z2269 107),(R Z6920 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z2998 u90 90),Z7522,(R Z2998 u90 90),(R Z2998 u90 90)⟩⟩,⟨⟨Z906,Z4708,Z906,Z906⟩,⟨(R u93 Z1610 93),Z5832,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u113 Z2506 113),Z7134,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3207 u128 128),Z7728,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u23 Z1046 23),Z5297,(R u23 Z1046 23),(R u23 Z1046 23)⟩,⟨(R Z1858 u40 40),(R Z6216 u10 10),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2664,(R (R (R Z7264 u10 10) u64 64) u128 128),Z2664,Z2664⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1110,Z5322,Z1110,Z1110⟩,⟨Z1962,Z6314,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7297 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z285 72),Z3882,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u72 Z1239 72),Z5490,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2200,Z6780,Z2200,Z2200⟩,⟨(R (R Z2861 u40 40) u64 64),Z7414,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4572,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u93 Z1495 93),Z5761,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2317 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3075 u64 64),Z7593,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z991,Z5213,Z991,Z991⟩,⟨Z1657,Z5859,Z1657,Z1657⟩,⟨(R u49 Z2528 49),(R Z7190 u10 10),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R (R Z7795 u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1132,Z5376,Z1132,Z1132⟩,⟨Z1989,Z6452,Z1989,Z1989⟩,⟨Z2763,(R Z7325 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R u104 (R u72 Z383 72) 104),Z4236,(R u104 (R u72 Z383 72) 104),(R u104 (R u72 Z383 72) 104)⟩,⟨(R u26 Z1311 26),Z5507,(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u43 Z2223 43),Z6824,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2904 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R Z746 u16 16),Z4628,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1517 93),Z5777,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z6997,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u45 Z3119 45),(R (R Z7632 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1007,(R Z5256 u27 27),Z1007,Z1007⟩,⟨Z1731,Z5984,Z1731,Z1731⟩,⟨(R u49 Z2579 49),(R Z7223 u10 10),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3794,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1150 23),(R Z5444 u27 27),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R u104 Z2077 104),Z6586,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2782,(R Z7351 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u104 (R u72 Z399 72) 104),Z4340,(R u104 (R u72 Z399 72) 104),(R u104 (R u72 Z399 72) 104)⟩,⟨Z1395,(R Z5682 u27 27),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(R Z6905 u10 10),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2973,(R (R Z7488 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨(R u72 Z823 72),Z4688,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5809,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7052 u10 10) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3181 u64 64),Z7664,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1030,Z5284,Z1030,Z1030⟩,⟨Z1782,Z6068,Z1782,Z1782⟩,⟨Z2646,(R (R (R Z7247 u10 10) u64 64) u128 128),Z2646,Z2646⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u23 Z1166 23),Z5470,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u104 (R u72 Z2093 72) 104),Z6721,(R u104 (R u72 Z2093 72) 104),(R u104 (R u72 Z2093 72) 104)⟩,⟨(R u23 Z2807 23),(R Z7388 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),(R Z4492 u27 27),(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u12 Z1430 12),(R Z5700 u27 27),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u107 Z2274 107),(R Z6928 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3016 43),(R (R Z7530 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z931 u90 90),Z4724,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R Z1623 u87 87),Z5839,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2510 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3211,Z7736,Z3211,Z3211⟩⟩,⟨⟨(R Z1091 u87 87),Z5301,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1863 u40 40),(R (R (R Z6232 u10 10) u64 64) u128 128),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2671,(R Z7275 u10 10),Z2671,Z2671⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3688,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1114,Z5326,Z1114,Z1114⟩,⟨(R u104 Z1970 104),Z6336,(R u104 Z1970 104),(R u104 Z1970 104)⟩,⟨(R u113 Z2720 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z3886,Z300,Z300⟩,⟨(R u72 Z1243 72),Z5495,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2204,(R (R Z6792 u64 64) u128 128),Z2204,Z2204⟩,⟨Z2867,Z7421,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z659 109),Z4584,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u93 Z1499 93),Z5765,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2323 109),Z6964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3082,Z7600,Z3082,Z3082⟩⟩,⟨⟨Z995,Z5218,Z995,Z995⟩,⟨Z1665,Z5863,Z1665,Z1665⟩,⟨(R u113 Z2549 113),(R Z7194 u10 10),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3353,Z7827,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1136,Z5380,Z1136,Z1136⟩,⟨Z2015,Z6462,Z2015,Z2015⟩,⟨Z2770,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R u72 Z387 72),Z4248,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u26 Z1318 26),(R Z5665 u27 27),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨(R u107 Z2227 107),Z6844,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2934 113),Z7451,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z750,Z4644,Z750,Z750⟩,⟨(R u26 (R u14 Z1531 14) 26),Z5781,(R u26 (R u14 Z1531 14) 26),(R u26 (R u14 Z1531 14) 26)⟩,⟨(R u109 Z2356 109),Z7005,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3139 109),(R (R Z7642 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1017,Z5270,Z1017,Z1017⟩,⟨Z1749,(R (R Z6028 u64 64) u128 128),Z1749,Z1749⟩,⟨(R u113 Z2603 113),(R Z7229 u10 10),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3813,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1154 23),(R Z5448 u27 27),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u104 Z2081 104),(R (R Z6628 u64 64) u128 128),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2786,(R Z7357 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u65 Z437 65),Z4362,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1408,(R Z5687 u27 27),Z1408,Z1408⟩,⟨(R u43 Z2245 43),(R Z6910 u10 10),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2984,Z7497,Z2984,Z2984⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4696,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1582,Z5823,Z1582,Z1582⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z7064 u16 16),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨Z3191,Z7683,Z3191,Z3191⟩⟩,⟨⟨Z1035,Z5289,Z1035,Z1035⟩,⟨(R u43 Z1802 43),Z6088,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2651,(R Z7253 u10 10),Z2651,Z2651⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3864,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1201,Z5474,Z1201,Z1201⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6751 u10 10),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2821,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u107 Z556 107),(R Z4499 u27 27),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1444,(R Z5704 u27 27),Z1444,Z1444⟩,⟨(R u45 Z2300 45),Z6934,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3033 107),(R (R Z7563 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z936,(R Z5196 u27 27),Z936,Z936⟩,⟨Z1630,Z5844,Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R (R Z7174 u10 10) u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3235 u64 64),Z7750,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z1098,Z5305,Z1098,Z1098⟩,⟨(R u104 Z1880 104),(R Z6249 u16 16),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2676,(R Z7284 u10 10),Z2676,Z2676⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3712,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1124,(R Z5358 u27 27),Z1124,Z1124⟩,⟨Z1979,Z6356,Z1979,Z1979⟩,⟨Z2746,(R Z7310 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u72 Z331 72),Z4214,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u72 Z1247 72),Z5499,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u43 Z2213 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2873,Z7425,Z2873,Z2873⟩⟩,⟨⟨(R u14 Z679 14),Z4596,(R u14 Z679 14),(R u14 Z679 14)⟩,⟨(R u93 Z1504 93),Z5769,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R u109 Z2328 109),Z6972,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3099 u128 128),(R (R Z7611 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z999,(R Z5248 u27 27),Z999,Z999⟩,⟨(R Z1674 u128 128),Z5867,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2553 113),(R Z7206 u10 10),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3373,(R (R Z7847 u64 64) u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1141,Z5406,Z1141,Z1141⟩,⟨(R Z2021 u40 40),Z6520,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2774,(R Z7335 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z391 72),(R Z4268 u27 27),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u26 (R Z1328 u10 10) 26),(R Z5669 u27 27),(R u26 (R Z1328 u10 10) 26),(R u26 (R Z1328 u10 10) 26)⟩,⟨(R u107 Z2232 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2949,Z7457,Z2949,Z2949⟩⟩,⟨⟨Z772,Z4664,Z772,Z772⟩,⟨(R u26 (R u14 Z1536 14) 26),Z5785,(R u26 (R u14 Z1536 14) 26),(R u26 (R u14 Z1536 14) 26)⟩,⟨(R u109 Z2361 109),Z7027,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7648,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z1022,Z5274,Z1022,Z1022⟩,⟨Z1768,Z6042,Z1768,Z1768⟩,⟨(R u113 Z2613 113),(R Z7234 u10 10),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3828,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1158 23),(R Z5452 u27 27),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u104 (R u72 Z2085 72) 104),(R (R Z6708 u64 64) u128 128),(R u104 (R u72 Z2085 72) 104),(R u104 (R u72 Z2085 72) 104)⟩,⟨Z2795,(R Z7363 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),(R Z4475 u27 27),(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1412,(R Z5692 u27 27),Z1412,Z1412⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R (R Z6916 u10 10) u64 64) u128 128),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨(R Z2994 u90 90),Z7504,(R Z2994 u90 90),(R Z2994 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4702,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1602 93),Z5827,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u104 Z2479 104),(R (R Z7094 u64 64) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨Z3203,Z7693,Z3203,Z3203⟩⟩,⟨⟨Z1039,Z5293,Z1039,Z1039⟩,⟨Z1833,(R (R Z6170 u10 10) u16 16),Z1833,Z1833⟩,⟨Z2659,(R Z7257 u10 10),Z2659,Z2659⟩,Z3546⟩⟩,⟨⟨⟨(R u14 Z255 14),Z3873,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u23 Z1206 23),Z5478,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z6763 u10 10) u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2837 u87 87),Z7399,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4506 u27 27),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R Z1460 u76 76) u90 90),Z5753,(R (R Z1460 u76 76) u90 90),(R (R Z1460 u76 76) u90 90)⟩,⟨(R u45 Z2309 45),Z6941,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),Z7571,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z982,Z5202,Z982,Z982⟩,⟨(R (R Z1648 u16 16) u64 64),Z5851,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R (R Z7178 u10 10) u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3260 u128 128),(R (R Z7765 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z1102,Z5309,Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R Z6280 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2680,(R Z7288 u10 10),Z2680,Z2680⟩,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,Z5317,Z1107,Z1107⟩,⟨Z1939,Z6302,Z1939,Z1939⟩,⟨(R u49 Z2694 49),(R Z7294 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3879,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1219,Z5486,Z1219,Z1219⟩,⟨Z2195,(R Z6770 u16 16),Z2195,Z2195⟩,⟨Z2844,Z7411,Z2844,Z2844⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4564,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R (R Z1465 u76 76) u90 90),Z5758,(R (R Z1465 u76 76) u90 90),(R (R Z1465 u76 76) u90 90)⟩,⟨(R u109 Z2314 109),Z6950,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3056,Z7578,Z3056,Z3056⟩⟩,⟨⟨(R Z988 u87 87),Z5207,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1653,Z5856,Z1653,Z1653⟩,⟨(R u49 Z2525 49),(R (R Z7186 u10 10) u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3322,Z7787,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3724,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,Z5373,Z1129,Z1129⟩,⟨Z1986,Z6436,Z1986,Z1986⟩,⟨Z2757,(R Z7320 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u72 Z380 72),Z4228,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1304 u90 90),Z5504,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2219 43),Z6819,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R Z2888 u128 128),(R (R Z7433 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u14 (R Z696 u10 10) 14),Z4616,(R u14 (R Z696 u10 10) 14),(R u14 (R Z696 u10 10) 14)⟩,⟨(R u93 Z1514 93),Z5774,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z6981 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3104 u128 128),Z7628,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1004,(R Z5253 u27 27),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5872,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7218 u10 10),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,Z5415,Z1146,Z1146⟩,⟨Z2038,(R (R Z6568 u64 64) u128 128),Z2038,Z2038⟩,⟨Z2779,(R Z7343 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u72 Z396 72),(R Z4324 u27 27),(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1391,(R Z5678 u27 27),Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R (R Z6901 u10 10) u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u26 Z2962 26),Z7484,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u72 Z811 72),Z4679,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u93 Z1549 93),Z5795,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3176,Z7656,Z3176,Z3176⟩⟩,⟨⟨Z1027,Z5281,Z1027,Z1027⟩,⟨Z1778,Z6054,Z1778,Z1778⟩,⟨Z2628,(R Z7239 u10 10),Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3854,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u23 Z1163 23),Z5467,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u104 (R u72 Z2090 72) 104),Z6717,(R u104 (R u72 Z2090 72) 104),(R u104 (R u72 Z2090 72) 104)⟩,⟨(R u23 Z2803 23),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u23 Z2803 23),(R u23 Z2803 23)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),(R Z4488 u27 27),(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R u26 (R u12 Z1427 12) 26),(R Z5697 u27 27),(R u26 (R u12 Z1427 12) 26),(R u26 (R u12 Z1427 12) 26)⟩,⟨(R u107 Z2270 107),(R Z6923 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7526,Z2999,Z2999⟩⟩,⟨⟨Z921,Z4712,Z921,Z921⟩,⟨(R u93 Z1611 93),Z5834,(R u93 Z1611 93),(R u93 Z1611 93)⟩,⟨(R u113 Z2507 113),Z7138,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3208 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R Z1067 u29 29),Z5298,(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R Z1859 u40 40),(R Z6218 u10 10),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2665,(R Z7268 u10 10),Z2665,Z2665⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1111,Z5323,Z1111,Z1111⟩,⟨(R Z1964 u40 40),Z6316,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2714 113),(R Z7298 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z286 72),Z3883,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1240,Z5492,Z1240,Z1240⟩,⟨Z2201,Z6781,Z2201,Z2201⟩,⟨(R Z2862 u64 64),Z7416,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4574,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R u93 Z1496 93),Z5762,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2320 109),Z6959,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3077 u64 64),Z7595,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z992,Z5215,Z992,Z992⟩,⟨Z1659,Z5860,Z1659,Z1659⟩,⟨(R u49 Z2529 49),(R Z7191 u10 10),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3337,(R (R Z7796 u64 64) u128 128),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1133,Z5377,Z1133,Z1133⟩,⟨Z1994,Z6456,Z1994,Z1994⟩,⟨Z2764,(R Z7327 u16 16),Z2764,Z2764⟩⟩,⟨⟨(R u72 Z384 72),Z4240,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u26 Z1312 26),Z5508,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u43 Z2224 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u113 Z2921 113),Z7444,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z747 u16 16),Z4632,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1518 93),Z5778,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 Z2337 45),Z6999,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3127 u29 29),Z7633,(R Z3127 u29 29),(R Z3127 u29 29)⟩⟩,⟨⟨Z1008,(R Z5257 u27 27),Z1008,Z1008⟩,⟨Z1742,Z5992,Z1742,Z1742⟩,⟨(R u49 Z2586 49),(R (R (R Z7226 u10 10) u64 64) u128 128),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3436⟩⟩,⟨⟨⟨Z139,Z3799,Z139,Z139⟩,⟨(R u23 Z1151 23),(R Z5445 u27 27),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R u104 Z2078 104),Z6592,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2783,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R u72 Z400 72),Z4350,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1403,(R Z5683 u27 27),Z1403,Z1403⟩,⟨Z2242,(R Z6906 u10 10),Z2242,Z2242⟩,⟨Z2975,Z7489,Z2975,Z2975⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4692,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1572,Z5810,Z1572,Z1572⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7054 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3182 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z1031,Z5286,Z1031,Z1031⟩,⟨Z1784,Z6070,Z1784,Z1784⟩,⟨Z2647,(R Z7248 u10 10),Z2647,Z2647⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u23 Z1167 23),Z5471,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u104 (R u72 Z2094 72) 104),Z6726,(R u104 (R u72 Z2094 72) 104),(R u104 (R u72 Z2094 72) 104)⟩,⟨Z2815,(R Z7390 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),(R Z4496 u27 27),(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1431,(R Z5701 u27 27),Z1431,Z1431⟩,⟨(R u107 Z2276 107),(R Z6929 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3021 u27 27),Z7534,(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩,⟨⟨Z932,Z4728,Z932,Z932⟩,⟨Z1625,Z5840,Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R (R Z7169 u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3222,Z7737,Z3222,Z3222⟩⟩,⟨⟨Z1095,Z5302,Z1095,Z1095⟩,⟨(R u104 Z1869 104),(R Z6236 u16 16),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2672,(R Z7276 u10 10),Z2672,Z2672⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3707,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1115,(R Z5353 u27 27),Z1115,Z1115⟩,⟨(R u104 Z1972 104),Z6340,(R u104 Z1972 104),(R u104 Z1972 104)⟩,⟨(R u113 Z2726 113),(R Z7307 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u23 Z320 23),(R Z4206 u27 27),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u72 Z1244 72),Z5496,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2205,Z6794,Z2205,Z2205⟩,⟨(R u104 Z2869 104),(R (R Z7422 u64 64) u128 128),(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4586,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1500 93),Z5766,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2324 109),Z6966,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3092,Z7601,Z3092,Z3092⟩⟩,⟨⟨Z996,Z5219,Z996,Z996⟩,⟨Z1668,Z5864,Z1668,Z1668⟩,⟨(R u113 Z2550 113),(R Z7198 u10 10),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3357,(R (R Z7829 u64 64) u128 128),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1138,Z5381,Z1138,Z1138⟩,⟨(R Z2017 u40 40),Z6476,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2771,(R Z7332 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R u104 (R u72 Z388 72) 104),Z4252,(R u104 (R u72 Z388 72) 104),(R u104 (R u72 Z388 72) 104)⟩,⟨(R u26 Z1320 26),(R Z5666 u27 27),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2228 107),(R (R Z6847 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2937 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z756,Z4648,Z756,Z756⟩,⟨(R u26 Z1532 26),Z5782,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u109 Z2357 109),(R (R Z7008 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7643,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z1018,Z5271,Z1018,Z1018⟩,⟨Z1754,(R Z6034 u10 10),Z1754,Z1754⟩,⟨(R u113 Z2604 113),(R Z7230 u10 10),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3452⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3817,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1155 23),(R Z5449 u27 27),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u104 (R u72 Z2082 72) 104),(R (R Z6652 u64 64) u128 128),(R u104 (R u72 Z2082 72) 104),(R u104 (R u72 Z2082 72) 104)⟩,⟨Z2787,(R Z7358 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z440 65),Z4364,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z5689 u27 27),Z1409,Z1409⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z6912 u10 10),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2986,(R (R Z7500 u64 64) u128 128),Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4698,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1592 23),Z5824,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2457 u16 16) u40 40),(R Z7065 u16 16),(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3193,(R (R Z7684 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1036,Z5290,Z1036,Z1036⟩,⟨(R u107 Z1815 107),Z6092,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2652,(R Z7254 u10 10),Z2652,Z2652⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3866,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u23 Z1202 23),Z5475,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6752 u10 10),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2834,(R Z7395 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u107 Z557 107),(R Z4500 u27 27),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1446,(R Z5705 u27 27),Z1446,Z1446⟩,⟨(R u45 Z2301 45),Z6935,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3035 107),Z7567,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z960 u27 27),Z5198,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1636,Z5845,Z1636,Z1636⟩,⟨(R u113 Z2516 113),(R (R Z7175 u10 10) u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3236 u64 64),(R (R Z7753 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z1099,Z5306,Z1099,Z1099⟩,⟨(R u104 Z1882 104),(R Z6252 u16 16),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2677,(R Z7285 u10 10),Z2677,Z2677⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3713,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1125,(R Z5359 u27 27),Z1125,Z1125⟩,⟨(R u104 Z1981 104),Z6364,(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨Z2748,(R Z7311 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z333 72),Z4215,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1249 u87 87),Z5500,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u43 Z2214 43),Z6806,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u104 Z2876 104),Z7426,(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨(R (R u14 (R Z692 u10 10) 14) u16 16),Z4600,(R (R u14 (R Z692 u10 10) 14) u16 16),(R (R u14 (R Z692 u10 10) 14) u16 16)⟩,⟨(R u93 Z1506 93),Z5770,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2329,Z6973,Z2329,Z2329⟩,⟨(R Z3100 u128 128),Z7614,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1000,(R Z5249 u27 27),Z1000,Z1000⟩,⟨(R Z1675 u128 128),Z5868,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2554 113),(R Z7211 u10 10),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3375,(R (R Z7848 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,Z5408,Z1142,Z1142⟩,⟨Z2022,(R (R Z6530 u64 64) u128 128),Z2022,Z2022⟩,⟨Z2775,(R Z7338 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u104 (R u72 Z392 72) 104),Z4274,(R u104 (R u72 Z392 72) 104),(R u104 (R u72 Z392 72) 104)⟩,⟨(R u26 (R Z1330 u10 10) 26),(R Z5670 u27 27),(R u26 (R Z1330 u10 10) 26),(R u26 (R Z1330 u10 10) 26)⟩,⟨(R u107 Z2233 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u26 Z2950 26),(R (R Z7460 u64 64) u128 128),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨Z773,Z4668,Z773,Z773⟩,⟨(R u26 Z1537 26),Z5786,(R u26 Z1537 26),(R u26 Z1537 26)⟩,⟨(R u109 Z2363 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7650,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z1771,Z6044,Z1771,Z1771⟩,⟨(R u113 Z2614 113),(R Z7235 u10 10),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3829,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u23 Z1159 23),(R Z5453 u27 27),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u104 Z2086 104),(R (R Z6710 u64 64) u128 128),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨(R u23 Z2796 23),(R Z7365 u16 16),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4476 u27 27),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1413,(R Z5693 u27 27),Z1413,Z1413⟩,⟨(R u43 Z2250 43),(R Z6917 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2995 u90 90),Z7507,(R Z2995 u90 90),(R Z2995 u90 90)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4703,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1604,Z5828,Z1604,Z1604⟩,⟨(R Z2484 u128 128),Z7098,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3204,(R (R Z7696 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z1040,Z5294,Z1040,Z1040⟩,⟨Z1837,(R (R Z6172 u10 10) u16 16),Z1837,Z1837⟩,⟨Z2661,(R Z7260 u10 10),Z2661,Z2661⟩,Z3547⟩⟩,⟨⟨⟨(R u14 Z256 14),Z3874,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u23 Z1208 23),Z5479,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2155,(R Z6764 u16 16),Z2155,Z2155⟩,⟨(R Z2838 u87 87),Z7401,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u12 (R Z586 u10 10) 12) u16 16),(R Z4508 u27 27),(R (R u12 (R Z586 u10 10) 12) u16 16),(R (R u12 (R Z586 u10 10) 12) u16 16)⟩,⟨(R Z1461 u90 90),Z5754,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u45 Z2310 45),Z6942,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3044 107),Z7573,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z983 u87 87),Z5203,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5852,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7179 u10 10) u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3261 u128 128),(R (R Z7767 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1103,Z5310,Z1103,Z1103⟩,⟨(R u45 Z1904 45),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2682 49),(R (R (R Z7289 u10 10) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3679,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,Z5320,Z1108,Z1108⟩,⟨Z1943,Z6304,Z1943,Z1943⟩,⟨(R u113 Z2708 113),(R Z7295 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u72 Z276 72),Z3880,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1227 u8 8),Z5487,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2197,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2197,Z2197⟩,⟨Z2847,Z7412,Z2847,Z2847⟩⟩,⟨⟨(R (R u12 (R Z591 u10 10) 12) u16 16),Z4568,(R (R u12 (R Z591 u10 10) 12) u16 16),(R (R u12 (R Z591 u10 10) 12) u16 16)⟩,⟨(R u93 Z1493 93),Z5759,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2315 109),Z6952,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3067,Z7584,Z3067,Z3067⟩⟩,⟨⟨Z989,(R Z5210 u27 27),Z989,Z989⟩,⟨Z1654,Z5857,Z1654,Z1654⟩,⟨(R u49 Z2526 49),(R (R (R (R Z7187 u10 10) u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R (R Z7790 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,Z5374,Z1130,Z1130⟩,⟨Z1987,(R (R Z6446 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2759,(R Z7322 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R u72 Z381 72),Z4232,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u26 Z1308 26),Z5505,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2221 43),Z6820,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2893,Z7434,Z2893,Z2893⟩⟩,⟨⟨(R (R u14 (R Z697 u10 10) 14) u16 16),Z4620,(R (R u14 (R Z697 u10 10) 14) u16 16),(R (R u14 (R Z697 u10 10) 14) u16 16)⟩,⟨(R u93 Z1515 93),Z5775,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 Z2334 45),Z6988,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3105,(R (R Z7629 u64 64) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z1005,(R Z5254 u27 27),Z1005,Z1005⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5964 u10 10),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2575,(R Z7220 u10 10),Z2575,Z2575⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3774,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1147,Z5416,Z1147,Z1147⟩,⟨Z2048,Z6574,Z2048,Z2048⟩,⟨Z2780,(R Z7344 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u104 (R u72 Z397 72) 104),Z4329,(R u104 (R u72 Z397 72) 104),(R u104 (R u72 Z397 72) 104)⟩,⟨Z1392,(R Z5679 u27 27),Z1392,Z1392⟩,⟨(R u107 Z2238 107),(R Z6902 u10 10),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u26 Z2964 26),(R (R Z7485 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u72 Z812 72),Z4680,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u93 Z1554 93),Z5802,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7044 u10 10),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3179 u64 64),Z7657,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,Z5282,Z1028,Z1028⟩,⟨Z1780,Z6056,Z1780,Z1780⟩,⟨Z2640,(R Z7244 u10 10),Z2640,Z2640⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3855,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u23 Z1164 23),Z5468,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u104 (R u72 Z2091 72) 104),Z6718,(R u104 (R u72 Z2091 72) 104),(R u104 (R u72 Z2091 72) 104)⟩,⟨(R u23 Z2805 23),(R Z7379 u16 16),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z512,(R Z4489 u27 27),Z512,Z512⟩,⟨(R u26 Z1428 26),(R Z5698 u27 27),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨(R u107 Z2271 107),(R Z6924 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),Z7527,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z922,Z4716,Z922,Z922⟩,⟨(R u93 Z1614 93),Z5835,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2508 113),Z7140,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3209,(R (R Z7731 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u93 Z1076 93),Z5299,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1861,(R Z6220 u10 10),Z1861,Z1861⟩,⟨Z2669,(R (R (R Z7271 u10 10) u64 64) u128 128),Z2669,Z2669⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3684,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1112,Z5324,Z1112,Z1112⟩,⟨(R Z1965 u40 40),Z6332,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2718 113),(R Z7303 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3884,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u72 Z1241 72),Z5493,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2202,Z6784,Z2202,Z2202⟩,⟨(R (R Z2864 u40 40) u64 64),Z7418,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4576,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u93 Z1497 93),Z5763,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2321 109),Z6961,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3078 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z993,Z5216,Z993,Z993⟩,⟨Z1662,Z5861,Z1662,Z1662⟩,⟨(R u49 Z2530 49),(R Z7192 u10 10),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3339,(R (R Z7814 u64 64) u128 128),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1134,Z5378,Z1134,Z1134⟩,⟨Z1996,Z6458,Z1996,Z1996⟩,⟨Z2768,(R Z7328 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R u72 Z385 72),Z4244,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u26 Z1314 26),(R Z5663 u27 27),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u43 Z2225 43),Z6839,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u113 Z2924 113),Z7448,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z748 u16 16),Z4636,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,Z5779,Z1519,Z1519⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7000 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3134 109),Z7639,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1009,Z5268,Z1009,Z1009⟩,⟨Z1743,Z5994,Z1743,Z1743⟩,⟨(R u49 Z2588 49),(R Z7227 u10 10),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3437⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨(R u23 Z1152 23),(R Z5446 u27 27),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R u104 (R u72 Z2079 72) 104),(R (R Z6598 u64 64) u128 128),(R u104 (R u72 Z2079 72) 104),(R u104 (R u72 Z2079 72) 104)⟩,⟨Z2784,(R Z7353 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R Z429 u10 10),Z4352,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨Z1404,(R Z5685 u27 27),Z1404,Z1404⟩,⟨(R u43 Z2243 43),(R Z6907 u10 10),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2978,Z7491,Z2978,Z2978⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4693,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u23 Z1580 23),Z5817,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7055 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1032,Z5287,Z1032,Z1032⟩,⟨(R u43 Z1789 43),Z6072,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2648,(R Z7249 u10 10),Z2648,Z2648⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3861,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1168 23),Z5472,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u104 (R u72 Z2095 72) 104),(R (R Z6730 u64 64) u128 128),(R u104 (R u72 Z2095 72) 104),(R u104 (R u72 Z2095 72) 104)⟩,⟨Z2816,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u107 Z551 107),(R Z4497 u27 27),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u12 Z1432 12),(R Z5702 u27 27),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R Z2294 u76 76),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u107 Z3028 107),(R (R Z7538 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z933 u90 90),Z4732,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1626,Z5841,Z1626,Z1626⟩,⟨(R u113 Z2512 113),(R (R Z7171 u64 64) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3232 u64 64),(R (R Z7740 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1096,Z5303,Z1096,Z1096⟩,⟨Z1873,(R Z6246 u16 16),Z1873,Z1873⟩,⟨Z2674,(R (R (R Z7277 u10 10) u64 64) u128 128),Z2674,Z2674⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3708,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1122,(R Z5354 u27 27),Z1122,Z1122⟩,⟨Z1975,(R (R Z6346 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2731,(R Z7308 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z328 72),(R Z4208 u27 27),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1245,Z5497,Z1245,Z1245⟩,⟨Z2206,Z6796,Z2206,Z2206⟩,⟨Z2870,Z7423,Z2870,Z2870⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4588,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1501 93),Z5767,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2325 109),Z6967,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3093,Z7602,Z3093,Z3093⟩⟩,⟨⟨Z997,Z5220,Z997,Z997⟩,⟨Z1672,Z5865,Z1672,Z1672⟩,⟨(R u113 Z2551 113),(R Z7200 u10 10),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3359,(R (R Z7831 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1139,Z5391,Z1139,Z1139⟩,⟨(R Z2018 u40 40),(R (R Z6490 u64 64) u128 128),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2772,(R Z7333 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R u104 (R u72 Z389 72) 104),Z4254,(R u104 (R u72 Z389 72) 104),(R u104 (R u72 Z389 72) 104)⟩,⟨(R u26 Z1322 26),(R Z5667 u27 27),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2229 107),Z6851,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2942,Z7454,Z2942,Z2942⟩⟩,⟨⟨Z758,Z4652,Z758,Z758⟩,⟨(R u14 Z1533 14),Z5783,(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨(R u109 Z2358 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u109 Z3143 109),Z7644,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1019,Z5272,Z1019,Z1019⟩,⟨Z1755,(R Z6038 u16 16),Z1755,Z1755⟩,⟨(R u113 Z2605 113),(R Z7231 u10 10),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3823,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1156 23),(R Z5450 u27 27),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨(R u104 Z2083 104),(R (R Z6688 u64 64) u128 128),(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2790,(R Z7360 u16 16),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z446 65),(R Z4473 u27 27),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R Z5690 u27 27),Z1410,Z1410⟩,⟨(R u43 Z2247 43),(R Z6913 u10 10),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2989,Z7502,Z2989,Z2989⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1599 93),Z5825,(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7067 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3201,(R (R Z7686 u64 64) u128 128),Z3201,Z3201⟩⟩,⟨⟨Z1037,Z5291,Z1037,Z1037⟩,⟨(R u107 Z1818 107),(R (R Z6098 u64 64) u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2653,(R Z7255 u10 10),Z2653,Z2653⟩,Z3524⟩⟩,⟨⟨⟨Z244,Z3867,Z244,Z244⟩,⟨(R u23 Z1203 23),Z5476,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6756 u10 10),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2835 u87 87),(R (R (R Z7396 u16 16) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4502 u27 27),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1448,(R Z5706 u27 27),Z1448,Z1448⟩,⟨(R u45 Z2306 45),Z6936,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),Z7568,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z970,Z5199,Z970,Z970⟩,⟨(R Z1646 u16 16),Z5846,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2517 113),(R (R Z7176 u10 10) u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3237,(R (R Z7762 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1100,Z5307,Z1100,Z1100⟩,⟨Z1887,(R Z6256 u16 16),Z1887,Z1887⟩,⟨Z2678,(R (R (R Z7286 u10 10) u64 64) u128 128),Z2678,Z2678⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3715,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1126,(R Z5360 u27 27),Z1126,Z1126⟩,⟨(R u104 Z1982 104),(R (R Z6400 u64 64) u128 128),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2749,(R Z7316 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z335 72),Z4216,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1254,Z5501,Z1254,Z1254⟩,⟨(R u43 Z2216 43),Z6808,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u104 Z2878 104),Z7429,(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨(R (R u14 (R Z693 u10 10) 14) u16 16),Z4604,(R (R u14 (R Z693 u10 10) 14) u16 16),(R (R u14 (R Z693 u10 10) 14) u16 16)⟩,⟨(R u93 Z1507 93),Z5771,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u45 Z2330 45),Z6975,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3101 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1001,(R Z5250 u27 27),Z1001,Z1001⟩,⟨(R Z1676 u128 128),Z5869,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2555 113),(R (R (R Z7214 u10 10) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3378,(R (R Z7850 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,Z5409,Z1143,Z1143⟩,⟨(R u104 Z2025 104),(R (R Z6532 u64 64) u128 128),(R u104 Z2025 104),(R u104 Z2025 104)⟩,⟨Z2776,(R Z7339 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z393 72),Z4298,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u26 (R Z1333 u10 10) 26),(R Z5671 u27 27),(R u26 (R Z1333 u10 10) 26),(R u26 (R Z1333 u10 10) 26)⟩,⟨(R u107 Z2234 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u26 Z2953 26),(R (R Z7467 u64 64) u128 128),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z774,Z4672,Z774,Z774⟩,⟨(R u26 (R u14 Z1538 14) 26),Z5787,(R u26 (R u14 Z1538 14) 26),(R u26 (R u14 Z1538 14) 26)⟩,⟨(R Z2381 u78 78),Z7031,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7651 u64 64) u128 128),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z1024,Z5276,Z1024,Z1024⟩,⟨Z1772,Z6046,Z1772,Z1772⟩,⟨(R u113 Z2616 113),(R Z7236 u10 10),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3830,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u23 Z1160 23),Z5464,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u104 Z2087 104),(R (R Z6712 u64 64) u128 128),(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨(R u23 Z2797 23),(R Z7366 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),(R Z4480 u27 27),(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨(R u26 Z1424 26),(R Z5694 u27 27),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6918 u16 16),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨(R Z2996 u90 90),(R (R Z7511 u64 64) u128 128),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z883,Z4704,Z883,Z883⟩,⟨Z1605,Z5830,Z1605,Z1605⟩,⟨(R u49 Z2490 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3205 u128 128),(R (R Z7704 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z1041,Z5295,Z1041,Z1041⟩,⟨Z1847,(R Z6174 u10 10),Z1847,Z1847⟩,⟨Z2662,(R Z7262 u10 10),Z2662,Z2662⟩,Z3564⟩⟩,⟨⟨⟨(R u14 Z264 14),Z3875,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u23 Z1210 23),Z5480,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2176,(R Z6765 u16 16),Z2176,Z2176⟩,⟨(R Z2839 u87 87),Z7402,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u12 (R Z587 u10 10) 12) u16 16),(R Z4512 u27 27),(R (R u12 (R Z587 u10 10) 12) u16 16),(R (R u12 (R Z587 u10 10) 12) u16 16)⟩,⟨(R (R Z1462 u76 76) u90 90),Z5755,(R (R Z1462 u76 76) u90 90),(R (R Z1462 u76 76) u90 90)⟩,⟨(R u45 Z2311 45),Z6944,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),Z7574,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z984 u87 87),Z5204,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5853,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2522,(R (R Z7181 u10 10) u16 16),Z2522,Z2522⟩,⟨(R Z3262 u128 128),(R (R Z7768 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z1104,Z5311,Z1104,Z1104⟩,⟨(R u109 Z1918 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2687 49),(R (R (R Z7291 u10 10) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3656⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35008 ok35008)
