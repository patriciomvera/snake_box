import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s41496 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260687) (lf 9002866882067200196644) (lf 57349)) (node (lf 97318121808009) (lf 711652312061558808) (lf 8707908152260916215888) (lf 97318121808009)) (node (lf 1126004372998013082) (lf 900815587817979950) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101272277) (lf 127558314950716) (lf 15101272277) (lf 15101272277))) (node (node (lf 13624500363) (lf 3522881) (lf 8707655929791062081578) (lf 13624500363)) (node (lf 26941189316623) (lf 8265042148516679974936) (lf 26941189316623) (lf 26941189316623)) (node (lf 96718788228421268288241712) (lf 954876376337989684) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7315693637) (lf 6567833598545164107784) (lf 7315693637) (lf 7315693637))) (node (node (lf 10671546503) (lf 3195253) (lf 1044931877553012784) (lf 10671546503)) (node (lf 105564995944616) (lf 7822257243650597011486) (lf 105564995944616) (lf 105564995944616)) (node (lf 128107668971721) (lf 109959216463944) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 8707655914397899292686) (lf 7315497005) (lf 7315497005))) (node (node (lf 88255274378863047984037892) (lf 900827139401121836) (lf 9002866893062316474424) (lf 88255274378863047984037892)) (node (lf 9076653869361651925158) (lf 900812292504485928) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510223437) (lf 1153044111160246308) (lf 6510223437) (lf 6510223437)) (node (lf 134706416615636) (lf 8560145015501272629268) (lf 134706416615636) (lf 134706416615636)))) (node (node (node (lf 106662426919046) (lf 3277089) (lf 9445831934216913190948) (lf 106662426919046)) (node (lf 58827831877675) (lf 7084324427007554584600) (lf 58827831877675) (lf 58827831877675)) (node (lf 35738356211759) (lf 8264979110216524578862) (lf 35738356211759) (lf 35738356211759)) (node (lf 1826971) (lf 1153044114113036368) (lf 1826971) (lf 1826971))) (node (node (lf 113810124955783) (lf 3490125) (lf 855777391849996330) (lf 113810124955783)) (node (lf 91277957943850287122137102) (lf 7084306415907579953182) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1613893) (lf 864791192066850870) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 7010591485112017682440) (lf 1892455) (lf 1892455))) (node (node (lf 972861642219094152) (lf 3408255) (lf 9445777897618454413360) (lf 972861642219094152)) (node (lf 1089973376620322962) (lf 86869472280606) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 13893197963) (lf 1004393985495842824) (lf 13893197963) (lf 13893197963)) (node (lf 131407344877774) (lf 1062927584633257998) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 100617059377319) (lf 13086851124) (lf 9445831945212029468728) (lf 100617059377319)) (node (lf 35737953542185) (lf 8264925065921484406828) (lf 35737953542185) (lf 35737953542185)) (node (lf 1728659) (lf 116009885728810) (lf 1728659) (lf 1728659)) (node (lf 113643491687329514818043960) (lf 765702100633337892) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 10134610055) (lf 3244331) (lf 9002812839971183280166) (lf 10134610055)) (node (lf 1053937981860438154) (lf 783709906099617816) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 96111964126363120197550110) (lf 954858786567913518) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 8657838169) (lf 6789068426640514777096) (lf 8657838169) (lf 8657838169))) (node (node (lf 663601) (lf 3490135) (lf 9002947950159027896362) (lf 663601)) (node (lf 131403384971407) (lf 8264916051025648255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 6912860231) (lf 8265006138411358617658) (lf 6912860231) (lf 6912860231)) (node (lf 8121032805) (lf 7674701293364533772296) (lf 8121032805) (lf 8121032805))) (node (node (lf 1269909) (lf 900803493190197272) (lf 882803388063383602) (lf 1269909)) (node (lf 64325255864341) (lf 6715398561528040243240) (lf 64325255864341) (lf 64325255864341)) (node (lf 12322920481182758551566) (lf 950352989393338382) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8657936489) (lf 7674584206371291693076) (lf 8657936489) (lf 8657936489))) (node (node (lf 26940786663461) (lf 900827140743299136) (lf 1098992666072973372) (lf 26940786663461)) (node (lf 106115288604825) (lf 8264961094718503436332) (lf 106115288604825) (lf 106115288604825)) (node (lf 974937) (lf 1004403883784994864) (lf 974937) (lf 974937)) (node (lf 16779215084) (lf 9002803831672416895012) (lf 16779215084) (lf 16779215084)))) (node (node (node (lf 110512261243017) (lf 3522871) (lf 8707718977986822127654) (lf 110512261243017)) (node (lf 11879686315) (lf 819738703118647320) (lf 11879686315) (lf 11879686315)) (node (lf 860289795624386718) (lf 102262634922036) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1892581) (lf 6272640657369000624136) (lf 1892581) (lf 1892581))) (node (node (lf 10182981059645284720644) (lf 3178857) (lf 8707664940288851722288) (lf 10182981059645284720644)) (node (lf 4362477615) (lf 86866519293982) (lf 4362477615) (lf 4362477615)) (node (lf 99135754527527676485877828) (lf 7822320312737077985344) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742763) (lf 6051198666989325418510) (lf 7315742763) (lf 7315742763))) (node (node (lf 794655) (lf 900827138461597726) (lf 9003056040948131495986) (lf 794655)) (node (lf 105015777091763) (lf 6863008542915004121128) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781650092016033906830) (lf 950356289404665892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 7010564470111323176980) (lf 16577896691) (lf 16577896691))) (node (node (lf 31339370061833) (lf 113262784872526) (lf 8560226103384309628990) (lf 31339370061833)) (node (lf 67624193450027) (lf 7600959372857044434988) (lf 67624193450027) (lf 67624193450027)) (node (lf 1826967) (lf 1004403883919212594) (lf 1826967) (lf 1826967)) (node (lf 8658034753) (lf 8781478931584518651940) (lf 8658034753) (lf 8658034753))))) (node (node (node (node (lf 155655) (lf 3490065) (lf 8707800041680603316260) (lf 155655)) (node (lf 128104447385737) (lf 6715371531134182948888) (lf 9003074071839315427408) (lf 128104447385737)) (node (lf 33539064504365) (lf 95665565106222) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101272217) (lf 140746078969916) (lf 15101272217) (lf 15101272217))) (node (node (lf 5301723147) (lf 3227973) (lf 6789203553321033809962) (lf 5301723147)) (node (lf 61026184060943) (lf 1008889885857775640) (lf 61026184060943) (lf 61026184060943)) (node (lf 141300197695665) (lf 116556286296116) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778560549) (lf 7674638242969750470664) (lf 6778560549) (lf 6778560549))) (node (node (lf 1253401) (lf 3375481) (lf 1153018270220517424) (lf 1253401)) (node (lf 92484965266054652776169490) (lf 864777994974527518) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8560262142083443769540) (lf 1008916275747618888) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 130307833233580) (lf 7010564466812788293646) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 11544101029) (lf 107213927415852) (lf 8707800052675719594040) (lf 11544101029)) (node (lf 9076653868811560468630) (lf 92367030419496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 663625) (lf 1004403883113906214) (lf 663625) (lf 663625)) (node (lf 974963) (lf 6494001601647080685604) (lf 974963) (lf 974963)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 8560054953404329705510) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 7822194189957278826520) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362592303) (lf 7600923345159537033262) (lf 4362592303) (lf 4362592303)) (node (lf 2056395) (lf 1153049062921994344) (lf 2056395) (lf 2056395))) (node (node (lf 927828394254614662) (lf 3440975) (lf 1062942977796046890) (lf 927828394254614662)) (node (lf 131403519221931) (lf 7822176178857304195102) (lf 131403519221931) (lf 131403519221931)) (node (lf 97926681079912863791333380) (lf 954863182198439990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 8707691939896383438856) (lf 7449927719) (lf 7449927719))) (node (node (lf 972878684850651272) (lf 3539327) (lf 9445804919216218685488) (lf 972878684850651272)) (node (lf 64325255864371) (lf 954849990474891294) (lf 64325255864371) (lf 64325255864371)) (node (lf 59928551710789) (lf 828737103797354504) (lf 59928551710789) (lf 59928551710789)) (node (lf 131407076245678) (lf 8781505941087655018510) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 127005875314855) (lf 13087211572) (lf 1062953972912341052) (lf 127005875314855)) (node (lf 66524279119913) (lf 864785690750517292) (lf 66524279119913) (lf 66524279119913)) (node (lf 102762089264516544363790356) (lf 950367284923760682) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1007675) (lf 8560054952304818077732) (lf 1007675) (lf 1007675)))) (node (node (node (lf 13356032135) (lf 3522861) (lf 8560118003799113007142) (lf 13356032135)) (node (lf 26941055131685) (lf 900803493190074392) (lf 26941055131685) (lf 26941055131685)) (node (lf 106115691372719) (lf 900819985864507444) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709958062288) (lf 6272631650169745866760) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 82814444134824463330082835) (lf 3473755) (lf 9445777894319919530026) (lf 82814444134824463330082835)) (node (lf 131404458745999) (lf 6862972508620426952734) (lf 131404458745999) (lf 131404458745999)) (node (lf 13490512007) (lf 8265042167208377647162) (lf 13490512007) (lf 13490512007)) (node (lf 66527500509225) (lf 9002866866674037407752) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10551816850382935736334) (lf 954870333587488792) (lf 1071954575231516722) (lf 10551816850382935736334)) (node (lf 64324987297813) (lf 7822203205952626606120) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858300559) (lf 950363984509779982) (lf 114912858300559) (lf 114912858300559)) (node (lf 8657936433) (lf 6494001592850987663380) (lf 8657936433) (lf 8657936433))) (node (node (lf 31339370061863) (lf 1008913531800387648) (lf 1099005860212703292) (lf 31339370061863)) (node (lf 864792845495894168) (lf 837764093791649836) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 974871) (lf 1004407182319927344) (lf 974871) (lf 974871)) (node (lf 1720445434587955262) (lf 7010564478907416199204) (lf 1720445434587955262) (lf 1720445434587955262)))) (node (node (node (lf 900812294652502150) (lf 3359035) (lf 9445669805729839185958) (lf 900812294652502150)) (node (lf 15906218155) (lf 7600896311467144855576) (lf 15906218155) (lf 15906218155)) (node (lf 4362592317) (lf 954868679756480564) (lf 4362592317) (lf 4362592317)) (node (lf 1925351) (lf 7010510420318724866056) (lf 1925351) (lf 1925351))) (node (node (lf 14295441557) (lf 3391851) (lf 828759092486406192) (lf 14295441557)) (node (lf 4362477613) (lf 86869472083998) (lf 4362477613) (lf 4362477613)) (node (lf 114912455614661) (lf 954868679756578880) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 8707601871202370748430) (lf 16040960235) (lf 16040960235))) (node (node (lf 6510092313) (lf 1008893184392323102) (lf 9445831941913494585394) (lf 6510092313)) (node (lf 105015777091751) (lf 7379535391378320605224) (lf 105015777091751) (lf 105015777091751)) (node (lf 5436465229) (lf 1004403882979688484) (lf 5436465229) (lf 5436465229)) (node (lf 16846315699) (lf 9445534687845413175316) (lf 16846315699) (lf 16846315699))) (node (node (lf 89464347826477860678582280) (lf 6198817661073102192664) (lf 8781695118660283990078) (lf 89464347826477860678582280)) (node (lf 94905178124558541550665754) (lf 954857684640301100) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 1099000916571226162) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3187075) (lf 882795691481989156) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 548883) (lf 3375385) (lf 8707908128071660404772) (lf 548883)) (node (lf 128105521160329) (lf 756688305382555672) (lf 9445804950002544263272) (lf 128105521160329)) (node (lf 1423172670715281452) (lf 819750794793762862) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 761883) (lf 1044957721847988286) (lf 761883) (lf 761883))) (node (node (lf 5301854223) (lf 3293511) (lf 9445534699940041080874) (lf 5301854223)) (node (lf 34637770743823) (lf 8265096191712208519192) (lf 34637770743823) (lf 34637770743823)) (node (lf 140750441922736) (lf 7822257256844736544822) (lf 140750441922736) (lf 140750441922736)) (node (lf 15638241445) (lf 9445525674049088651272) (lf 15638241445) (lf 15638241445))) (node (node (lf 84628054252196339615170568) (lf 3473785) (lf 9002866888664269963312) (lf 84628054252196339615170568)) (node (lf 92487031319406406267060242) (lf 864777997927317534) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 8560262142083443769480) (lf 116556286296140) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 909415) (lf 8560117990604973473806) (lf 909415) (lf 909415))) (node (node (lf 15302230181) (lf 107214061273134) (lf 8707908139066776682552) (lf 15302230181)) (node (lf 31339772813337) (lf 1008898683561574440) (lf 31339772813337) (lf 31339772813337)) (node (lf 14027440328) (lf 1004417077253636134) (lf 14027440328) (lf 14027440328)) (node (lf 135805928259766) (lf 7674593222366639472676) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 1006706695) (lf 3211559) (lf 792724797909237798) (lf 1006706695)) (node (lf 96218878664843) (lf 6715398552731947221016) (lf 96218878664843) (lf 96218878664843)) (node (lf 4228341815) (lf 7822320302841473335342) (lf 4228341815) (lf 4228341815)) (node (lf 6510321749) (lf 6272532570977943535624) (lf 6510321749) (lf 6510321749))) (node (node (lf 7600842271574514024582) (lf 3375445) (lf 7674701312056231444522) (lf 7600842271574514024582)) (node (lf 105015240155279) (lf 774706000816341022) (lf 105015240155279) (lf 105015240155279)) (node (lf 116561655931074) (lf 927841586850152502) (lf 116561655931074) (lf 116561655931074)) (node (lf 15638257831) (lf 855758700152324104) (lf 15638257831) (lf 15638257831))) (node (node (lf 1269907) (lf 774702703288090648) (lf 7231952437086679138354) (lf 1269907)) (node (lf 29140480991253) (lf 6862963506918730334248) (lf 29140480991253) (lf 29140480991253)) (node (lf 100344827939109294114947140) (lf 936823494854443016) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449976913) (lf 9445669792535699652622) (lf 7449976913) (lf 7449976913))) (node (node (lf 127005338427527) (lf 1008913531129298998) (lf 936856480001851452) (lf 127005338427527)) (node (lf 66524816023577) (lf 1008900880973856812) (lf 66524816023577) (lf 66524816023577)) (node (lf 119311307415701) (lf 1062965521945559082) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315707) (lf 9445498667844487168036) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2751668233) (lf 3195187) (lf 936839987327369254) (lf 2751668233)) (node (lf 59926403964965) (lf 1008889885857579032) (lf 59926403964965) (lf 59926403964965)) (node (lf 105015911309471) (lf 1008906378532012084) (lf 105015911309471) (lf 105015911309471)) (node (lf 843877) (lf 738665109706276872) (lf 843877) (lf 843877))) (node (node (lf 12013723795) (lf 3440993) (lf 9445804915917683802154) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 7600842271570151194654) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1646665) (lf 102262635069498) (lf 1646665) (lf 1646665)) (node (lf 128108541542600) (lf 9445615746041636225032) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 999903581552459926) (lf 107212585238552) (lf 7674701316454277955634) (lf 999903581552459926)) (node (lf 31339772796967) (lf 837761893560385576) (lf 31339772796967) (lf 31339772796967)) (node (lf 131405532717255) (lf 1153044109683851278) (lf 131405532717255) (lf 131405532717255)) (node (lf 7047094321) (lf 7674611227969055965204) (lf 7047094321) (lf 7047094321))) (node (node (lf 57728185999399) (lf 109964249989192) (lf 1153051255569743932) (lf 57728185999399)) (node (lf 34638710399019) (lf 837764096744439852) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 1044951123838697520) (lf 1777863) (lf 1777863)) (node (lf 2105473) (lf 8781451909986754379812) (lf 2105473) (lf 2105473)))) (node (node (node (lf 5033517067) (lf 3244349) (lf 9003074048749571244070) (lf 5033517067)) (node (lf 15906218149) (lf 7379562404179991855128) (lf 15906218149) (lf 15906218149)) (node (lf 35738222010417) (lf 927851479636181044) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925315) (lf 9445480638052814864392) (lf 1925315) (lf 1925315))) (node (node (lf 3691192343) (lf 3342701) (lf 8560118009296671146032) (lf 3691192343)) (node (lf 532529) (lf 819741998700740638) (lf 532529) (lf 532529)) (node (lf 114912455614601) (lf 8265069192104676802624) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846282987) (lf 8707610878401625505806) (lf 16846282987) (lf 16846282987))) (node (node (lf 319523) (lf 92363473453096) (lf 1062950674377441336) (lf 319523)) (node (lf 135802102669479) (lf 864783492532666408) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436465225) (lf 1004407181514620964) (lf 5436465225) (lf 5436465225)) (node (lf 64329148440629) (lf 9002839851673342902292) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 128104447402149) (lf 6715326495137909162008) (lf 9003074061943710777406) (lf 128104447402149)) (node (lf 105015911276699) (lf 8265069181109560524844) (lf 105015911276699) (lf 105015911276699)) (node (lf 8120901717) (lf 1004417078461595704) (lf 8120901717) (lf 8120901717)) (node (lf 3318163) (lf 1071946878650122276) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3522841) (lf 8781713118765142343716) (lf 1597575)) (node (lf 8560118005452542083208) (lf 756688308335345688) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 35738356244535) (lf 7084387489496965791790) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 1153044113307729988) (lf 1007643) (lf 1007643))) (node (node (lf 96217938911371) (lf 3375437) (lf 8707691958588081111082) (lf 96217938911371)) (node (lf 61027123585063) (lf 6420223629252828135454) (lf 61027123585063) (lf 61027123585063)) (node (lf 581699) (lf 864791189114060854) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 7674647250169005228040) (lf 16443547845) (lf 16443547845))) (node (node (lf 101715094446217) (lf 3219847) (lf 9002947953457562779696) (lf 101715094446217)) (node (lf 102266796662930) (lf 8265042151815214858270) (lf 102266796662930) (lf 102266796662930)) (node (lf 7181279307) (lf 1008919574282502222) (lf 7181279307) (lf 7181279307)) (node (lf 7449960527) (lf 855761998687207438) (lf 7449960527) (lf 7449960527))) (node (node (lf 88859811120685952419553314) (lf 107214061633582) (lf 8781713129760258621496) (lf 88859811120685952419553314)) (node (lf 66524816023607) (lf 7379481350381815316524) (lf 66524816023607) (lf 66524816023607)) (node (lf 696403) (lf 1004399485335765034) (lf 696403) (lf 696403)) (node (lf 70926621024313) (lf 9445480653445977653284) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9597689991) (lf 3326247) (lf 6789203551122010554406) (lf 9597689991)) (node (lf 102816082649227) (lf 783709903146827800) (lf 102816082649227) (lf 102816082649227)) (node (lf 34638307647519) (lf 1008901980485681198) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827023) (lf 7674485120582419595272) (lf 1827023) (lf 1827023))) (node (node (lf 663567) (lf 3539285) (lf 9002893906963499352106) (lf 663567)) (node (lf 96218744414351) (lf 7379472335485979164702) (lf 96218744414351) (lf 96218744414351)) (node (lf 1630279) (lf 7379562422871689527354) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 1062924286098374664) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671579275) (lf 878301993096364056) (lf 8781478939281100046386) (lf 10671579275)) (node (lf 33538930286613) (lf 7822194198753371848744) (lf 33538930286613) (lf 33538930286613)) (node (lf 12249124504285802504260) (lf 1044957718224109576) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7449944113) (lf 6567779561946705330196) (lf 7449944113) (lf 7449944113))) (node (node (lf 1035923583082487942) (lf 927848738104918074) (lf 1153029265336860732) (lf 1035923583082487942)) (node (lf 94300641436780481642561560) (lf 7379517379178834346028) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 972894631594852500) (lf 1153037514493132842) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16846332141) (lf 7010555471708161441828) (lf 16846332141) (lf 16846332141)))) (node (node (node (lf 79791760605869319544422404) (lf 3359031) (lf 1098969576328626214) (lf 79791760605869319544422404)) (node (lf 59927477755949) (lf 7379517368183718068248) (lf 59927477755949) (lf 59927477755949)) (node (lf 864796144299327662) (lf 102259682132020) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 942183) (lf 8707601867903835865096) (lf 942183) (lf 942183))) (node (node (lf 46732801122323) (lf 3195235) (lf 7010564485504485965872) (lf 46732801122323)) (node (lf 3288719405) (lf 819741997224329246) (lf 3288719405) (lf 3288719405)) (node (lf 57729796874309) (lf 8265096210403906191418) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108541313192) (lf 9002947931467330224136) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 253977) (lf 878301993499017246) (lf 9002866889763781591090) (lf 253977)) (node (lf 93696104730989123407855654) (lf 927833887449972776) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092566125297862) (lf 116008409333780) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380159482652917808) (lf 7010555462912068419604) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 57727649128485) (lf 954876383787122766) (lf 7674728344649111994430) (lf 57727649128485)) (node (lf 33539064422427) (lf 7822284272944942678060) (lf 33539064422427) (lf 33539064422427)) (node (lf 2023635) (lf 1071972721602969648) (lf 2023635) (lf 2023635)) (node (lf 1056865) (lf 7010591500505180471332) (lf 1056865) (lf 1056865)))) (node (node (node (lf 1663115) (lf 3277119) (lf 792726996932493354) (lf 1663115)) (node (lf 34637904994347) (lf 8265006119719660945432) (lf 34637904994347) (lf 34637904994347)) (node (lf 70922862567473) (lf 113254932774964) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315726437) (lf 7010528434717234380808) (lf 7315726437) (lf 7315726437))) (node (node (lf 10268893319) (lf 3441009) (lf 9445561724836340236336) (lf 10268893319)) (node (lf 106114751766697) (lf 7084387480700872769566) (lf 106114751766697) (lf 106114751766697)) (node (lf 114912455598217) (lf 1008911877701107776) (lf 114912455598217) (lf 114912455598217)) (node (lf 15772246187) (lf 8707628892800135020558) (lf 15772246187) (lf 15772246187))) (node (node (lf 29140078370853) (lf 107213658980392) (lf 7231979461982978293816) (lf 29140078370853)) (node (lf 100617327796375) (lf 864783495485456424) (lf 100617327796375) (lf 100617327796375)) (node (lf 53331750395977) (lf 1044957720103157796) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724918087124272316468) (lf 1044916484390223892) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 101716168335497) (lf 711652309108768792) (lf 9445669822222513602628) (lf 101716168335497)) (node (lf 138001260109995) (lf 1008900882584829996) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288921) (lf 122608297689148) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 7674701308757696561188) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293455) (lf 7674728330355460833316) (lf 90117)) (node (lf 128104984289445) (lf 6346436649659320827928) (lf 8781695128555888640080) (lf 128104984289445)) (node (lf 1126002723126591642) (lf 927837185984856110) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 129756532932668) (lf 14564368585) (lf 14564368585))) (node (node (lf 1417355) (lf 3547567) (lf 8781442906086034505770) (lf 1417355)) (node (lf 61026184060967) (lf 900803496411463704) (lf 61026184060967) (lf 61026184060967)) (node (lf 106115691389105) (lf 1008919572671742004) (lf 106115691389105) (lf 106115691389105)) (node (lf 7315693605) (lf 6789194527430081380360) (lf 7315693605) (lf 7315693605))) (node (node (lf 12282224791) (lf 3277173) (lf 1062946276330930224) (lf 12282224791)) (node (lf 1466419) (lf 8264979101420431556638) (lf 1466419) (lf 1466419)) (node (lf 119311039013001) (lf 8265069196502723313736) (lf 119311039013001) (lf 119311039013001)) (node (lf 13429720636300764741676) (lf 8781442890692871716878) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 88255274414891845003001860) (lf 927848737165393964) (lf 7674728341350577111096) (lf 88255274414891845003001860)) (node (lf 9076653869361651925142) (lf 927833887450169384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 663629) (lf 950352991003951142) (lf 663629) (lf 663629)) (node (lf 2023543) (lf 9003056024455457079316) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1409359877) (lf 3178789) (lf 6494019617145101828134) (lf 1409359877)) (node (lf 58827831861259) (lf 7379472332187444281368) (lf 58827831861259) (lf 58827831861259)) (node (lf 35738356211743) (lf 837765196256067630) (lf 35738356211743) (lf 35738356211743)) (node (lf 1728715) (lf 1062977069569114216) (lf 1728715) (lf 1728715))) (node (node (lf 113811198697607) (lf 3539277) (lf 882798990016872490) (lf 113811198697607)) (node (lf 97318524510375) (lf 7379454321087469649950) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734412161093) (lf 7822320307239519846454) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449944167) (lf 7231952413996934955016) (lf 7449944167) (lf 7449944167))) (node (node (lf 972878684850667668) (lf 3441023) (lf 8781713125362212110384) (lf 972878684850667668)) (node (lf 33538930286643) (lf 8265069173412979130398) (lf 33538930286643) (lf 33538930286643)) (node (lf 15772246155) (lf 950352988990685192) (lf 15772246155) (lf 15772246155)) (node (lf 131407344877742) (lf 1071934784022216718) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96218610196615) (lf 113262784528436) (lf 882809985133166652) (lf 96218610196615)) (node (lf 35737953542169) (lf 783720901215895596) (lf 35737953542169) (lf 35737953542169)) (node (lf 1744981) (lf 122606955495466) (lf 1744981) (lf 1744981)) (node (lf 113643749955258445145505848) (lf 7010528450110397169700) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 11208351879) (lf 3260715) (lf 828753594928267302) (lf 11208351879)) (node (lf 1053944578930204810) (lf 819738698689445912) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 106115691405495) (lf 1008901982096457774) (lf 106115691405495) (lf 106115691405495)) (node (lf 8657838161) (lf 666607515668217864) (lf 8657838161) (lf 8657838161))) (node (node (lf 1225023082331226120) (lf 3539287) (lf 9445669807928862441514) (lf 1225023082331226120)) (node (lf 105015105872015) (lf 774706005379743774) (lf 105015105872015) (lf 105015105872015)) (node (lf 98531217785703672605851654) (lf 864793391090106426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032777) (lf 8560145008904202862600) (lf 8121032777) (lf 8121032777))) (node (node (lf 1261716) (lf 900827138058944536) (lf 936846584397135922) (lf 1261716)) (node (lf 33538661720085) (lf 6862972514117985091624) (lf 33538661720085) (lf 33538661720085)) (node (lf 12322920481182758518798) (lf 1004396184921784334) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 7315726417) (lf 8560027921910960783380) (lf 7315726417) (lf 7315726417))) (node (node (lf 31338833174565) (lf 107215269232704) (lf 1153035862406725692) (lf 31338833174565)) (node (lf 105565532897448) (lf 819749698234925100) (lf 105565532897448) (lf 105565532897448)) (node (lf 729111) (lf 116010288382000) (lf 729111) (lf 729111)) (node (lf 17181868268) (lf 9445525689442251440164) (lf 17181868268) (lf 17181868268)))) (node (node (node (lf 92369178402950) (lf 3178809) (lf 8781505954281794551846) (lf 92369178402950)) (node (lf 130304007577771) (lf 7084387477402337886232) (lf 130304007577771) (lf 130304007577771)) (node (lf 1581121) (lf 900825483422728244) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 6494001586253917896712) (lf 1925349) (lf 1925349))) (node (node (lf 10268876947) (lf 3211625) (lf 8781451916583824146480) (lf 10268876947)) (node (lf 4362477615) (lf 927828389891833886) (lf 4362477615) (lf 4362477615)) (node (lf 99135164195684672269221896) (lf 8265042170506912530496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449960491) (lf 6272631653468280750094) (lf 7449960491) (lf 7449960491))) (node (node (lf 6510092319) (lf 107212987531294) (lf 9445777898717966041138) (lf 6510092319)) (node (lf 101717107957927) (lf 8264961092519480180776) (lf 101717107957927) (lf 101717107957927)) (node (lf 1712209) (lf 1004399484933111844) (lf 1712209) (lf 1712209)) (node (lf 16846332147) (lf 7231925398996240449556) (lf 16846332147) (lf 16846332147))) (node (node (lf 57728186064937) (lf 1008922877850550356) (lf 8707800055974254477374) (lf 57728186064937)) (node (lf 32439015923739) (lf 7822320301741961707564) (lf 32439015923739) (lf 32439015923739)) (node (lf 2023623) (lf 116010422599730) (lf 2023623) (lf 2023623)) (node (lf 8657838145) (lf 9002839860469435924516) (lf 8657838145) (lf 8657838145))))) (node (node (node (node (lf 548871) (lf 3391763) (lf 8781587017975575740452) (lf 548871)) (node (lf 101716705222793) (lf 6862945483724127797272) (lf 9003083079038570184784) (lf 101716705222793)) (node (lf 35738221977645) (lf 6863008546213539004462) (lf 35738221977645) (lf 35738221977645)) (node (lf 14564270233) (lf 140751649374268) (lf 14564270233) (lf 14564270233))) (node (node (lf 2080497671) (lf 3293509) (lf 801734196187250730) (lf 2080497671)) (node (lf 34637770743847) (lf 83570937397272) (lf 34637770743847) (lf 34637770743847)) (node (lf 106115624272048) (lf 123153356161076) (lf 106115624272048) (lf 106115624272048)) (node (lf 15906709733) (lf 8560081958509419560968) (lf 15906709733) (lf 15906709733))) (node (node (lf 1677893641) (lf 3408249) (lf 8560145030894435418160) (lf 1677893641)) (node (lf 92487031319406406334308386) (lf 7600923336363444011038) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7969930299079227113608) (lf 954876376337989708) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1957999) (lf 8781451897892126474254) (lf 1957999) (lf 1957999))) (node (node (lf 125355869667493) (lf 107214061076526) (lf 8781587028970692018232) (lf 125355869667493)) (node (lf 1515577) (lf 927833890268758056) (lf 1515577) (lf 1515577)) (node (lf 794705) (lf 122606687060006) (lf 794705) (lf 794705)) (node (lf 974903) (lf 6789149506826970382372) (lf 974903) (lf 974903)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 8707628905994274553894) (lf 4630683653)) (node (lf 90068884532266470469812234) (lf 8264916047727113371672) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362592287) (lf 7822284274044454305838) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 1071986467847127148) (lf 1663131) (lf 1663131))) (node (node (lf 927837190347636870) (lf 3457359) (lf 1071950177185005610) (lf 927837190347636870)) (node (lf 105015240155303) (lf 8264898036627138740254) (lf 105015240155303) (lf 105015240155303)) (node (lf 97926681115941660810297348) (lf 1008906378532192310) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040927463) (lf 8781478916191355863048) (lf 16040927463) (lf 16040927463))) (node (node (lf 1269787) (lf 107215269134371) (lf 9445831940813982957616) (lf 1269787)) (node (lf 33538661834789) (lf 1008893186003435550) (lf 33538661834789) (lf 33538661834789)) (node (lf 51132727140421) (lf 950360685572194312) (lf 51132727140421) (lf 51132727140421)) (node (lf 1076488969238724782) (lf 9445588727742406836238) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 127004935774343) (lf 878304194132918326) (lf 1071961172301299772) (lf 127004935774343)) (node (lf 66524279119897) (lf 900814488306352172) (lf 66524279119897) (lf 66524279119897)) (node (lf 102762974726248130400632852) (lf 950373881993625642) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056435) (lf 8707628904894762926116) (lf 2056435) (lf 2056435)))) (node (node (node (lf 7305658333200028598407) (lf 3457327) (lf 8707691956389057855526) (lf 7305658333200028598407)) (node (lf 33538393350187) (lf 83567984410648) (lf 33538393350187) (lf 33538393350187)) (node (lf 106115691372703) (lf 100060658843700) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668568) (lf 6493992579054663139336) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 10134659219) (lf 3318163) (lf 8781713122063677227050) (lf 10134659219)) (node (lf 7010555477762724118670) (lf 7084333437505344225310) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 15503843527) (lf 900822188109135930) (lf 15503843527) (lf 15503843527)) (node (lf 108807751456828358694338600) (lf 7674728314962298044424) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 105014032031887) (lf 1008889885857439768) (lf 1098976173398392882) (lf 105014032031887)) (node (lf 93091568007182266614972436) (lf 8264925063722461151272) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 131405666967751) (lf 1004407180038225934) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315529777) (lf 7010510426915794632724) (lf 7315529777) (lf 7315529777))) (node (node (lf 26940786663433) (lf 107215269593152) (lf 1153049056546455612) (lf 26940786663433)) (node (lf 105565532782744) (lf 7600896322462261133356) (lf 105565532782744) (lf 105565532782744)) (node (lf 12618104419557378146326) (lf 950367285326413872) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 1720445434587889726) (lf 7231925407792333471780) (lf 1720445434587889726) (lf 1720445434587889726)))) (node (node (node (lf 109962438312073) (lf 3391803) (lf 8707908129171172032550) (lf 109962438312073)) (node (lf 11879686309) (lf 7822257240352062128152) (lf 11879686309) (lf 11879686309)) (node (lf 35738356228145) (lf 1008911876090232884) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 7674593206973476683784) (lf 1990887) (lf 1990887))) (node (node (lf 116558434312338) (lf 3457387) (lf 7010591507102250238000) (lf 116558434312338)) (node (lf 401453) (lf 6863008537417445982238) (lf 401453) (lf 401453)) (node (lf 128106595147973) (lf 1008911876090331200) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 8781388847497343172622) (lf 16846266603) (lf 16846266603))) (node (node (lf 794689) (lf 1008893184392585246) (lf 855785088431390776) (lf 794689)) (node (lf 105015777091735) (lf 8264979106917989695528) (lf 105015777091735) (lf 105015777091735)) (node (lf 5436465229) (lf 116009483075620) (lf 5436465229) (lf 5436465229)) (node (lf 9224480056519836713138) (lf 828743699323617300) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 97318121824421) (lf 6346391613663047041048) (lf 9003056047545201262654) (lf 97318121824421)) (node (lf 94905178124558541550600218) (lf 1008900880974053420) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 122607895019576) (lf 1777753) (lf 1777753)) (node (lf 3219847) (lf 936838887815741476) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 8781695104366632828964) (lf 77978150488493595035746308)) (node (lf 6789194545579406164104) (lf 7600815246673852039192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1423171021246464044) (lf 7822239238048180518958) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 680011) (lf 1062965523287736382) (lf 680011) (lf 680011))) (node (node (lf 5301985295) (lf 3408201) (lf 828755793951522858) (lf 5301985295)) (node (lf 61027123585067) (lf 954846691940007960) (lf 61027123585067) (lf 61027123585067)) (node (lf 140750441873584) (lf 8264979114614571089974) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443613413) (lf 6789203534629336137736) (lf 16443613413) (lf 16443613413))) (node (node (lf 84122774184073) (lf 3506553) (lf 9445588746434104508464) (lf 84122774184073)) (node (lf 102816619585683) (lf 900806791993557022) (lf 102816619585683) (lf 102816619585683)) (node (lf 8560262142083443753096) (lf 123153356161100) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 909391) (lf 8707691943194918322190) (lf 909391) (lf 909391))) (node (node (lf 1368103) (lf 927848737299611694) (lf 8781695115361749106744) (lf 1368103)) (node (lf 66524279136309) (lf 783720896652492844) (lf 66524279136309) (lf 66524279136309)) (node (lf 15034097870) (lf 1044957720237375526) (lf 15034097870) (lf 15034097870)) (node (lf 70926621122665) (lf 8560036937906308562980) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 2617319431) (lf 3227943) (lf 7231916401692590342182) (lf 2617319431)) (node (lf 129204361732267) (lf 6862972505321892069400) (lf 129204361732267) (lf 129204361732267)) (node (lf 34638576082975) (lf 8265042160611307880494) (lf 34638576082975) (lf 34638576082975)) (node (lf 6510321741) (lf 6789041405042750504968) (lf 6510321741) (lf 6510321741))) (node (node (lf 122889) (lf 3391829) (lf 8560145027595900534826) (lf 122889)) (node (lf 131404458762415) (lf 6715389548831227346974) (lf 131404458762415) (lf 131404458762415)) (node (lf 125357748953282) (lf 8265096208204882935862) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577847527) (lf 882780298319200264) (lf 16577847527) (lf 16577847527))) (node (node (lf 1269899) (lf 878296495538143256) (lf 7674674294856513683506) (lf 1269899)) (node (lf 64324987412517) (lf 7084324435803647606824) (lf 64324987412517) (lf 64324987412517)) (node (lf 12249052440094493458500) (lf 950373879711924232) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 7449976881) (lf 8781695092272004923406) (lf 7449976881) (lf 7449976881))) (node (node (lf 127005875298439) (lf 107214598504502) (lf 1044942872669356092) (lf 127005875298439)) (node (lf 66524279021593) (lf 94566053478444) (lf 66524279021593) (lf 66524279021593)) (node (lf 134704738771093) (lf 1071972721200316458) (lf 134704738771093) (lf 134704738771093)) (node (lf 16846250171) (lf 6567833613938326896676) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4899151881) (lf 3227955) (lf 1044926379994873894) (lf 4899151881)) (node (lf 59927477723179) (lf 83570937200664) (lf 59927477723179) (lf 59927477723179)) (node (lf 105015911243935) (lf 100063611633716) (lf 105015911243935) (lf 105015911243935)) (node (lf 876645) (lf 7010501413119470108680) (lf 876645) (lf 876645))) (node (node (lf 12013756563) (lf 3473761) (lf 9445831937515448074282) (lf 12013756563)) (node (lf 8781505959783715618958) (lf 7822203200455068467230) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 57729259987013) (lf 7822347331036307374138) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541542568) (lf 8560226073697495678984) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 999903581552459918) (lf 878294296917508126) (lf 8560145031993947045938) (lf 999903581552459918)) (node (lf 34638441930791) (lf 864783491727261736) (lf 34638441930791) (lf 34638441930791)) (node (lf 113813078204559) (lf 950349691261059092) (lf 113813078204559) (lf 113813078204559)) (node (lf 8657707057) (lf 6567833605142233874452) (lf 8657707057) (lf 8657707057))) (node (node (lf 57727112241161) (lf 116561319460940) (lf 1099009158747635772) (lf 57727112241161)) (node (lf 33539064487979) (lf 7379562415175108132908) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 1044957720908464176) (lf 2023641) (lf 2023641)) (node (lf 1056889) (lf 9002812838871671652388) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1171595) (lf 3277117) (lf 9445804913718660546598) (lf 1171595)) (node (lf 1062946280693907620) (lf 864774696439644184) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 4362575929) (lf 954873077803057204) (lf 4362575929) (lf 4362575929)) (node (lf 1990851) (lf 6494019600652427411464) (lf 1990851) (lf 1990851))) (node (node (lf 3691241495) (lf 3285391) (lf 8707691961886615994416) (lf 3691241495)) (node (lf 97318524526761) (lf 7822239229252087496734) (lf 97318524526761) (lf 97318524526761)) (node (lf 128106595147913) (lf 927847084408291392) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 8781397854696597929998) (lf 16040943819) (lf 16040943819))) (node (node (lf 352291) (lf 878301994170105896) (lf 1071957873766400056) (lf 352291)) (node (lf 105015642841255) (lf 7600923341861002149928) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510223439) (lf 950373881590972452) (lf 6510223439) (lf 6510223439)) (node (lf 66528306045013) (lf 9445561709443177447444) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 101716705222823) (lf 6862900447727854010392) (lf 9003083069142965534782) (lf 101716705222823)) (node (lf 105015911211163) (lf 927836089292013612) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385241) (lf 1044957721445335096) (lf 5973385241) (lf 5973385241)) (node (lf 3350935) (lf 1098968476816998436) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 9003074047650059616292) (lf 1204363)) (node (lf 8560118009301034123400) (lf 6420241640352802766872) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 35738356244527) (lf 7379535394676855488558) (lf 35738356244527) (lf 35738356244527)) (node (lf 12765696388744587329562) (lf 1071972723750453328) (lf 12765696388744587329562) (lf 12765696388744587329562))) (node (node (lf 113810124955787) (lf 3391821) (lf 8781478934883053535274) (lf 113810124955787)) (node (lf 61026049777679) (lf 756691602306826270) (lf 61026049777679) (lf 61026049777679)) (node (lf 1614019) (lf 7600923349557583544374) (lf 1614019) (lf 1614019)) (node (lf 16443547813) (lf 8560090965708674318344) (lf 16443547813) (lf 16443547813))) (node (node (lf 119309428007061) (lf 3416479) (lf 9445669811227397324848) (lf 119309428007061)) (node (lf 133053390700723) (lf 900806794946347038) (lf 133053390700723) (lf 133053390700723)) (node (lf 5167996939) (lf 1008922872817385556) (lf 5167996939) (lf 5167996939)) (node (lf 7449731119) (lf 882783596854083598) (lf 7449731119) (lf 7449731119))) (node (node (lf 88859811084653856798556166) (lf 107214866432052) (lf 9003074058645175894072) (lf 88859811084653856798556166)) (node (lf 31339772715033) (lf 783720898263105580) (lf 31339772715033) (lf 31339772715033)) (node (lf 1745107) (lf 950357389318963242) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445950943320) (lf 6494019616045590200356) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 10134560903) (lf 3457321) (lf 801731997163995174) (lf 10134560903)) (node (lf 129205167055019) (lf 7600842268271616311320) (lf 129205167055019) (lf 129205167055019)) (node (lf 4228309039) (lf 95665565302830) (lf 4228309039) (lf 4228309039)) (node (lf 1826975) (lf 8559928836122088685576) (lf 1826975) (lf 1826975))) (node (node (lf 5436219407) (lf 3359063) (lf 8560226092389193351210) (lf 5436219407)) (node (lf 131403384971431) (lf 774706002426953758) (lf 131403384971431) (lf 131403384971431)) (node (lf 5302198343) (lf 864793388137316410) (lf 5302198343) (lf 5302198343)) (node (lf 9076870068535266164902) (lf 1071931485487333384) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12550660251) (lf 878304192119652376) (lf 9002839868166017318962) (lf 12550660251)) (node (lf 64325524332597) (lf 8264916056523206393896) (lf 64325524332597) (lf 64325524332597)) (node (lf 1695823) (lf 1153044109281198088) (lf 1695823) (lf 1695823)) (node (lf 8657952849) (lf 6789140490831622602772) (lf 8657952849) (lf 8657952849))) (node (node (lf 1035927981128999046) (lf 954870335869190202) (lf 1044949469739221052) (lf 1035927981128999046)) (node (lf 106115288719529) (lf 819749695282135084) (lf 106115288719529) (lf 106115288719529)) (node (lf 1098997070630109332) (lf 1153044111562899498) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 17248985325) (lf 8560081973902582349860) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 1153012772662378534) (lf 92919001325703)) (node (lf 59927477723173) (lf 819738700165857304) (lf 59927477723173) (lf 59927477723173)) (node (lf 864796144299327646) (lf 927843783054671924) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 843843) (lf 8781388844198808289288) (lf 843843) (lf 843843))) (node (node (lf 46732801155093) (lf 3228003) (lf 7231925414389403238448) (lf 46732801155093)) (node (lf 3288719405) (lf 837756396002246686) (lf 3288719405) (lf 3288719405)) (node (lf 44535120437257) (lf 954865383637680186) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108407095464) (lf 9445669789237164769288) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 4362330137) (lf 878304192522305566) (lf 9445588747533616136242) (lf 4362330137)) (node (lf 93696104730989123407855638) (lf 954855485616848936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191291231262545068174) (lf 1004393987374891044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380158383141290032) (lf 8560081965106489327636) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 31338833158153) (lf 1008919579315667022) (lf 8560172060188781084734) (lf 31338833158153)) (node (lf 67624059232299) (lf 8265006130714777223212) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728663) (lf 1071979318672736304) (lf 1728663) (lf 1728663)) (node (lf 1056833) (lf 7674674287159932289060) (lf 1056833) (lf 1056833)))) (node (node (node (lf 10403045515) (lf 3350935) (lf 7010555475006696325162) (lf 10403045515)) (node (lf 26941189349391) (lf 864774699392434200) (lf 26941189349391) (lf 26941189349391)) (node (lf 8657575997) (lf 116553870311476) (lf 8657575997) (lf 8657575997)) (node (lf 7852597349) (lf 7674611221371986198536) (lf 7852597349) (lf 7852597349))) (node (node (lf 12282175639) (lf 3457393) (lf 855780690384879664) (lf 12282175639)) (node (lf 97318457409704) (lf 7379535385880762466334) (lf 97318457409704) (lf 97318457409704)) (node (lf 128107668906181) (lf 927851479636213832) (lf 128107668906181) (lf 128107668906181)) (node (lf 1941613) (lf 6567833601843698991118) (lf 1941613) (lf 1941613))) (node (node (lf 55528894308389) (lf 107213926858796) (lf 7674701319752812838968) (lf 55528894308389)) (node (lf 135801968418983) (lf 900812289551695912) (lf 135801968418983) (lf 135801968418983)) (node (lf 5436448841) (lf 1062965521542905892) (lf 5436448841) (lf 5436448841)) (node (lf 13724904574675183108148) (lf 1062930883168141332) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 128105521160359) (lf 7600770210677578252312) (lf 9003056050843736145988) (lf 128105521160359)) (node (lf 855786745484361882) (lf 819750793317351470) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120901705) (lf 116012436029500) (lf 8120901705) (lf 8120901705)) (node (lf 3178761) (lf 8560145024297365651492) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 155653) (lf 3375377) (lf 9445615761434799013924) (lf 155653)) (node (lf 101716168319113) (lf 6420223625954293252120) (lf 9003056057440805912656) (lf 101716168319113)) (node (lf 9224227823600260169882) (lf 954858784151732270) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368537) (lf 129757338239036) (lf 14564368537) (lf 14564368537))) (node (node (lf 1409162) (lf 3178821) (lf 9002803834970951778346) (lf 1409162)) (node (lf 34637904994319) (lf 927825091357147160) (lf 34637904994319) (lf 34637904994319)) (node (lf 141300197744825) (lf 113257751363636) (lf 141300197744825) (lf 141300197744825)) (node (lf 7852564549) (lf 792708305234821128) (lf 7852564549) (lf 7852564549))) (node (node (lf 12282159239) (lf 3309941) (lf 1071953475719888944) (lf 12282159239)) (node (lf 32439284441139) (lf 837756400163045406) (lf 32439284441139) (lf 32439284441139)) (node (lf 128107132035209) (lf 927851482454802504) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726061) (lf 9445525677347623534606) (lf 15906726061) (lf 15906726061))) (node (node (lf 88255274414894044026257412) (lf 954870334929666092) (lf 8560172056890246201400) (lf 88255274414894044026257412)) (node (lf 9076626847213796245654) (lf 954855485617045544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510223433) (lf 950356289538883622) (lf 6510223433) (lf 6510223433)) (node (lf 991351) (lf 9445777882225291624468) (lf 991351) (lf 991351)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 765703200144965670) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 774702703892070424) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592311) (lf 7379562416274619760686) (lf 4362592311) (lf 4362592311)) (node (lf 2056403) (lf 1071984268823871592) (lf 2056403) (lf 2056403))) (node (node (lf 113811198828687) (lf 3359055) (lf 936842186350624810) (lf 113811198828687)) (node (lf 105015240155307) (lf 756691603917439006) (lf 105015240155307) (lf 105015240155307)) (node (lf 55531042086981) (lf 8265042165009354391606) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047274567) (lf 7674674271766769500168) (lf 7047274567) (lf 7047274567))) (node (node (lf 7969822186296669536392) (lf 3473791) (lf 9003074054247129382960) (lf 7969822186296669536392)) (node (lf 31339638579237) (lf 927828392710619166) (lf 31339638579237) (lf 31339638579237)) (node (lf 1053955576127045770) (lf 950356287525617672) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1076488969238724782) (lf 1152999578522845198) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 127005338443943) (lf 116561319460916) (lf 936853181466918972) (lf 127005338443943)) (node (lf 66524816023605) (lf 819749693805723692) (lf 66524816023605) (lf 66524816023605)) (node (lf 64327135043605) (lf 950363986388828202) (lf 64327135043605) (lf 64327135043605)) (node (lf 113643749955257345633878072) (lf 7231889378995314442276) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 13355835527) (lf 3309867) (lf 7010591501604692099110) (lf 13355835527)) (node (lf 1053944579064422538) (lf 837753097467363352) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 106115691405487) (lf 837769590141796404) (lf 106115691405487) (lf 106115691405487)) (node (lf 12987084341976316444752) (lf 7674512142180183867400) (lf 12987084341976316444752) (lf 12987084341976316444752))) (node (node (lf 1204243) (lf 3359067) (lf 8707908131370195288106) (lf 1204243)) (node (lf 131404458746023) (lf 783713200071098398) (lf 131404458746023) (lf 131404458746023)) (node (lf 13893181639) (lf 7600959380553625829434) (lf 13893181639) (lf 13893181639)) (node (lf 8121032745) (lf 8707718961494147710984) (lf 8121032745) (lf 8121032745))) (node (node (lf 1302559) (lf 107212584878104) (lf 1044932977064640562) (lf 1302559)) (node (lf 64325524299813) (lf 7084333443002902364200) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858300615) (lf 1004399483456716814) (lf 114912858300615) (lf 114912858300615)) (node (lf 7315726385) (lf 9002749779680795328532) (lf 7315726385) (lf 7315726385))) (node (node (lf 22542605918217) (lf 927848738507571264) (lf 1062977062656868412) (lf 22542605918217)) (node (lf 105565532897432) (lf 7084387488397454164012) (lf 105565532897432) (lf 105565532897432)) (node (lf 974919) (lf 122607358148656) (lf 974919) (lf 974919)) (node (lf 8657952831) (lf 6789203550022498926628) (lf 8657952831) (lf 8657952831)))) (node (node (node (lf 109961364447366) (lf 3211577) (lf 9002866883166711824422) (lf 109961364447366)) (node (lf 11611234469) (lf 7379535382582227583000) (lf 11611234469) (lf 11611234469)) (node (lf 35738356260921) (lf 105558217064500) (lf 35738356260921) (lf 35738356260921)) (node (lf 1990885) (lf 6789149491433807593480) (lf 1990885) (lf 1990885))) (node (node (lf 117108257235091) (lf 3309929) (lf 9002812845468741419056) (lf 117108257235091)) (node (lf 401455) (lf 954849988058710046) (lf 401455) (lf 401455)) (node (lf 99135754527527676485877768) (lf 900825486644019264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7181262891) (lf 6567779558648170446862) (lf 7181262891) (lf 7181262891))) (node (node (lf 532505) (lf 927848736225869854) (lf 9003074055346641010738) (lf 532505)) (node (lf 101717107957911) (lf 819747499211669544) (lf 101717107957911) (lf 101717107957911)) (node (lf 44535523156041) (lf 950357388916310052) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 7674647256766074994708) (lf 16443662515) (lf 16443662515))) (node (node (lf 57727649128457) (lf 116561319755860) (lf 9445669818923978719294) (lf 57727649128457)) (node (lf 94902964506261946789871642) (lf 8265042159511796252716) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 122607492366386) (lf 1630359) (lf 1630359)) (node (lf 17248821441) (lf 9445561718239270469668) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 155659) (lf 3277077) (lf 9002947946860493013028) (lf 155659)) (node (lf 128105521225897) (lf 7084306412609045069848) (lf 9445804936808404729936) (lf 128105521225897)) (node (lf 11658630518499585720364) (lf 7084369475098456277038) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 761931) (lf 140752454680636) (lf 761931) (lf 761931))) (node (node (lf 5301723143) (lf 3342661) (lf 7674647268860702900266) (lf 5301723143)) (node (lf 25841409253391) (lf 8265069170114444247064) (lf 25841409253391) (lf 25841409253391)) (node (lf 1153027620231119024) (lf 7084387493895012302902) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16443580645) (lf 8707655911099364409352) (lf 16443580645) (lf 16443580645))) (node (node (lf 3825410069) (lf 3424633) (lf 8707718983484380266544) (lf 3825410069)) (node (lf 92487031301390908245950482) (lf 7822284265248361283614) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8560226109437932765320) (lf 1008919572671742028) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 909419) (lf 9002812826777043746830) (lf 909419) (lf 909419))) (node (node (lf 125355869667493) (lf 878307492130979886) (lf 9002947957855609290808) (lf 125355869667493)) (node (lf 35737953558581) (lf 8265096200508301541416) (lf 35737953558581) (lf 35737953558581)) (node (lf 123709085573321) (lf 950363986120392742) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577880247) (lf 747687702123823140) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 6567833615037838524454) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 774702706844860440) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 34638576148527) (lf 8265006131814288850990) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056347) (lf 1099009165123027054) (lf 2056347) (lf 2056347))) (node (node (lf 927837191354310794) (lf 3490127) (lf 1098971775351881770) (lf 927837191354310794)) (node (lf 97318524477583) (lf 756691606870229022) (lf 97318524477583) (lf 97318524477583)) (node (lf 97926681115943859833552900) (lf 100063611813942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577798375) (lf 9002839845076273135624) (lf 16577798375) (lf 16577798375))) (node (node (lf 3959676955) (lf 878288798956634136) (lf 828760191998033970) (lf 3959676955)) (node (lf 33538661834773) (lf 774711498374479912) (lf 33538661834773) (lf 33538661834773)) (node (lf 59928820162629) (lf 1004403881100640264) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976937) (lf 7674728318260832927758) (lf 7449976937) (lf 7449976937))) (node (node (lf 100617059360903) (lf 878307492667850806) (lf 1098982770468175932) (lf 100617059360903)) (node (lf 35737953443865) (lf 94563100688428) (lf 35737953443865) (lf 35737953443865)) (node (lf 102762974708232082422267924) (lf 1004417077522071594) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056427) (lf 8781415881189735350308) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1122313) (lf 3522863) (lf 855775192826740774) (lf 1122313)) (node (lf 59926672416811) (lf 927825091356950552) (lf 59926672416811) (lf 59926672416811)) (node (lf 106115691307167) (lf 927841584031383604) (lf 106115691307167) (lf 106115691307167)) (node (lf 140752589668560) (lf 6567779555349635563528) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 10403094675) (lf 3375457) (lf 9003074050948594499626) (lf 10403094675)) (node (lf 8781505959783715651750) (lf 7379481342685233922078) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893165191) (lf 954865381221695546) (lf 13893165191) (lf 13893165191)) (node (lf 128108608430249) (lf 8560172030501967134728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 105014031999119) (lf 1008889885857701912) (lf 1153019369732145202) (lf 105014031999119)) (node (lf 1499191) (lf 783718702192640040) (lf 1499191) (lf 1499191)) (node (lf 114912858267791) (lf 1004417075643023374) (lf 114912858267791) (lf 114912858267791)) (node (lf 8657903697) (lf 6567806583544469602324) (lf 8657903697) (lf 8657903697))) (node (node (lf 57727649128487) (lf 109964249628744) (lf 1071986461069115452) (lf 57727649128487)) (node (lf 1531963) (lf 7822257251347178405932) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 1004410480854859824) (lf 1777875) (lf 1777875)) (node (lf 1720445434319454270) (lf 7674647265562168016932) (lf 1720445434319454270) (lf 1720445434319454270)))) (node (node (node (lf 1138699) (lf 3178813) (lf 8781695105466144456742) (lf 1138699)) (node (lf 130304007577765) (lf 8264979098121896673304) (lf 130304007577765) (lf 130304007577765)) (node (lf 4362592313) (lf 105561169854516) (lf 4362592313) (lf 4362592313)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547))) (node (node (lf 1237015) (lf 3178861) (lf 7231952435987167510576) (lf 1237015)) (node (lf 4362477609) (lf 7084369466302363254814) (lf 4362477609) (lf 4362477609)) (node (lf 110514274869385) (lf 105561169952832) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906726091) (lf 747675607495917582) (lf 15906726091) (lf 15906726091))) (node (node (lf 1297089473536049176) (lf 1008913529518686238) (lf 936849882932019256) (lf 1297089473536049176)) (node (lf 135802505339063) (lf 837761897721184296) (lf 135802505339063) (lf 135802505339063)) (node (lf 53331750412361) (lf 122606552842276) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 7010591491709087449108) (lf 2007157) (lf 2007157))) (node (node (lf 101716168335525) (lf 6420178589958019465240) (lf 9445777905315035807806) (lf 101716168335525)) (node (lf 94905178124557991190806554) (lf 94566053675052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510288981) (lf 950363987328352312) (lf 6510288981) (lf 6510288981)) (node (lf 3252619) (lf 1044925280483246116) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 9003056033251550101540) (lf 1138823)) (node (lf 8560118009301034123428) (lf 7822176175558769311768) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1423172670715232300) (lf 8264961095818015064110) (lf 1423172670715232300) (lf 1423172670715232300)) (node (lf 1007691) (lf 1071972722542493758) (lf 1007691) (lf 1007691))) (node (node (lf 43433863667727) (lf 3424585) (lf 7010591503803715354666) (lf 43433863667727)) (node (lf 61026049810447) (lf 1008889887468552216) (lf 61026049810447) (lf 61026049810447)) (node (lf 1597507) (lf 837769594302578742) (lf 1597507) (lf 1597507)) (node (lf 15906676933) (lf 801715504489578504) (lf 15906676933) (lf 15906676933))) (node (node (lf 101715094462613) (lf 3539321) (lf 7674728336952530599984) (lf 101715094462613)) (node (lf 133603213631667) (lf 7600959365160463040542) (lf 133603213631667) (lf 133603213631667)) (node (lf 1663051) (lf 8265096221399022469198) (lf 1663051) (lf 1663051)) (node (lf 909359) (lf 8781478919489890746382) (lf 909359) (lf 909359))) (node (node (lf 30239724216359) (lf 954870335063883822) (lf 9003056044246666379320) (lf 30239724216359)) (node (lf 35737953558569) (lf 6715398563727063498796) (lf 35737953558569) (lf 35737953558569)) (node (lf 123159329751240) (lf 1153044111294464038) (lf 123159329751240) (lf 123159329751240)) (node (lf 70926621122617) (lf 8707610890496253411364) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 8560081975002093977638) (lf 2617368583)) (node (lf 102815948431499) (lf 7084333434206809341976) (lf 102815948431499) (lf 102815948431499)) (node (lf 4228341807) (lf 900815591039369262) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 639585917903945736) (lf 6241820749) (lf 6241820749))) (node (node (lf 3288457225) (lf 3424597) (lf 8707718980185845383210) (lf 3288457225)) (node (lf 131403519221903) (lf 6862963501421172195358) (lf 131403519221903) (lf 131403519221903)) (node (lf 1026937276696404162) (lf 954863184614424630) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 936823494652952584) (lf 16040911015) (lf 16040911015))) (node (node (lf 1532059) (lf 878297595049787416) (lf 8560118010396182773810) (lf 1532059)) (node (lf 64324987412501) (lf 7379472340983537303592) (lf 64324987412501) (lf 64324987412501)) (node (lf 12249124497688531386436) (lf 1004417075240370184) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8657952873) (lf 9003056021156922195982) (lf 8657952873) (lf 8657952873))) (node (node (lf 819750800968704134) (lf 878307492936286266) (lf 1062957271447273532) (lf 819750800968704134)) (node (lf 94298575369917379513745432) (lf 6863008545114027376684) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 134704470204565) (lf 1071979318270083114) (lf 134704470204565) (lf 134704470204565)) (node (lf 17249034485) (lf 6789194542823244169252) (lf 17249034485) (lf 17249034485)))) (node (node (node (lf 4899282953) (lf 3277107) (lf 1062940778772791334) (lf 4899282953)) (node (lf 33538393350181) (lf 6863008534118911098904) (lf 33538393350181) (lf 33538393350181)) (node (lf 105015642808479) (lf 864793387331960884) (lf 105015642808479) (lf 105015642808479)) (node (lf 942181) (lf 7674584199774221926408) (lf 942181) (lf 942181))) (node (node (lf 7748434236364146507923) (lf 3490145) (lf 6789203556619568693296) (lf 7748434236364146507923)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 40136939708425) (lf 8265069188806141919290) (lf 40136939708425) (lf 40136939708425)) (node (lf 1049465172316979368) (lf 8707800026287440527368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 999903581552427150) (lf 878297595452440606) (lf 8707718984583891894322) (lf 999903581552427150)) (node (lf 34638307680295) (lf 900812289283096616) (lf 34638307680295) (lf 34638307680295)) (node (lf 131405532717199) (lf 950352989795991572) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577380159482921549904) (lf 6789194534027151147028) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 31339370061861) (lf 123158389325900) (lf 1153052355081388092) (lf 31339370061861)) (node (lf 33539064487963) (lf 864785691555921964) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777815) (lf 1062965522348212272) (lf 1777815) (lf 1777815)) (node (lf 8658034785) (lf 9445534696641506197540) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1269899) (lf 3211583) (lf 6567833617236861780010) (lf 1269899)) (node (lf 1433647) (lf 7600923333064909127704) (lf 1433647) (lf 1433647)) (node (lf 70922862567481) (lf 1008916274136809524) (lf 70922862567481) (lf 70922862567481)) (node (lf 1089999768121016514) (lf 6789167505832317108232) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 10268893331) (lf 3375473) (lf 8781478938181588418608) (lf 10268893331)) (node (lf 106114751783085) (lf 8264961087021922041886) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311039013061) (lf 8265096213702441074752) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 6494019603950962294798) (lf 16040943787) (lf 16040943787))) (node (node (lf 417827) (lf 927848736896958504) (lf 1098979471933276216) (lf 417827)) (node (lf 105015642841239) (lf 7822284270745919422504) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510223439) (lf 1004417077119418404) (lf 6510223439) (lf 6510223439)) (node (lf 66528305913909) (lf 855765297222090772) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 97318121824393) (lf 7084261376612771282968) (lf 9445804926912800079934) (lf 97318121824393)) (node (lf 138001528610987) (lf 8265096202707324796972) (lf 138001528610987) (lf 138001528610987)) (node (lf 6510288969) (lf 1071979319209607224) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 1153011673150750756) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597579) (lf 3490079) (lf 9445795905419894161444) (lf 1597579)) (node (lf 8560118009301034107016) (lf 6715389545532692463640) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 35738356244511) (lf 837765193303277614) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827019) (lf 1099000918584492112) (lf 1827019) (lf 1827019))) (node (node (lf 113811198697611) (lf 3440973) (lf 9002839863767970807850) (lf 113811198697611)) (node (lf 61027123585039) (lf 6715371534432717832222) (lf 61027123585039) (lf 61027123585039)) (node (lf 1630403) (lf 7822284278442500816950) (lf 1630403) (lf 1630403)) (node (lf 15369543845) (lf 9002812823478508863496) (lf 15369543845) (lf 15369543845))) (node (node (lf 119309428007049) (lf 3359103) (lf 8707908134668730171440) (lf 119309428007049)) (node (lf 133053122240658) (lf 954849988058906654) (lf 133053122240658) (lf 133053122240658)) (node (lf 7181295691) (lf 950349690455752712) (lf 7181295691) (lf 7181295691)) (node (lf 131407411798191) (lf 936826793187835918) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 88859811120682653817520134) (lf 107215269134388) (lf 9445795916415010439224) (lf 88859811120682653817520134)) (node (lf 66524279136297) (lf 7600842279266732589100) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728707) (lf 950360687853895722) (lf 1728707) (lf 1728707)) (node (lf 113643749955258445950943288) (lf 6567806592340562624548) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 11208302727) (lf 3162411) (lf 7010564480006927826982) (lf 11208302727)) (node (lf 837765199746654346) (lf 7822203197156533583896) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 4228309023) (lf 8265069182209072152622) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8781289765007005958152) (lf 1843297) (lf 1843297))) (node (node (lf 401417) (lf 3424599) (lf 8707800044979138199594) (lf 401417)) (node (lf 105015105904783) (lf 7600833264370896437278) (lf 105015105904783) (lf 105015105904783)) (node (lf 6912811079) (lf 7600923351756606799930) (lf 6912811079) (lf 6912811079)) (node (lf 1908841) (lf 1098953083654209544) (lf 1908841) (lf 1908841))) (node (node (lf 12550627475) (lf 878307490654584856) (lf 9445561725935851864114) (lf 12550627475)) (node (lf 31339638464533) (lf 774711502937882664) (lf 31339638464533) (lf 31339638464533)) (node (lf 12322920481182758551622) (lf 950349690858405902) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8657952817) (lf 738671706776043540) (lf 8657952817) (lf 8657952817))) (node (node (lf 1035927981531652230) (lf 1008913531397734458) (lf 1062963868517138492) (lf 1035927981531652230)) (node (lf 106115288719513) (lf 7600878308063751618604) (lf 106115288719513) (lf 106115288719513)) (node (lf 1098995421161226388) (lf 950357389721616432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17181917428) (lf 8707655926492527198244) (lf 17181917428) (lf 17181917428)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 7231979452087373643814) (lf 110511187370119)) (node (lf 11068532865974057410596) (lf 7822239225953552613400) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 864796144299262110) (lf 954865381221548084) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 942187) (lf 9002749773083725561864) (lf 942187) (lf 942187))) (node (node (lf 10182836929063844724740) (lf 3309923) (lf 7674647272159237783600) (lf 10182836929063844724740)) (node (lf 3288719401) (lf 864777994169122846) (lf 3288719401) (lf 3288719401)) (node (lf 57729259970569) (lf 1008908579166224442) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925227) (lf 8781695088973470040072) (lf 1925227) (lf 1925227))) (node (node (lf 6509813785) (lf 864777994370547742) (lf 9002947954557074407474) (lf 6509813785)) (node (lf 93696104703966975552176150) (lf 1008898681950601256) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8781650092566125297806) (lf 950352990869733412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1990771) (lf 6789203541226405904404) (lf 1990771) (lf 1990771))) (node (node (lf 57728185999397) (lf 113257751363619) (lf 8707746012778725933118) (lf 57728185999397)) (node (lf 34638576115755) (lf 864785694508711980) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827015) (lf 1098994319367241776) (lf 1827015) (lf 1827015)) (node (lf 8657838145) (lf 8560118002699601379364) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 11476787339) (lf 3375425) (lf 7231916403891613597738) (lf 11476787339)) (node (lf 61026184060971) (lf 900803493458673688) (lf 61026184060971) (lf 61026184060971)) (node (lf 4362543153) (lf 123151745384500) (lf 4362543153) (lf 4362543153)) (node (lf 7047258181) (lf 8560054936911655288840) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671546515) (lf 3482023) (lf 882802288551755824) (lf 10671546515)) (node (lf 105564995961004) (lf 837756397210255390) (lf 105564995961004) (lf 105564995961004)) (node (lf 119310502109321) (lf 954873077803089992) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742797) (lf 6789194530728616263694) (lf 7315742797) (lf 7315742797))) (node (node (lf 88253503491431971867082756) (lf 878301994438541356) (lf 8560145035292481929272) (lf 88253503491431971867082756)) (node (lf 135802505322663) (lf 7822320299542938452008) (lf 135802505322663) (lf 135802505322663)) (node (lf 5436448841) (lf 1062972118612672548) (lf 5436448841) (lf 5436448841)) (node (lf 16443662549) (lf 1098959680723976212) (lf 16443662549) (lf 16443662549))) (node (node (lf 128104447402121) (lf 7822131139562495524888) (lf 9445777908613570691140) (lf 128104447402121)) (node (lf 1126004372998078634) (lf 837765192095268910) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 5973286937) (lf 122609505796156) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 8707718976887310499876) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 8560226089090658467876) (lf 90119)) (node (lf 128105521160357) (lf 756688303771942936) (lf 9445777915210640457808) (lf 128105521160357)) (node (lf 35738222026805) (lf 1008901980485484590) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101272265) (lf 134155384815676) (lf 15101272265) (lf 15101272265))) (node (node (lf 1171471) (lf 3195205) (lf 9445525692740786323498) (lf 1171471)) (node (lf 61027123601455) (lf 954846689524023320) (lf 61027123601455) (lf 61027123601455)) (node (lf 141300197744817) (lf 1008922871206674484) (lf 141300197744817) (lf 141300197744817)) (node (lf 7852564517) (lf 7010555456314998652936) (lf 7852564517) (lf 7852564517))) (node (node (lf 6715326495144419672198) (lf 3252619) (lf 1098975073886765104) (lf 6715326495144419672198)) (node (lf 63225610018867) (lf 7379562407478526738462) (lf 63225610018867) (lf 63225610018867)) (node (lf 128107668906121) (lf 8265096218100487585864) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676909) (lf 6789203537927871021070) (lf 15906676909) (lf 15906676909))) (node (node (lf 125905692598437) (lf 1008913530458210348) (lf 8560226100085774745656) (lf 125905692598437)) (node (lf 9076653869361651826838) (lf 1008898681950797864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223433) (lf 1004399485067329574) (lf 6510223433) (lf 6510223433)) (node (lf 8121147447) (lf 6272640672762163413028) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 7010528451209908797478) (lf 4630585349)) (node (lf 90068884532267570048622626) (lf 7600833261072361553944) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356146207) (lf 864786791067549742) (lf 35738356146207) (lf 35738356146207)) (node (lf 1728667) (lf 1099005860212703315) (lf 1728667) (lf 1728667))) (node (node (lf 783713206178758790) (lf 3408207) (lf 1044928579018129450) (lf 783713206178758790)) (node (lf 97318524510351) (lf 7600815249972386922526) (lf 97318524510351) (lf 97318524510351)) (node (lf 46734412128261) (lf 900819989085880374) (lf 46734412128261) (lf 46734412128261)) (node (lf 7047274535) (lf 8560117987306438590472) (lf 7047274535) (lf 7047274535))) (node (node (lf 972878684850667656) (lf 3506559) (lf 9445795912016963928112) (lf 972878684850667656)) (node (lf 31339638579221) (lf 8265096195010743402526) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535388921925) (lf 1004399483054063624) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407344681134) (lf 8560145012202737745934) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 100616656707719) (lf 123158389325876) (lf 1044939574134423612) (lf 100616656707719)) (node (lf 31339638497305) (lf 837764092583641132) (lf 31339638497305) (lf 31339638497305)) (node (lf 102762974726248130400632900) (lf 1004407181917274154) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056315) (lf 7674611236765148987428) (lf 2056315) (lf 2056315)))) (node (node (node (lf 11208417415) (lf 3326251) (lf 7674674288259443916838) (lf 11208417415)) (node (lf 1417261) (lf 864774695634239512) (lf 1417261) (lf 1417261)) (node (lf 106115691405471) (lf 864791188308672564) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345441489) (lf 6125057697579801018376) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 3422724115) (lf 3391835) (lf 9003056036550084984874) (lf 3422724115)) (node (lf 131403384938639) (lf 6715398556030482104350) (lf 131403384938639) (lf 131403384938639)) (node (lf 15503794375) (lf 7822320309438543102010) (lf 15503794375) (lf 15503794375)) (node (lf 7047028777) (lf 8781505937789120135176) (lf 7047028777) (lf 7047028777))) (node (node (lf 4228112399) (lf 927848735823216664) (lf 1062947375842558002) (lf 4228112399)) (node (lf 64325524299797) (lf 7600842277067709333544) (lf 64325524299797) (lf 64325524299797)) (node (lf 131405666967755) (lf 116008006680590) (lf 131405666967755) (lf 131405666967755)) (node (lf 8657936465) (lf 9445471637450629873684) (lf 8657936465) (lf 8657936465))) (node (node (lf 57727112241189) (lf 954870336271843392) (lf 1071984262045827132) (lf 57727112241189)) (node (lf 101717040758936) (lf 7379535393577343860780) (lf 101717040758936) (lf 101717040758936)) (node (lf 581655) (lf 950363986791481392) (lf 581655) (lf 581655)) (node (lf 1720445434587955310) (lf 801730897652367396) (lf 1720445434587955310) (lf 1720445434587955310)))) (node (node (node (lf 109962438189190) (lf 3277113) (lf 8560226090190170095654) (lf 109962438189190)) (node (lf 130303739125925) (lf 837753098675372056) (lf 130303739125925) (lf 130303739125925)) (node (lf 35738356260913) (lf 927847081589604404) (lf 35738356260913) (lf 35738356260913)) (node (lf 1876163) (lf 747672308961034248) (lf 1876163) (lf 1876163))) (node (node (lf 14295408787) (lf 3342697) (lf 9445534703238575964208) (lf 14295408787)) (node (lf 3288703017) (lf 1008893184392462366) (lf 3288703017) (lf 3288703017)) (node (lf 99135754527527676485861384) (lf 927847081589702720) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 109412288176133265261412394) (lf 738668408241160206) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 794649) (lf 954870333990141982) (lf 9003083062545895768114) (lf 794649)) (node (lf 135802102669491) (lf 7084387486198430908456) (lf 135802102669491) (lf 135802102669491)) (node (lf 53331750412365) (lf 1004400584444756004) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 9002812830075578630164) (lf 16577880243) (lf 16577880243))) (node (node (lf 57728185999369) (lf 123158389522528) (lf 8707908142365311565886) (lf 57728185999369)) (node (lf 94905178124558541550665770) (lf 900814491527741484) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 950363986925699122) (lf 2023575) (lf 2023575)) (node (lf 17248813248) (lf 855774093315112996) (lf 17248813248) (lf 17248813248))))) (node (node (node (node (lf 548875) (lf 3293461) (lf 9445669804630327558180) (lf 548875)) (node (lf 128104984289417) (lf 7379454317788934766616) (lf 9445831958406169002064) (lf 128104984289417)) (node (lf 11658630518499585720364) (lf 7379517380278345973806) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1007709) (lf 1044951124778221630) (lf 1007709) (lf 1007709))) (node (node (lf 3154370575) (lf 3162439) (lf 8707664936990316838954) (lf 3154370575)) (node (lf 61026049810471) (lf 927825094175735832) (lf 61026049810471) (lf 61026049810471)) (node (lf 140750441922744) (lf 7600896327959819272246) (lf 140750441922744) (lf 140750441922744)) (node (lf 15638241477) (lf 8781442887394336833544) (lf 15638241477) (lf 15638241477))) (node (node (lf 3825410057) (lf 3449251) (lf 8781505959779352690736) (lf 3825410057)) (node (lf 92487031319405306755432466) (lf 8265006123018195828766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8560262138234951729288) (lf 1008922871206674508) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449960527) (lf 7010591488410552565774) (lf 7449960527) (lf 7449960527))) (node (node (lf 15302197413) (lf 900827139535339566) (lf 9445669815625443835960) (lf 15302197413)) (node (lf 31339772813353) (lf 954855488033030184) (lf 31339772813353) (lf 31339772813353)) (node (lf 123159329751240) (lf 1004407181648838694) (lf 123159329751240) (lf 123159329751240)) (node (lf 16577781943) (lf 7010510435711887654948) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1105927) (lf 3162407) (lf 6789194543922755797030) (lf 1105927)) (node (lf 102816082665643) (lf 783709901536215064) (lf 102816082665643) (lf 102816082665643)) (node (lf 34638576148511) (lf 864786794020339758) (lf 34638576148511) (lf 34638576148511)) (node (lf 1126021966727823514) (lf 1153052361456877678) (lf 1126021966727823514) (lf 1126021966727823514))) (node (node (lf 927837191354310790) (lf 3539279) (lf 1153014971685634090) (lf 927837191354310790)) (node (lf 131403519221927) (lf 6420241643651337650206) (lf 131403519221927) (lf 131403519221927)) (node (lf 125908377215173) (lf 7822347328837284118582) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638257863) (lf 9445561702846107680776) (lf 15638257863) (lf 15638257863))) (node (node (lf 1302683) (lf 774702701744513048) (lf 7010591508201761865778) (lf 1302683)) (node (lf 64325524299827) (lf 6715389554328785485864) (lf 64325524299827) (lf 64325524299827)) (node (lf 59929625468997) (lf 116007604027400) (lf 59929625468997) (lf 59929625468997)) (node (lf 8657952877) (lf 8560226076996030562318) (lf 8657952877) (lf 8657952877))) (node (node (lf 127005875364007) (lf 927848737836482614) (lf 1153025966801928252) (lf 127005875364007)) (node (lf 66524816023593) (lf 954857684640104492) (lf 66524816023593) (lf 66524816023593)) (node (lf 134704738771141) (lf 1044951123436044330) (lf 134704738771141) (lf 134704738771141)) (node (lf 2056379) (lf 9002776810074652622884) (lf 2056379) (lf 2056379)))) (node (node (node (lf 40133852209157) (lf 3162419) (lf 882796790993616934) (lf 40133852209157)) (node (lf 33538124898341) (lf 954846689523826712) (lf 33538124898341) (lf 33538124898341)) (node (lf 105015911309487) (lf 954863182198259764) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564909264) (lf 6789140484234552836104) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 12013707411) (lf 3408225) (lf 9445795908718429044778) (lf 12013707411)) (node (lf 8781442908838841073806) (lf 783713201681711134) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 15503777927) (lf 1008908577555447866) (lf 15503777927) (lf 15503777927)) (node (lf 128108474212521) (lf 8781532959386884407304) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 999886538786652302) (lf 1008913529116033048) (lf 7231979458684443410482) (lf 999886538786652302)) (node (lf 34638441930803) (lf 819747494782468136) (lf 34638441930803) (lf 34638441930803)) (node (lf 131405666967695) (lf 1071979316391034894) (lf 131405666967695) (lf 131405666967695)) (node (lf 8657903665) (lf 765693304540315668) (lf 8657903665) (lf 8657903665))) (node (node (lf 31338833174537) (lf 1008916280780783688) (lf 1099008059235991612) (lf 31338833174537)) (node (lf 34638710399027) (lf 8264979109117012951084) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 950373882396278832) (lf 1827033) (lf 1827033)) (node (lf 1720442135784570942) (lf 8560090981101837107236) (lf 1720442135784570942) (lf 1720442135784570942)))) (node (node (node (lf 2885804043) (lf 3195197) (lf 9445777892120896274470) (lf 2885804043)) (node (lf 15906250925) (lf 837753101628162072) (lf 15906250925) (lf 15906250925)) (node (lf 4362592305) (lf 109956263641140) (lf 4362592305) (lf 4362592305)) (node (lf 1990891) (lf 8781397851398063046664) (lf 1990891) (lf 1990891))) (node (node (lf 2080579607) (lf 3244397) (lf 7674674293757002055728) (lf 2080579607)) (node (lf 401449) (lf 7379517371482252951582) (lf 401449) (lf 401449)) (node (lf 128107132035271) (lf 7822347334334842257472) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726059) (lf 7674593210272011567118) (lf 15906726059) (lf 15906726059))) (node (node (lf 303139) (lf 107212987891742) (lf 1044936275599523896) (lf 303139)) (node (lf 101717107859607) (lf 7379562412976084877352) (lf 101717107859607) (lf 101717107859607)) (node (lf 5436465225) (lf 950363985986175012) (lf 5436465225) (lf 5436465225)) (node (lf 66528306159701) (lf 7674674278363839266836) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 92919941079177) (lf 711652307498156056) (lf 8781713133058793504830) (lf 92919941079177)) (node (lf 105015911276715) (lf 7822347323339725979692) (lf 105015911276715) (lf 105015911276715)) (node (lf 5973385289) (lf 950373882933149752) (lf 5973385289) (lf 5973385289)) (node (lf 3293443) (lf 1062939679261163556) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 9445777891021384646692) (lf 1204359)) (node (lf 8560081976655523119240) (lf 8264898033328603856920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1564735) (lf 819750797746552878) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1071979319612260414) (lf 614427) (lf 614427))) (node (node (lf 81605370723245044522893318) (lf 3457353) (lf 8560118005998136262698) (lf 81605370723245044522893318)) (node (lf 34637770711055) (lf 6346436652957855711262) (lf 34637770711055) (lf 34637770711055)) (node (lf 565315) (lf 7379562420672666271798) (lf 565315) (lf 565315)) (node (lf 15906676901) (lf 7010564463514253410312) (lf 15906676901) (lf 15906676901))) (node (node (lf 101715094462601) (lf 3187075) (lf 8560226095687728234544) (lf 101715094462601)) (node (lf 133602945163411) (lf 7822320294045380313118) (lf 133602945163411) (lf 133602945163411)) (node (lf 5302231115) (lf 954876378753957966) (lf 5302231115) (lf 5302231115)) (node (lf 7449731119) (lf 9002839848374808018958) (lf 7449731119) (lf 7449731119))) (node (node (lf 88858040197222780681601030) (lf 1008913530592428078) (lf 9445777902016500924472) (lf 88858040197222780681601030)) (node (lf 35737953558553) (lf 6862972516317008347180) (lf 35737953558553) (lf 35737953558553)) (node (lf 15034097864) (lf 950356289807319082) (lf 15034097864) (lf 15034097864)) (node (lf 66528306077753) (lf 8781397866791225835556) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 8707655927592038826022) (lf 4765048839)) (node (lf 129205167038635) (lf 7379481339386699038744) (lf 129205167038635) (lf 129205167038635)) (node (lf 4228341791) (lf 954858784151928878) (lf 4228341791) (lf 4228341791)) (node (lf 1843423) (lf 7231763262812585050120) (lf 1843423) (lf 1843423))) (node (node (lf 401423) (lf 3473749) (lf 7674728333653995716650) (lf 401423)) (node (lf 105015105904807) (lf 7084324430306089467934) (lf 105015105904807) (lf 105015105904807)) (node (lf 125358554259650) (lf 1008906380142968886) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577781927) (lf 1044909887320457224) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671579283) (lf 107212584681496) (lf 8707691962986127622194) (lf 10671579283)) (node (lf 33538930286629) (lf 774711499985092648) (lf 33538930286629) (lf 33538930286629)) (node (lf 12249124504285802504266) (lf 1044951121154342920) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 7449944145) (lf 9445777878926756741134) (lf 7449944145) (lf 7449944145))) (node (node (lf 1035927981531660455) (lf 900827140340645946) (lf 1071964470836232252) (lf 1035927981531660455)) (node (lf 94300641436780481776877608) (lf 7084369473998944649260) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1098997070630109380) (lf 1098994318964588586) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 17249034477) (lf 792723698397610020) (lf 17249034477) (lf 17249034477)))) (node (node (node (lf 40134926082057) (lf 3391797) (lf 1071947978161750054) (lf 40134926082057)) (node (lf 59926672416805) (lf 7084369463003828371480) (lf 59926672416805) (lf 59926672416805)) (node (lf 7084410014100092207262) (lf 900822184887795764) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 876647) (lf 8560027915313891016712) (lf 876647) (lf 876647))) (node (node (lf 1220629) (lf 3514795) (lf 801737494722134064) (lf 1220629)) (node (lf 1450033) (lf 783713204634501150) (lf 1450033) (lf 1450033)) (node (lf 57729259986953) (lf 927843785873408058) (lf 57729259986953) (lf 57729259986953)) (node (lf 1049465172316979368) (lf 8781587002582412951560) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 8191210140077751713934) (lf 107212987334686) (lf 8781505960878864318514) (lf 8191210140077751713934)) (node (lf 93694038668630720082395158) (lf 92364077432872) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 131405532684431) (lf 950357387842568212) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380159482921353264) (lf 792714902304587796) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 26940786647049) (lf 13087211596) (lf 1153055653616320572) (lf 26940786647049)) (node (lf 67624059232307) (lf 7600923344060025405484) (lf 67624059232307) (lf 67624059232307)) (node (lf 1728711) (lf 1062972119417978928) (lf 1728711) (lf 1728711)) (node (lf 8658034753) (lf 828752495416639524) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1400971) (lf 3244351) (lf 6789194546121779052586) (lf 1400971)) (node (lf 26941189349415) (lf 7822284261949826400280) (lf 26941189349415) (lf 26941189349415)) (node (lf 4362575921) (lf 109959216431156) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 765686707470549000) (lf 1876069) (lf 1876069))) (node (node (lf 10671562903) (lf 3408241) (lf 9002839867066505691184) (lf 10671562903)) (node (lf 106114751783081) (lf 819742001653530654) (lf 106114751783081) (lf 106114751783081)) (node (lf 128107132035269) (lf 954868682172563520) (lf 128107132035269) (lf 128107132035269)) (node (lf 16846250155) (lf 765690006005432334) (lf 16846250155) (lf 16846250155))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 1153022668267028536) (lf 1351717)) (node (lf 135802505322675) (lf 8265006128515753967656) (lf 135802505322675) (lf 135802505322675)) (node (lf 663631) (lf 1044951123033391140) (lf 663631) (lf 663631)) (node (lf 64328208916533) (lf 936830091722719252) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 128104984289447) (lf 7379409281792660979736) (lf 8707800059272789360708) (lf 128104984289447)) (node (lf 102816351084699) (lf 954857687056285740) (lf 102816351084699) (lf 102816351084699)) (node (lf 8120967257) (lf 116011227922492) (lf 8120967257) (lf 8120967257)) (node (lf 3514795) (lf 7231979450987862016036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597587) (lf 3522847) (lf 9003083054849314373668) (lf 1597587)) (node (lf 32438747504683) (lf 6862963498122637312024) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362592315) (lf 7822257252446690033710) (lf 4362592315) (lf 4362592315)) (node (lf 2056415) (lf 1153037517043269712) (lf 2056415) (lf 2056415))) (node (node (lf 96217938911367) (lf 3457357) (lf 9445561721537805353002) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 6862945487022662680606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1663171) (lf 8265006136212335362102) (lf 1663171) (lf 1663171)) (node (lf 9003074085041038983332) (lf 828737102253850632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 828746454143238280) (lf 3383707) (lf 9003056039848619868208) (lf 828746454143238280)) (node (lf 133053390676114) (lf 1008893184392658974) (lf 133053390676114) (lf 133053390676114)) (node (lf 15772278987) (lf 1004392885984198664) (lf 15772278987) (lf 15772278987)) (node (lf 131407143362735) (lf 1044913185855340558) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 88859811120685952352403462) (lf 109964249595956) (lf 9445804923614265196600) (lf 88859811120685952352403462)) (node (lf 66524279136281) (lf 7822203208151649861676) (lf 66524279136281) (lf 66524279136281)) (node (lf 1990867) (lf 1004403883382341674) (lf 1990867) (lf 1990867)) (node (lf 113643749955258445950812216) (lf 6789167521225479897124) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 13355786375) (lf 3195179) (lf 7674647266661679644710) (lf 13355786375)) (node (lf 1053944579064430763) (lf 8264925054926368129048) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 4228243487) (lf 8265096203806836424750) (lf 4228243487) (lf 4228243487)) (node (lf 8657838173) (lf 9445372551661757775880) (lf 8657838173) (lf 8657838173))) (node (node (lf 663561) (lf 3473751) (lf 8781587021274110623786) (lf 663561)) (node (lf 131404458746027) (lf 7822194193255813709854) (lf 131404458746027) (lf 131404458746027)) (node (lf 4899528711) (lf 7822284280641524072506) (lf 4899528711) (lf 4899528711)) (node (lf 8121032807) (lf 1152996279987961864) (lf 8121032807) (lf 8121032807))) (node (node (lf 12550627467) (lf 900803493189935128) (lf 855781789896507442) (lf 12550627467)) (node (lf 64325255864357) (lf 783718697629237288) (lf 64325255864357) (lf 64325255864357)) (node (lf 12322785372643846045710) (lf 1004393985898496014) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 7449747505) (lf 7010501419716539875348) (lf 7449747505) (lf 7449747505))) (node (node (lf 1384489) (lf 107214866939962) (lf 1071971067906097212) (lf 1384489)) (node (lf 101717107875993) (lf 7822239236948668891180) (lf 101717107875993) (lf 101717107875993)) (node (lf 729159) (lf 950360688256548912) (lf 729159) (lf 729159)) (node (lf 17181917420) (lf 8781442902787499622436) (lf 17181917420) (lf 17181917420)))) (node (node (node (lf 110512261111943) (lf 3506487) (lf 8560145025396877279270) (lf 110512261111943)) (node (lf 97318390292645) (lf 8264961083723387158552) (lf 97318390292645) (lf 97318390292645)) (node (lf 864796144030826654) (lf 1008908577555300404) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 106994141370981130044981282) (lf 9445471630853560107016) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 10182981059645083369476) (lf 3342691) (lf 8560090987698906873904) (lf 10182981059645083369476)) (node (lf 3288719401) (lf 900806791724957726) (lf 3288719401) (lf 3288719401)) (node (lf 57729796874249) (lf 900825483691229248) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449976939) (lf 9445777875628221857800) (lf 7449976939) (lf 7449976939))) (node (node (lf 532511) (lf 878307491057238046) (lf 9445669812326908952626) (lf 532511)) (node (lf 93696104730989123407757334) (lf 92367030222888) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8781650092566125265038) (lf 1004396186398179364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7852679219) (lf 801722101559345172) (lf 7852679219) (lf 7852679219))) (node (node (lf 57727112224777) (lf 113257751363651) (lf 8781532989073698357310) (lf 57727112224777)) (node (lf 34638576050203) (lf 900814488574951468) (lf 34638576050203) (lf 34638576050203)) (node (lf 2023647) (lf 1153044111965552688) (lf 2023647) (lf 2023647)) (node (lf 8658034785) (lf 8707691955289546227748) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13624270987) (lf 3440961) (lf 8560081977201117233194) (lf 13624270987)) (node (lf 34637904994343) (lf 7822320290746845429784) (lf 34637904994343) (lf 34637904994343)) (node (lf 8657575993) (lf 8053686324) (lf 8657575993) (lf 8657575993)) (node (lf 7047258149) (lf 8707628889501600137224) (lf 7047258149) (lf 7047258149))) (node (node (lf 12282159251) (lf 3506545) (lf 936845484885508144) (lf 12282159251)) (node (lf 105564995961000) (lf 7600896314765679738910) (lf 105564995961000) (lf 105564995961000)) (node (lf 128106595131529) (lf 1008916274136842312) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693645) (lf 792711603769704462) (lf 7315693645) (lf 7315693645))) (node (node (lf 88255274414894044227608610) (lf 878304193461829676) (lf 8707718987882426777656) (lf 88255274414894044227608610)) (node (lf 7010591510958326464662) (lf 8265042157312772997160) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510223437) (lf 1099000915631702052) (lf 6510223437) (lf 6510223437)) (node (lf 16443547861) (lf 1153002877057728532) (lf 16443547861) (lf 16443547861))) (node (node (lf 101716705222821) (lf 8264852997332330070040) (lf 9445831951809099235396) (lf 101716705222821)) (node (lf 1126004372998078618) (lf 864786790262145070) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8120901657) (lf 127557509644348) (lf 8120901657) (lf 8120901657)) (node (lf 3162383) (lf 8781505953182282924068) (lf 3162383) (lf 3162383)))))))
set_option maxRecDepth 524288 in
private def p41496 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x391297dd2e91d3249fc00583cd25f33ad419c833b1c8a4bde76c92eb819e4a72974d27f04ca002c73d88f187a63ad23f9c7f311e14b7648b882ea4ff4a64744817102e605d47358e7b1d324ba40f68ea524fe061c75a8339067611c47228ed9019e4a743b28235046e08bc1f783f907ee4b7293fc1711cd64ba40f68ea503221a6c93f52e982e639ec972c26503114b5612381888017002c96a92e38d2e063a96ac00b031e3b5494c8e890d224b92969c69d031d11e634d818e860f1aac369400b88f23a6497492f704ca4bdc97582071da607b473586a725c611e474c81bf1cf64b4c9688307107e1fac418819b00164b5476a867925e54b5697192f71cf64b4441e87e908f23a6497592991d123ad419792d51db14bde23c8e9903221a6c76c832f1d694bd63f68832a5e74aac370884711bf197c3f988dea5d7091c96c52899da64a649448e88a57f0ca495f52e388f23a6494c92e324da07b4974d2871d494b8e13a92991d124a1c75281ed1cd60a0c1408ed71c721bd403e92cd84ca0902410c8f310414a1e1918eb488f34a64744847903221a4434b92871da54aae370822688f34b3472280cf037e4a649718e7b25d611e475281ed040e4b4c735926d1da60d3496886a7242a20fc420866b0cde19cc3ae87650f621fac3f68ed91062236c33d819b2502002c0178e390cbe0084371813f1dae1004164872288f34b347228479242a1d9493fd2ab1db111e69718e7b048e4a6497492d1107a1fa4436927f1d6a0cec23c8ed8a5e31bac376862e88f34a6423c8e88a4ff4b8c73d929925d24b4441f87eb106220f43f48885069a4b347228eb51daa061c0df92991d120cec76c8745243a3b4c35581f11cd648d493f8197033213442d185b50002002c32892ef89563b2a968c24725a14bb63748722a5d339ec9748e88a5d74b8c9668e45019e4a7418c8ed9069a4b4c9558ea4a5d349b413c83731d814b4e73d8247037e4a6496952e3a59a3914067826725c64a7418f92e78ed21f02971c2671daa3ad40c392991d120fbc1fc83f7045e08d411b92e30eca3b6419d8ea5040e4b963a28ed2a5c74a647448eb51d82119c3e092dda42a3b040678d331a6a4b7496f92e1893e18ba96fc675004206cc33a80210f1e04141c352dda42a033c94c8e891a6634d40f683bb06ca0d9c1df8e6b01d609fc2d9898d0bd219d42678020a5b70c7c00d8242a59b4b349498ed906823a9496cc2071da64a64744928903214b3694c8e89259a3a9410392d79da609c494352d590da11e63dd841108f23b6a969c1ed040e39ac9368ed30d4e066441887eb107e4b4611392cf8dc209c476a52cd86723ad2965c8312593246441f52c583d64b12963c2a3047d4b161358188a587031c184528b85164a2c73d52c1826a0ffa945c27505320a5c94552bfa5263b6295ec40d044a4aee957886ca573487c06e52b78d3609ac0c852b584064ac2959c49b0d3a12ca407c6ef04851fc63f8880ea5631a440c552af922e20f294cc26b25324ab676a92a98d2e0642953c8311232214294cc26b25323a940c886910d363b4c76c92a71cf64aa4955c33b1d694aa676c87971d6a094c5d952a784d606443488ed3243201dc12082a9254b1cb476b52a380120c32950c5d5070d4a7e30185ba9113241c444529d8eca0c7a94dc2a504794a660ff818887e70fcc3175297920e209a94ac6f90102090a949c69b03214a46067831ea51f1fb446d865ea51b0a04141928b9c723b5c03e86f504814a2634b92878e8a3b52942c31b0cca0642941c6010c914a060b98035051a066a40dc91f103502be3559234815b02b400a80aea4ff1d943c0527d9caa3ad41a18e44a4f716242c1857719f549e675a8edb08ea3a9293bc131026a0c7a93ac57b0d864802939ca5300a631da7bccf791e860d1c7f64f79868a0d247bc527180661a9c0cd48978436084c34886d090ff1bbc12247f7921a243c43f46db8db62a8c3628b1a8feb244448987f50fee225c40b84e50b8e0442937c8fd112d49b67358e8904ee39ea36dc6c70d862ab236cc6db0cc21b62935c6370b3618042f4523f839a070472b4dcd825e053a27dc639247d13ae27d84eb0bd1372e6e68dcb0bd149a637b8240a4cf499c3a8874b2321499e878874321e5499692d8720a4c7100c3d9c7b30f6219d2930d23902ae04e401045138d4e0672286c5130ba2143292fc49b0b6a1a6425b525d8d3a064292ac275011e495292dc6f30de218ba92cc51f0c5e1bc42b052578c16049292ac9ed012627ea929c13102660082928c60b024d493e467924d923622ca925c5170a6549262908560a48f1fdc45652459992114c61952438f5e49061178400a47f13142af523d898a18dc2c6855aa4771ebc3e0472987822ab2393c6f504890ff639486690e4d04a611e8241026a1bdc37c862e823f04a42ea811e87f70ff431683faa47303f409b8156a46f0b1c0de52358d1a1b42919c7050e0e19d2918c13b02a148be182835aa45b03c406d8110a457018428752298bfe0e7c3cf52278e6e1cc48e25225a44a05ac0af8b2aa44b2c440b08cf8a44704bc0a85221a4464884650839118d9488e53d8a61071a294a910c3a3072e314a90fce45021a3a9290eced71daa1ccc744521b80ea01e431752198cc6064290bc17305260f441135215819e0c72909c16f0301) (q (ReplayFast.packedGroup 6 0x85c59f8b5125a239ec3718ed705923b04217815115354c361228e7aa5af002c72a83490dba34cc69a92d7048a39ec3718ed70e4a155c2f486d109d6180c76585a518094b5e0058e55005205bc3298183104e241c43886dd25a239ec37182491dae089416493351d814b4615e82431d82091c75a846708294b3e0058e5502de0d341b18e6b03820662966c01706314ab61b280d106394a6634783c307960d941b3811b251b13ac2f486af0dad4a2630185e893171ac40058e5502de06140be86770fd706fc36947e9809206ea32dc00b1caa3ad493e832b068a3a6476c836304471d9490a400ba5323a249448223001607c496b4659a61a08aa005d28d1cf64ab40058eb4827b04fc09e802080174a647449289044607b47528471251a39ec990800b1752196c74c83d3174e0fec22184450cb22e4a32dd2991d124a2411181ed1d4a11c49468e7b02e64c84005865b1d8209e41e8930d044d196e111928d1cf64c8400592991d12196c1b9865984fa09ec76b8e390d6a010c91b4223a5323a2475a847725124a6411182071da63a243a28ed504e24a2411182071da64a640df9321251a39ec735926d0d4e1fac97787e910da19640058ba907764cac94247eba51a39ec3708ed50d2e064494692cf1cf519667358e99251206fc9468e7b02e64a649368223040e3b4c3538659107e1fac418819906aa3b049408e391d124b34944928d253249b473d81731cd606fc11182071da61a9c74c8659107e1fac418819b005e4c5c005898b1d6a00841e98bfd027a4cf2966c2c92599196673592890446081c76986a7251a4a649368e7b264206fc00588f10cb14ab637092ac8cb305cc11382250cba001c006819b254e0c3a111d28d253249b47358e7b02e64a240df8ea504361a4432c82231d320d440cc88310fd620fc0c8928d1cf605cc47892d084471964752928d253249b47358e7b02e64a240df82231d820d4c0cc88310fd620fc9a292d1266b0f4475a465b8cb62ea2111c22326894bbe0b9882f107a066c3f6c0070451196e5c98449088a4a12111c223253209c490e4223a512196494c821b1d4a4a349368e6b1cf605cc99081bf0d56088c1a6819910621fac41f92d1079a196c71c806f25dd196e1a682c92692005c99b4223a5124a6410d928d24da39ec0b9865b25a24cd411187eca66b4a3494c926d1cf605cc32d932125df4b3c114465ba5124a6410d86ab0cb23a9498b928d24da39ac73d81bf00163a2441f87eb10624a0471c8eb508e2196a32cd2991d4a3a2432c84711d691fb69468e7b02e64c849688229079a01bc18d8e390cde0b2498f46599d4a39ac32c83531d820d4474c834d0d523b5c3509317251a4a64936800b1d124c5432dc2c917fe4cd400b80a7088e1c8c337831a8cb34a249a28e6b0d523b5c32c929904363a94946926d1cf605cc0df800b0cb6001c006806f032e38e441887eb1d6a20fc42892d1061a0f341e88e991d820b249a4931f002e19bc18f465ba51239ac3548ed70d42196c32b86511d4a4c5c946929924da39ec0b99321037e002c74487ed04523a6441e883f0fd21fac43188851062065c000802f006a38e49a48ec108d64ce41da8e450212033c07588970042168c268849b25dd4d2698b928d253249b40058e8905922fec23e8bff0896029a99cc0d7251a4a649368e7b02e64a240df93210cae08a441e87e910c63a940058e8908d64ce29a3c34d06394d1694c92892662086a9a1ced7059238e2951d2cd1da51fb6946929924da39ac73d817326424a240df800b0cae196435382291da620fc42082070fd61fb4752883110a60d449518196a683247c484533f90824bd49405317a5324c5c744533d8f5e100a99dc6e31dad4ce690f83b4a66f4ccc18f5335863a4cce3378722a51b099494693318d220642995d32100160f342078eb4a51b4cac946928925323a24769821b265f0aec966532b84ca4a6403b82410dde1bd490e531f8d561c8a980c275263a00d4760931f03354a36132932b0dea4c04946532ba6564a22996c7651db14a36944928d2657081c76992991d124b3639c8ed6a51b4a241038ed303da39ac3538171264206fc00592991d124b3471c80350502066c41787e910da4a3415f8ec11d6a119c20752cd8dea01f416092cca51b09949465329920e21c2946d32100164a64744928d17254c9e34d826503214c960a680a6a64705c413a819903360d5401a8ec1057a38e2990d2991d124c6434b8ed504b23ad298fc6a9057e3b5a98ec27502e20d4c0cc81970d5200d476b82c11c714c6e37b862ea633091c0c8531780e64c5605b8e38895b125c34285a509594c4e48b884e90330f4420647f98ff22062482c77b01be1fc44825309a6121dea988c691031d4a260c7869125114c3e1628ec0a61b20f43f4886d08194c2e35886d2a613168c2d284b71d954c1e02285e8a60b126c25b52fd8d561b5297dc8f312054ba602181b8a5b301f439352bf8d623b4a93fc69b0315002e95f818f257e49fc005869b25ca3b6473d8eb507a60cec74c92fd1d494afe93f800b079a4ba496c8ea5257e3a649498ed906824bea981c65f1062246446c5301879a4bfe03b8242a5f7391406781910cca0c7a96cd2d925d349fc00582651cf64ba474c92fb1d4a3ad497ec3cd07a23b041b0831b06321d940678ed9068e) (ReplayFast.packedGroup 6 0x144c9968eb48a27002c72a935726ce3b6434380dd079a05bc0c28827120e21c42898e7b07de3ad47608469081d144e4118917107a4d4c76a800b1caa03741e680d102de4aac13a85131d82120c17e5365a55e208a9a9c0dd26ca04d49a953678eca0c72289c2910516144c71c80431cd54d969ab93638ed20c729b0c8cb11154d7e1538240a6a703441379352a65b002c72a8345265a0c729aed2dd10454d660058e5502de09d4159933b044d4d56332866f0e11240e0058e550cfe05bc48153539a6634d431781430dda48543328708a5b34a340c24903830a060432d8902a51b209c48388710825240e0e38e6a8a2709d41458e6b03e606d225bc20d251903769a980d10016395406e84631d6a144c769820d096e0d941b392d91db20d1448152d98eca4a7493b93549207002c72a816f1a6634d4343841510e2241c4138185005a1b642758eca896f3ad40058e5506360c643ae8765018a034c0678ed91c8a49f43438029096e2412289c0d101ba122476d93530016144c18d83190eca033c76c8e4524fa1e4c48145138016395433f80d101ba3ad42418ec126a605bc1a683631cd61a9c0e392d91046245c417883d0a26067499b80351cf601f471c52d9801639540b7817f26b20602289c00b1caa05bc417883d03324cdc13a82991cf61c9c76b40dda6a6002c72a816f01ba0d341b083631d8239ac289935926ba3b4c33f86a7038e06044118917105e06740cc803504ea0a2c14c8e391cf64b6476b535d81ba0d9c1b280d11a6634d4106935d1db21d9494e868d019e4a363c083cb0c0a4a342dc535d8a26002c72a83451d694d660058e5500523914067929d1d6a0d1476c451381ba0d8c73583611d820d9c1b2834d26a603440058e5502de34cc69a9357063e4a7433286731db21a1c289818502fe00b40e38ecb1da613ac25945138cde002c72a816f1046245c41793591da61a9c0e38513033200d413a828b1c7239ec9adc07d04894d663358665041a1b4a9abc0d326ab033c0a140dda6a6002c72a816f06360c643b280c5019e3b64722868700520d240c2882911e6203406e810907894d4e0689351801639549a58e7b269f093c75a534b9d6a002c72a825b26954d36127825b1cf64d2e76a80770dde4b429a4c035033d4cde14583d1044e089432b8007033d12de00d8d331a6a4cdc25b8e7aa66f09849689295263512de2d28ecb001639540b7868700520614413890710e212dc34786951da63b5420984150e5a0f442318ed71d820acc22c44b78b4a3b2c2d1801f096d1c0e3708702a617120c15882fea5a3098412152cd89920082481c75d001639540b786870052061441488f312061de21fbc4970b4a12aa068ce890016395406881c11cd606fc1b181d91da61ac40dd80470092005c6998d3507ee0c7291bc16f049201bc1128841120e209c0c243f78cca1d9c2f483c70c161b5a068ce8901a20d8c96683cd07ee09d49858e7b25a248dc0058e550cd61ad43588ed71da619fc9a452d1879a010c9688e38a6173a2406892cd07ee0aec76b921d0e723b4c951c68b03f64c2a1fbc36307ee4cdc0da81bd03f61ad49515349801639540b7824904fa1b8c1138841120e209c0c08029242a391299bc3632657005c18e43f7879a0d8c69a866b037a011c0218e3925a239ec1f783f70cb63b040ab8285028e2b12968c00b1caa05bc13d824900de08944208907104e4cda966c0d106c64b44995866b259a06f29a2c725028a14ec04b532b86c60c6a987c6690cde06f400b8320a5a303441b1930f259a4b42987c0d106c619ac18d52d19d1203441b1930d037607ec9878e7b246f3ad40058e5504920d8c9958823122e20f4968806f1c7248dc161932f9dae3b0490bc6e3242d4c3e7698e89265e0342968c00b1caa09540b7822925a21b8c1e8930f1dad4c3613a930d2673005400d81bd0cd60c82986c275267206f400b8043064238e4337827b26194ce613a86690d6a091476b827d1cf503467448e6b01a209d4140926d050609fc71c8ed71d8201f437a83ef0489034674480d1122e208c99bceb52657002c72a816f04aa0b0476c876526563b54341817f030249f40168ecb0d3216d43c0532b8eca4ab40058e5502de34cc69a8693259e05f40c0927d0d1219fc90a8ecb1da60d9c24d85b509d612d2967c6930016395401680291d96391424d85b5096d0b060b78687068a05fa068ce6b1d12034441e882f001639540b7834d259e065c35086570d52001c01a8ed71c724c241148e7b0dea0b04391530980164cd472a40d19cd63a240058e5501a20c6418e87651db24cd40058e550d0e0f340b793091cf60fbc7608eb508ce0d14990817ea61320f44178227044a195c003819a81a320f4744800b1caa05bc00f80cf1c8a00a4068932b063619943ae87651db21a1c1a48183105223cc481800b1caa0d243439308a657002c72a932b266b095475a532b879a002c72a8e45005205bc1138e7b07de3b0475a927d08ce4c840be40d1801639540678e45005220f44178e6b1d1205bc32986570332066c00380351c7203441e692d11cf60fbc7608eb524fa095423381832643209c98bc90725af21c420652d182de092411240d18ca61b740058e55019e391401480d101a6006c744816f1a6a0c6c332866b0ece1d9476c83490306209c483887125ae))) (q (ReplayFast.packedGroup 6 0x91c0688ea5001639540b78eb5066e4dec9be82ab06e6144c4118917107a1ffc11482250dc60f3476b86b50e4a4a340de853b05f200bc04b814508ad144e0058e5502de144a9bec247001639540b78ec107a208944208907104e05fc341826f1da94dee0688ea50016395475a833708fe39ac1308e7b048e05bc0df81dd1da61ac49468ec1257b11941e892bc88ff098473d824701a23a940058e5503861e5423f8e3926de4d9601a828d02de4dec0cd86510cae05fc9b2935ea6f705bc4178831122e2464411883f02fe194c9af4795801639540e1824702de3b041a98eb5066e4dd448b88230a2705fc160817d0d063b649678ed488ff0344752800b1caa070c0c9865904c239ec23f85131dae4bdc76d824701a23a940058e5502de3ad493c833704de3b54341817f104a209c48c890710ca21c420783cd0f29144e0688ea5001639540e1824702de1b8c14786a925de066448b88311046246441f82290006144c9b7c3371d694bde158937a88ff0ac497b81930cb20344005847f26de3b5c9bdd31f04324cda9b7c0d11d4a098473d828f26de28d42398eb4a6df03447528391072e2ffa9a9c0a7008217a223fcedb25ee0d340688ea5001639540e1865904c239ec123847f26a60e4490f9369079a3ad49b7937984463b629b7d321058121ce4798872a6d3033c18c53539d4a11fc158800b1caa070c0c98a35141a0a3c10c931f1dad0fc61f8814b08ad4bde0688ea5001639540e1848705f23ad419b8a0701a23a940058e551d6a0cdc69a864d01a23a940058e550386262e0b38b5c8f2b034475283b7076a1e5497b921e8cb3091c0688ea5001639541378ed51d6a196473581c313160d340058e5502de1a0c0688ea5066e05fc413890710e24d4c1e69358a6a719bc9a9535f80de0a341145353801639540b7868301a23a9419b817f104a24644328473076a4a4490f498b848e098473d86591cd60344752800b1caa070c0b7826f1daa1a0c75a833702fe208c48b882f107a262c7608827120e21c49a982f905e64d641e68458a6b3034475284730016395419b840ca5df0a3c9775353801639540b780d11d4a3ad43418337038605fc41488f3101a19bc9a983cd06424ae606280cf25714bbe35492eea573002c72a8e4500523a9419b92b8a6a7002c72a816f1d4a3ad43418337038605fc4118917105e20f44c58ec1104e241c4389359266e49e42075337890e0bfa4c5c353266d19660688ea50016395475a833704de3b5434186dd0cd2098473d824702de262c0c2817f000606fc9468ec108ca0f4432c528d85560dcc0db498b9d6a1b74123800b1caa05bc4118917107a4a3411583cd13154a36413890710e20344752800b1caa3ad419b8669048e01bc71c8043055a49f60de83731d82119440c498b8dba002c72a816f045608a41e882751d820dcc9874513848e0344752800b1caa05bc0c2817d0cfe070c769898b1cd512de02481b887f305bc0e18299033103760058e5505460a947358ec103864c72068c0d1096e49f41fc851306c203742318eb506c639ac1a683cd251a4a661308e7aa51b3b040058e5502de4dd448b886d082149f61fc8d350a260d8406e836501a212dc91884891db60ef42318eb506c639ac760834d079a4a2c93e8e7b251a4dcc41f891910ea11040a387c51c720ad476b528d94362abc0ae864d174149f628983631cd60d84760928b07f234d406e836501a212dc91884891db64a640a38e3924fa1bd49465299955e0aa4946c7c51dad49f603e935e87f3034425b84891d6a03740058e55048e096c1278ed51cf61bbc1fc870912071a4c3de44b79d6a144c1b18e6b06c23b0406e831506ce0d941a680d1001639540b792991c8a49f401493531cf612dc481824704b64a2c76a80770dde090415482a71dae38e43548709006a1a2c0cf8ed3105e071c48b88230305240e005927d1d6a0f349468902896f002c72a8d331a6a1a1c33f84b69207002c72a8e45005249f40b78d331a6a240a9a9c00b1caa3914014927d1d6a05bc6998d35049e4dd448b8823120706144818687096f3b4c25b8ed8a53303449b4826f26d23ad40058e5526de3b2c9bc8e7b049e34d469980d101ba4da49b78ecb26f239ec28983631cd60d84760928b1d6a0d341e6800b1caa05bc9ba891710464d4c4818ed3041a4a629a9c00b1caa05bc0018225107e246443a9352a6f31a549bbc6ef0e114dbe9b48eb50a260d8c73583611d82037418a834d001639540b784a10d1200b49ab8e7b049e4dbc411891726eb20bc41e9336a6df3ad40058e5502de06140c08903068a06fc7698ed90d164dba9b9c00b1caa093c0b79217044a3b5c03782b51c714da69b48ed4a6e3195c0cf536f8f021b4c36c85b30d5e142a9b4c51306c639ac06e836101a23ad41a6936926db09849b5c1350f5e10029b4cec12516002c72a825b1d820f340b7935310f223cc42192ab1cf64d5e03b8084a6a702140398e3908d24cb60a38440896f1a3425b4513801639549a98ed50a264b6612d8eb48a27002c72a935726ce3b6434380dd079a05bc75a932d25b24d4c76a80d10a26098473d86e126ae4d9c76c8eb5265a002c72a868701ba0f340b780030456210441e8907122e209c436817f081e06fc23183c28a274d4c9ab93670016395428980291c8a4b9c90a4513a6ae) (q (ReplayFast.packedGroup 6 0x1bc71c92a506f20dec3c287230f8e198c49086d11236134427588c71d96186c29784a8a57b1ad4976529580ee144c06e8727048a1bbc90e451381a23a940058e5501ba3a241e692951d8211ac75a833704aa4c8428943f986a61aa41fc52a58d624be294dc0d11d4a002c72a80dd1d12075490f451381a23a940058e5501ba3a240ea83370a254a561e683ef01a23a940058e551d6a0cdc06e8e891cf6092423881d52642144a945c2a507e31bbc11f40dd81ba4d441f88eb490e301dc94d46dd85664cec0058e5502de09d4158822900de38e21f8c0d10dba03743ca8513104e241c4388ea508e6105206ec0dd07de39ec0058e551d6a093c1e680d11d4a0cdc36e85131046245c41e83f102de4a2c112806d01091b7606e80d11d4a002c72a81c303ba39ac36e8ed2a51703741f78e7b07e209d4042801500e638e414a828d1dae39ac35a8373037921d603b824081bb03740058e551d6a093c73d83f126ad03760688ea5001639549b780dc9033118c996440d84ea0a8c9b98e7a81bb037443a881908c60f3476083f101a23a940058e551a6a04d475a840d10e2241c413921f038607747358ed306f24afc71c8157028e2ac243ac81901ba4a2c0df8874a51b4ca4413487588c60f3443a921f104e241c96b8eb490eb0344752800b10ea3952945c3f125160344752800b1caa21d4596528b81a23a940058e55038607747358ed30d6206ec00b831d24f31994369521f8a263ad243ac33d067e4de472248198016395476083f101a23a94236936f1751037676080dd1d6a1e540df92ef0a26209c483887101a23a94232800b10ea08641f8921f1daa25c440c8e7aa43f1e540df92ef0a26209c4838871243e39ec1e89358a43f0344005887504323b4c1f892c70dea4a924b8c6ef258d21d60df81f71cd63ad41f8928b01a23a941a98795001639540b792ef0a26208c48b882f26ea066473d86a9263a3b5c38cc6f5047d037693c8ec107e20344752800b1caa05bc06e81c303ba4a347358ed31cf64afc71c829100de3ad423292ef07a2287c112839b107e246443a932c81bb3b041f880dd1cf63ad497783d1166103761f880d11d4a1c6406e927c8e330fc494a92790f2a03440058e551062246446c8a07243e033c975831f1db219bc3ae8687047e25c40058e5502de34d415182a7055239ac76b855d0d522d6438c865ea4f31e547608eb525de49e495e8e7b25ee4a361f880d11d4a002c72a81c303ba39ac76986b125194af697780d11d4a11941f8800b1caa05bc1e88b31038607747358ed3257e38e4148806f044a20fc48c8875257a0d3499652bd96622ed41ce8bd0a4f34af475a92ef01a23a94760846502121e541f881bf05ee144c4118825122e2464417883d10ca0ed493c834d06a639ec73583d1242e2e5c76b82910d6a38e497cc04303794af675a92ef01a23a9476084650f2a0fc45e283d11cf64af40df92f78a26208c4128917123220bc4329278a57b0344752846507e24bbc5e283d11cf6002c72a8b33257a070c11f8e6b0cd24a32977c00b269a395295ec465001639545998bc503860f4473582a31cf54ae634592998d6207dc369486382de218c433891711e620bc4148199032e19440008182a51b0a8c11e8015037149f603b823ca4f304243ca8ec107e203447528d3501ba08f411f80150036007403e866f0dea0c8471c8ed7069a03ec14e83b524c22e5c20e8aae8f2b034497c8ea48dbb0dcc35881f7055606da1f8c3f1253119661bb879087e31964068800b048e39ac7528e5503863ad419b85131046245c23f8ed707e249e4413890710e20344752800b1caa0cdc123841488ff1b8c97743f18dba0be41238eb501a23a940058e55066e196473581c30a26209448c88650f2a4d9471c82b108fe04246998d3525ee11cc1da834d07e2496a36ec0d10cb239ac23f81090db93b6e34683068dbb091c75a8ea50016395419b81c30a26209448c88650f2a4d9471c82b1266e3b6c93c87d3077119660688ea50016395475a8337048e05bc36e865903ba3b4c35892bf251a38e4760806f05224af232cc0d11d4a002c72a833708fe042412385131046209448b8919107a219432c927d05560abc997527d801639540b7937b036e005c021866b0d6a0c8471c8ed7079a01bc371829504591b760688ea50016395475a8337048e05bc0df82f30a26208c48b883d0dba1ad495c87ff9dae38e4392c6e3052a01bc11446dd88fe042475a81bf048e0344752800b1caa0cdc28988251232219432c8823122e1ffc41e82f305f205bc0de8017005e010c71c806f0e4a3b0493e82951dae0c641e6822b0dba1c8a93ec06f001639540b7822504520f3436e86e308ae4d1476b472580de105c148937c8cb30344752800b1caa0cdc1a68373076a1194760447f88fe39ac32c8043055a1c941308e7b048e0344752800b1caa3ad419b8513104e241c438927d2573010c9bd872501a23a940058e55066e144c41488f3101a208c48b883d0cd619b40d486b51dae1b8c95c800b1caa05bc19083cd045601b4010537b8e4a0344752800b1caa0cdc2898823122e20f40dc81b50d6a0dcc99752bf855a1ac40fb92e88e4b0344752800b1caa06fc0ee92bf0371196623f8e6b0cb2098473d8e390e4a09d414a8ed70d6a1c8a392c2611cf601bc23f8e6b0cb2) (ReplayFast.packedGroup 6 0xd540bd827502de487c4118917105e213c0cb8009061111fe989882286f31ac4187c68b0da500160c28005061d0c2e345870882f701c474c80dd0dba3b02000c0dd1d8209d40388e99001639540b780011db20ccc343875f02f60f341ee8e7b054e0a8c1548e391cd63b5c01a83550d52067c4178831122e24644118851061a00149a5818482f701c474c80011db21d7c0058e550d0e0ccc13a816f02f639ec1858e6b055e0ab423f8ed71c7201bc1168841120e209c42988db061e001400881850cbe09443518ed525723b4a185c17b1cf601c474c80011db21d7c0058e5506660374760827502de0d54185885511e620d442186551c720ad476b86e30d520de232ac06f006a4dc4116417b80e23a640008ed90ebe002c72a833301ba3b0413a816f054e0a8c1548e391cd63b5c1aa80350d520c2c953819e8003002c72a865b000219dc3418ed502f61946131937682f7196c00080dd1d8209d40388e990016395473d83dd0fd638e41568e6b0ca20d54420890702f5194606e8ec100e23a641ee82750f2905ee32a865102de20cc429819902f60c2a3f5c0dd0fd6002c72a865b000219fc76986831daa021c95c82d48fd7196c000865101ba3b0413a80711d32002c72a816f05520abc15a8e7b1cd638e41ee8355006a01bc0cf92cb0459196e06e8ec104ea01c474c800b1caa05bc32b847f1cd60d5432d8ed705520ad473d8e3907ba00d40cf8831123220fc3cad3731d69196e0388e9901ba3b0436e8275001639540b7847f1cd6195c0388e9901ba3b041aa86e31cf60a9c71c8035033e20c448c88510cba0344185447f85460abc99d8e7a8003037476080711d320004350847f06aa0d3c7358ea5055e07cc76b86a307be3b4a23fc6a101ba3b0413a80711d32002c72a816f08fe3b5c15482af056a39ec7358e3907ba1a9c01a806f1da608b43468841120e20cc3f5819688ff1a8435486a31cd63b4c0fb83df8d1a1b4a000c47f1daa0f7c0008ed687bf0374760827500e23a640058e5502de0aa415782b51cf639ac71c83df06aa00d442092f5033d000623f8ed501ba3b0413a80711d32002c72a80011232209441f885107be39ec32d86dd879e3ad232dc00b1caa4b640388e9901ba3b041518e6b06aa002c72a80d10a2705bc184800503090f7e0b783dd04a24aaa000c83101ba3b040058e550a263b4c34680011d4a0fe494c8e6a80031a3423f8ed501ba3b0413a80711d32002c72a816f041a1b4c3588e6b06aa067c00080351c720a9c73d825107be3ad2289c47f0e5a3b5223fd2cf01ba3b0413a80711d32002c72a816f1d6a0f3c19583df049e39ec15382a31c7239ac01a8355033e20bc4198917120e208c43b824703062064206c1bf06010f7e0388e990016395419580dd1d820f3c13a816f030a208c48b882f107a089c2068e7b1cd60a9c1aa93491c710de60cf8007045903760058e5501ba39ec9a7837881bb03740058e55054a0adc74481c11cd50de606e800b1caa05bc1bc890710821b7474481c11cd60b1416187fe86f303740df8275001639540b7883306f20aac15882b31cd638e476b81c3006a1aa4752819f09060d341e1437986f2214c41380dd0016395474481d503823a9473582c5243a01c474c800b1caa05bc23f8ed906661d7c0c2800507bd11fe0058e5502de4b3c32d818486f3214c06e80711d32002c72a816f0caa05ec1bc8e45018e0f7e478830e86f3002c72a86871db21a2492f8eca81bb01c474c800b1caa05bc1bc8e6b05560adc16282c31d1239ec76b8e3904921c944208907104e03721bcceb506f239ec0388e9900163954195824f06f239ec0058e55243e4d944118e39122e0b2423f8ed686f301c474c800b1caa0a9415f8e891dae1aa4991882f122e208c99a80711d32002c72a80dda43e03461958eb480e3002c72a816f01a23a9406e8e8903aa144c3ca83df2536208c48b882f00e239ac1bc87ed1d82219473d82bd260238e2432c7ed1d820de40388e6b0a261e541ef929b1046245c0688ea50016395406e8e8903aa11fc9b293428fdb0de413a80711cd6144c3ca83df2536208c48b883d105e0344752800b1caa037474481d502de0d4c98e8199032e39ec32b87ec86f30344752800b1caa037474481d500e2084c94a926d0a261e5459f40718a261e541ef929b1046245c41e80dd01a2002c72a816f00e23b041b98865261e4ce41bc82451c7239ec3928ed70d6a06dc98f821c90cb01c476085130f2a0f7c94d8823122e20f40058e5502de0adc16282c30ffe39ea1bcc043254a08740da407181a23a940058e5501ba3a240ea851300e20d3498683df0f2a0de459f821d254a4c521efc0dd26123a221bcc0dd0a261e5494d8823122e20f41ef8e7b10ca38e4163837890cb037405b8e8887bf144c06e886480e30374289807107be39ec432c2bb243a13ae377807704d2090a1efc07101ba3a24289879500163954124929b1046245c41e8379058e4c521bcce8900163954124837880e3037474485130f2a002c72a92951cf6092494d8823122e20f403883799dae485c75a407181a23a940058e5501ba3a240ea92951cf609e423582490a261e5494d8825123221941db882b1196222c4118917107a05bc6998d311a6a1c2c35a92bd1daa1a0c3a286e125561d24769822907be0f84001800f00e2)))) (q (q (ReplayFast.packedGroup 6 0x2092373c8fd0dcd227e47e889e900f23f4403483b91fa20ea448c90f1121231e487890c918b246c46248bf923622fa064c91b0191226e48d889a90af246c42b48c1923e2302434c91f10d121ee43d88e6911b21ec446480b9196202a401c8cb10051ff646587fc90f323cc43c486791e6219a406c8f31019130e48b84c28dcf23ac37348c591d21b9a32fc8dd0cbd230e46c865e8c37232430d48c1918a186a45fc8c70c35172e45f85ca917b230c2e54891917a172a447c8c10b95130e44784c29017224426140c9901603229cdc6a7033b05c40ce52ad8eca4ab29ccc12f253303dc0a852298f0e48a232ac59b0ca9492631b9298895b00ac256472582e61c926e6c63b1b993a6631c9248896b126c25a476b8b3e1daa06ac5a101a9193631b864c8c9318dc32445bd8b3616f22dcc59b0b71149624f85248963126c25844b3893612ca2adc6390ab5193e31b864e8abb18e42ae45598c7215622afc6390abd158631c85609cab002c72a407180e23a620aac63b02a9053e31d814e82a318ec0a852398c7648e29cbc021104e03d4090464b8c6e181c3255395825e040c22a81578c76055a911c63b24454e4e26385e8a723005c075538f8276114c0a9c63b02a54e36980879ea71719ac369538981b62ea2918c59b0efe48c29c3c77517514e162f38122a70718e426285e8a7030d041a48fd6a6ff13cc2f4537d8c6e1c4c5eb858d0c91225617787588fdf1fbc44a48a191ae228240bc81709c11fde3fb8480a6f71e143d4841f05da1f249bcc79509014dde3d687ab0ce94dd631687c0a6e7243c44a491da6121e8a483c91f123a1f22429c90710a54dc63d484310f161f229b7c39d26b31e1c3d145a98b3216a2737c63b1cdd16de2db84af0e114d4631b864aa69f23d43ac51fd894647f29a6c4bb09c94d2e3ad890d0fdf243c47c40138026232c3f7534983ce397a9a2c0fb176d4d0e08f812101f60f0a9a0c5e502414cee3d1871326474c8c48853398c6e39be304864a9cb73b7472d81c71cdd229648f88a4a66f1aac390532f8f0a4cba99ad32d0eb14b6621d92d8a65f1c543ac87cd265b210c47a53298b8617041af53238eb223ee47e88faa5db1b143d15231895e16da456c63b24612136441884c90bb217c42e88d7121e22b449185410c2a1f3a96cc19506bd2cee492884b91fa212a599d31d0f3d0e063b687bc86ff0dfc2f38380952f03a407d860502451ffe31d87fe9407153c05648b391662a5c599815914052cce96c8b3b0c6e1824976929916654bb645992eca63b493448552d9a63a22ce459921f25b14c861d293178eea1e7a98ac12d25354a7e2cd929ea5df182c091529b86b62cf61f4885b10d7246c4354b2d965a0d6a42cc91f10b12ce62519140966f0c148974865825e18ec07b860924463734325848510ca050a59ac07300412cc63748708965f1e7c596d34110b122ce94d92ef165e2cf459a87e516764c5454b80f302ba10f450188b3026a2cc43d488331246243c42e922f165922ce59e85f72536050c41e8b39166e2cb4318857f0eea22cc3225315967a4bbc59a87e5262a2cea59ad31716762cbc59e863725de4a643048a03073e181c59a929b00d6014c1e38eaea62f4c5c98ec161152d4c5e59e93158bee4c540b38a02a62b4bbc097863b25362cf4597878701ee20f49118ed916722cb420b8b3107261dd4987c7a9261b1e7c984c7c92603210c48448bb923e22ec2e552f986060d6a440c88311014bde06b8142a5df2ccc96c92ed82be2a5a96ccb3302ca4b3c50152d7924a22ae47e88aaa59f03dc963c63b1b9a4ae60398084a54f1c4c29e522f8f0e0e4c917529b8fa62cf294cc7e50c954a562fd92838d861e8a11dc7b3047549b6221848a9167234440988b2a43f04bc430521d8bea1614322423b889e0ffc200831504751b5635886d4a42f486c0104ed98c763b6232ec63b0896197401c81548cbb18ec22588610cba04dc0104ed9888e48c240fc883103d3b5e31687bc9d970d147ea4e8986b639ae487885c902b243c40a4e458f5e1ef269ac91f10b20d6a699c91d05e2247c69947958f2a2472699c87d090134c614a91048b77166c2dd48f18b3616da46ac8d711a9236e374830a916b1c2c3ac48b381ae03a459c85990bda16aa449c3052299222e3a2916e90ef1c543e5486d87220d6a432c12700e600e441348618c76112c081815090ab220c43048518dde0902427c8cd1087247c48e483f8f1610943e4483d81d2050a419c78b087a1f2211dc23b0ce920be216915a904f038c010481d898a144240cc4e7102f22cc48d88929027243c45a47ff88a2040c91847fb9166246c40947ed81ee048a3f5c8d710391fa646a88d712251e5648f887c8dbb18dc941465d827205420c0c02d0301195630185b88ca720bc48b87fa896f1ae435b85e888cf1bd4391417b8d721fa206ec5e90d7212da069c66f01a60c7a002c03d037100060058e5500023a2499a80011d1203443ca80dd1d823ad423386551cd605ec13a80711d32002c72a816f0fd60014207886d122e20f411386dc800b05bc329865d00091fae0008e8901a203747608eb508ce05ec98b88528f2b034406e8ec100023a2475a846702f64c8236ece7b05724c5232dc8d7102d03460388e990016034472a465580023a240058e55038201c474c80dd1d82) (q (ReplayFast.packedGroup 6 0x1bc13d82249aff100c42887be9acf359c7038d6d066637926b3cd7f1bd20d146b34d7f865e0cac6bf485184d22142a1cc32b22d150de2229240a86b05645945433846e19d2a18c15101fa03aaa17c855125150b6218922ea857056457454298c5a050aa13d229284b4c049b8542399b6508c5494e89a6e21e2c2188e88a84732d49b8843101e20c143c58e899d12248a9c6d38d26e1508615e8272a83f01841df80fb24a1507648388cca837210c955541988921232a0bc5ef0a61505638a87cca8270b9438a8758a823017c010540f8d161f0aa06c7a9086a1f22a05c32707d1502602681930435501e01e8062a80b0c7400d808489a7134c3d054038ba21562a00c76d1c894b3e25191b090ef10d443b4bdd87661b14177805103d12f661e9829e97af1e143cf4bd58d9a1b3c33a4bd38dd219d255bc2f7091923060c2888d911a20b2272c4e5156e1f4499c88c0978b1a542594ba98f0e0e4c3d04ab791822adc0748ba8976f04e404d814e975323042728ab70c1216ec9a8859b0c6e1ed49de4ab797b213945ee88c10c121e142f88bd50c6a2adc06b8ba90eea16ac926890b0f361e7c9f986c307160e4c4598bd3176e01849a24ab789ca2f7446086090f0a17c43248bd525b22f145d4877517ae4b3c55b4bd78f5218d42cc84e5025a10dc3e48921249a22fc2d3851709462f5c2c68bd2a7ff169c9fed3a90a714fee2d3931d0f354fe640f8914a7ef0e4c3cf4bdb8bc61442272c8c109ca03a45ed53e1898a15629a2c0fb024d2f6e46084e50c0a2f6c2dc85bb17ba12843b685f70fbe4d145e985850d864f84468921d0c662f529fac05b01f204829a2cbdb09ca2f743ef85f7118218142dd876d17522f542bf86330c8a234446393f3116601849a2879f0f0e2edc1df80fb24ad4d16460838b07264d1492b53f38d8a0ea43d253f18c2a14da9f0c8c726e649629d1c4bb246d15e631885ed0af2128c9d1538982ae4e1e04c809f004148fe929814289cb4f845e98bdb17b216145ee87df27122f6c5ec93e117a62f7491f86310fbe48744689373118e1b0c2c285ed1182047c02684e50b8a4e1c3cd523f8c621f7c90e88d1118e17b41c59387247d4fbe02680c2a7db150c05a87588ed70c543b548b5810e02d445a8560a7d71a7498253e981ee37329f3c5e7024d4f9645588d2a7c703dc09353e19182182c5ed8bd90c6217b42c58bdd0fbe19149c488d1118e4f84090812300c20e2c45986c517521dd43d253e1918203dc0b08ab6a7bb03e49cb53d7898a164a9c4c5ed01ae493c5d4537d807a0852510c4a10eda23c2460ca2111814d7e31487c0944328842ff8bdc91834f5c51093dd17ba2304300935117521f441d58159156e04bc0a180d726be18049a88a2102b22adc097814301ae1b745ee8ba907562f543c287d127ae16349be8bd70a2e4e240438541114e22a4455889b118e24943cf87c70eda183c47884a10a654d7e5e9805326bd4f7e45589250f9923069ee8bdd27ae28845ec93df17a6014c36188c117aa20662518635103216a29efcbdd27ae181c5ea864926a218d42c687d126fa2f5c28b88c12712021c2a088a7249a4e1c2d553899442056455b812f0f0a4e246e681530206105c5db87cd073e248c492881511560444059854096672ccc2d553dd9442059c5ed53db81e20e4408853d981e21e2c44789270f8d4ee69dc8924a7af158c2c5858917b64f3c5e953d58a7a4b5c3e353d3814237329e8c921249a16aa9e7c6070c914f360818dcca79706a43c786baa793013428753c5826a1ebc9e253c7807201929e2c7bf0f7a18bc34986ed0e110e0635e86cf0d9a1e6c9bb8380a78717e406d924ea783128435e850ea77f18543e353bda43602129ddc6010c9d4ee64558540a76f20cc9809228a76b1fe449453b3810a4ec600a80648aab496c2aa8524a6b30e7c9ac53af898a156a9d6c4bb0a7d4eae2f2855a81ff041407f4531894616a429893a9913e22da927c6310eea493a9d3c193042d4e962a192d70f954e8e2d4924d119e191240bc6350946205c2d45247a48e23fa9d0c0fd00414e7e0a7813b08b14e762ea8dcca71303b40778dcd156d4e0644889230f9d4a1e34c84b280e34a1c038535f8d861e143fa87a2a65f4c742d352f38cfe484a96cc1350285493e322924f0b554b0e07e80d491834e2451043d787ae2302941c7df2505197e009865ea5571ea43e452718d1e12ca92cd2590f35498636184e6a4b31714270523f8d861f7c3d252378a2e14f2916c8a50a79247e38a843b0f99246e0d0837e923313142844917807e17a207fc0ff004116de2cd85b6921f05cc979490d8fa64cba32ec1030cb9240613d92368feb17f43fa48fd8c764982479c78b25b123ae31c925891d317cc91648e7868e4e020c0c689030121c6130887091bb05c49af48d9839648fa46bc1752585232e0e99270910705cc955419782e2065a188c17506210c360ba830c861305d4184419b82e2066a0cfc171033d06660b88198845305cc114422582e60892115c1730455089e0b98226845b05cc11644a9892e12a2255c497095516b62cc85ac82ff05bc0bf418582de06122d5c5990b55169e2cc85a6830705bc0c1417d82de05f2424c8831091223e46b888e9013235c40448c39232230a464c9191201221e48c888690df246443748259232) (ReplayFast.packedGroup 6 0x44ac869944322ce50d6a1a8a92a8872a2ca07c1591641434e37d90d326121f4c3c39450a61333345438b1d0c7f1ea431f50d38f0e158c3e9879f21a6242c307889b0a6d45a6a2e8a90a257158c20b838b1672163481087d32255459e31a8537275216aa895cca7196a51546565021882e0e2c810912b15ee0564530512b8f0a513a81fc60f16654086a1f8af2967332dc64987d328c115162b183c101d604c42d0801f0c7205b42268483090a105c1dd944726d2035c2e884b9099613142a293510c5e1e9c3d593770c82085c15b90210f7248cc34a8b39207e3b2c3ec87d3196d40fea33903e96732ce481f87d928d617b43c590b98c62507281fcc75190e322c5288c7d0bfa510a59ccecb0fb21f4c66e8d1b17f23424689830508122ce2810c483090a105c1c587c304e61db44109021207e42e42fb87df21a71e1c98650b98bee1f7c927943aa07f40fc848caf702ba298281fc273212240fc66d86310bda1e2c3ec941ca07f0c14204903ea1232b0c0ae8a2ca07f453486b874f228940868108cdd196e40fc5fc50218fa6408281fc409060a3f1c86b8257228d40863c29021192632945e086c30812472a810d3091f971e7c91485f1152120863c98ae71916314431f8a508f271f643bd85f728d91dee529815d15d11906346940e8c7f1f4c9db430d861a37a2261c7d528c50c363ef85f728b505b6241848507820eeca23936901ae118c0df80eb002e006c00f80c50262032c31f87ab0f5a09142308145029e19043dc8643207e198435080ab0a76515c810816d061a4c14261877b10421e4c7cd80c11f4e153c39e8fac8f271a140df802d030620a497d8fcb211641e43af80bd0ef239dc3c98211214d3f2e20a8fa5848e0212410cfa5214641f4343825508291dee0df877b1f961a1c410914121fa1d7c124817f10524bec3bc80bd0f263acc10891b29f973fa41e98fca8ef71a143bd83d328fa208612784148ef71a1441090d71f6e1d7c016877b030520864108e090e9e1cf47f686ab1fe138260b98249030120863bd875f0182450c2a7947a8ef720a497d86850fa61de2261c1bf22ce130c1e9910701821cf4a3f44c3a15a42147d790b904aa1a2420a430d8fa631820b6c483090a0f04231816d21a6475c895948122d105b61c581bf21221d7ca418e09221242bc7fa82490d0e05fc41188292626208497d830d02da1dec3bc878701e202f42f981111d7e20440fc80651176416c2688499006e130aa41d4791f863ec4a40c3d305ca2ff2a3cc687082a50e61278255210d4246873914d21223f541258687082b05fc9468414a04351e4765d02128723b2c8a65439865e0ccc7fa5021a04250e48eb5479a8f2459ca40910706563f02a40c7530e7a51fc195901f0a9e4032a3fd1c10a9e474a8b3d0e50e9e1cf48b086ab22cd51e6a3c832f068a51f67d9874f0e7a3f3c3558fd0a8f351e486b874f228a1aaca3dc73d229151e61998fb701823fac2a7873d1fe1515e1e080eb00361214241863f0f56511c3d682450c821bec3d3945728e61f7c20b838b0bee1e143e48923124a231c47d879f0eea059c51e858b0e2a0b943ab54738bee105c3e9878528e3059c527863128b3162ca0e545787760f0431f87a7082e51f431885ed0fb2059c2c58a6128471e2ca0ed41d0c8940fe33a87070109190e34b94728c831f0c3c0869b04e6021231fc3c101d604c406585a10036005c1dd944728d2120c242841726d2035c1c587bd0f7e1db437d869309d61e04335866f037a516431785150a4a515ca11947128f251ec32186410c7e51f42d588b7113e14dc6688cad18760c1484690dd04ee40faa3ec167152551ee66e8a95196e346c68985f301e20c1431a85ab116221643c5835aa8f30f0407583bb01ae511c06593690fa6508aa3bca5f02b22bd2a3acb0302b229b2a39c271032151c63df87bd0d261e0433794590fa6294c0b38c8aa8df2b9ca24c15914a1508e2d084850f7e04c4a34801b0f7a1a4c3c0866f0c5e14943b094590eda120c20b838b284651246308c5d0f0a5142a24c7bf28d218bc3de86930f021d843b69448a8db519c3c3946328d7293c0ae8ae4a8cf290c0ae8ad8a89351a4230814f0aa617a42f5944928ce51ac6445449990e31f464587852891508e2d0813128d2006ca119452a8d318ec2305423a8b21ef43b684170c5e1494230814f0aa617a42f59469284651ac65b8c43060a0b94873546b8c6216ac92688cf0c8a059c2c08a8aa8d35184a33c16728cb1e143cf89091086518c9b88a5ca8c718c459954618f0a1e7c48488591086517c599860f0f91517e5488cb301e248baa2ec159164d516e0b3816113fa162c92754598c6e1934317852528af15246e68460a8a71efc37d81310b42514c66d8a6f0be6059c66e86372492193431786070ac614546688ccb28ab18d429854538f7a1db420b878528a2324453585ff2452244c32d93db28a6059c66c5453a492181c0298cc6a8a317c4a27cb330f3e183c9845447878204d4075801b019e511c24284451afd50aea158a52a89b17c4a25c775289318d45995447878203ac0678135288b1ebc1ff54438d86205aa20c4a30b5150fe0ac8a5ca87b0be417b9268a87729740ae8af29c0f1e7c3f4c7e90c8937a66f48a0102c22a526f4c16702b22caa6f2c767242935fe3d78d7e844b))) (q (ReplayFast.packedGroup 6 0x3263c58a60809f013c2e2878b0ac632c46538c95196a1ea438980c90f9632b431a8517102e1d0429840c98ac62494455853d0a2e32b2027c793009e32c46538c9515ee32d425d87a90e2603bc2cc9380809f459c1f6804f1912345c0648cda87db31dc6658d0501930c143d490d2809f16640278c61190a1ea438984bb2701013e2cc85cb164a335c4ef89dd025a0c143d4835b10b6217c7358c8f10d6032432d87eb111e248c3bb877107da4f6c0a484bd097e1f3c371806f009e197a2e5c563097622f42e5885511560d6c1828713246e33423c9ca9314a629845378a8f150616648b38305097629741ad44d58f0a13543c98c49122a2924532877518bb1f4c9c64a5d90aa22f248ac7d30d861e8c484884326e21f343898a688f27293c52e89fd14fe03cc3c944d58f0a135448a8caf19461c4c3e986c30f9a2c5698087a2922b03c448a8c73198e1f4ca214915922a31743e986c3284a1e8a48ac0f10f271f4c36187a312122164421922f0f9a1c4c66944d58f0a2c5462444d38b3216b426a811110221fe445d891509a5135626a84dd0f25323e2cc885b10be493432d85ad022213544474b1581e219342b180d70fa6323c58a87130f9a248c46388151cd64d64088835f0d7a01340c98c59042d2c566388cc5162a1dd48954c8f8fa6166436187a30fea24244858843117649343e484d50c1e16a2624c7d31892242442187c90f9a1ea43898c8e98931e7c3d187750d8631223c9c8bb12121e821c0c30d02da113424284170782511c06b83bb07160e043c9931d0f0a50849da943aa8a3057452e53b5a8421f7c9da944f13fa4dc407989231cd648baa27c0f1288748bc735892326e14ed6a1093b514d550862fb93d98eea130a9dac7df0bee4ed449187c90f4e1ef40ae876d09862c029dac5f7118e1e7c3ba93a782ba2c0298ed09121b6335c66d8a6f0e2615cc3ec85f30c621e2c986c7cd109e191286dd167060a1e2c3d490db06b5459e07980f11401436e73589230fb21f223c9c38b0f2632dc66e8a951a320c143d4878b01e2434e389835b285e1f3a3c9c0d707161e143c9876d200a434c30787d30f3e2ccc4848cd910b2517a869d0050fa61e1498650058be217fc5484c4b8c6a16aa410c50109de17a23c9d36918b21542357c6af0d5a17a22a8c7d31d950e06186816d089a120c24284170782511c06b83bb07161e4c3b687bd0f4e3164075801f104215446418c8b15ce321c6288a510e261f4c3c280f3106616642f893d9124612ec4638e6b18ea0e049d3835e8aa30f040b684850776035ca23844d07161e4c3b687bd0f4e1542410c3c10776035c20b844d071601348108551a8e61dea186c16d089a120c242841707820eeca23936901ae0e2c075801718b20c340268211189615443de87a710424014810877b07160eec1e080d7288e105c2269369090a08442418821200a0134a39902199162b9c6438c5114a21f4c3c280f30be21f249da8110a00b3b2c3ec8de90eea45a2410c7931d961f64a3b8821060a51d2410d1610e9e43922a8c3c101d6005c1868c4b02da1134a2380d707760e2c3b685510f2720843c987a918bd312e924860700c92ce62bd88188c7f1c0493a45f9952617e468d4551878203ac00b830d00ca13142428c590196168400d816d010a401434987810ec24e0c2f583c101d6005c1868065019616840b6848502623164262801b010a401434987810ec24e0c30386390f7218bc28a94470df61db422683bb01ae2ce46f48c4b0c7e51d48b485510e9a459a802c483090a1efc13994210c520afc2b04b398b421ee434987810ec24e0c3038b38861b0f0424280eb0262316406585a10c7205b422684830776511c06b830d0586085c35e8641200a1ef431787810a92154c3b0864d204217a2802c3c1090a03ac62c848302da0c3416182170c821af415e82c90196168400f8639089a0eeca23936901ae118c0df86290f561eb49bb878117aa132c35684b50ab217a42b185eb21a6436c80291ff2612128c527815915c94c265708159149547fe524815915bd40168ff91b928f2401286dc7d32855434e76587d3286a436c8698a6ea1b7434c5308a8b15060c142518819017a436a869c15916422c6c029881898b3190c3df87c30f56151634d8780861b0f04075816d089a120c24283bb288e035c1c5830d0c9a151410b82c50aba18a43de876d18b237a43e994530aa217dc2f891688aa312143de876d082e0e2c62594608a8b120c18683c1090a193407581310b42007c31c816d089a0eeca2380d70d7a07ec32085450f7a1efc317878109d64c1433582cf0da2154428590218bd62ce66f4838b090a1ef43b68c59167218fa62cc79328dd2ce624287bd0eda105c1c58c4b167245a45d48635189f4c742d54c4b8fbe516a31fc4170716312c31f87df20421e1ca3193088c7f2ce46678b1f0c7e2a22625c79318f9151631493770e3e1572186c3c101d604c42d0801f0c7205b42418485061a1c7c2a382c50c5e085c3209376861b158c1e080eb0196168431c816d089a12141dd944701ae15142b085150c521ef43df876d0df61a4c3c087610bd217ac18690d3189e459c5708c4b18b218fc5254c4f98ba293c627863f15c944ae3d493b6a1a732248b38c7e861b434c31e830ca1a712143df86fb0f7a1db42b184170716) (q (ReplayFast.packedGroup 6 0x21c0508c830e361f3c49189251cd6212c5ec835a85b30f0452883bb18a203c464587870bfe269c027838b14fe105c242848302b22b9c223844d025e317c60381430f52035c07382d9004204046e680a119061c6c3e78923102a044405e87d322110b66041807717620b6410f907894ff0f0452889df02b22b9a4efc9a71227488c2d6812f02022cd40a945cb80e602aa1a5c57f1495022e2238490809f0f04045834b0b96294c1f683bb1486294402792d9148a22f44f7842f14a61e1c52987df149e18c4525857f10bf1ea4a0e45cb8696022c02783c102ce22f4a3744d5a8521ef2261c5d50bca143a1a5c85f0696172c1c584d50782022c1f684c290bf0d2c2e5863109aa1dd41e0808b07da013c1dd838b13be2c943e887850f3e244c46a8645175229fc42f88bd086e27c25d4c57f14cd2c964ef8b250696172c26a87750782022c1f6804f07760e2c45e849105ee1f7c59e8a7f0f26217a59ec16113e52c964ef8483090a105c1a585cb09aa1dd41e0808b07da013c1dd838b09861e1442f87df0f3e29fc484881b10b2210c3e687c90e1618643d388bd0f7e11844f984eb01e605241af808703260b3a53fc7850eea4e3242fc78514aa1f54987485b8cde1e02261c77501b61e1426145cb89aa0d2c02783c107764b6445e943b0faa172a42bc0f30cb74dc4a17942c8b5b04dc07e815089ab0f0402788bd011637a2269c30516090d2e045804f07820d2c45e8de88697013c45e808b06960f048b4434b809e4b643ba8a7f01b62c941dd808b07820fb459e804f028618b4098831909a61efc275947701b60c141a58f4c89a70e2c3e884d286970e2c3c380db0eea03c418283811ebe06fc1e8922f09aa216c42f88591ea6215c926865b12120d2c62585ad27b62ea433f80251c12312644684a8967b0f040459474964b013c45e4b13826e4b0a53fc3c101161dd44ef8a6d0776297c3c3804f071622f44ff853110b224243e98fca94bb10bc0798531025a217c3f5814893bf013c96c494185061f3a49fc54f0b2522e628b854090ab04049d048338af6145c25d92a68cbf0c142178b3d0a6113560ff84831e7e3dd41958f60894f17c42fd8a7e894b1e1c62e40d9814a054a045c04f078222f445c84d50be2022c06c87e502861934325862d0ac61efc3de86fb0eda1fe48ff40d9917a4c22045c3c1009e215445c84d50f0e22f41c587750116036c07880d90be21f94325838102b22c4a06cc8550782013c45c84d5011603c406d88330eea17c462588b110b250b2045c833117a1dd42f885990f0e1f940a1864d0c9604ac31685630f7e1ef437d86930f021d744ef89f7127e250453e80f3085e18d4917885b10be216444d924d0fd6223c48485390a6e312c0a48ba9094e129428c851b01b2022c352865e93bf19342b187750be21fe44fc80f3085e48bc42c89090d862ea2419c5f1117a4b641c587e502861934325862d0ac61efc3de86fb0eda20cc4ef8a650ff2299a4efc5f10f0e036c078815907022bea419cadb02b2291226ac3c1009e22f426a89fd25b2215445c80f116022b94a168e6b12461f4c9b844d58782135402792d9078220cc0ac8a6a9067215421780f311721e1c1c5830506b639ac49187a90fa620ca45cc8b90782013c45e943493bb1f9432648b987820eec0278855117222f4a1548b9917a22e248ac131028522e696c87e52492050c326864b0bd618b409885630f7e1ef418c86fb0d261db425a88b915061fe454548b981b6245466888b91995245606d83051ec6503c2518159163521561dd88550782298402788bd02b22bda42ac3bb009e22f442a8af307760f04a1f48bd825e050a42ac3c10776215456c8159148521563ba85f1009e0f041dd87e502861934325862d0ac61efc37d885501b605645778af1117318d425193fd1895215652c8a5b0ff318d425193fe89ab056452744bd8492095c12a90a882db093c1289102820f032c083404f8782013c26a816d0fca12f424847938f2610fc21a8aea8f272b1c21b8c0a8ef710ec218843d15911dde3e9871523e91dc6361890c89af135c64a8435182d135e21d8c23085e2b5a26ac12f286105b61e0816d097b0be4042830d803603aa0b6c04f0782511c1dd838b09221f440b6830d0ef6424425e84bf94de057458244bd8862436a186cc8b196e337418291671d1105b61e0804f09221f44a2380d707760e2c0b684bd09a612fc26a946f0eea30fc2169371285e135a0b6c3bb288e035c1e0838b0bee1ddc3b8879302da51942fb878502ba0c320b6c78502d91e4e2fb878728c6172a3bbd4670eee29140ae8ada8eef1e142fb87a9086251c23b8c5f707161dd43c285cb28a20c322e5c5cb274e29aa2e5d3710862248ca278e6b13fa14c6079942c897f035c26984d501ae12f43c290050f5212fc4918927118e39ac3f587a30d7a10c426b8ae7204203cc096804d06be05240c980870596085c03b82652432090a26bc77528bd1356659877518a1134e25e8785200a1e7c48488430f5212fe3e49371086e0c3225ec785200a324c5368cd918be2c0c3ba903f276d0fb62fb90048703166426988b11172493445d87f91216044426b87a0861b2b6457a93d915e505b66228c9327b23242027c16d089a120c242841707820eeca2380d707160c341c092490c9a17ac30384d5009d) (ReplayFast.packedGroup 6 0x17fca1293589abf358c6cc8da304aa357a6ccc24b295d358e6e28d63049e3662428c07710a211142754dd7802a02126bed4ad1afa095412d8dd69afb358c12c8d7ca98b1a5498254c38bc2173c09354c19b02383412a8ddea97f35c46fc82551b9152f622e81a1070952ee6ba94b99b5a093c6fe54b78c7218dc2c954b58fb21f4c6214e17852a385aa59c71b19e552c6200949f80ee2142465c171119511fe23f949ea95f09246b654ad9c0a371412b8d6ca95718dc3f354a98d6206daa53c69104120632a4dc1fd293552963fe882a9af319a43844d39841e0c0223fc47f1a72075c6bc447f83b211faa51c50500cd5286224848a836319b40d88020a93f358c69381df1ba5527601e8039059d362658684a3160d35a621b8c8c9ab7356c6e08d630386361a6adcd691ab607546c44d69839207046b4549b8d6200f40dd54998dc208a268fc63b1b2610fc21a8af888ff079468f4309861211fc0c252bba576104aa4bc6b5036d37ce02181b49b2710a46c94d219a42361c69381c51ac5348669081c10396347a690cd2103ae356a568c71315a1376e0488c289b6b10ac21e8c0c9b2718ec20f842b1591362e6b68dc50382362a6c7cdf31b1e36d46e081c303b6364a6c7cdf3037e358c6b481c903c2356c6c78d1e9b6b06fc0e081d503ae36246c78d2c9b2706fc6f98d871a4e363e01e86b10371353e6a78d8f1ab607646c94d8f839a07046bc4d4f9ac6374c0e38d869a8718e45a3c7150e262d1a149c43f08762a72143c2871a860a746da428785260a446a74285a6ba51f2058c2851b1e0a1c0584d8f9b1e3722142cd4f1c2e0a146ed54958ce600821ebc3d507ad524e343875f0ef152462158425083e2baaa47c22f0805523621e843115f1522e31d8c19086e2b2a6a2c03328e502c613a829d053235140588d869b1f09d414482831a9602c46c754898d6a06e2a43c35303315216148806f0451520e019819ca90318e431d807328d551fe3718228a8fb00d414d9472a8f700f40105479968610dc54c54758d5618e43748720a8e71aa40cd547180e602a2a36c0350d4e066aa35c0390151519ea328aab02ce27a2a32c16102b2285aa30c3d31679517635a92e8816318e431d807d008602c26f9d45d1be637040ec8d68a8bf0ce419e8ff2a8bb51746e981dd1ac551760ea81e31af117262e481dd03b63b0a2e4cffb03ce394a1accffb067e47aa1abc3590b920d5aa2dc1d903be3a0aa2bc113020d51560129212a8a713e49594f5da8a63d741a18fc4a8a70cb41958f3a8a7f12ec2b6853ea8a31e143e987c69edf51447b78fdb066244caa28d4511eca0cf47e65451864a0c9c7a04cfb8afe33eaa27c5690ade33fa67dc5730b0a33ea3fcc4ff0d1e12d2066c5ef0ff101ee066807b004121de3d48876a7cb040c22581548a7b15cc38994470f8e17042e2864527ca14f2a23c925124e22ac46a853d0b7e1912a21c71310661e2c9ef543f80ee0912a1dc68f286b13fc2595189a31243bc3a2918684cf1bbc34b82670e1150c636286c316fd5086a10838f07222862a10ca5307362d7aa07c3a907260eac5045401a8022a541c88cb6a8030e4c1d58a5e966b1e1459a53ff85ea1c8a9fec0e90b714f669ec8fdd1f26073c72b53d9a7b2070c0ed8e6ca7b33a9c0e29048a76f23ec46953b589a21b42772cfc9028e3b929d3c6950d321f0a7e5c6c316a9398e73181d9039a07947234e639f96077c0e38e629f973f2c72553a1a742429c7f6824922014e869d0824b04aa3ea29d0cfbb049e41fa9c6c0cf06414e0608580589f3b3f241e88f9ca63b071c0bf530f8516089a1aec5f706b94c26864824f202d4b0e0e381cd1f6d4aae4f386c3139d48be83d8fb9049e43ea8ffd1ff0b0a15fc4e651ff939e15bc4ed5169a30e463c3a09188a2cf459c1ee83cf214d459e8d383d321652cf6a3a8167167944ae32086d2a1b7013c1e350d385b20f1a7e0c42f085a2b127d7cfaf203609347e0509185521c623f4c7e90f4540fe603821f18bd408681a83552215401602d80209f97074c7c44f6384020622269cae909a62bda7b0cc8b19ba0c1465b4f4d9e9a0e7c1c98a2e9e9b28c41d58bfa9a2f05845824caf995e32c47e983411e7132c619f833d1ecd32be89d8f5d06923f12651c697031524de300935086971ab43c840c98f0a032216cccb1090a1f4465182d90782345c52985f7195e27bc1dd8a43126e3d345229371124e23541a54f4d8b5a04ec3d784011db2054c03e8101004132c61e08d1714a6328c16c83bb14860e2c3ef85f719620d2e1a5863314950d2e1a586449d1317544784d179946059c16c4d058f0a4aaa66bc7a7082e1f22669c6330c89331e3da862e998b18cc2bf8644996b028404d802099631e1c46688d11086231c9b8879f280229121aec7df0afe381a0bac17102ea0d72657cca302c20b62651c04f191f18049244c738c2a14f262ec1550c5617942b04bd9a4661efa5d4c2eb17612cd63cf93010f8d2c9625b81bc94ff148401049df8dda14924a0c6690da10b661e083bb18a2322c02782d914a203c43c385ff0716056457389df088e11340978417090a120c62f8c070286035c07387a914fe02f4088881110b2210c4a0835e94ff29440ac8ae713be105c0788787134e29fc010808300ee2ec410f87d3210d29fe3d481011b9a))))) (q (q (q (ReplayFast.packedGroup 6 0x45c484c83d3226d388e6ea8e230e7238aa920c1352481559e7908ee9049e3be2847d08f216a45541e991a8a11f559c85483cf211d559e1ee83d1228d559684c87972199558e24e859d0bd155863808756aabf0c3c3458d78a7bb17549ee4faf9f5e557c12b82492199557e89282512109557607a80d4aab717342ed8122a70b174c9c2555981f2012aaabc5d90b3e0c7c1c254f581f653d40935555a1fa441c2d28f56a68317449a050f9a1f211cc23e9108a1f343e423b9176aaa743cc876852d21dd5546aa8847308da11f487d5551aaa243ac23b916aaaa311bc23490e8aa9f1324025554d8856107c56d554b8a22142caa4c68f2609551e302870caa8b00e4033554381d2278c4135541934e209aa9fc60b0242048c03083c2aa7b430c8af83d323854c5e2f89316aa77057c0b58ae6aa7304d42279516aa6f182c9fe80e909f20482a9ad5030f52101c1829533924221ac1f4533b8b22192245fc5990c6a22fa916c7130f3a1d642df922d11e91e763c2933a8b831e742e087a4aa6315ec3618818aa5f2424a96c8432a0554ae3c295298e26549e3e69525a5ae22e2997c6350be24cbaa91c7750be20bb43629323a6464fca997c6c309464cbc3d24b2f8f0e2cbc2985521813a3a624acc9590041231607c805d0241223e11c822f01091c369fe84990efe12ca24cc0e90b7505d63c285f10f3e1dbc0ba835f09320d6a352c453115912663c285990be218d444787a30f3e126435280370cf61ea4362819b1062230c37e870d0a3223141f188beaa3b15eca8e485b8cc6216aa8fc77514a14f563c287a90e264f52a8ec635094617fc94a86c312162444926926f0b52042c273551b8c0e163432455198bfe036ca2555178f5e490c2008239010954562ea8648aa27040c22a9222aa231c4c2b48756aa1f057c4f553038ebe4c0c0cd548d8c6a5102065c10101960082941c6c50d86283a933c15f02d627fa8c4d2672311197e096865e967317bc59c45f58bea4a0a927c5f7249d20662f78818902f17bc40b548b884a52326dac43f1b69347e68f948aa89f15cca27545b83ba516a48fc78b123d517e07e814ea63b19fc98e43418682517a658c325196105b6124816c8bf30fb42fc47938ef61e4a9acc5ff26b1202e24c880a91d30e4447455038fae540aa63c631298d0f9e34c83e6aa1b07d4a034d1f84ea347aa85c6ab061d515e01d9456894f17fc253418182de06024b8c26312e14a2e131928aaa1303dc76c55078c0216e2a82c609249148c63019230aa071ea420f8a7eaa031c4c63987ca94ff1e143e4455f8abe15742668a7ea513166c94454ff8b361556317807f0aa953f609d814e8a7b1ea429e54fb8ce219cc336866729ad53e6a1487c0a037406ca7c833b068a3f7aa7cd171239e0cfc7f754f58ba60e12a70c4450915406e8cd901b066e473aa66c66d0cce1b4aa61c60111e13b7638989829cb73b7472d81d303be3e5a810d187222e072483347efa9ee1f94a7094f70fca1f443f781612041480e31c94e6a043126c9fe89e713c617c43c286730cce1e044d387c10eea1e9c3d789bd086e1f2449188c70f364fcc35e92ab12ee387603094f4995f480488b873324051fbe65794f70fca1fbc3dd849b27fa19b433383c1077a12143698161003219b40dd8673003e0c744f389e3134e25dc4d887750d8a0bbc81090e4995f53dc3f287bb0f6e126c9fe86730c86387406b814324ee058406b89e713c6269c3ba8caf28be0cb48ba4e1d8c86127c339859d003e3874a73862f063e05040b089e713c6269c3ba8caf1ee20c947a24e1da96e058431c89e713c6269c4ed87750aee38723f7d4f70f6e127c2ce84890fde047c0a094c30c5d1fbea7b848709121bec24d93fd0fca1f440b087ee9cdb1c8c2b047ef85ae126c24e866d0cce05144f389e30f0a17c473687ef00c21b4c4bb85090d8a158c3ad88f9118e1e8c1d489a68fdf013416b849f0ce2127400e866d0032019c4e792ab05ee1fbc0538723299939b6338801d0cda00640a285d30baa182c03381f505ee0e1c05387231cd953de24d94f726724ff4a7c418d84020632a7cc6710ce6007c33686670f02391418f8c5929ae3b2c0b089a6a9ef19cc00f866729c224dc3c080eb09a953860b08159129d41b638980911e65404e31687be9dbb3b7483681c52025533e33886730cda199c4f389b1134e26f4a6b865a86bb18cc1ae4e6d932e279c4d889a7299e0e4c38a8f14998f126c24f859d198e23c246cce6329c223647c981d71cd953d624d849d0c16143aa79c4c324a153c61378492a9df15f406654ed90a21242a75d43f04e553a63d787bea9cf127c2ce94e5826a1ebc31753fd8c0a4ff2a71c49f0b3a04bc31752cf8aca4b3aa70ce631d163eec0e29034a9af1f64a6b54df828218baa6ec7bf29b70ffca6cc8510805535e33a87d313cd45268a494d71fc20cac8b954d7864a0c8c7f851499fa244e419b9148a9ab064417c818ea9a7111424854d185b64202a67c49f093a021c04a94cd8ac2276aa65c15912d94b4603b92d08fdf15bc9a687ef0eb55326290855aa98f17b432246199f7643c419b910087cf16d425a43e587ce18641f254af8d561bc433a54ad8c7218dc31d8ac117e202545d04da3909e4dc25f0c6390c6e2f845f8857117c92f862ba858717c136660ac8a2a9ac7) (q (ReplayFast.packedGroup 6 0x37ae31f87af026a166c2458417088a37860ac8d9fab9a28fc2c18dc1011e43bc3178efd0a92583a31fcde10c7e0eec1c5960c8c7f04ac6f081451b3e427431f91a1090e582c8c0463fa13a497c2d992eb0efe18fca6a8deaa13b0b5cad982f905ee3664ada81590e0228fc2c187850e2a37c69f895609bd744f48bb8fe50656512231fc7bb090e0dfc6f595b305f207dcaf28d990b2e18fcaf14deb9bd61c046cc82f92c1937ae0a2917f2b8e0a8cada4de182b2580ca008a512c1229b26cfc4932bc204ac073814509161124a5680831b3e1f043d587ad063e091484e4d9f8256122c0a295e1089252b4041841701ce497c2d992eb0efe1df43da8df108f2378404180e7028209946cf4de182b2253cae68a3f0042160c48686bd0d865754af14d9fab8e462c6f58d9f28c237828c5c59b0c5e331c01080ff034e0e143c7867524b6147c2c985832aa61ccc8c54df18106039c2cd82732bae050433886f9004203fc31785df0c720e142c98583034e56cc6f854ad9b321c04a569615224952b62cd92930f6a35360429357277a01cc31c8d5f295a164c2c18d4cabc35784249560181020912af0c6432c01427684e815914a257348728323220d42768ba95e12139585e2649288ac2b0564ae6560182561eecb0a87070df6039c24584170106585cad99600ac2f105caed81450fde2cf4ad387a914fe23c449084a11136160c29a55db863e0dcc33586732bb5585624980e726aa0c7c95487b70f7651242cd8d672779584e12a901cac234b8c2cd814109d6357c9d0862f28621bb42db560faa562a32095d2d9025557fe21f843d18294b7e18992de8a6b14d43068538825704ac1c595ff2c1b58040a2960b886e2cf2affc38b05b20eecb01960914da57fc64956098f0a1ea453f8923118e39ac3cf85310bfe297ab03c84314fd0b9e62f8bcf16d61c040bc82e71f79580e21b843d192558060a28b3d28ca1ea43628a7f26021702a7fc2cd29fe0b2aafec14528ee215c59e55f98b2e1b648c455f7810a4d5c90d87b51f5d3dbe196837787a6317a095cf6f028604cc098862d0c56188409581452b6657d43df87c1253a1dfc042847906ee098417a84872b6a3d768b5912f28c242521bbd5b306ee294450b8f5d05de43a21bbd5b3028a580c139848b082e1124aeb87270cd219c436980ff2312164c2cb84c525120ddc2b055f5abea09bcafb4f6fabf2050c09981310c5a021417c848b082e1f043bf929d1ede500422495fd02b2253cae68a3f24a6569c2c1890d034e16e435e821b00be4aca7b7c14302620514afc862d0266021417c87c1253a1dfc24584171ede0994ae3960114a229b43d48a7f1246231c2e087451eaa5816874832d21a958060a296012c0757fca3b5601826604acb0086550936494c07f81a700be0e14aa783778f06021c1bb56018b2e12cc8c485b903e2174c2ea83849edf050c09881452bf218b4099808505f21f0494e877f091609ccafe846128ee0adc10a8213287657fc32a8a510b2e160c7b755ff828a17fc2528b3cabfb0be40a181330262575c33892532b4e069c2dc9435842a50d410955fb843a084c3589234abf357d417c95f7ab92124aafac14302660212ae4c7bb2b5b5724ad655f385ca24325bec6c516f957c698092949f971b147e5527189ee49c2af7c0cf07fd57b617b848aa51b4a340c055eb8a9218baaf4ca372a3628eaaf3c2f90925577e2cb95deabcb07d40fb93d6abc72a041d58c74abc32cf41e9913aabbf160c8c655dd85ea5282aedc0210426085402f86d0abb3174c2ea8382abaf122c13984490489569e2ea85d32b4e0e12aeac4c900be143aae9c03900c5062e34d826b031557468c88fdf03be3aa2ae7c2ef16b956cead98a510752285aa00d4012b8a29428ccd0f323221ce48cc53f98d324c121bbc5ff01de1e7c9fc814886eb0ddc1ba85e8ab9b0b9451f55cb8b9e18baae4c6930d2a16f2ae3ce2b167957161cf8c50ab8717c42fd8d06ab834d5c20145678a2e159c38d94470f9956fe2648510ab7b159c669481b90360522a04c6bd281156ee11a8400ab731eacadbc31f1d9556d621b843f184156ce1d583b316b9564e94f9592ab6342bc84382551f6156be2668560ab5b4a7c25985bcab5718e42629288ab530eaca8c55a7834e0082ad2c0a300414df69be821cab47087c85755a182f23fd2acfc43528394a862e992a0a6fb4df40325565aaca4312acec4371a09566e2c0941c819704bc911815300e6032a9ebc50f27ae14329fbc78727ed56660fa9597807a019aacac55d0ac213142cb5593a56616f2a05cc4b262e0ce4a0555918f0a210ca0653d1886e1e143d4877527a21f22597c393165d563e1de81350f5e110c936958d8802562e03b8261010956263028498ab0f1dd42d545b78c0616daac2d21526ce199433787090f81560e37d876d0f81560603588d928c955fe9ee8126aafb0e941d88a48aaf71c049f8875aa65f1dd499755798e2e22e2abbc6070b1a20729a5d34b0f45523e09a87af291d4fc647a88f71086226c3e4860f27e155d618f8388aae71e3c265926aaae3039c010556f826a113c921541197aa181c2c684c52822144237fc6ff0dfa230a450c5830e0214e43ad88a111fd55b636193fb8bf618d4251877527f54f5628b84bb27a955ae0758142aad33ef40b690809c57) (ReplayFast.packedGroup 6 0x3a441e870d0936231492955198be22ccaa7fc0731be153863058066a24303d40104f3784d63d8a6f8c039014d22861c3837f0f1a0c7a3adc0e90782047c0309546825704ac3ad81590fca4924303937d0c9a173431b859111424a0c36c806b1dbe37c40598f37017a153c89092110e2a28dc15882f523da4f1421b8a649be347f402a8a1491431f9432685632492181c02794cb213a123c16b82f7082e228451b8a230e2a1e143808df091431b0ca688635094622844868a1aa9a3243451e54cb809e579a45ac4a30af61b0c2f8812d0f5229fc4908923124a249c45f937311f61fac28a84e109ce12e42e388b5029152c627c84f727d60872a50c6c5251547f636191fca89304340879530a86b128c535537da74e12d284ec7e509251d6e09583ed0eb60e2c027909d142e448c3628a6d25171e143d4843712392c563c28b1510ed49d63458650a13b04ac3ad909d22474b644a690daa13b04ac3ad838b07da1e1484e8cd92a32317a84ec785009e0e2c3d4843714fe248c46387a30d8a2e34a8c8b5c9297198c33486d28eb7252c0ac92750eb64274536475ba4ea05640958a9112960b5c1f6812d0f5210dc53f8921124a493445f88fb224628fc17b82f5142e28ac36285830e021d6a891c63505ae1c542c19123282549d60ac878502562a444a582d707da160c93a82f705ea285c51586c50e024d2a93ac785147e1c5421f87cd1246231ca8f879ea13b2a342219400951b1ebc09a958c929b1ebc09a84432bde55aa4a5c12b07da0564548894b213a25343c285830c6a166409687a9086e29fc4908923124a249c92688bf11f61fac28a8517151a528452f80f30292224404380b709721584385875922471d5c3cb85290b4d42763c28583147e57340478715087e24343e686bd0d8a249450b880710963bf6150819327de086a4a5c1590b0604ac54883ed1dfa252c4a6d4e114d9252e13a8785129a252c09687a9086e29fc4908923117e231c28c87a30f3e1b1435f86c10ede285c46f883902ea297c0cc8449034241120bac4370f5229fc4918e6b118e249c49080f302e93bf651f95cd011e1c5487790f5127e3bf238cc5050db10b6e5fa8cd9187e1c54380821f05b61c627aec77519b2378632d8cb28e33448c38c90809b33321c5c686c51ef1359e6038bb118be087c38094d092e301cc053412b991e04aa0c3c49b29ce173c478412b82561db40c38971026a1ebc72284872b1925c60c3812b0eda05144b887c30f82122424387ab0f5a50a496880e7063e4274ae38f5d0e0256d417a8d9892e3061c095876d2b5a039ca1a897109120eec3de92e32b7251224b8c18704de061c84e8d99255225c4243928b1fca427c127917692e304ac3b681452b5a039c95487ef26aa0c7c0c3909d0b36123c1bf87b712e23d74ada81ad289200846b3921a830f04ac3b681871bc204d43d78e450f821214869d517296137860c390d31bc204ac3b687c10f561f0ca1480e7063e1eb40c3848507764df404194cb25a6063c47886610cce48c434885d30baa55c41c481ad2b6a1c8c93a54cb81061f043d5942901ce0c7c3d68273287e1fbc07f9571035a0e242e9878f11e24ddc918868f2b014df66cc818926ae1c0484782e69bc3061c6f090d3abfa434a6f0c12b0eda061c1dd92e32892378424283611d953786095876d2b5a061c1dd87ef28923784a7c80832ae203fc38284910f6e4df40d694cb071153e63c7878d2465532e0d680e7063e19ac0a084eb059a53fc31c8720a6fb0eec1c581452b6a2cf4a3287850f5204b43628a7f1246249c46387eb0f46170c2ff8149011e28fa93ac597286247848f4873f22153786ad692e301ce36649aa95e32b6d367e3c295e114fd061e095876d0b36122c20b8187026a4b6493687af088a039ca0087850f8221446cf8643080617fc6a68303063a020c339957124ea1e8c35e86c51bc2519293ac0ef028a242442c835b28ed37869be805f0439061e245841702561db40a294f901ae039c93a80831bc2575c3e087ab063e0994ad995db0106532cab880ff030d56cead9818f246257e20c3c187034e4ddc3c78384abb7500423087ef2ae2576c5288a6d10ae297aaedc1a30f0a05142ff95db04361af43d1890910862cf49b89476abb703bc026949d02221c2c40888430f99575e3218de182561db493a80831bc21f043d695d7286937866f09435abfa51226f0c12b0eda051424994f924ea1c1c3db808301ce122c20b859b08920504a659571286a56cc6f05435abb6569c0d3943511e1532ea65894ea9f357d4a7c52759b321c04af28191255248c434881590b2e49d454055e582561db424995c901ce3664380848b2bca1124a00960920362ea487956098f6e1fbc6eb859b00424d5c6af921aabcb1c042cd93571a9a1edc80d8ba92ad1090e3d68242abc71edcaaf9610abc31b1458a55c9ab9253e2095cc8f0255558636195f2a95b06d40db8047096d466e1a58820a32b028c025518b8c0216ec94395069bd713e4259463fa33643dc3a29194825704ac073863f1bd6462ca30c7af026a4604ac2936727e339143e0848504d210028c5cdeb0c7e0eeca9c8159142e573451f85830d8a10fc48651818f5e100c1ff8851090a1efa6f5c63f026a04ac07387af1bd6562c20184010886121c9b38e449bd718fc6f5926d2801))) (q (ReplayFast.packedGroup 6 0x2bcaa580830ac6164c17d93bd2a421e9c385933514fd1b3e0ba8001090e04ac1eb951f05f20bdcaff8a8d26d21fbc0f4860b00c249442ed85e10bca02bcaa585930a424ef403987ab0f5a15845ea87230986198498241e98962165c2c191d9234a45ec8a883230323321c2518c7482eb000424382d702560f5c07180d72a3e03ecac788a1032605d40c89251009a1b3c17a818903d22d7462f8bb10f0a1b1421b85832af507a644b86c5075207a441d89110b821dd466c8bf5086e05e47ec4897971a2dac2f8863527a11b3e095958f07ae038c000848701f62284a8f81750322494401e95b506b30bec041852a8323563c07180fb114206441c185d305b7565c09341918db250c4ac780e301f62284975831f0cca19cc3d5818f0f82389c0d695b50d9e0d648be417585ee07d4a0f81eb03ee56d425885970b0647648f0917b1d823fe48d284dd066e31d2000c12b07ae038c06b951f0916105c0008175009a0b6c3c2819100ba225c09a87af088a1b3c4bb808300ee5614201497781ae550c413944d13620e744bb4897825605d4a8f83d701ae000402682db03220174245814508c209d43f788270106062403982e7112e24064808c86912f1b141d488970a0a13fcaaf82ef2aa50b9e5b58b6301e632ba16dc175000204ac245841707ae035ca8f926d08922ea402e852b01060624367807300ee0b9c16d46cf96ba573c60386c50b06243216dc6cf0d8a0ea444b87852abe513416d48978c3202dc78846cf971a2dac5a588b30eea0b9410f908485cf1db43dd82db05ce17c431a85ab11621ea4b03452b81ae359caa195410be218d42d588b1249a210c48593f31a0a2daa0c8d4310db2225c2cb85830a5646ec8c38479139d05d60c8812b1752182c92885db0bc203e40ba87af29ce486c9cb41758bc2176c07680010256122c1eb951f028a118405782750106486c0c487b705ce32bc3678c8702ea3142367c6cf0cb657dc5e04caf96ba196c5b14ba9800250c436c85970b0614ac88b91bb230e11e4ae789cf866e401a0c8c001025603ec92886d928620644295c5970b06445c8dd9205230e0cecae74191825603ec00092510db250c423c87bb0b2e160cafc9117200e46ec19b95ce815f03b407c94cf104d0006295812b07ae038c0a08001009a018402d80af0f5e06442019585242a020ca4a419181c6035c03b80212a8654c44e740af8256547c1eb80d70002013403088970b2e016c295848b028a4da423087ef0d9e209c041807300ee02bc0c84897990e54c463a46cf8eea3d740798cb28323160caef915d223247041918ba8815f165c3dd9293015e526c16291890b0632bc3618ca5072631d2057c215015e0b3a000c52b0256122c1eb951f196200043d784450f82190c10e82130d621a2c0de86d101f24942000c52b02560f5ca8f80010c16494407685db0bc2179407c94cf2a9652c49eb86cf0d9a209c9bb921a800304ac245852b028a11841eb951f19621e1420b80e30b2e1fbc44b8d4d010601cc00092a903221a4410d9189058a1e5cadb4001882e084c162855f0b06000468a877518a231d4a218c829a2b160c0598d149a9b00849ee81a3024e1744aac80870146160c68a87752a56320a68ad52b1a29225e2cb80e301ae225c04180771a9a4aa40c8869104360b1479a4d4dab86087410986bd0d621e6c368890b0d1649347d78c4b17e9225e2cb80210346084c44b821b0c861aac79a4cb18282122c07187b526ce32c42228403264e087410995fb0d9a494407c81bc99631ed40718cb124a203b42ed85e101f2533c90b4cb18916051423095fb25261a6c04187810fde19ac01081a3112d14ae09583d709161124a0f926d2a3e14ac6cc805b0b2e359c0418cb10f6e190c6a685831b9e37bc6fd833b1751389e071831f104e020c9aa4d9989161124a0f926d01f6038c0938d9929ea389c0d38cb10106359eaa187752a8132c69ab82db0eea359a295c12b07ae14aca8f941f2b86122c224926d082e038c06b8cb109161124a0f926d01f6049c6cc94f50b2e06a471387c10f5a1c8c79ac5832416482439991189c4f173c2e687b70fde486cad34d99863e0dcc33588968a57547c2458449082e038c936929d0eda507cae180d70a5632c60268cb11a0e30fc2c19560996318d42d5953111623324ac88c328a57507c07195fb29ea4a4c34d81a7010652543c043d78256547c0a292d92852050caad8621026204cc1eb876d0f82190c3f793bd04de122cac6852b08c209d429394310db23de46cc8b5d1203314462f8175873a05d2295c11f01f6048c30592530b2e50c436c803d1ef2160c8108b5c87af04ac0a1813302621884aad942925b2547c1eb8487277a0be413782f52b661f04aff87ef27f2149c2cb94310db2479c8ed852d23c10f5e0958143026604c408f942925b2547c245958d2b661e1418c95b90f824b8ca6288510fde0f5c293c60b118a00821ebd5c30b2e50c436c95452bbe1e6c7138f83202a47249028f3523f6431c8b0911f1962242401486890a4e14ac1eb8900ab7304ac24592d9028a1184a1481432b1a188408f955b08f21eec9de87ef04e60afc929805d0b2e50c436c95b78b0632baad9c11f270a03ec091860b0b2e50c436c8067007a160c1c2929d2409563608f805b2b0304cc09887ef0041547e9fe870d8c0a) (q (ReplayFast.packedGroup 6 0x1e145a38a211b6a311c631843d0d8614e4a218c55116a319a6dac3932ada325a510c00102be2d1c11c84990f0a17c430486490ac63fe406b92d9202a1ea421b928b0f921b0c4918a2118c52d1e000849902be1b3c3c2951b168e38b41c98c9b1c4e105c21b8db5191a3de609a9516968f08e424c951b0002057c36787850be218247168f830eea513498b806101ae242c09092d9249a3de425084c30d7a4a2c6468b4719793e0e00082390932057c36787850be2182432485631c5a513406b92d91f5d38b66238c67168f10f471346cf8472126407d86091f060e2c093804d0246035c0af86350be219242b180010d9e54c463187750b5622c445b8843100e2d1cace8cb8968f54e4612808f05ca030a367c23901f612643048f830716048c071812702be19242b193390c6e0004a8d941f0a0a01745a386cf16e60ea46334b47aa721ebca7383fd05fe0084041921b00ee13940c487012742388c3cb86c50f762d1c7164f838f0a08e407d815f0be2126430486490ac600047c18ff901ae4b6409183bf202a4a2c810c6c50d862dba80accb9265e31527fcc5f1289634d46314f838002126411c86090c92057c2f885632a36507c7c18faf9f5e1b3e38987850be2389c21b8c5516ce1dd43674faf997a52845b94f838002057c3c285f125b254e406b944b18ce2ffc21f8e269bc318d42518de08933057c24c4f798be218d42d34f6f8f1e4e4a6f7c59f0f1a17a2659c26526ad1b3e36282ef2645126600082390d9e04d424c8dee9667091c9de4499996608e47b7941f0c6a17c4000878504723dbc3058c6b09321b3c5bb83a9166532ce00082391ede182c63584990d9e04d464f8cb31bdf20f467a4cb387261e142f88635166732cc59946cf800231ac00082391ede182c24c8cc10d9e37ba24cc76d0eea126467a4def8f5229fc49188c7124249344358785025a3dbc11c80011bde33d42f8940a9bdf1ea453f89231cd614c464f88c701d237bc5bb8dcf8752373a7b7c00118d6338c2be8f6f19ea18d425187751bc31b0c6f04f6faa8e08e26f0c5fb1bc13d7607d83bf02493b0622792409bdf03ec03083bf24ad225e6f787be8473000411c8896914f023c4534a21918e4c5a11cc15f0471229e0488a3a847305643c28ec114ea145c048856b047229dc31a87132a52150421e8437087e229c52b8a63146a226cab78a20847305647608a750ad602443c2893d0c6e166c7ae8a71246254a421e8437087e295c5318a35026a1ebc11c862e9ebb180476084d126753b060ac8f6f02b23d7453b87850d863b0229cc7af094618d42f892d901ae510445b924d113e242c29c95830f3522d621b88b49ebb05647ae8f6faa3629c27aec159148e18042cd893d0c6e13442fd86c307d2298c09a87af231618bc290851f2ae213347ae839314ae03fc2f495730f1a19d43bf94c30d2a1f027aec6c30b061e1494a89091222216447d9413146a1ebc09a95172a724ef420b8a57291e03cc97c43e98f0a04b421b87a9251629fc490892310d6231c3cd833b06520fa279ac1a1042d3b069fd8a469cdb181c2c6864e9c4f160c04895289bdf1bec29b4d4da56635342594de18b4e22dc926926f121649626e7c6c50b81366637c852486cb15ac925431386ca17a211dc607098a16342854239889e08ec1ff84010cd208e418985249acf12749664d4d8d2a09ca18ac3ab073e311a189c31506264b7ca0883ca9a6b18d43619441102e49342e2890b252932ce06b92d892034ddc4804a21996613923d2c6c318c5138646393730f4a28842704d15810603fa659c5830e0214da658c2491fe932be3c383990f3d2ea628b88be971b24241818d34939f068c10b49778efe1c1c3e04897828a225c0ad9266912f000444b49018f7e1ef43be9232912f056453c46cf886e10ac660452b81fe585a095d17506863f8a000c12b2a0a0002293c4b703750f5e8089191038641aa1acc66d0ce61e44ab142e78cce19b436841e9893e1484413419184264a9410e4175ab160bd495c82d4815f19b424e8671093e39b2000c12b0002064405780e302ea04d472287af26ce53720bac12b015e03a40c8800101ae1e14b0181e907160f040ba82e70f521b1453f928b124617c47358359190d07a60a2848f0926118413a82f705ea0b9c0c481e912010d66a268531196502be0c8800102564b640a1862d0f7e13ac0988319015e0f0409994f705ce1b141ac85270db10d667c291cb22c63dbc8644191800204ac1de80fb152e563c2478493082e112405780d703220f5c928805d06b10f5e9be94310db2465c1eb8c8723fa31d21ebc3a9112d07a606b8897075245dc7f2834506564684975913c83230ef4057958f152e507c2cb937d0b0647e48e1918f03220cec191920f25d6457a057c4930286556c310862d277a09bc3df4001825600041de80af25b2038ca3040af825600041de878507820e2c17386c5015e035c07481752516170c2f88de1190d05d662f944d19b102be095800107820ef417386c52c0612142448143015e1b6430588c52b0102be177910a800304ac1eb80e30002121c0ba80af026a1ebc20083ff04c25612057c12b2a3e0f5c06b81750d9e1e14000848726d20b9cb0186c503d202bc02e852b0106062417d827512020ea4a268fd902f22fd2057c60b05ae49442ed85e10bca) (ReplayFast.packedGroup 6 0x158c5af82f10e264efc43e906709020e2c1c6812716ca00e4a8985caa0cf2d7c07b8b7912f2101c45e8b6d01c601cc3ff8021078600e4093485d92f254145c88161155a487c9cc812f117a03dca848b65082e11340a780e300e62db45a6808716be00843d4878b060a4b5c0508b8b0aea1c6c3e7885d124a0d6c4559066a5af50841c5878b0f524e642268b4d01ee25e44328b911b9a021c45e80e300e6008401c80a124a22e2c5c085750e3612ec96b87cea72b02949ca55c3ab8e570a5c4d51b0db22e0499c89370c9a4d4450c806b171e17540298b89094612c47688ecd0e6a05647678aad0a9e3732ae3d5c72b9b05949f48a18ab8f25e4050809b02d605945c88a190c12546c07b882700ce0482ae1c15f155904de01c8136aa5315a4a94470384a21c0aadcc3610631543e0b2950eab6f54ec56e816118d5499e528816b148d3f560b284e49ed3499c4fa816114f13d1eadb8f691e8e0cb47ea4f6986860cac7b455b79fea3dfc198914cab673afc26e91b8ab4f131c28755a5803a0212ac8c51f0ac1563e00b801b015556363ed87d919f1495e2b49256aa5715a4a9554cf888a533aac3c713277d561631987e8ab071e141ae558184e61f0491d87ad04891fa62fb87e8a1734b4c0c786910a1d14c66108531180d01ee0938123007201ea7c1cf83031d08f603e823c980b30145fe87a9217114ce2518532a5af4b5c2a1557b825a03cc2178148aaf316042c38c6eaae719f446584a9110e20c2ab6d51b0db1554e5c98b9f0be21f4c3f293510c9617545cc86c31db22e5c3d4921f24462e5420b839f12392e4e36e89370fca13945c98b9902be05945578a1b01ee54da5c9c9370fca139436e85630c02166c3e986370f0a059450d8b93074a13844919503172e1ebcaa9815f155d554e07b813b291a53f431787cd0a921c4c5ce413780e6018c0108df1026e5572a43c1c9290d4be65d08ba325f22aba7f1cfe31fa6452c19b913a9fc73f8c7f9832522e93f8e191832b1fc54e8e09385db0bc203e49d154d9826a5362a71c63b29c54efe4528843277d550e1de8a96aa8318b409892a4aa3b06541505501806a0a040cd54f79f6a3f740e68f8aa9eb04bc0a954dd88c608e4910435f8f160d7a11fc6f7047d533e17a848aa97b03dc92854b1885250529cfc0f7273e3dc2a4ac44712254efe2a185410b8a4efa7b8c0f702a93dae1b482c303da06d279dcf6b1ee20d1479d548d882e107c4568b9684831be412052f9a5f2057450d52f9a97a52345ca80f3296252545c9865b172e04d43d792f925b152f60b184e4a96352345ca878729622e5c09a92d9107a035c5c98b9f292a0e4c3ba9440a96352c4a4683cd08c152c62fb9509292a112c5cb8b9526e2248c46388bd01d22e4c9918b9ea943049c245803d03ea06e2a4ac7d52a0a2e82a46d21f155e54140b08ba0a8c710dc2158cbca1b7436c1e254618ad255e2a2fc5f72b85364e2f7948c918b182c4624d1f9b26347aa25c13728bd512637c9600870317f41c053ed8aee4fb2a20c5f128c550d631e94fa8a7b1f6429e543183ee0bfaa08c71f0ac1502e00f80eaa7e74a4c95487c0a7cf014c5c053dd8b42167c18e48f38f9a1714a80439b873623ca98ec5f726390c5618a8a470726295a0d8c1b105a54f463598790a4c3128c9304c8d8866323288bc6bd222d4b862ce92e0a747494c31753938d861d529b7cdfb049e36aa99dd1cf215a09348834faf81f60efc7d7532f8cce19cc3c053238eea4fda915c60b24554c7631895868347068caac52f9884e0ffa04ec09d2b494b7e2f1804aa0cf171c2a14ab788920eec55b4ed39da6401c0e29066a59b06b4aac43eb87d6248224cc77509314a962ed80f9242d0b7e16f890ca4df132c2f4525989a2551a92bc71327be48da925c6af0da5159e31985669b9f17dc3188775189e373a923c7a91239483e2e993e6a4171b149b7486ba89254721f5c86b07d52d4e5a98a0d0752291a5a9c3ab07662d4a904c3990762297a902c2e3121947f60d3804a884f033cac244238846109a8fdc001170d24763c2891ca3f350d453351e1874a0ebc1d88a06a3b307147ec5191a6024c5a597c5f10eea2cba8c4c00118f945ee0008ccea2c74edc3ac4a7d800229f23b5c77d0ed545860008a889427072c6a24095940a0254509515d8d8a0bb43ac5151a74e4c1289ec04d01ae047a88bc38b0f452cb638b8b2c8f37248c463879a9a6b15ec69a50c780720082835c2950459405601281829ff34c749ae939a9f5f52f41c14f838cce0082213c427181538b634481849c4f486c2924e078086029a6f0c565274536d609a883c9ad31fdc2e04b7b8d8a1b0c5bd4c478c121922295c52b2ae12df62fb8e06968f1dd42e04b2d8eb2491c2a14a21841a1b62270c6c30bf6231c27085c5252914e606b8120893315ec6f0423987320e941d88a42800308e424c86090c9200049fe80e90b76126c34c8deb0242050c09993dc8003057c29c8499000231a45108cbf0f0a10dc5968ce10bf61b0c1f44b2daa36389c6774a218002057c29c8c6902be14e4000823909321e1430487af026a19242b18a211c4e33bc2c68ce10d8657cc6159539111e3274201839301e60c0c5969294944304d420b843f2a2e30aa45ac6c316f91b3e21e8d688a73057c11c84990c1219242b180010d9e)))) (q (q (ReplayFast.packedGroup 6 0x2a7a7b8c0f71ee1492e348924aaa3b1f4c2714f918bd213cc0934f2f969605840b38a992732281246ec435087e10ec54f921f16c1184e35486e3051e184a32bd2dd255e4a0432b88dc9da73cbc7c881d31da53cbe0bb81df1da538e671c8f2e9e5b1f5c3c287cc9c7338e426e8f2c9cf742dc26e8e7aa9e7137480154dba3aa42bc147905aa91b0e943c287d70eea5462a34d3dd242a1da4317541ba7ba18ba928c06124a10b7616e951ca7a74e1c15e85aca73f03e49e952a58eea0eaca8c48958d8a2252913c5770f39443e07b87ed0416048280ac59f063d3e164af8e278002270a16dc0fb05b60e1a680c0f7029d2cb60498b2c98670b94617442182be2b6a03fc07f015510760af896e883710742108aeb08362b1a210c41908422b22606d10b221e1cb48864ba3825e257c9294ba181f2245a211cb7b09c61b1c680441d883a108a5cfce270c5d2e76343901497373064565842f18190d561ee828b06aa302a5ccc0f525492e4e92d85470a49242e3c2931691cf052caf547a1974214c62988a1b174605940ac84e52aa62aba298c531174514cea8284e48a6314c45ca860926a25414272842507321f4432487870a662e642c6815f173a2e6c557952b010e4e7a299cb93173e17c42b186c3252a2474485860f0c2a226c2998b9a8a6318249a887d1174603ec92484e50f0a2e4c2988b9f116617c436283af02be1e8c557845112125234a0d8b968a63507c5cc80fb0c120efc09180d7024e01345c98b9f2a622e6a252c4a5244e46ec39691bc894b46fc8e38743239905b625284bd02da41e2252cfb71fde09347d043038606310a184d1771fea070c82d43038fa61e141818a3f0bfe0c24473876d090e105c3cf8909108629fc3d387a90f7e3084a6c95bb25b10fa606b88bc86070c0c56a844b182a111c610830911ce1db424189970f3630fc2f884a48607239c24183030d7a1b143618b4b1866018408f925f29e50c0e1f48c150f0e03cc18488e70eda121c2418417132e1e6c61f85f10f42242442c835b060614c4a6d94e88f37181407492d9107a048ca34954087d3239c3b68309088630843e985c126025672184c3e9147e0e7c18443e987d21b143618b4b1866507cb0043e991ce1db47c2879b147e301c1c98c150896110ca0f8ad5184230cc3e985fb07d11e6e2ff839f182a112c2218ad50f36308209cc139029d3e16b038b4a8f371e143e9879b2b390c2660a844b06113cee0ed81cf1f19239e2418c072bde56ecb058f8502573cec473812a9f0b582caf795bb1886301c243848307260eac1a083a9182a28fc5a5941f023e30cc10787d30d863e12b05c4870c861f0aaf7c4872bde1f0c13692a8abdf301c2418fe32bde0cbc19d8fc5868a3f12b04c32f1fc557be60384832bde580eb018329067e3f1ab01cfd7066644b2af7c483180e57bc7be8fe32b7756ec28955ef8682239c8ba55bb890e580c5d095ef2b75580e621866b0cca121c24182f916961b4c36296032c0f0ea460356038fa6465aaf7d5ef1842102460355ef8eca3912addcc432b7657bc61084432c0330541c98c06abdf56ec6218c0707260eac1d48c15147e2d2c225941f15aa30cc2fd86c30fa60fa2addcc4305ae121c20b87d32bdd144e067921508860c7a184c15915a908ae010813d2b75003628988410456000c00683088a274a5c4298512abff0464aff5483804a520c9ae9212abff082cae955fd81ee53f2afdc71b01264ee43e354db8f5e04d4a6d494d929a4b62afcc447091d57de1cf9294abeb113424555f385ea124aa99c3052a664dc2af7d1772212120c8d755e582765792af3c0872a5557962299242abc70b8c3b84f718c1201ee7b8807b02a157869df88cc88a311449cc55dfabae209aaedc1032445575e07c805d24a11e563ca9370ab9f47447fa8251215d57360818150ab870ad4ac6c54f07f94cfe99f88dca90b0b241fe53db85721ac4974452d8dc25212254c52d09b612a2953c2470e11208641086d8a4f317541b7817aa297168c3c04ff38fa656327b3c32d079e553462a417b82f606ec02385e88bfb13fc2fe4285850a060a7afc48305fd2e261288b889e733ce48a58f5f068a0cac7b34f399e7249e47f983351f8d49e619683471fa53ce679c8f3d065e3d127afd14b1ebe0ccc7be514b86920d0c198914a971f00540314b898d06061441192af0dc223725c0c21106da2d96356927906952ab608c814292f30474283806a91d3140436c48bb8d0e0d240148182915319fc0c1485d8386060a423c839108e184e0cd8007045117f634786d689c717f42718b8b2b862e245c845fd90ba28640b28b792b861f945c840d9889a0362271c4e32b9a2e02271c85d143205945bc8159155a487c5b2878b01e217f402984bb09c622ec44888111246184c5c788e916bd184e42e8a1902ca2de40ac8aad243e2d94ae18b9112f2525449b8b6d0fa24dc2271c5710976138c30992a689c7217450c816516f2570c5c88159155a487c5b2878b01e222a49b988152b9a2e042fe8053097615c444884e30b3212845c7950701ae4f6c5af55cd90ba28640b28b792b862e44ae3c6072491570e42e816714314b5e41388bca5371e2c079812d08121ea4182929aa0cf00e42e5485d90ba2de4ae1816b02be2e2c5c88aad2732182473780f72b9a105c32487d1010e) (q (ReplayFast.packedGroup 6 0x1394b08864b0ac62f9c02996190fa24b5c9a885d51db22f443d4863d0fba487c9118dcd213a2f0c20b844d010e0b5c3c587a10e2a030c3e788431009586656192d70fb61394a828159145958560af84e4ac234b5c3e8864cac1f2b0c3618ab8ac0f14142cb55e1832a0e3c7c590390656410aaddc0f9024d563e2248004873703c41cd55798cd61e3c18f8382a92f0564560502fa092076481754479e76399aa11d0311dfe0a3483c529f832a4a7aa05d02320620f4c81653df8b42166c313956aa7830b14a4b53bf8232497c28753a5a81622f2994c44d12254c5696c88bd08c11f763ee92d6a53f10b481e47dd8fa21f7494f9339078d4bde2518ecca4ff328c93f87c28fbb1f4c3e892f709ca4c5451693390fb94c5694f92f702120f2a97bc3bd25ee28b23fdc7fb02214bde0ac921f15854bbe1829314a53f1f4494f885325af1f4c3ec8bf8a53f1f6c272528fa8d2100a3eec7d70fba2fe2429c937009d200e0ad8ac28623200c41b401182e608b44208853251e00441885247855e5222902c5e906e2149a88bc3cd064140fe30288f09c0f00f4a8681bb00ce03ec9774de189ba009c380957287ef00ac1fb4c878076045c0314c8389f230140324c8189664a7c9824c6f89a20192630c7090f5a486a482c769063d0cd62d2802b018e1d7c19a8904980b551c258488d855a381a3f6c689095622340c0460d9bc2364a2bec16505c229422b8c7e10001150642a85e885c34e6407b8dcd082e021c4cf857d117a038c3f689a719064e1c60382e118d6487ca848c5118be1e2c3d4871b0f9e2494455884b05ba2d7416c925118ea128625d85710a850b864cf87ed18de1fb44cf857d190615dc07b899f0fda301463a8dcd2732105c2be88bd01ae03a464389a701c64e1c30582e1097216fc2e28c071906021c38d93bf0f9a22c447a89251156150430685a90942504c35e90670a1d0b863f6899f117a269c07b8dcd01c64e1c60382e10afa320c0439399082e31846408543115e213414f87ed133e269c07b8dcd117a038c9c3903f1762301463a80e9010656ea640c99f0fda03dc6e6857d1906269c45e80e3270e1c5c6034c718e364e92630c7ff18a21c6c3c593df0a85316e3d487ca980b1fb44cf88bd01ee37342be8c83134e038c9c384bb0ae2301c1708b2d0d86322a3f6c7ed117a03a407180f71b9a021c0b58575180a2674634938717fe1c6c3ec8c09abc2531a602c7d927321134a84921f0fda15d445e80e9082e30146044c4dabae172a604cc8918c2314c2f686310f52508a602c5750bee1e1430a8c05134b15d438d95fb0f9a183ca2347ed8afa1fb42c5857d117a03a464086310bda4e6420b921f2a12313462d878b0f5250743ea8c848adb1134604453f8faa17dc2b686150a7e229445588cd124a19143078a7e8c2b17dc3c286150c1a50723f6c16b18cd15f64cf80f71b9a4e7c04d857d134e4b5a2bec0f71b9a026c9cf857d0faa1fb22c3ce6b265115f6601816b0afa03dc6e6809b273e02949cc858708b2267441392d88b0f03dc6e6809b273e161c3f6c9a925ad161e2c39399082e1fb453f892711aa03dc6e6809b273e531c4d292d68fdb542407b8dcd01364e7c3d4899b25ad161e2c3860b2af1161e2be80f71b9a026c9cf863b06b24b5a2bec57d01ee373404d939f133e4e640978587134e209c3f6458782d6161a2bec587133e15f43ee8c6f8fae322a2bec587133e15f40b58c8a8afb182c2c3899f0afa05ac63a457d8b0e1ffc4cf857d0f5205ac62f457da732105c53f892511f6161c07b8dcd014a267c0b58c070afa1b0ca09457d8afa31f22c3c7ff2732112c4cf841718d631543d48c6d0faa29fc49388d518de18143058c6918c6161ca634c6fa732112c07b8dcd01364e7c4ce8827025e1fb63f683612aba0082601c12f1079267e601899f2a8e2694b064c03933e583c99c87d1188e03dc6e680872732105ca8d953718f654ac640499fac1e1e14623856326721f4407b8dcd010e4e644cf951b180631e43899611277e249447a88ab112a15045ab860d283e31c2601c0f70c12267ca8d89a12a0a583c3c293390fa24e6463791172c22319ca588c02a22f03dc6e6860926721f44b078785133e18d488b951b1342541463785caa22f248c4638921249a17c446280392bae011406b838b0b524f043d14c71aa3603dc6e695050c122684637958f1246231c490924d0be24ce43e8953f01ae01cc2e585a91ace00e4aeb84a1222e143a637c0f71b9a544c04c809f104e54fa4d0cdcd0c76006400e83592a2602aa4cfd60f18de581c490924d2c1a268497b899e98df583c2f88c470ac64ce43e89399082e54146378c7118ce1b0c9028c032a26114c6268c5b0732491a637d60f188e158c99c87d101ee37340439399082e584449288ab2a561c4c2a184bb18dd58463c284170e261f32b07cc470ac64ce43e880f71b9a021c9cc84172c1e546c63f8c850a2e1c4ca9485410f1622ac62989250ffe1f2c3d48c60ac1f26a4b06cc4701ee37342c8960ba73e026c96b4e258e661d14712560781ee373404d939f0c76541445e80e30042539c4ce950313354bde09792f71b25378645888a51bc158063be87af242a0ffa9d6c571275957be3798524ab77038c30588271ace4e7c02e85932a95554e21a871b0f521f3aaa0c435087e) (ReplayFast.packedGroup 6 0xc7c4dc89e10cda199c00c85a30eea4cbc38789af07260c1489d804f12ea06ec0c790411fa606540e081791326439417a89828e1f487c35f46ffa7323734373c44d01551afe3f789648beb126c9fe4427893610c421393fd128d1666312861f0bd115b617e81a106010f8e19f8b9c86bf0f8c1af856d088e112c22684171806166460a8c21180e28fc3e984268b331f7c51185f71a0a249c46a8cc502ce28e22b6c3e306be1134621816714650f8e1f1856d0b32113422587d90bea23344219371182d17d62c594c7188116662268447184515b61f1835f089a310a1f1c35f088e112c22684170fa60f8c0b38c15133e308228ec7a928b10f8e226835f0a3a1f4c22383e3144e308228ec5f70be230fa1f1c4170fa6341449188c70f0a0d7c225844d07c630fc6098a3d241603dc5a483c124a230c417083930be90f8e20b87d31a0a249c46a8923118e0d7c225844d0a3a531c1f1451d8b160f8e60a9323180d0d7eae3856c806f1f4c6828923118e17c490585991cd6249449087a901e20e7c914935906be0d6c44887730ede1afc01b819b106220dc46186ff1016147438786e707c622fa2b6c41710d615b422687fb0fa6112c6079505146e109c60047fb889a15b4ae38c348adb1134225856d0fa6305c4328c8f2a0a49242ea844d0fa6290402980f10fa230ec45e92c701ae532ca1087fa8adb2194435844b089a105c2b685890bde541460b8a311a0a014c491937324c230422b6c86b26e2248c463878b082e2ecc21395f70ad92ece43593711246231c3c5844b089a2ecc94a95051e992ecea828a40975b4fb49a64865991e21ac225844d182626545d98bad10ca28f25d9c7d318812eb63c593711246231cafb8c409467300c520486b8fca111c225844d181624dc60f93510f1618243038a331846306c3e9886a8ff717bc3fd8d9297573a145d2c0b71c69289e60f844d088e112c60588bd01ae23cc5fe4a2382ce28ca435c86b1839267e2138c0692fb05c435488de92f739440e58f8c925f17b4a0e48038ae61c4c60445678862109e3c5892f26e103be21d8566811b03bc213880312fa18dc046897b0c1203dc1ac84d12c1925ee3f284e512f602343ee8fd5145a28942fd84250d8608f4a21891d0a62289c3d480a5271e287a4bec0ef084e25f427292490baa4b1a4bec46326a217549118dcd0b9a193432586370b224f14052845892f70e5c1cc8a2c9007109c077880309ca25f404684d102ca583450e480381de1f94a828bc30f0a2e945e18937177e28743ee80db075651345dd4427811a134407787dd10065414272815f15862accb0785fb0732109448e87a9084e2ad2401c0ef2a1e13943f28803126e02340ac8ac3157e2acc3c38ac30fba21ac55d40ef92f603ba4c4c4bb0ade1c4c639945092f725ec4c48bb902b22626a8989890c022afc561808d09a2583c5588785011a1f749fd8aba9313544c561878512f627ac04686370fba492427283b1252a24244219503156a1ebc9ef93bc92f71f74a8284e52a2602344bd8ab115860e943c285fb252a24244219503156a04d496c883d01ae2afc69a8aba9303070c87843818ce21c841c0497baa0a58521c0c97b1dba4522077c0ef070228b4a8284e5011a2624268815f2c1a2b0a1c0c38109ca541490f8803977227aa1c0c63d0f42023411ec589126103be077823d1006023431e87a108521f7438a827881df08f431e87a109ca1f9408487dd011a24dc4a680ef17a22fdc5d980db10ee24849268d9317d903be49b80ef0f0a1f745588abf156a0eac4859301281903be3c28937011a18f43ee80ef0002260406b8bad07022fa24c0c7dd0286316431681310f7a4a747a38bac87031dd41d58380847b040c11e8dcc84f31e141d895f11e5908f631e87a10e2a1f7404687ff047a059427287e508961934ac691f521a210d413c828b17a244a483986c3257e4842498c4292bc524bea17886d81e20c1443648f38eea1e1c1c994408dfb0ef49a246c190862294389857711e516fe212953489830ad417e408d898202342df950509ca057ca8d8c470ac61f7421387ff01f6507c5588abd2a6e22cc3898abf2a462b0a213c1350f5e4b6421395c08b7f0234a8284c1011a13943ee815f0d822f2455d8bed1806540c2df8be88d83546c3ee86c117a22ad45e580f72732373420b95e68d83182432485632a3613943ee86c115862fcc20f87a901ee1c4c6e687cb010e5492360c4e50c1219242b1951b0fba1e14a81841f124624944638e6b11f61b0455e871324ae22542e388b3283e2acca168ab08d831e143ee80f718063734043899f2a520e944858bee8b7f248c463899f074a242a299c0f70d4913060468533011a26040af960d1571023604692d7144502365d592d70c0e1394a8d8a2705e219242b1892f1262289431e87dd145a00043c2871313d62f7c4918925118e39ac45588fb117248dc3ac951122ba021c049808d0b8e16fc26086c10dfa3734a7a8103082e28741cc8caf06be4c0c1ad52d797563f525f3c2b5056653d25efc7dd0f8e1f34a5887a9082e10943d08f79176a544c55a4bc7a6ba232a5d5d5c717552ee631e87dd144a00045164bab944618f43ee8be717562ae40008bde97572f9c4c087dd243e52545dc8bc701e2196c5d547dd8fa6586496b87d11cde1f6c51692d70fa2))) (q (ReplayFast.packedGroup 6 0x26da1acc187006e0d6420c89bd00ae0e0449d8069136a0ec43eb94e30f4e488c20b8a7f1246231c24d85ff0f0a1e7c3b694c31376242c4cd4069830e00dc1ac841900d226f220cc6bf030d0e060c386bf030e0d6401b877313790d660c383590dfe1afc01b816712750d660c380370d7e26d42fa8037030e1afc02b817901ee4e646e68417010e0d6429f89b686b310640c3c18702f219c402b87d3006e256c33687210e26130a0c3c1790dce015c0c387d312da15cc24d93fd12ce531c46888c7119a210c45285f713120e044b0835912a5061e01b895b026a05e4373896d0ae6015c3e9866d0cce24b439587e70e261ebca7387e30886255c1ff83ab278637d44b3848906c60eec0c386d312a611e46a747e3a9ce24b409a801f003a00644ac839f1bea121489192d92c02061a395c6710cda1c82373c0370e1e256a30ac7130fb61f322fac1691275130e71794e687ab078c0ee8e4a829b1b1c9a64057806e26fc387805712a2059c4f3405780ae25bc0af87ef1395015e01b89bf003a0064afe8533015500de02b803713ce05344b7816707aa254201bc057006e05344b78069803201a2213c78505cd1076218941c85cf17dc3d487d52b3d05363f7803680af00dc3f780370032053402b8069a49217542134057806e05340bc801d003254143f2892d0c96258417386c300ae214c84e80a900ca0bdc0298e3b0126255202bc7e50c9625843619505125a00644a9806900ae1f4c76f43818ae61f7c24d93fd12ce531c46988fb0e2622521acc49b27fa259c00f801d0032507c4ac9323130505360bc814d12da1f7c2fb87a90e26514449388d52b7a258a0a6c3d5006e487c1c083c7006e487c31d841d06b20f3400f86730642130c245814d0c29130e01b921f0c7610741ac866d070200640dd86710e420074261814d02ea02aa261c3cd006e19c4968849b243e18ec20e83590cce19b41c086d30032018c2618595003e19cc190817929ea17d424394350ae654f21c0c037243e1074338866d0e420f3400f8673064205e424d801d0cce4e9447894e30f6a53ec3738493091e50f417c94d506be0e0410f871b21a11b9e01b93a529f61074a71849b11e21e9c3da876d243e18ec1ac80ed02f20e2c16c86e70bee1cac248835f0f971c6c59a472b803a006417b8483015653d2373c65b1361185690f817929ea105c1af85f50ae612563ea84948beb1cac4d844958f0a18544d2441d806e007400c85d51b9a1b9c91143d58dfe00de01b849512ea057c0b283d512da253c20cc7cb0c161f8a1eac03702ca125420e815f02f2181c32586490fa2158c1ea892d05e2107c38986c111ea22543ac85f512a50f5624a864b0ce219b439086070c92158c3e8803702ca10740bc849b0f961f8ca7189a1101624e44a287850f4e03b4a6183990832540c38986c10a2e0bc44a48921124621f447a8759117e39ac41983d506b5264e9e4811093070b844ab497582d600da3f1c63b12e917d635e8e1c883b00dc20e81790bea1f8a20ec037130625443b9841c9307059401b45f58bea267a405d3510f6a538a24ac037092a202c4c989e70bea260a4c9c80b09364ff401b849505ce268c9558992934705e4a7d85f7134656f40b48944934754b4466480b892a00dc40587e1092a47fc2c781790ce219b439087e70e2648324c9c6730cce19c433694d702f21c843f387132421202e0bc87e393ce1f8c2b989e5298e2334421880a90671f843db87b5239a474c3a287970901125601b8993092a20cc0bc499f82ca254224ac1790fc21dcca818713124624949b988ab11f6059424a8942932700dc0bc8993106727443ed880b124a22ac41989d6932700dc0bc87e1132625842b793d512c5264e01b86710cda1c8417389930d8605e400e8019015241b24c9c63d0ae227320adc95102b625ba4c1c16912a125d607b835892574a4ca6145c782ce272201bc1790aee272c24d87a90fa61c4ca28892711aa00dc4e494c712e900de0bc89cb0e261ea4a2889251156249c3f585771256171c01b812d086e02440a4403782f2272c00c895f1746538c3e589ad006e270a495d237138512562bb85fb0d8612ec5d6403788621f4c3c287a90aee24ac24d84950a2e4f54a9595fb1382021c325814f0f6a03dca61893d006e271a4bac9c727fa21aa4b2c2c7015521ae0b3893c8e5705e4338801d0cda00641af844d01261c6c39580ab037a21aa4a3d21f0ace26c2448d10507a6438a435cf0b1e2a0d4477946ff81ee1bfa432cfe310ca3f14b0148659fc60cecb0146ff803a006437f4395872a0bb4240480b883e1dba3e5c103003a0064a8980ab1b991dbe3d487130f9505e6432886b1212202c3b7894702f2271424d89e107621e142ff879f0eda530c4ec890b134521ae0bc89c5108621ac4b286bf1372540c4f046bf8f5e1afa435c76f128e05e40ad89c490cb1dbc4a38179138a05a44ed480b82f21f6c4e2476f82f227143b7815f12c91fee09a845a8edf1dbc4ed87738c1203dc4d0476f82f227143b989e10f0a1dbc24d93fd13b205e44e2939929c6105c3d389a30f920e948c8477382c625923b7c1790fc6271235fc63b02764b820bcc1790f5e538c35f470f8c6e539a213d2231b9a11342e54179934626e40bc89d9084e1c3c4d7442793c2109c3e887d5126e276a0bcc01f0ce6) (q (ReplayFast.packedGroup 6 0x36bc0be8da9005a36bc08680951b3a1f746dc848909ca175c2e688b32426082c0f9882b1a46143c6c187fd09ba00cc5f2816900b105f604a8d9d0c4e06fc0ef83cb155a348a086cd97021a36bc0ec8da104aa166c04a8d9d1166013c23b84e4821b368412a87dd1b7202546ce859b021a360c0e088b3009e02343f3410d9b42095404a8d9d0c4e18940fd88b303ae348ca4d836906c636942008d9b06560f3c5d34095821a360c04a83b902f911962cf859d0d162f4a1dccd970772350405e89b71a450ee605a80bb1a4636ac1dbc03d03fa528a0bec0951b2e05f469183b5936e02dc6a0417d9b5e02546cb838b02ee013410e89d0812b26e40868d830b3e167404a8db30d6a1bfc691802503b61e64231817d0dd219d433b868b0d26060c6d78db710521e5c433810f077105f63cc8463021a360c04a8db30dfe348c0ed802508ca36844dc89af02fa20a443383b703ee0ed4a5443b7821a360c04a8db30dfe348c01281db0f3236844d789b902fa20a497d887310ce118c2cf85a11b5e1cac6d487c51b6e1e5c4b083b71b351f162cd93f88e5704346c180951b661bfc69180251372076c6d089af02fa20ac9b08db109521caa3cccda108e604346c180951b661bfc69186b50b3e16742eb85cd0f321ba433a868b0d261a546d78db71b52143c3cb84dd19c91e660868d83012a36cc37f8d2308ca36c4a188daf0e861cae6d5896508eb02cc6a043b5869a0ed204ac4650f3202544ed8145021a360c2438da5028e27846a0409593b61c2c232810d1b060e2c31185d70bb617346dc87c51b4a11d44f281f7257e1cac6a085611a46049c0ed810f012927964f28db8944709bc17e43b5821e0ed24edc9db08ca1e666d0810d1b060e2c2ed85cd05fe11cc0fa8d23024e043c38a8a3488eb11946d0810d1b0611d451187990d6207dc0028d2303b62d1438d8b728f3336bc3cc94b3185d288e385810d1b06188c2eb8561257e279639a8dae93b7276c6d284650e2a173424393511b721f6418149db8e16119431386250bb6105c200815113b610d4568810d1b06188c2eb856113c301cc44649db8e2a2b22232c10d1b06189c31286230bae176c15782ad055615846a08da502ae1004232814713b62bfa232c10d1b060aac1568da51a82051c0868d830b3e189c31282ab080216846d08da5079e366c19081af08ca0bdc17a85db055a055c2eb8623055e15844ed8aa7157a07744d7830f1b5d276e0868d83055e1c4c6d944659b4204346c182ab1b4a119431385db055a055c6a085d70c460abc2b08db3028e27663898b0a93a304346c18739016a36cc1638d40821b04344dcc3371b41043608683511b36167c1a689b8821b04346d0485d936e3502086c85d1052219c0e1859b0b4211cc08683b51aaa0424075410d88e604324e6d4c50e8636c242ec1c30b3621744e2c59b0d121a0c6d494c51b61217642e817f005a36a4a6289bb935e36824dcc5a1063926de2ce85a100e6431a4d8c9af1af6094c6ae49af84b6093c6d849ad8b9a572a1d6c3ad16bd26ae33086630e4526962cd862e9347006400e80a6932b0dac1b685988aa7160c2c58cfe868318e42eb85530c5d04ae095899506823cf419f8f7c90cb2194b018fe29337005c00d80a690cb582443249998d1a1e024cac12b06820cdc19d8f44932300940be898fa94a0162113c6e3051e089a4c6c58900b10fd60cb92cb11050fce1fa83f28dff07d437f495580a63b3249ac03712aa127424f86710cda1c8c2ac858d131e265449a8053003201944c8898d0cce266436887d30d861f9476f499592aa2644a82898c932300dc4aa849d093e19c433687230ab216344c789910032007405780a709361f6c0b2893527fa266ca7189951242128c31a85ef249a16a406b9428933700dc31c80f70c12558c3c1939919ae538a4cbc4dd1da925564cb899b02ce058449a895513430d7c9cc499b932e05ac4c6499385e20b944c6440f89ba12aa1dbc3b7081e0d3488b496580e6153c02189649317179c93c498388362e6a4c0c0272ae525e6217929a92eb1f7c6e7470f805a1c3a4b1c2c92b190cd634283348347016c0d147ed805a1fb2254c6810951258619994928e071a0c38149598fb652c240ac5a110290f8e0ed83e292931214429493b842225e21fbc68507ed1dae3d8876a815f02bc01b493984d64ad2040c0811b31090604082408f3b1f4c3ce48ed8fa648b2431c5f11a6920fe3f0915c90671f4ca9548158bb6555a3f1c635282d1e7e2f893228ed71e343b54773a3c22d4a367c42b0d9d1cae35881fd2b1e526a387c6891892060237fc03d248d1b9e22c835f08c10b1e163945c8d7f23b447792af252e526400181848beb3f740e98f8a8ae71d1c398919e8a7f15cc29f94f7039207447dd45738ae640bc0ea81dd206915ce7c58f8903c63e4a29fc1c1038e2602261ceaf1d521cbc75544198c7618bc2ed81508703162c2c18a8886b31a0ca2a42799316281a0c3c863076905e608188a0821b04341da40ed825e16b431d8151253217540758cc70195015e332938a806f015c0af803700ae1fbc034c161139100de38780570fde00dc4da815f00af015c1c08037083224ec03489b50762061ca7187a70bfe05e424d849d0fae0d642ea80ed020626aca148425107e035c389891d124609e435e88151326) (ReplayFast.packedGroup 6 0xe4c59b4b4d8c16575c413812290c30be427187850fa21f945dc8a9f15561ea42c585f7283a18cc552433fa2d63f9c430833f067a46b49758f7490c345ac7f38325227d1dde0dc848e85271f4c5a641798b5a040c0aa81792af24ba20dcc7770912120c14982f905ea4ce449b90db249217442e985d50c0e19343de87bf0e0a1c1c2c887810cd61d949ff838925d206e42b080170c5655aa3bbc48909060a4c17c82f5267224dc86d86290c5a192c9a8864d10c217442e985d50eed2376aa094788eef55ac0a18017019e266c2c8838929121582394c43508762d82149c48305f20bd43948f2f0eee0f1c9cc82928eef0ef4a3387ff11b91ca617c82f50912120c39483bd243e138c3e987768e531ca417c83c696fb09bc3e1472989064e641c582f505f22eec54c8a9b175a27a43948bc915562f1c2c5871516fa1db43ba958915512f265dd82f9175a27a42449338978f1f4c3ec8b9097770be427187d305f20f1c271848926722ee60b091fa976709bca744bad82120f1a3bbcbad0eee05645024bada8ce192c36c86db23d91ddea33808f1e561ddc501864c88eb28240ac8a9c85270a4c23a8b40974f28442518a1497472e8c0ed81e11f752e8e87881d71fb92e760498c7096fb1e142fb8b7d1737183c59a4b538782401408f4755a65a1d525a4cf691692059c0ac8b0e969305947b449838836260c5a4842d08722be25a4cc8d15d92bfe86e90ef0652446255ec4b3298528ce03e80aa9463153c2c84a278cfe077c9094a138cc235e24f2c63907f927860b389ec86d70dac2f449db82b228ba4ecc0412649274634882030da517e6a01864887db17e41f685ed0be62a524e6c27302da1f724e2ceb11cee0f7474a48e59f82239456c49bb885a2b524dcc6a7267d2606095929110c92396217843317f51cae3958e66905f0c1441748e180a63a9a46bc6c52395219e00b812329c2047a42ec1e51d7d1fe61828a608e571cac82947f1851a0a5482b472b83be3e32347c5a1202916969018036896b11547b844a988a64e2223ac43d15310436141810c88cb13e425844059c4a388a1dacd6b03b237fa1c8c39103b2075c69b43919a3a07946bb419d84fe521a0cdc2150a7e22ca0c2c369058637ca0bec6b5058a06f2086c6a90331037e13e947e818f176c2e68126812b081c98840098012365c04a80bd1a45025600483b51b2d00260048d5d04d600246ae9293012a00246ae8db7018e06fc0f581ff0406360c6ce8daf0cf61e5c92e8daf0d4e348c01985d70b9a36a4287802709ba1b2c47088e525ba1ff40ce8059072231da063c0090312357204ac0091aba3d8c004826b1ab900262cd85a1012a36740be80090f8a3552004c0c71a82002405b8d968013189c2ed80c7029e35040048db702fa043404a8d9d0c4a188c2d085d701be360c37f8db30ac2066c15582f51b4a051c0c29367080a52444ec41859b4a00a42328daf0cfe043412380951b3a0d341b18d9b06620614411931311ae0f3c6d0419b807a082c2cf859b037219843c040df812a36740be820b018e350401484651b5e071c35380350e56208c96e84750335031e4db817c80130434123802908ca36bc33f8349030a208c96e817d012a36740048da9018e360c254820b01bd12a62328daf0d4e071c0be882325ba365ca80885c81bf11946d786a7038e02546ce80df1a8200d4a80819b1b2e11d613a82971ebe369206fc17d08ca36bc2cd803900ce13e44e68daa818f16742d0817d007a0084041810c80130434123802908ca36bc33f8349030a20ac9b08829101a208c96e817d012a36742cf85a10b4a0fdc2688475037e07e46c180df0012031c9cd93471b3511960be810d048e02546ce859b04221fe46d4802d0d1211946aa83b91b6e16941a4818510564d843f883f709a211d6035810901c111960be859b012a219c6ce440d89a201aa0bec4651b2e02546ce817d041a260469180250c4e189423a92bf2616360c6d281c50e56208c96e840d05fe100446e8f2e88eb11d4691417d9b5e11946cb810d096a36ac2548db30e5a05f225ac4651b2e26ec08644a99a4611d44c0893e88cb26e46d584650e7e36ca232c9b91b5611943a88dae88cb1aac2328d23137236ac01281d70e5620ac9b0859b0bae17346d884a91b521a3caa584b49373348c0eb80250e5602d46a0882325ba260404a8d9d137236bc49f8db3135e1ccc6c192a31b6126e60eb80250e5602d46a0882325ba1ce46d989651b060b9446549819302348c05e8d96935f0a0c50949819a46043404a8d9d135e260410682f31b5e26e46d589bb8e8605f24dcc10d04de36c431386250c461cb40598db31a82153ca428419015926be2e6848926a1260669182ff1302077c0e28daf1b064afc23a4981804a1cac41192dd081a11d2395c10d048e2714909440d84ea0ad41568db31a8a360a0bec26f1b610436086872b081a02546ce817d004a00a469189811aa905f6395810d012a3674180820b1a4608346d7872b02fa1a1c08680951b3a0c0417e81f3135e09d46c18bc7030526be1a28da09303166c433c5a10f8b0464075479989ba2602395c17d0eda043404a8d9d0c4a12243de417d9b6e05f4349859f0b361e020bec9bb02f90ee62cf859b133105f66db810d012a36743ee8db9091236c4341859f0b361e043468699011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a454c47f787321fdc65745758aee1b0c2ba42ed8d8a0bb447642e385c625642149378914b1c4c3ac88f5114a210c4c44c31a866100235fc2510d7d308e1788c32981f0714a414b938f52303a5a1c6231725157e25e855e8cfb118c5a1440f8cfa103a4c5c5db1315289e0128a26983f010c7b54a03856a280a60ec42f25dd306e0418c60982f182c7c84c138fa6489a608c11b277d2e662f08b9891cf18e44734c0f886254ca605c7af29b130260268ed281b7036c9524c0187320ec44f8492ba4ba24aa250c71b09412ff631c878f24dd2fee2a685e8843f087c5fc44a98746314209dc13b09512fdea1f89cc97e710a420f8c2095f710a43ed82e3123e0e349bc48dd95f6128c57e48698aee1c4c36088dc8f2b37942f443958f2a0e5242cc4552b990f9642c886907c92c6e3638b3889cf1b1c273481789462c6a25dc4bb0aca205a235d1af08d645da5f6c6950a192fa677f8d3120f12d3e1a88b4e97bf4c441394bd388f209ca5e5ca51071a297a1f2c35704ee0f92566c57915992f265db80a10041128604984a097771e144ac4bb9a5ba232a2b4c569117115d625d8574970b07047f542df8d8a0b7a596c39d123903be3c580ee963b56542c94a878c521ef24e9c161160121f639b91008aeb0b9459644b58b12558224ac21f047e42ba212c04f2bd90fa62128ce907d205ac6874425896a2c742128a872732105c9f489a101ee0fa468789d3117a4b1c04188270142342c2ba84951a21109625a8b1d243e32a42128c7a907f09bc17d4425884a33341f48d0f0cbb1f642b3442587d2343c21283e91a1e12d458e950902ce2a1a25ac3e902c2343a212c16b19d10fa61f48b1d084a19721f4cd1107d2109454383ab18f50fa63e98785084a2a1c1f48cfd0c0e49240b28ce887d31b0c2c48053252a0fa43fa442593a61824a828ce902be12d458e8ca91cde1f443248d11084a546cb06442585e20e642b1842502be2c7407b8d0b0b221b04389887d11ea12043ac8757107e04bc9f486bd0df62e140a18c7b24a2038c03984071ace33349df923a8cbb056454344b5896a057c58e44b59772274c3ff865d199a33a45dd84b507160efc6888b851cde1f449bd44b593a61974674860901f63dc425a8417186e1924688856312620b8c4868cfd0d8a49445c2465d8c12197437e4bbb880e31ea5dcc165150d2e9e5d38a0e975b071c7324b6381020fca3b7c4370edd0d06040862e80ff01142eb862f068201fa5a8d2e30a7d2d2e75f8ff503be472a5a1cb4307592cfe27187d7167d2d0e3b983a3074228625a0c77324410eb63b98a53075a31b259fcb790faa2dda59bc7610f211dee3bd8ac695474aa454ed2930f852a5e742824f1ce50a2685582891ded2856ad88a151962442250ad43904963f0a25ec49d093e156401b416d82da12f450a824b04b23eaa50acfbd04a63e6a25ec16d097a096cab44a0b80ee13ac12187be941308142494a05a3f2299211fc3f1047e1efa450c7ab0efa1ef219cc8a12b6a10d456a432786720c9c7aa4339ac0a0c9e5028339064e435a502cf5706463d4a4a9c2812049246e0048e15052a3522470c66b0f1e55d2450d5b5160521b630287de834303ec48d81a1109f22841c380cf270914d62bd84a30a69207e4d6924887d71ea410f843507d650323f1c5f70c891f7e92e929311e11f3e374931e8daf1abc36b43838bb617641c1479b8bbe0e0a3b8c5170fc51d8e0bc848a88eb014c551418786a6061a13cc4b7000906e6325859082f30bd417c817904f206e422184750ec62a640b08b4a8ec7519c6da87cf15562a745548aa50b161f642f68cd3109e247a23ac1790372110c13c8487082e0bd417c84e30fa624dc23a8aa902b24ce450a447589c61d8c3c28475282a2a640ac9505140911d63ba85f11246231c9fb933908e906e617c8179090e09e416b82f503721d8c3b8879b0f9f058427187d323f51e6e17c827905ae0bd40dc8179090e1d8c3b8946712a62aac2c587cf15522a5c3cd47cf85f209e455587df0f9e2a923efc7df09c51f3e17c8a9f0bda0bd454c8cd3119a210c43b47718ee24ce44f4864b09c61b6c36c8aa300d60eac4704771882e056499c8a050c96138c50785890ee11d8e54d815902c2281c99c8b5c85cf24dc99c80ea84f305e424382e704f20d7c225844703720bd409793510baa19340a18dcd2b1a09ac9b48b3685cf09e40bc835f0896111c17c87631416282440f8583082e1c543d4878b0f9e248c735886d142e1f641734a0b96d6059c50542e78f16159c50b863305ce138a3b1c2f502f2112c601827906be111c24381b9117a09ac13793690f7e1f0c3b1878113562cde38a914884f30be459b82e104f12cde17c8179090e111c225835f2a3a1c545a887a9082e2d3c3c587cf1246231ca828b5f0c96281cafb8b5492e719ac99948dd91ea1d5a0bcd36d02f121863d782610801207e5c3816714211dde1fd936308011ca6287859082f31ddc0dc82f505f205e4135872882f32cfc5a88179169e207c54d87e5273209e240fc7d1011e55ec40f8929123d05e60bc8a9b02c21f945ae472985f20bd40dc886112e623740bc872908622d02504ca0902ce2d8a4b9cb430e5205e446e48618eee06e417a82f9067e138c43085ad02f20c644b98b6107263f64195912e92e72cdc4b98912966f) (q (ReplayFast.packedGroup 6 0x1ddc8d7893f046a4754446829920b52e4e181845e8cb70c0c17f8b49017202cc188d1c31d7e01842cb430995aa057c616430391260c24181910907d6196a181c2f902f20c0c8d783111e4a574c75f83eb00a227fa188c14715aa0a4413090ae8607110c18194770e2a06548ea93c120b50c264498db529960c24884865b05de2172184c8931b6a532c0bc83111e4a0c244cd8135091e0ef413087768613110c2418df304d60c22188cb9306222ea62cb8bf323852e4e8d7848f028e0ef456a843b15e90c4622183030906575c18848939c1638349e2431185f606d40bc831120b6065457a46f7848e0c0210fd5b3239505f610f8e0b025e05f49a8864d2672175430086072446053c03993c7199a28c40428ebf014a239c8ea83b1215e1bdc1cdc0bd0736442237bd21f06be532c6f994da87631bdc9ad439b848e0bfc135826f037e3fd48e883590e5a208c8e592dd255e50c4698417d82fa2e9a171d44f1a0615ec686417d843e2ea49ca839b23862fcc5d4817d17d60bc488482ff283e0e044498b9307621e141714bf399fa15ec2a94ba982fa0e6c8e18beb175202949f48bf297d7160c675439b82fa0e6c5f580a527d24e545f9c12f02a62e4c20b920902ca29b452f8d3326e12fae05293e9272a330464f8a790ace31aa58bcbe70ac10e6e0be812f1752040c1cd814f162e224a1cdc17d1752040c2cb8e0b27324fa49cf860b013624fca0f938317fa0bfc974836d073643e46164ba988b246bc5f98c4118592e4e0b28a94912730b40b28a3e8737416c8ea93e929b60a0c9ad91090ce20bfc413910e84bf1c5461e417d974e2e4c90f812f01b205f48e183810b06333c4498cab187221dc05c892322123c94735809b010a0e6c0bc417d825e036490f817d235e31045d4417d86be1c548ea854f1e4a053c080817d20b60a3414090af2212424412f8483191a05e25d4cc21086230525c9cb93174f164c8e185831a152e4e9cc844d01ee4e7c5db8b9313aa224c4138cfd2212182c241812297272e4c2c191c297274fa44d08b17927e1c548ea4a7d94fa2a0a56fca7100aa283223ac47513ee01544f4447580a211d255bcab7011e376a55bcb0b01262b2a502cceb000233e246ec8dd1751252649b84b123724ce40af816519ad21768fd84e28623051c8d780b7011e0c0c884423f8622025a10fc21f047e2d2442e815f11bb056444a485d92924d4449b864b10ba17ac9be91b911ba205c1d88a04902f2c8440b8b2891bb23745804a05883e540c3d4891d12461b0c4638b1712162b7a4a4c937198d235e6138001185d2256539800114f5217649b864b26fa33a224ac3c522ed08fe11f821f112a21740ac864b26a2180425891b9140a235c24a94cb0db2472c21180011526128c5414495892a023246bca390002290244ac64b26a2180425891b913ba22548bb8cd7021e3afc03594cb276521760ac864b26a2180425891b913ba17542e98e0b1c1a281421b91af10ba45dc84e82ab05ee208482d8ba703a2472a42ec60109062524474910900d62e9c42e91ca912b4d44325885311d232ba11fc21f047d224e1728c388cb70b9456a423f847e0fac32d465f99ba32dc2b38c8a8cb727fc581865b15ea112455b849115560bd45738c611581196e2b38ae6847f0fac19c8b03163e2b545958d05124a23ec32d823f2b462b0232dcad50e2a2cac2c182e5112a05e488443eb9a2200046f4421fa672087a069c0d30c5d087e10f865b07d6489232dcb0f16062cac20f9503125222041788481074a54ea1f5c0011a45087e32d95051126087c0008ccf17d631f43c2812d0f5210dc32f83eb235e32ac2248c38843f337410f8c8b025a10dc5c991af089232da10fc23f043e42ba449d5051126000469a4893aa0a33740968437235e224c2248cb71726322a449d50519ba10dc8d7846118860ef4aa1871510ee45dc24994cb23aa249416b817913560c1c425808f23960744150465baa0a2c7c595865b15821c048e88d3726aa284c46b8493077a2b9c5818af50636224a46bcb2b05ee0c3c46b8aaa8cb7541458187a91a820bd4248849315ce105c224838b07822bd4555865b0d8a170c48e4d41aa0a2c0c19c8ad5235e341438a8461124a0ef447d849302f2160c44a421f99ba087c6214d3795aa2c0c56083f12b4534d66678cfd1a26567421b8927235e1fac69a8461077a507c8bb8b87075231f269ac44905ea32ac88480b72af534c6309905a9a47057c6754d1182b22a22687c5972385342e2c98d0d0aee470a67ec59719fe16248e14ce9a372335e4fc89fd094627da669c16513f1331e32584b1198d333693d85912385331e5d491b899630bbc5b84caf8db6472a654d449263532368bb8ff50612076c37f8ebe98f73c9449f91d486ab43348b291f106aa41c25d4cd8916111dbe3d48ba912421dba121c24724761f04121816c987b1c4c61e4c739b1e0372638cfef064a451a630d27f2b4131763da94c298a30a2c83c45698e2615a2624c05300a22dba614c7150e2630a2618c71319791ece3d98c30988310d421d8c92987f1c6c2b580932a4d30ee22680d9014a317261bc087018530d6242848721d130ce3c294152602482a54cc02500b2529451349898f2e44021f2c3e5121113862c484e0914b1c149198bd52b4d15be2b786c3114925f64be883891db) (ReplayFast.packedGroup 6 0x1aa3f6c7ed0f01010602080a890574abc30947ed926e3fca3ccc0bd17491c3e23c87c285130a2413e827b1e4512a601e84a88dcb1b9472881e51fd91b960ec81d71d6d1b564bd81d70382399a32dc4d10b21194e06091bc8a3718a43df44f183f2124a141c28328e5125626884b2891b022c24691030e5e4412246c7490e7a4732235c18123690e6e225848c86130aa437a818c86030bec18092b909060b52112c2470cb50636130887482fb07f49ed40df89ee4aca045c08b0612037c112817d031a3fd20bec17d07350e5e3458c1a82fb089413780df010a01cc79280792b1642bc16b86fb0c7a382c70685632c0e13c40be85970b26472c33b8693274e1344aca91d723721c2c37f802d20b61a9c9408757106220e447b8825110e21ec92688a9117612ac98e86ca844b190c06f839b1fea442437d863d0ac6581c8e581d908d64d5c04290af142a01b403982251e4a475413d8b310b2e4e9c268839688d718f4b0391cb03b2158c37d824704d242bc11291d5127e165c79284d109f209ec0378397a37238243f6870f104618c4a6392af119e08a444d86e50a6d0896b0387392395037e32180de82fb09bc1cb40df87363afc7fa802501be09bc16b86fb0c7a382c7068563092a165c2c98a1309a21314112817d239611ac38586e916624e9c8dc850f0bd61c8c13a82af20b61e643ab93b7198911ae137846b0d261ef431492b92b2911ae1378e0b1c1a0e5e60d808482fb09bc7058e0d0d162cc418591d525e256440a092bf1efe416ca6d810b00663514329805881bf190c1cd8ebf221218f406f91cb016a1ce463d40df9fea442434580df048e05f206fd27123721a2431e859709a2158c0eb86fb28aa1fb438788230c62531c96e92af119e02d444d8f250a6e24fc28d91d501be26bc857905b0572527a184c08b072e11ac79b83091fe913c60df8e0b1c1a581c8e581dd038e45dc82d8c872a1a00f408e80670a4e13c4277c3710bd10c268e8863d0736562c85782512c0e472c2cb84f923720c241f844a9990e019c2788503240911ae8e89109072e022c254846b0a0a13ba254c4a90737162c8e1439787360e5c13586d5037e062236acebf23a224e48e5826b2b16021485780730dc23c9436a92c520b60a346f0925d23711b5645981eb1372416a1cbc39b1d7e022c8848397037e079498891ca8d4b091c998465ba9d2282a1cbd10923a20e5c277c74523950e5e32d91091d7e0e5c05a8f24872f18f475f85970a0213bc26892712372009c49f91d5072e416c0f890b8872f00cc4d788370ffa0e5a1cdcebf23a2022c1cd910908d602d4792863d127e1ccc8ea465ba2124744235c74b23850e6e8e88ff507360944ac590ae87373fd475f863d0b16470c24a839b24e211ac8e544a98c7a165a24acff51d7e382c70681bf169607140ed905b22ee164c2cb86b111d2262c26285e906e22d921cdd1b9238618f475f859709a20e6c8e591c30c7a11ae0598f25127e0fc639691d48737060441587fd004a0e6c82d92bf01663c921cdc033072f059c02c426d848e49720c6c69704da0632188c2471ec50c2649f86ff1e4a416c14cc1c7044f195c4118180844b098c9e2909107e2548440741cb848e4aa20bec7090dde2852045c08b02fa089c7058e0d278a0a64184864b29d2442499c806b1d7e08940eb81cb03ca3fd482d91cb0d2e1b52112cccd29d2442411790af048e04d41e687af1c8a4b8c188822510450c2614c822f04ea0f3413790af048e4ce48e8888310824a5c325824700d63afc1358ff506b21b645a542999c1638349e29339026a0f34123829922120c2485794e90c9601ac6668ebf0f5e3914112882325c63fd40eb83119fea060494391b8844b382c706862f255e089479285550a92475439f91c2861309a4a744299a6720bfc325817900d61b641358b4a825301dc0944227811605f4184822705ee534a113c299044e192c1cd430981160c24188885309250c46184910902fa022c113839706220b94565431185ca235a184c17d0116089c188839706120e5c0be808b0622089c1cdd339126e12c446e91b8872f05f414c808a8623382c70682f927890c2673680ad156e3c9214cc22705310c0e53e89f68533192c4a44227a6724d4432685d50c0e3b6445694fd0d4a01cc9e380851d7e382c70685912b1a15248ea83f3073642ba045c22702fa1ffc0be822711262e9c045813508a6029411792390eed022e0458893048e0c0c18482f122120a6408482e1062245dc1c683a5196d0c460df820b03fe08340f98ebf1fea472c82d8033004a289c41587fd00b226342688d0e85330a6424a43098116327c6168beb05ca1c5448f892511f61d5c37d94e886070bfc5c991088117224c90f95f901160be4a8483c685332f2c1cb84a8844f05f414c83032212196c5a48b931752089c8d78309077e11ac5024227a2122e4c0be8893045e42bc12383cd17e63c9416482c323aa416c113884125ea26bc39f831097e744245c980bb016a0c425d4c2f1161d2e4e17882ef16ed196e18194d305310c0e4498299026a0bd45a4830324850c26215843d193d0c0e5d3813505620acc7929595174e050c05981e91d7e01745d4429986060a6488482f105ca30b214cc30305fe2d245d38893026a20f4184865b1e4a266c5d484c50c16507c0308b932a96))) (q (ReplayFast.packedGroup 6 0x1cec131823b178e20e401e92e300c62284acb88930c160ed408b94190a4d0ed61da8dc289e33fcc13184f10e8d22867008dc503b235b241cd2e30dc91cee39d823b06f2098a39dcff304c607dc50342918e760a4235ac6b5058a1c8a3fdcb650e761cd48df47d584c64af411d47cf9cee0924728474f8faa3392207c027081d0a26a4f82892969155e1349356859704c431742638ff608ec13186e91fe626dc165874f13ca1f3c1fe87230aae19b4359807309260f0402786430b36085c01c80650c0631023a7c2cb136e3fcc47b8262859726dc7f987fb16ba28244db823b059652d4a4f827a85973fcc3fd89b71072085402788a107762d74131823b170a09a4165844d0e9e164ca5b854b0b2e1c7c30184f90f2216e4a2b9288970b3fcc3fd89b7107208545ae82630476013c1e08b3124624eca41ccb5d136e3fcc41c87fa96bb1d1c4dbc2630ff63fcc17b823b05f21ba44db4ab78fa61f6464549b9a3763ad426e91b08e9f1d3c3a9874d22011d3e87f874f23750b8e67d82e28ff708ec131950b178e1fec97186d4936f284c39147fb978e542c13792e3139a1cac04295a51bae494c5568b8e851f04bc3fd4263937226dc11d828f04c61bbc27587090d263912551c54901012a763ec8b5c93733fcc54e89b904752a7611d9275051d26e6a76828e936f26dc8828735220126de39e874f238d1fc6321823a86031f4c54a428f8476190c18087f1296a0b9414743019fe61fc4166844d060226dc1e087d31bd126de7f984930fe30c044dc89b70fe20be495c47f193721fc4a5a49b7944608ea39dc74d0e76471a481cb1d136e18a448149b986020bdc7f949b78e121bb458e4301978e0c042808ff30476224c36a85011b161c6454e89b9136e351c05d8dc2953b0c3c36c85070d5d0c0611d826f153a0c044e64a9d84de557a147d03120f20a3c88249b9a1fe2e1482846d5937240c496191008a03140436a9030822f00f408b83bd023a149a233c6b50576119a144c28917d11b963728fb71d0a077c8804a0783f6124a0f8c1f10a0a565a48bc5e725bd20e610884928f330fbcadc474797561e640598efe8e1f13442cb46ad817e46f201dc03b122d195649d8c870d5d09ee13d94228a031b5432a8fb68527146c8e2872f238d08ee11d829304d62a72149c2930e1e1ab411d8c1b0526022c28082f903ee562c3ee82970a371cd43a091cc8a031c3c11d850118360a4c17d80831072146a387c23b0a02164c2cb84c518360a4c17a82af18f51406149823b01161c3c60e8747257e07dc28048399be6487c446451b8a362c72356c6b50d591c3e1578c1c8de7014c50346ad8f7e1bc439145018d560ff439189ab0de64ebc97e4307a12645c41288fd68527306c045823b29d21efc3d687ab25a21ab42cb84d1052606fc17c87dd2b4a4ae43a48bd515460a5c55b87410d4e42a4940883910f61f4c36542938476022c60d87bf0f5a1ab42c985970f86404c38794e925a218a430f86250a020a4c183872b139a140c6438143023257fc1e38b1d17fa1c8a183c08b2c0e19041838bf68d5b30743a386ab22560bdc39145018b26165c262808b05f6318404185010c820f7ca6683070d5a310458e470f8b26165c262808b05ea0bdc6eb870f178e1cac4e680631822050a387c2f52b4a164c2cb84c50e1e31eea90808498c30bec0418c61178e0a2c395803900c64e646f84c61890627340bc4c418a824d4a2a9c5890aa530f661e9447208530f661e81c51e763f5a61ece5103863a7a5fbcbf70e5e3fbc82a81c51d712fde82b8ff1038a3aea3a3cbf70e8e1d348e24c1d983a46fc39791bc983b1cec3a391cc98373fcc0454bf7a37a1d048dd4a33808628ca502c63b169127364e68a0522de070c7f64bf39fe209448554beb8086172a5d4cbeb2366137c759428b85162ea25f5c4d909b63ada55bc6790cfe3fba14bcab723890a468dd8feb03be3ad2145c2911dda0a2c77b4291852e0a448124bcb9ca23ae41288e7697533c64826828d2141281650289cc8fdb1fb48de4ba5974a3fb472881e71fad2e965d281db03ba3ada5d3c7730cfa0e9c53d4ba5a2de077c74f4b65a38e429c14a8f1e969742847f38251235128160e881c71fad1cae502872a8e931d2482a4ab79fda09448534a05940a071c0e98e5095473c8453ecee704a23bda502cfed1d6e071482949cda0a63e340ee90428fe31fc482b9025052a3bb23f8c9cd0fe20a3c79149cda1560a6c77b48dd9fd2094485147eda14a09447f547499f1a0944812470f8f561904a57448d932a116a11dc749011612343f6870f0fda1efc3d587c3220608ec3a091008fdb3fcc4e688dd0fd919560e28e848b7b195491a85bc8fdb53a44e686f517ed1d26246808b0fda1c3c3e187bf0f561fb411d87488d370934849423b8d361bc43558207041252bc3909235093608ec4fbc4931fe51fb63f686410e911fb6a7489cd0f7e1bc45fb82bf0f561f0c24887ec937326e40e081cd1fd926e67c681d920a526368a18feb06623dda3a4c7490e9e47124c5d4631615150631d854092f721546e6415790aa055a4a9cb7702c22a824a4c88907ed09ee13d8ef704ee3bb247bc2c9092109ee13d895291bb0afc24848d7848e2a8a45dc0ff070922b60548041260d22a60798c1c9127321c24948758ba21582429d3390c96) (q (ReplayFast.packedGroup 6 0x1b140b389f90c661e143f444d786ba02c41c587870c7a323c92489dd0fca17ac30388e910a61fec26b84e302b24a0c50c928a89af4df41c584d7111b08ec0ac882f95162a4c54186c725ed135e36284d68ff71fec0ac8a6e8ff71f4c000815914cd1e1e1ae816107d61dee0ac830089af1f4c945435d810602c41de83192a0a0f041c587870906122417a817906ba1fec26b89d306720c148ad8cd7296a023c94f888d1e11135e3bd84d719f60c143ec915a8ef717dc3bd87d90d8a058458a8ac68ef70c140b087d9105e1dec8ad4787810654141de83c101620e2c1ae87870ff71fec454cae7191624bc63e47fb8fb225343fd816115b11fee2fb81610ff62a6a3c3c3c1077a54141ae831907161e1c4e983051152035c08c80e914ba2cac5c88d1313ce0bbc21788270b06437474090d90b2602cc23080a31df529764e983050f0a2aa466b8a5d016602dc7404aa990ae2c7ca268b269153274c0a18cfd08f222a24e9caf5196e32ac497c7d3000122a61c58305125e2cac5c882ef13a622a2497c305125e307466b8a5d016e274e7d983431ea524be182885d1e8e12141778c1b21b11e1e1e083bd2a0a0d741c589d301ae03a43c387d919f6162c927816115e51e1e3c387d902c22c8459487a90f1610c42bf8633125d1e1e3ec878711e6058455483e90b161b14ac249d386320e2c0a18cfd0eda11e44e98cfb02c2560c57849d3860a274c27187d91e8e10c4177848521b1274e2fb87d9284a4fda1aec97506ba24524bac9bb19990d763ec835d01ae03a468b89d316c225d4648435d86320e2c0a18cfd0eda0d743c5878519290d760b08b0506ba2bf267ed37525c63ce220ec5f713f227c43c28581083933a674880b71c7d302e0748c0a999b33748bd8b0293b32a541c089d901925072605c8c524a524560b08ada86334da448a831893a723cc4e949bb8fa63372454c7a9115110ce4dd8af5086630524ddc42f137522a63c588a893331f4c2b3494d82c22ba2437c057133108de5738ad519fa2caa115caf516762b52058c7af026a3334681822b08020984058422b8886121498a94e90446302a058c4910b4a1ebc681813507fe244c9568765080208dc6668ce9079a091c23187e525b2033c23c9215069a0ef44a6836706c608ac9ef877f0b6600bc33a86a117fa133c05683fd0b2617a40588d0b033e20c441a886f10f210446fc8d8b28ca1102685cd911b0e02ec69f4d03826a1ebc9f843018fb20c0250cc7d3143133f638a8802868318dca8d8340836f2a548b089fe836b06dc0da866b2655217642e8aaa99f7058457b4ce9826a1ebc1dd92d92302088c9f84cd78fa62caa4d1c9a3015d31de7e58b5f0d8e31da666c7af286d305e1778c168347028c0d14cc7986a45da5a2c2ef05ca2d120a6c055029912f633686710e4612f2662c7e72419068e26681a289cf01542734caf8e2a4c3216ec2dd123d32368f283d12185305e90e85850d8e458a1a5c6d900ae0d2c60b4c7b91b21abc18786d30cc653aa1d8c3b128924d6c4d2885a974f282c50a49d994c210b4520480387562762254c1bf174d07e60fc84a8872b1f6c1ca43158fb2200a11cc239062926dea6e89b6859716841654105820a47f22b7c7d30add1afe34186be968718745a14a33857228ca5f5c2ad17d507be0f7940698c3082c64340ed890a03b21cac41f072906861df81a0988307d4703407f8bba01fa5a8c1bf16a130ce0528037270d2cee21d8c3285bb2cec16e4117822e442260ec7d1022d306e218843715e9185e30b93ac80f703dc03d4893883e224a5fbc3b325d92fa60b08ab48f4b1e946364bab82ca2a0a5d4c1c71ce12e6e0af89f8970b1f6c53d4b6599da330c3b78cf696bb1f4c67246cfa9221b3a511cb0709322c3245dd47b1175282615882fc940f02149de80730bb637324fbc0fb077e048a4f4c9e9003201924f4c065276200e44bd49d98bfe1e1406d877517351dbe096876e937333cc1d58c66936f0c54910494194c64dc452b49038c124d1247bcb1107562b72450cc650726326244ac60927c5224e21b8435159520fe331894090732a8421b8b668fe32a840ac8a0c8d9f1b3c3f847f58b121b0c02987f525291fee3d484311b3d1fc6a458aec8fab0594525473b82be05944f746b985660dfa2acc635291913c62bb958686d70db41b544ef912a27d21dad51524450e6e9ce8648851305940af89e884c705940af8a008477014402a8a82830b4f9c50c408b8116045e13181850512045c11d82ad14450a2608b823b030a098c156883f022e061413182ad008607cc14489710896123a144c18505f2098c08b823b055a010c50981bc830b098c14481171fe6124c0c284908513098c14481f913ed0a267f982630512045c02187f112e20e6c1dd81bd0d6e1ae4336804f0b3618ec2e5807304764af41da85970ab22a1c24889d9096e16cc45e43b590aa56aa1cdc39b03210a465d489b885133fcc13181170586124208bc26305220a240fa8117107e08ea148c11704760a4441f87468523045c131823b051207dc13792bd1206527c3fd94b485130a4408b828904750a463ea81179fe6098c08b82ab05ea0bdc14882632a1a08ec1da83bd091d0a4608b873b04760bdc9718bc705ea098c157890305210ed65098dd70375045e08b8ff286df0dbc277411789e2) (ReplayFast.packedGroup 6 0x2cf2162c7850bee162c04182c509ae217c5758a9f07da1d6c06b8b0111e624521f6c95b028604c41f644d78c660d743ad8aa487db2d4c54f42c58d8a1e8c3c285f70fd2183c48e4277858a22f40db84d70f0e487c041827707d91e1e49a8ad887db059c4a8863d14de2a2c53087a912f618cc07789d9151e0fb40738cb484ef162c00582c5117a06dc26b921f010618f44d08c0301ee0b941ae831905c209dc0bc84e324a2165c87790ff0646437213bd3e9010e268438a921f037e09dc60b89b3194e04dca5e44d7a43e170c3c285f7243e002c1728787102e1d8c0bc8417133250543198923118e0c640b38a4b09ae296a40bc58b0bee2cec16f8167086a29523c3c7850bee4e64601841706ba26622e1c9350dce032a162c14513460b1456b8519119a210c48f887715ee0c9c58245198b16059ca638a0114322ca2162c519064e0b143c389e10b160b7c0b3843513e50b162c583270f0a17dcaa1835d0b861d8c20b89990589170e2c585f70c8a234c47d87850d8a1fa4a0983a91589146628c85c30f0f1d8c20b81670f0a17dc4f689f90c6626622e1c78707660e744f845198b161e142fb8083001614643b18417262a035c074835d1332209caeb8acc8a331e142fb86c50a3236d43d1835d0fd11466362879305be2b2456387a91659135e1c993f7198e0fae19790d4858b217c56441b78b4a52520a2c00b036e57741628161028a310ca8281591481051600581b7058a05841f58145213a27743f28c8f0c960be40bc859126fa135c36c888c828b05146f443eb8e2a0b9421f808f064e002ca82954319ba346c09688770f52344c4908925124e160c31a88bf249a201c47d87eb0eae052429485c3018644f42d442c5836e002c0a295dd1346058428c8001058a056451c42c5836e002c0a295dd1346058428c843f058a0faa28cc001064e002caee950501f656d461c95050002020c00584b5169a33fa193c00b088604d4430926c858b27743f2856305be24420dbc145001606dc84e87e505ea123c5d98460836f05840db8145001632dc079843d102e337409693710f5237a44908925124e23ec3f58149016e023c04880b91886346417a848b058a03a418c832719150b166898087048e346c45f85150a32565438582bf058a1d643ab86fb0a5209cc9f590ed206641f435381d1267d205e21e800b028a533c6898c430b06023c1728715123e09dc492817910ba201c42588fb01860a84a049412836f002c0db863d213a54143f2864b00020be40bc86d916f6205c8cb41b7828a06dc0b089d2836f058400081b7199e215c63e41b7887a0004041814500164b642d294cf187212d467f81592bbe06da567c6090b66209a566cacf159a2b4a579c00b05ca2cec0bc90f495b30d7c0654a3d896a28f2554cc4d27d110ee21d8c3e9507014475381590db520be11d882e94bb533c5814a43937a32d466a4a19907a302caa349998b1632ba497cc0b10791d8e00587629223002c0bc849291fb0eacae248e980160bd4afa483ba08e461c0e98ea4902f0ecca07839d148504de01c8827026d1fee6558c7d0f3e0fa23d1c7a307520e3c57b47a395b20e74574477b9952091232ec7432201179643293690255174602f95be8b67016cadd45878b0e179426688fc8b0f3a642b0862b02ad154623c94ea89af39b40354433947e0d5c52f441d88662c0c2198c210872324a06ecdc91b8e03721e3d017232e076c76f4357873a065448f843b1676161c49142dd887610c4610427788761c5416e4193871e0d5a076d5d7163102c62e885e5024d01fe4ba84d7036d002e0c988bd010604bc90f863b016201fc02782d907820be464780e7063203b4248841706be113413b800b0e0a09c420e83c70aa110766898f6113ce0b942c1885512f62f242c990dc8017039c04187c30f7e497c2d987ad29d6081c10293d70b2e12f442a897b179249ec005841d00a6342466489991949107654a84b5150109de0588193243e22f403f804f05b20f04647831901da039c13b81670602107213bc0b1032622f403f804f05f2323c076849106be113404187d904ed1076041812f0c761c141388ecb078f1ee4a7189a510aa25ec5e4852484ef1f0c3df925f0b661eb412294eb040e07b410293d70b16165c861911b04ee41a2076c19301da22f203fc193243e01fc1e343b1a1ce0f4c843407f80fe064c09788bd243e18ec0589399180654149f480f705c2046c08c8319090a120c2268c591be6107492f886f07624f5c46c859716fe2f1c5b585892a7901fe0c9921f078e18f40c9812f117a487c31d80b12732300c9f480f705c2046c08c8319090a120c2268c591be6107442d925f10de53ac9eb88d90e0e1ee42c58597178e1e0403f8e1f08eb1d842f4441d8f7a3b2c3128c7b178d0d76319863107d1064e1ae80b10326013c1dd82d9191e11d420e8b0514022cac32e8af6883b2cf420e89ff19ae135e2b389d2883b1f643d4816713f218cc20e44759bd205844ba89d30ef6215a0c9c35d09ae064c647924913ba1f9430388e910a64df436d84751dbe3b343e988168327135c1ae80b107161fec5818b2b13fe2c7c5558cd70f521e1417786c50bfe01442c187a3162a2474484891115aa105c421883b100e0bd4a288bdd0e16064c61b82d28ff7135c1ae94670fb20e2c6f487878b16)))) (q (q (ReplayFast.packedGroup 6 0x8a45fc8bb1179e09f45e09543032610dc68287851246231c98b83a91166507c0d08be5096a1e8213ec229179e1f7442b4229845228ac13e950915820b145e082dd082e11143d0808f17621e2ca848ac101e636d40c987dd25b22fe406b877507261e7ca8c89090c22206a16ed509158236d40c98bb101e604d43ee87af17f21e2c1ff83930f3e10f45c642c584fa110c09a87af26ae100213ec4e5032a13941148a2b130e1f7422893e901ee14cc5e087a117f20e6496c8c031762035c0718193291a2f242f887750c1e1f2c5f842299faa261ca4a9496835f0e945d8419582be2b020c9c193011a2fd20c9c1950326058455f9509035d064e5e68193035f059c5144193832606560b584e48327058455f9399082e03dc3ee921f13422efc5d79371060a248c4928e6b115606bc5f18229116606540c94229809e49420d7c98502c22afc4d093e90942582c5f7419b86be14c497c419984b2093485390ad0f2e424a0a2d5cf028a40741298fb0828b093c12d90ce81cb0db41b383fa809301241b740dd88020d8499e4007aa860374003826f142503762cd860501f6551c0cc8f6e80b33b7c0e2906e800f1e3c335866901f618142cd800710da016406e8387070a05147b786af0bd2066c26780e507de4b6a072c66d0c0a166c0b68bc5207e16e43dc80e5242d05163c780fb0b36181406e8385070e2ff431b8d5b028a1f74459819b0d9a2f842ca8e212a861f9a0a2cd7d1abe0fbc27540dd8f1e12dc0d781a918e622cc6be949f1abd0166003886d0f1e03ec302859b077a0efc02c84b7035e1ac41b483630c3e18841ff8d1f1ae20374a5f8e1103b222ca02cc3bf077a001c436860500b206640a282291a42353c08c84ff0b7108a6003886d077a0efc02c863711662cfc3f394c0828b18dc436822911662cfca608bc5028908a636c8d4e800f016400580070333187ca5587be80b3166c30280fb00b1001e138800b01f618142cd8269000e40fc1628d4c800f03ec30281090b361eec00380599ede551a003c2690016091c350834d0c6e3fcc6c08ddf1b760b74717827d0dc60b7c3588d950382066499f8831106e354441292c90ffa52040c082291a76386400180071a9a134402c42df9c5e17743c793cb0d7638a40d781d91a850b766ef94751c5252dc3a88e20858b3dbc30f94ab0f790a7e3348bfd0a4909de1298ee2834311240d0423781f6213c1bf422b9916462457341b992ae00820a2c7bb207d04de09f8235267901ee5b68cdb19962c6c668407183722772005c07b0fa2002c03895050c9a4d44647864b213a24442ea94cb0db201ac2c884b105ea04dc0a2921f1b9a09bc1358df30a9e396c11583b328420e9c629422b8e5e57420a2c06b0db21f4c54183a7285504de03586d90fa620ba038c07b0fa2002caf9807b00e20c0411594b5156e05143e8800b0926244424793df074e37a40b3863b243e04bc7b08cb7063209ac38a91392bc2496c35a407180f62adc0a287d10016124c488808305f22df423c823701ee487c45e93e918060c640718df3265e21bc5e481371552164c93d8c0900e220ea11bc07b0fa2002c24982f916fa11e455b8145091e52d423095430e2a08dc383878112e61d948a44237a0261efc0a187ab25d61e044d5914884571f4c03d41799d260cac727414580f61f44a74800b29e103b69bb8bd881b718c406d407b828a002c13b807b01da08ac31b909d249227743f2864b05f205e42e685d30baa2084035823b1d5e3b7c0ee826b1cbd08ae0768b2b152a487c0db865e81db020ca8289e7165625ec90f88bd2732268465b8d1301c6105c3c58c3f196a346203dc277028a002c03d80ed0c6e427492489dd0fca192c17c81790b9a174c2ea882100d61b1413583c681db051413b807b0106002c076921f117a23a40db87850b860b94115876302f2105c38a9415124624944638807109608dc2ff88fd0016331c87a8bd712e61c9c9c6907721aa0cbc1bb42378e2a0b944a78381142e25ec48680870d7a3bf2115c4330bfe0ecc16240ed80f6002c4ff80ed2bba0c9c56a833916061e141728715096a50543d48b191246231c115876302f227fc2ff8ae7046e4f7c1d58b2721ea2cd46638dc10c060ff419784c506ea4352115c5ff17ed03b603d89ff0bfe002c57a839f01da1d8c0bc822b299e01fc573422b95ea020c0058ad508c20b9438a81350f5e37046df8af3163e18bc2c18b4321dd03b657a85ff00161b146b18a5d045501ee005950501da487c45e88e9036e4e644d093e91806038c9b48785082e0b9404382e100f605e438a94151246249446388ab10961feca30829f0b06290c4488973135656343c08afe81db541400580ed2bba0c9c56a8339096a2c7c58c8583283e0b7c55540edaa0a020c0058af505ba2aac3b1875b164e03b4a678ccd26e2248c463879f15cd03b6a82841712da2b5498a84b501da209a16ed50515ea25b400581bf05de1b141ce835715aa0bd48788dc11b7e1b641a595d722410b163628357162a324a03dd5090d8a0b1449a86e7182a308403d82dd073a1ea42f5891c858b54241ab8c93086a0b7c2c18caa84ef051400582772bba23a4a6782c512de2bdc5828da30a310b16005814504ee0bd4aee88e9299e122c2c58417058a0fb43198af113f22bf42b38ae087db1e142fb863d10be) (q (ReplayFast.packedGroup 6 0x10961259564803b447400e90f2839f39247c381cf1f3d0fbe3ec89ba87db0fb4808824f21890fb612d82531f510f1e1e383ed03ba077c75743eda6923f921f2c24b1c910e9e5b78b7509322dc21cec34523410e662f2923b0256219490a80cf073203ac2f287b1026a17842ea88f1073a2f144d2866f003201e442a85252a362d221cec66f0cca002c38443998256219490a85e500321ec45cc43938ee619f45bc4287850e369c70b8d4a81a71a3c0694387864a2d3a1c2cb3d08120ddea37816102ce27ba19cc1db1cfd0c9e220887910010c563478085277a006c48242f99ae635d431742f58aee160c2c58d0c80e34d4443a807085bb1f5c20383a526f2540a139c9ad0c9106f686b8fb70666441a0b6c27302da02320dcd009201a1eec80741a1803206f400a804312f5020e041808c82d34904046415b8f1610ea057c019122501a697592e7252100de98491ca803f0b844544019803e02bc00c849b27fa0e14435401f815e006424d93fd0b4a00dc00f815b129e26f44d389471391007e057801f12da1fbc4e4401f815e01a401b801f1f0902be0b280ae82b7006424d86011016530a057c16b08c6006424d93fd129e1804a61880b070d01a600c849b00d2279c30094c3003e272c9fe880b02b501a600c849b27fa25440348169139501a62d289bf015e26cc90f8068815f006424d93fd12a200dc2b389a880d31fbc4b740378fa253ec49b8018803f323c00c401d8f2e449200cc01900d218f41c28377003a389c4e5401d82be00661c285a5006e0ddc00f801d003225bc4af896712b6540c2f88923118e05340dc4069870a00dc17a838500d20be401bd5a500160c5419380af04d6068416e8037126a12f42b1899f126205944a14037806e127c24e80a5162d0b7600585a50ce6182416e939910160bfc1708459077e26020d0c3771396271c4e189c109322672057d5a500160ce44c986710cda1c8c49a8377015e1c5489440af862a00dcad28339097a158c05780870016264ca7187a70b4a0ddc31c86710b3a007c24e801d0032191c3db94eb274a4e6407b8f83082e11642f483bf0f06483c0d093ee867304bc00f82dd2ad50c56ad2800b06720b7418a4339ab4a24d40058393025e050c06b833902d60b844f389e30ab227521c9d4e30f4e16941bb89cb136a27244e18785086a17dc1ae959a871b10a453f4315862a0ce60b28338864f00dc24f801f0b1a0c9c91e4387927a25144a8857112590dde1bb838513ae1f844e14385803a0e1a1bbc7d1006e19c4339801d0cda199ca6b8e6d0da24ce41c28377070f002c04243858cda19cc333867129ae1f4499c87e1133d0dde00c80650936272c4e389c1127a1b0c251895486970d2c23b847d22e10d2e881847321e50ce60b5894e864f30cc25e43158b8e24f2180c25b1f850bd617a895e85f3057c17ac16b12d90b7e23d8c1c85bb007c61993e8858b0cbc114c47721ed06be0d790d508ee44b20d7c47d08e6435a0d0c9071009066e65f8cb9094632ea0c9c193159210ac60c4193887e10a457c4099871a0c1420387750f3e0f943fb408d811a059c0468161013227ac04c819b09ca24cca4a8a1f2652286c0468a250c6616042138a2c8133066c2728099032602343ee8c032a8636d40b08ab3156a4dc449388d5157602343ee86330b0219142fb8ac281330264272819b82d602320a6c785264102661148099243e053404685ed0c621f7455c858b0c8a233c92682c5243e2b0c90f808d077a03ec305812301ae4c745584099811a05840cd81af11a2231c0d087dd01322b0a162c16713d5066e0db819a835f1f7404694c70b1602320d0c19b011a068450e950905b9066e04685ed0c621f740cd8bb50b1605843228ab3119a04bc4218877172a0d7c162419b833625fc04685ed0c621f742c58645119a210c48f8161156a2b6445e419b8f1602342f686310fba10c428e414d829a22cc0cd81af011a18c43ee921d119a210c2d182df123e4dc45cb842506be2fa216fc08d0fba2ed40b0887715662e541af8424829b066c0d7808d0c621f7490e88d311f623449b985850bda1b1c16f9413182e05340b08b950e162ef461d8ab285bf023431887dd243a234446388cd108617b4905937117a10b760b08ab2858b53d406c8087062a2ef20cdc1af011a18c43ee921d11a623ec467924d119a210c2c285ed25b2035c2d5876d24761bec16284450336247c38a939317850b1609a876d24761ebc869427d911e527a0d7c229035e023431887dd243a487c46988fb0b0a13442d1827d1166013c93682f7155e583ca0941afa43e023431887dd243a23342d181af04522abc224827d084a22ca13ec08d0c621f7490e88d126e616142f684e709462aea114c161011906be421808d0fba21dc5f441a182ce023204cc79f156102360468098832b16b461994f4813306842728195025e08a40d781a1130e3f5451593e901ee4a6404384590132027c052882717e22fe45d88229179e1f740d78bc126e2249445581a109ca54fc2df861717c906be1148bcf0342139420f87dd04fa2b04097885917f21e84a8181af05ca24a44408481080e2ec213ed61503430684515827d243e525a13ecbb1178206845158229179e1f742b341a184522f3c3ee81a11582300c90f8bb103262f049b88923118e1e7c5fc41a18fba) (ReplayFast.packedGroup 6 0x244e31e89132b6d15f6231857d2b6d247604089df02d9244e170863d02ce499a488cd93275214d20b1c163158a0b8445e8a2f01960d7c488416382c6057c5ff87e51226058a48ac40f0c8623f20b1cc0702ce058a489d33913b524460b28bfe82c7244451782e117fe058c562491182c22b141af80ae916f25f40cf4249849609221c3c1c3070d05363eb814c853f188c14f40dd8f5e03723b8d43f02d901fe03f800a8acb15943b8438d8fae0e3216ec41f05b90d5e3e98356913f00b4716475186ce379232ac4370c5d090e1218750875f084432a42ed875e0bb21b2c8b7113e128c31a8364920f18dc599428f954e2e2c0008b82845308a48ba41238c4e0a3c07d89f70242048c033836d174124160978d01061a1462480ca971c9523f600488fd0496094c6ea48fd9b86093470148f387a20f4c86c48e9838e39a246dce3504a638c2453d255114e27b245fc1c71ff122ee6248ade860f0c1c45d8f9f04b6426245dc24f04a63f7a459c9b10012380c1288d6a91533cd41e2821c914b11848c543ad9302179418b886487270e4c1d648979c9e09547414891a0c23ff40e28ec4911f083c17f488d8dc601bc835488580e6010c01048819a4e349431745b59ba2374c3174205840a4b52254c5472bdd0e4e25483928b470d341958015005e00f429590390f1e21c407585a30b6a44c444083df226922060168689038e4e6c4188887081a12aa438c32b00723c1c01e903900ba0f9c89880b70172435489988712112093c146806f04de44dca4c8841252e06040e38719226921d61988f81038e3d2a436d0f10e5a43d22f5c63b0bd521ae0ea8e8a90c321840e38f5b0662437a430d02d06623d2242ec893032506d61b181b490af010c592483b974620ec0ef8fb490ab0e9c5bc484f8b2a208a413c82705a1212e8a9833323d520ee0f28ba2905f30cc28c482b97d60862413c369059d035606a80208a3b166c2308519008a14722d2c8270b4a443412590b48b4b09642d24827a352428412690fa9043002c03f8492903712f40a74817983a382a407c8bd02063734073807324d6011401043bd81f60ef40719579046e002ca5095d90ecf01a438492908cd74b6407187af026a1824623863701061c14117843b26ce4f74a3492150f821bb42928549168619ac3b3826f034605ec167427f825e4a649f488bd0b7e1162123c24704fd202e12392fe810b091c0424129848e04a2046cec1011920061238a06862b091c18a4137826e02323fdcb7d01191fe69b6808c8fef25dc04645778aee02322a8c551011915662ac808c8a831504046400b801602323f7c247174d1fa61238a088fbf091c6eb47dd848e236a273c4e701191396272808c8f972f7c04647b397a602323d8c24714151e8e1238a128f43091c93e4797848e203a2b6c2470ad90c2e123830a8f0f091c5984773848e4ae23b1c247258d130612384c08eb757940464751ab020232120c24704811c8e12393f28e13091c9aa4707848e4d5a23ec47d01191c16a47808c8dcf091caaf46d1aade023235dc247294d1a3e1238d388cfb091c9584675848e328a339c247280919c612393b28b6f091c2db466d848e4a4a333c24724d110ce219808c8cbf1c140464617848e4862138c27101190996132808c84d709ac046426f84de0232134c26901190986130808c846708cc04642318462023217ec24705f91846383808c85e70bcc046422f845e023211ac235011917ae0818f6e81db03b404645158a2a18a444b45dd893a048a2e3cc1d22ed092612682492352190c7f345c5a7d2170e00592b8813317c404c45bf813e10ea2dcc13525b21ebc2009445293e088c91d43b9a7d201cc0718021008614c48338c0301ee04bc31d8c470c1222541e183b929ca17a45518de526790ee69ee933d293e48ec993885b0772063410b44d3807201cc21d44bf8ad630fc2e28b9c827304e4010440f8012103c12582491ad5103e6e1824f1ac10f06121807702d909fe31b81432852189c9de4207917a1b3a0aed04d1d62468c8d38de1235101fe0ff8207040a07b412383c1009e0b641dd925d250a168c49588d70fa212142dc827f015e1f7c90c860325fe01fc7b084d3097e05743fc407f80fe0c1459e407f8b7e103c0ae807e881f29542078a588b7f2bac577840f8d86459a13fd0d7227e450474a903b228a103c13f8bb9110916e61e0804f05b2235c24280af0812091c4958b3c897f337405784be84771cd47df4185847606122d5d1710f2e47122d2c25320f516762d2859d2239169612582592189007600e85a504a64cec4c490e88b4b421483b879720fd0bee00582fb09151676129907e810b2e3c0424189801606222cad2dd1055161e60e91d0803300645674585803224ba2bbc0191a29156600c890081db00640764541803250ca04ec019013914ce00c85868a63006465a452b803222ea28ec0190a81146600c897a82af00640ab44e780321eca272c0191149135e00c8b528277006409d44cf803255fa25ec01910a9128600c93d2893f0064b06449d80322e6224dc0192745120600c852a88fb0064a7c40cb8032032a230c0192ae103fe00c80fe827b006409e444580322f52221c019247d10fe00c9396887b00649bb443b8032209a21bc01924a510d600c9262886700649194427803219d2010c0190041))) (q (ReplayFast.packedGroup 6 0x4b6427540918122190c005840f1abe0902048c64300ea1352038c3e51c95006e321801b047e214403a8492803708fc0058153090e3b5c0a187a30f7a10f434a8fa5003601c42e287631d1203aa038c00b047e054c24387731c8a1c243d187bd087a1a5c4c0868b129e2144048822b00e2036458e8ab702c6483479882952185024600584870ee63e94722898105ee0aac159844900e20c6c0db80d9163a2adc8af900f240e02448c7423f891601b42474153847e050c3138153001609063dc8b32847f054c3dd848f10a21a4c00587870f720504336823f0dda4bc440f88170012093c3b980d9163a35ca11fc94d0015054e3dd87b900161c8c2478851001604ae31c86210c3a18dc17a94b71bfa0be41278dac8253079c1ea407580da002c03a8d5f081e178400541139bd21b14a33407582da01b6095812900ea044c036800b0b8618e40a9822b0f6e0a1c2ae4153847e0ce2095c075090e04ac120812f02a61062120c12b001601b409480750c721f9408987df12e209041158b1d050f188c599424191662cca095c4870c5a050c065862d0286002c036812b02521f94089848709121edc3da87ab02f626041bb83bd087106de0399594825704a4243936a825301b400587a1036e002c03b806d0cce01d431c82410f4204d44d283090fca1224aca899b29fe04a406380eb25b101d61438487091201b41f6936b00161dcca7a82fb0fca044c03a8141026210dc26b812b060e05ec04b83271bd20e140a381a705162552095c7bb02560dda143c487091201b41f6936b00161dcca7a83fd0226050c14e9369064e1eec14385e502c610e448d43278f2605ea14ec143090e122403683ed26d6002c3b994f507fa0bec3f28113077a4f7c193837f03ee0a1c14b829d06ee1cb48a442878f6e1eec5998865050e058a193c76702850a760bd809712ae051c14e8ad082a718ac2a48152845726ac3c341dbabae10ea089c6430016044c0c6c7df0885044e0c481eb0402121c244800b0cda044c1bf92a1019e1bf413688f101d5044e08984870016063449783fa831b121c005818d0ee653d20c6c06d03b606343f2841c831b002c3b98fa500f21f940058113090e01b40c641db831207ac089806d090e1224005863d26d602bc3ef87731f4a10dc03c81430cda1f043d5929106fe1e4c0c6c18d13564c620c6c0d9163a42c48f182532349044e036800b0c2e063206cc56305ea13ec2a9406d8fca121c036856302260bd405280d902aa18ac9d541138fca01b417b811302eb162c2c18b868227173c03681130912002c0ba877303b602e47898ee903863bc20edc73103b608ac1938ff104a61c1c7d6432785520ad411fc0b9012d08ae128825b0386415c154902483b70c1c0ed82a904b645ca0edc30705523f820bac17500da158c3dd81db2b12154c30582f5298a24620edc2f70dce002a0bac2f700161b9c036811305ee121c244800b1bd21b149ec8b8f07023de41d9879712b501b617b84870912002c03681750cea08ac33286930fca3de40ed422b80da194400582f700da19d40ba848709121c243f287bb26d6076e4c080af06ed02460ee838716b22a6c0488eee82eb01b4089848709121f443f287bb2b12002c17b867502ea1c247bc898082eb4e6437d82d7045605d41ae870b0eae23fc46a94c712561912036c5cf00d9073e01d8062832f1d7c45b4187830e3f7c0e3904a80db562c036418783a207747ca872d1f2d01b63f2800b00da0ce20bdc8e51695025eab38a7d04b605ea036c00b0b2614ec3b9800b0fbe1224183811305ee121ca7a806d28ce018c0ed8c3d04a6096c0e7406d80161224183811305ee09d42438fa500da025c0c38197214209447f34197a9ea065c7c68ee706a6051c3808f79046e2bc20cbc2511dee40940a381c30e022a920c3c9512ace3fbc82a814703860d4c01a823f032d025e084848900160c1c0898275090e118c4728097066e093c12d902b0386061a04bc487001623942448fa500da53d4183811304ea118c0bd814707063e547d58353006a0f44193809687071c047bc8afd08122b82089c00b05460abc15681130fca173c7d280792b2a2c7417a83398fda0ce4129825b1f4d0ce685e824f2011076e0ed8383049e0ce20edcbcb03b63fba2e7c00b05ee4b521c1c17b016609de72482531cb105ee13b956682270e0c15682f7090e122400592e30f461f7c3f287b706f2259c0dd8113174a519c0bd80c70b9e2cca089c7a3022654322f0c7b716650e0e4af83830912575c30582f7090e002c3d1817b0376044e0898c40870756644af8489018e0bdc00587a31f4a1edc0bd85cf2435044e3848f791f4a1edc0718113063e0e0a089c11301c6486c18f879a82f7031c093920f0dfa17840bd495f8fca257a4b3d3e502aa04040dd495f92be0a8c243800b26d60e124afc2ad090e53d24add09722de093c9718fdc92af432c8e6824f203125560b183ab13d9254647291a8929f1bb4543894d8d264a9a4a3c787056626aa4a2c62916650fb6383800a852f0fb414b430d861a050a4a1d5050ded24f64a68c8a926b006c7d2493398a243ea124c24904aa3e8a472c8e504a6093c7fe48e59f46096c85a443982c6239456d8439188924be98c866524290c361868fa4925b1ebca0d9444925717dc6444929800231b248fc2250015) (q (ReplayFast.packedGroup 6 0x45c20c6c11f006e006423c93390f76050462386090dee020c0ed85910876097426795452b2e0bfc14385d90c4615841598f7905b601a41c34019a6721ed43dd811f0c6e0064041807724364adc45941278c7a4ce43e8811f05c2107492f87bb0c12035c01b951f12860bfc23c8083099e076c02695972a8a08a463b89cd07ae11cc2348f11230a41247ee917d005a0a945c49096806f182499c86372a3e047c06b80370f6a1274093804d00f6020c00c81db10de11e4acb818d0a7e08a20c6d339006e1ed43dd951f023e18243e88637093a049c03d80830032076c23c9597093e14fc271818d074e18640af86da831b138c1d3834b074a11dc445407b8e0e24545994037823e038c99c8637031a00dc21b8021010601cc03c8077062a24549f4862f0f6e0f04352807b05d606be162833b0652435a03dd3390fa218f420e834b05d21c0400e8c7e806f182408f818d01ae547c99c87d1188e005407c85b32bae133c38c95972a8a013401f82f724761f0424386290f56166401b8c7700f643c4177822880f71824aeb811f0b66311c99c87d12a3e035c0c68015099e1c64acb9545009a00fc17b923b090e1f0431487ab01f2166401b8c770f061e9c60293e90ac601ecaa8846d08ba116c3c7843d0d3e32cc114949d0f920bbc385933480f74ce43e8863d083900de3c1856310ca063c65986610b221e442b0837f0e16105c0d7803700f61f3449288fb05de502c3ac81d1058b0fac87440378eea1b141d4803721e106be27183a70eea0e940d788b5058a45ba17bcb510452138c1d38775074a00dc45a90f084532d7c5aa8b5b2a622d5a0c6c18d0892311c08f827d08e20b8499c87d10c7a1074aa8822908b6240c244801903b61c6463b911f05ee4722244c08300ee11cc99d4471823e0b8407193390fa2182431b863d0f6e13ac24e841d024e554422d84710106245490d44719f4a11f4295427d826a4cf413e923a8893047c0c682e10c124ce43e88c470c7a11c418a84cf03b6107438c8c7705e2447a0c6c11f2a3e182499c87d1188e06342438471062a133c0ed87192b2e55142244487a47601a2224cb5109c611241d283a6862b18dc18a4471823e18dc00c8315810601e403b891529ca0c520c6c11f0c12219432184710032020c039807726760634224447190ca190c96a9311010618fc26781db2a8a063488391cf0e8a4722224d0f7016e3c5a0c6c32321ca02dc786411f8c1218dc0a1955b270a063408f42f788e208a216cc2f705b10e1e31186250ac2100c15986cf1bce36346b783871bd905ee22d817a836f182431b8119036e050a12ec017099a359c2c841e98c12546caa384b126721f4431e841d04ba11240f4425d883a068c9fa85b308be16e44c180d707164da412e848319ca33dc6618ca109460c148a744838f0a0004a268b0c84bb337c67684b5184d07a699c87d10c7a050c071951b2a8e18dc01081e9010601dca3482eb267a09746768b091976326445089788893182421cc14127ea10da1f2d2d90f5e3de422783e484bb09740008a2284bb1c046728cf729de128c2f785350c6a22744518813109216a41a4834704b9107656e892918c903366328c63019a31a220cccc102c22be2204c09d2b5e00821ffc08710650fbe3aa87cc87cb18e40718135004207a403b928e87ab01cc13f43bd859614c21cbc44f25b2088c3824385813a157a1c1c36106c60b5213bcbcb04ee096c1278e7e8703088c0a083fe86ef3c7c77688db1bc23c6a1aed23b0f821b3c22d87ad101605ea198c1d31f0d0c9e0bd936b0d9d0c6e84f824f1fc90bee17d9029038a39f217dc1df038e398217bc2f720be071476142f783be23a216cc2d91ff50b9e0af816b15550b667c781d31ca50a765f98956852b096c1298fd919664252145d0171f32074c72f4287a7320ac49f441e783a2079c723425580da0bf211dc23b04aa355c1a18d6484ab0cb41958d528483370c31385b51b0a36f46b0832b117d08fe37a86e902d908ee6f18d6b06623562115c039004106de313818d807610da0a9d52f029904ae07b939f176e046e21d88bc818f09ac1888113018e4f7a089c26b03fe4b5206cc59f0b36151203ac59b27d501960418020806f0bbc1788b74803701d400d80650912190c00580d9006e17349a887070116002412787731a3a02cc69e40d98016190c30f8707025500de032800b031a006c49a848905ce06340058b330f5e1eac3dc8fa5072e0504978801b00ca122404584830016032c32192a7036e1a5400d80650912022c06c801b00ca1224ac58643001600dc00d80650906032c03a81530226046c9eb41b780160b6494884091d961f644ba418d831a002a0a9c01b00ca1224045800b09d6190c2a9859702a6430c127900e82a7122404580d9801602461f78409156d01d600d80650016082c3ef8085086e2ab2032c01b0c86002c048814101b2046403a849110a2357c20792f1254e1a4c3ef8065010a16dc027407580ea002a06cc00b01b201d6383864300e903660a9801b01b20b6404881410c86002c248808b10a201c46af840f142a4bc4953868b27422a7446c81e503be1ad411d415382a6024206cc09101b2054e3f2800b126a0b9a06cc64300161c1c03a864300161c1c2078fa51abe01e450a808b081253941f740719202095403840918122) (ReplayFast.packedGroup 6 0x20e404193390fa2311c2b18243032e076c96680b31cc6028c4c5871309e24d3a024c02b2a3e4e64041800d003218246238637012a0b6c07187c5022a10ec9f5825d0a1e164413880d924761f04367862500925564051885c81b318dc06c402b8106003400c8609188e18dc14a951f05b6045421d81e904ba00ac06cc54501b211d2015c43b0032038ca8f87c5012a00343048c4727d60974287859104fa0efc0f681a32ab216e4518936905e243ec60690d92222099c197802a84fb0034971827d05e2121c87d90d9065e44420f4c2950106003400c82db0876038ca8f87c5012a4e643048c470c6e190c9f5825d0a1e16440f483c308f21f0431280492ab228c40518b45181907a600c83bf03d10b6e30481430c8632cc21c87b326e90a569cc8083001a00641c5860926721f4462381090c7a547c14a83c3037e10e40a180d701c61f1421d802f04ba0b6c20e82f11f723a1c0af899115d22b944318ae085b700640a18115001a182431b82c505e2371c87d8fb90bd20cac3a890d8858b050c06b80190786547c9cc838b26721f4431b863d03d2247449682c51622120c58442c5858a2d9467942c580020fa465d8b2f19310a569cc800d00324ce43e8863d077e09f414a82ef05e22de4658800115410a5607d8c470c1218dc6e390fb1f720d0c1958f5921b210ec1b3825d0bd109f6a8f9399001a00641c593390fa2311c2b1863d083a0bc40af8a9b15d22b9436285f10f3a442cab68ae2831b05a42dc402ba732003499c87d10c7a107417890fb20f623cc210400d801a00ac1374037806e40041978fc8806f0d1419591588057003449a80190dee0efc384831d05fa0a1c32193390f761edc31b8b332b1609f4004845b0319003600680370dee020c62382ff00320f0ca8f80fb03b600ac3e08127285100ae00c8c47006e0bfc37b83c303b61b4407d951f001a020c093802b02864a7418b927683b718240d68371036e02c2015d51f0c1200dc437876d2672311c17f86f700320f0c36880fb001a020c14382d707161f442b1863d024e050c9a1826104d610dc0268465036e23143c1836d05aa1c2c0ed802b046e1b6c211800109c61b1c0af8ce4846f1d6447f88f91012231c2e084e3046e030c0a38b05083e2c4211bc87522a500ae1148c7707de3e0482f8f2723b642cc0158b8883b700641e18609268606dc1b693390fa218f40cf822918ee3fea0cfc1db0db63b940cf8f3f065a3f9a0edcf431fda0cb47e7419f828e3b947738f671dc1049e07187c508760974025400d824e00dc37b8083030e10ec017801901c6547c3e2811f26164ce462382ff055a03ec3fc88e1013a01a41a682b5054e0a1c13a87d1021218f4135859109a2076c3e0843d0cee00341148197033e08dc0e2829506560ccc82c4295a0760d14820419f833e3f1c7ce8fd108d230c20cfc19f08d20f3c1978c31203d067e7f88fef1f423e3436f83dd0d52067c965930e832f065c7288e5d065e39320cbc1971d3a0d1474a4229aa9a10720cbc32b06663af2006c22924e2065c14a8ec71d923ac473c8e970dc60d141e9800c832f3e3c7fb8fa320023f247fe8fff0d52125c3708196852b08dc44881c5209a40f482e902720ca418c3af849707a61c444874237804a263ca2a422985b208a411b884b13223b0a11bca991d8e1cb476242299fce3e3c7d18fc91ffa0f4c1fa41db90de30420c3c60902864d0c01c8436824f00dc1e18018806f006430483bf041607fc01b811f024e076c17e818701064fd421f41db85e60ac41538326830f311c01b8019077e082c08f81271406547c10681ff03e606fc99c8109015a117c17e951b0a9207a43fc80830962106c21d802f02f601a431b814104c218bc3da818706aa45548d48ec523ce423c8ee832f09ba315a0c3c1871d8647a482f8ffb2166213c1ac41878e5a46ac8ef8ec723e6455c7ff84dd065e26420bdce0f1c2a1cb47094127917a0a1c1dc83d4823f311c9a080450a9a038c2e58c3328e100de00c81ff04160efc62380372682047c041825d0875047e2eb93e9267218dc1ae87b5166500de9f480192a3e08340ff81f304160efc3048c472ab202c41ae803727f21ca2058c083087d00de00c951f03fe0efc17e835d07ca216c40586cf02f500663048c472a3e047c01b80e30032061c010808300e61bdc9f481db24761f0424387ab0f5a02c41148591024e3a62114c061283e111428793eb06b902c62f180b11f5e0c441ae41278c1200dc08f80192a3e12c4623859103b648ec07181870042020c17e827500e64fa437b871f0a960acc1578237024e07a4367835d28ae27440ae8473052a45fa0edc187023e038c010807327d200dc30480830dee0bf403c958b2672311c31b87b70c862ccc24e849b0bae002492881f50b223a641f28947102a06363678d6f049e37da0c3c609006e047c00c8c47002a03e42d995d704ba133c17f86f70b22565caa2826f024f1f0424386290f5616642b086b927a1006601b958b006e006408f951f0c1221bc09386f70106076c62384cf2a8a565c21d847926720bfc3da87bb05ae038c3e886370282063401d862f0ec212a43c082d50cc20e5c32c8b37229208a44e68187058a0cdc43842c59fba0c8c7e741878e5a061a114c4170eda138c1d383a50452101c2d18b690d863f72114cd690e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x33606686270c421bac599865e819b1bac37680cd0036197c3748935296e1dcc4d28b1d001a55aa066c6ed0dd6066c06986430199034e0a08272819b03340cd86e90dda17e49e7927a819b1bac376819b0c6e197c0dc813501a6066c32687d10c92181c37488bd0dda17e431e8123019a0b1438991be8337006c376865f0dd219bc331819b27c24c6417a81b9025e050493b95b70247048c4c641b98dda1bbc37582f926de52e4978419b8c861bac37686630cbe1bbc1718553178a19bc0668c1d238646c46fd87bb25e2537c8e092771eee0cd48a140cd8dd61bb4331801b0dde197c17186e90cde19a45e286fb0646066c00490b7217e4bc4a6f92771ea2048c846833521821eec32690c305be1cd406685bd2175066e00d866f0dd61ba432f86ed064619a45e286fb049e0be4805819b028256b42de876d200e1cd40dc43238aa617e493d419b849e0be48018135028249dc7a08fcd07a60cd40cd847b03710b8e31b86390b1e0b8c98c94ba863b403c8e1824f21850c5e75b8773062b02cc78f42f7803a1f9a0dbc1b705ed06d641d81b486233f6482281c722f90bde9ec82f7175a393a17bc1df0be90ba625e94fc845701cc11542dba1fe21f488242d384ce003439d42c598f232140008ae28537118c489857c8503174c5ed427b8106118422142678036002c00e9339126e404c186424ba9e639520d0ce231c4a37443968dd880ff1df43bf8426803b0fb400e404f8cda48ea00ec01d00da013c24582670896113400d816d001601fc96a86a5043501fe0b681a10cc24c6200ec267025e002c00e87731a010076036801b02da07bc005801b00da05b435d804f0916099c223835f089611343b9944b04f6092c12c825300fe3bd4811829b210601b40b6800b12e60c8483a83510e0219b400e8cac849701b4027848b04ce0d7c13d801b00160b141258ef9050240aa162c26700da006c027848b06be002c8409037051a1dcc780429584da143203fc06d001601fc129907684cf01b400d816d001619b4036804f09161f9400d800b04ba4dd43e087ab0286144c14782eb035e24f212ec26704b90a3e0b6866d0d4a007203fc00b22e21a6c61a404f80da006c0b6800b009e04d403f92d4809f01b400d816d090a050c005814125aa013c1dd807f01ce1dda13fc24b1cfd09f613e874b0cb909f68dd874521fd066688191c50e72473200ec01d04ce066421285aa84bb4cec12e912484cf4cec12c824b219909761299084848f010c4b84241803605b211bc7b70c5d08a693b814303d3033cab541e7868e0d247f7419f981a067c3a2873323d1067e0cf91e683b718e45fd40118ebe00420dec16702d628320dbd3d903ba079a0dacea728b6393a0d9c0172a26172ca2541a384161bda0cfc73923dd063620f8a9e830f14c428c4185841a1bda093d0ed21e21374741412382463d941a18fcc82470cb41958f40823f18dc50241158266148c4d240d98942512a03dc8bb0fae0612017c45f070100ae75c872f1d7500667f987d30fa2006499c8b8480331f4c00c87db19d900663ed8ff30fa61f443258b5d0fa224dc67b84a326a2175432584b10c9a04240ac80530b222c4445e89e91b9a035c2a78b390e6a3b3a006c02b001a4ce431b8019005e0126383816c805f1edc03d4019803200bc0a1811501c6547c3e2802b001a1824336861703964b5439193192476202c1df87ab0cc21e442cc811f27d21b3c22d85a4805f00ac0a082468057311c024808301c6008412e8019267200bc3dd95890f8a00ac134814101b2127c2c88123024e116a091c36901ba5564051845c81b301240a0802f04d209c46238609001a020c071802104ba4ce43dd9589298a006408a87c50f6e1f4431b863d2a36143c4ef862f0b3e10cc27286a10d620f0c1a680dd02460364a8982f11689048e2ec88811b9635846ee8d850d0a303a06cc2ef05e22d9c1478cb116ea1dbc55040498056020c30486370286048c09888c5004100be01586090c6e00bc0a18123118a10da017c0490032003401580832672311c071843b04ba03643da802f024e09fc22d41278cd60ee422f402f988e10ec12e802f02da038c3cc81152a3e182431b834d077e0db41b481db10de17a4093808d0c465634202824081b30064304824324761f04417848c80930064006951f0056020c3048c47012a0b6c9f580e30f8a045421d825d01b2143c91d87c1093e1232015c019273200ac0c683bf01f6020c3048c470c6e012423e81b72686038c21d825d0bd2167c21981b304d24dac470404980324e64015818d077e03ec024951f001a0e2c30493390fa2311c2b186370c7a068c0a192d90242061c3138131086e4dd4114804d03f21c64462876d10b6154494e82d3033e1c2c0da883905de21820dac2f102be1b6c11b418d8d9e1ebc0c641a38346311c015800d0092020c21d825d0032038ca8f87c527324ce43e8863d077e0bc40da822900d2076c23481bc83b70efc3e2885b10de30442a88591013a4b320dac7af247605a4960886f036a10ac46c88ec8347311c0068049010610ec12e81410032038ca8f87c527324ce43e8863d083a0b141df81a30f5e48ec0b492c110de30440da88d910a9068e00c83bf0056020c21d80e32a3e1f140249399001a01a441c82ef0346216c437855103b623620d1c019077e) (q (ReplayFast.packedGroup 6 0x2e4059828d1d721a3c0d1820105fa47148b88fef05661a9c33f91a92502051c2368353106220d443c844104420f840ca895d11861e2408687d10eae4cb43e3410d8032474205fc0bb000a13048e640bb806a415400291cd01763ae405f91bd01723c84086826b056a00e42e582ff041645c40b78589238a46f405c8f210b161d348e8810f278e311c63a410faa361f9a086c2b5111d02fe1358fef000a473418490a9017e3c84086810f00d630148da8369044d043e28284f9238a0a648da410d9fde06fc105865726ca45c4411901b067a06047bd91b509f20f9a05fc039056a153c2e540bb800a473405f80b3237a570c7904035800a473437f8eb9006a25941ae4035800a473437f86ad1d71001600291bd006a0e02002c0051d7200d405e91028053007499c8586800b00a401a870b000a08240cc4005800a00e401a870b29460662002c035021a00a4881800520aa07c419440059e42440c85486e3000a00a435480bb267d04360148265005200d488180bb8d760ca201ac029006a3ae40598f2100cf01cc7d2826a806b00a41008034800b00140df810f005100160df80292206001475c81e505c6471413287ca800b00a488180671e4206fc00281ef00d641540e691c50a0a02ec8de4005805206fc972800522e204740df8c872206019c3858e031c0a42a408691c5039a415401e8279104e149a086c00522e204647bd811d037e00a46438479239e019c7908e031c0a1a4433e83af0e4a17f436b8841236a13444a440058052440c03381bf0e16380c70281e303c207248e28eb920aa0c8c0f7949b0d62565c00282d10c1603ec279837d0bd1019e01480671d7206fc0869103021f0cec135410d837e079498891c480cf00a40df8035220601cc1158067021a4712033c1bf2ba603d401c80670c16380c70281e3039a45c482a8c1f0a4e16b41b784c528d504369888028806b0d4437b826a80533fbc01a817d0052043475c8039037e380c70294a3238a071c0ee81fd20a904360ef81d7038a0cb2014c02902da05f401a8e031c0a04340879055110a28cc2a4824700fa16b2087c10d021e00d40bf8eb9029653fa0bfc029220605f47f789af26ba0a0a0a5c029021a00d4881814b235205b40be8e031c0a419c2a4807c8297105c05e8eb9045616b4a7f410d821e00a40b6910302fa00d47f7870b05720af41179055235202f475c822b0b5a0434418882506bd0436881846f017a3ae4354800b0e1604340ce917102962a841088198829705840ac842f14c60034660410f8052012205ac0bd1d7101f603e814b07e61dea014c0b500523ae40be80351fde1c2c0bf800b05060984411882d215221ec2ca905500864afc5f58247238a19fc35182ff03e6146c8e881c30d961f9c8b8800b1d72163444a810f2afa29c20e1c07309a213748da84b1114a165a0bfc33505f902d67f7827500523ae401a82ad20aa3514418882502fa1dcc1414029806a00e40be8029238a083ca514029806a1dcc7f7867f006a00a48b8816f0e160d540bf882303860bfc0fa90550b2a02d20eac3cd0ef5070e15682a720aa165485440298e160d540be80351fde57fc10581a31ef600a417f82ad054e415485485950e32208c97991c482fb00d438586ad1d7205f40ea820b038612920eac3812379070e7f795ff1ef600a41aa81a31c06381419791b50d1255141d784d107be473c0f388c107ed05f601a8fef22e205f40ea81dd03860cb688191c5257e41520bec0350d5a3ae401c8fef0e160cb48e2817d10460dc40b68355041e019c37b84ff08d50dc63568eb9006a46f4385837107031cfc881437186aa0a9c447417d865a47143568eb9006a45c48de8fef0e164b741b8817d20aa0fe48d482bd0e7e440c1aa888e86e34abc96e80350e1642a40b68355257e083c82a86f70c250cb639b91bc82df3fbc638833d1ef6033c11540b584c242a201acf2102de440c01a80b51d710a0e5138181238a49c48da41fd83f245c201ac16f220600d439f91bc806b05bc385832d03fa0cb40df816f02da01dc8818f211fde1c2c82a8035050620c44128fa506bf06048da927103310cb60b791031e423fbc1969055006a07041418831104a0d7c0c091b509f23014035435f82de0122196c16f0e160edc0cc416f9e423fbc7018e0506ba3ae40b7826121521c94420929725ea0d7c8de832d06e241541db959903f2471427c91710cfe46d40ee802d24250cb60df81f506590dc6a3e8369838e1c648e2435f86ba3ae40b7826121523c843928737238a083c42092f5252e1c2c1aa8fef1c06381417f835f0d62526cacc84f30a0e13fc1b791b507be406c44f435f9e421c2c7018e0520aa0b54a3e81c322e2318449d8a2117024dfa0b7c70b06ba3ae41aa86f702de083c252435580da0d448e8820f06a905be1ae8eb91e423fbc0b7868f0dee068c8e281bf03ea45c433f86a320aa51f441892c90e0e24d43ef90a919061b8c44691b5079a125c01688c3050a1d7418f8c7086bb013479080b31d710d661e6929c86ab146c8e2435180da214c2c3433b8dee0cd603682670b0d0cbe27f8a20865b51f482a43298e7247120fec1fd03310c9e26886d8864719f413242e383ca075c8e2867d1fdd0b7e95993eb05024a22162c0872a5109ce3498249819a4a9a0dccd5f081e2cca0cdc249245d) (ReplayFast.packedGroup 6 0x79c067933d04c232cc0c84239a5b202bc20b875b01b6035c11c845710c61e143fa8a3c88af12d43c287f5147100be041813502861ebc1118705267a511401782e915464f7c03e4341a67a4f7c1a0445385ee3912226c85b173d10e69cc843927d1112ea8d80da8893017c06d4447898a036a222c0e90c0a4fd4221444185ee022a20fc06b083e3ada21fc60701b5053e926951b029d10e645e80730b7e0a6a217c0af0159052e1aa815904cd002e005814a823f002c08f41478016051a0dec00b037906160058184884b002c5a244238016254a03dc00b00f50036005800c8833002c20c40198016006220ec00b083900be005802e8843002c5a0441f801622ea1c9c00b0725106e00588a8840f002c103440f8016224a0c9c00b0325102e00587e8880b002c367416f801605ba1fcc00b11ed08e6005823887ef002c4db43f5801625021f9c00b13710fc600584ee87df002c5c943ed801630a21f5c00b0ad90f9e00584c087cb002c61143e1801640821ebc00b29550f0e00583c287ab002c5bb43cf80161bda17fc00b05fd0bf600582fc8797002c5b843c98016339a1e2c00b18c90f060058b08877f002c67643bb801632621dcc00b19d50ede0058cf2875f002c67743a98016319a1d3c00b14e90e5e0058b72871b002c65e438780162c2a1c0c00b19350df60058cf086e3002c65f4369801629da1b1c00b19390d7e0058cf486bb002c67b4357801629ca1aac00b14f50d4e0058a7886a3002c52b433b8016283219ac00b19850cbe0058c54865b002c65d432b8016298a194c00b19810c8e00583ca8607002c6354301801631b2171c00b08b90a6e00584588533002c613428d801630aa141c00b185909fe0058a3484f3002c617426780162c4212bc00b161d091e0058aec8483002c586422580162be2110c00b1595085600589f48423002c1e4420f8016117a104c00b08ad07f6005845a83eb002c67c41f18016327a038c90100e21f3a0f3c00b078907662dd80830a3900ae015829b001600ac4898c6a829f364c06d402b8c7a00ac0a7800b003210720a7c02b117a035c0ec402b80164d442ea864b0c9a003449b873b025e053c45e89e901ae12c40158165149d00ae51887d501b6128c48886fb00563b448dc927308e6218a015c7e108f649cc01541e18aca183439684ba83b3002c32587a5001a291c49b8c6901b619342b18053103231920a9c00b2449018603080da829b002c04e83fd1989043e041891c81b7002c0a9814d021e036c0ec800d02ca29920ecc00b01b60bc40a9814d02ca076416e800d149107660a981e10299054e06d863d02a5043e06d81530016036c006810f03b21ffc0b28a5883b3002c00681d8821f002c006810f03b3079c0f8410f83c2002c00680db021e002c00689e9015e114c3d7863727be486c28c834d078a036c3ed81e7146e076457d83572476102c507864304de06420f8c0db0fb618f418141e782ca036a0f2c7af120d076606d81d902a6078600580db001a2eaa0ecc1d90016036c0a9800d021e036a0ecc00b01b6054c05788bd001a1e14178876d05ba0e949ef81d9094e24145eb808712120594278884314ca256422995e883b322f431d89370dba039c3da921b030e164206dc00b03b2053406d8161160d036e00581d9029a036c6708c0302ce29c206dc00b19ca1e140ec814d0e9e07940f08a7101b6318a0f2c00b0b06337a0f0c00b2732105c0ec814d0c621e142fb885f0c8a32e44688451118e318c3cf8c9683b3002c0ec8b07001a056453841d980160064005800d14e2339463183ab015e105c45e81e1197234142b38923192e231c081890b1b9a338403981d883c3002c631800d14e202bc9ef88bd0c6e1ebc229921b184a146438a880319c2076623086dd014216420a9c16b029b002c67181d90016338c0f2800b19c634240a98c03273222f4683945f248a31d406b814d291a242430788430719054e684800b03c2338c0a981e582be2c620a9c00b19c6300c683945f02a60b820f0c00b19c607660b28a8083af43fc74284db21f9072601a903103b23e320e3c80b02d9036606c882e83770d8c99581ba838b08940b641c380161fc20abc12f02ad035621b80d4838308540ccc2bb02d906367ec912f065645aa0bfc083014a146208bc12f0aaa146204ec00b1fe500760058b488037038c041809d2b5e10ea005c01d0036099c005406d822e05fc0368ff482ff0634b094117822e0634893400ba9d2002a048c00507e2472a036c2570009002e005817f0016090427581990481002e005806d11ae01b4005801b0f7e1eb440580910289068eae98518833b067413f8e8c833b094c12c8e728333007448f418d84b20c020c4cf0104a63bd20bfc189003a20820bed1bb2176093c803416f907210ac0c6414b801a1f9a0a3d4c30fcd047631b94df18ba03aa087c165149102460488c1c821b16b444294f4817f0acc1fe40bba8960ac42d640b5926640c201ad2c3220207047f6402988765572002c029220600d405d8029220600148e6854f016a22f406580bd0592419c75c40b5817600148e6854f0052440c039946b016902ee0148653220500d605b8f20805300148e68035001601b401485870c9a192cae18f21016619c475c4035800a473418490a9006a41540b882d701761bdc0df80bf1e42))) (q (ReplayFast.packedGroup 6 0xa5c4188185104a0c1c0c183e3067a0c948568f4f0226422a0aec72f0009054e72880b30ee63b9a089d36b25d503de13687730e0e03dc087c277012f02cc04b40f78d2a0922063c50f01b502d6345824880cf09d417e400f8006003c13580c700a2019c33687c080cf09ac3ef8437018e014400282fd04ea044c3d787ab0286070c136929103920acc5f3815d06fe1012028d4b70bc1003e0338003817601441328271000a02e407b8e85220240c483c80330cf205c435386e1267e3bfc4b180b521f6232c4238831106e4b243fe94991106000c00783cd07ba237c86b875d25223d5c51884d1270103de05d805104e200143a280bd1d6d02ee3b98746817308dc8828745238d014610b8026807b0e2420240358bae166ca62850880530054039810e804f002c1eb8027006a1b64014816502be0bc417b86072a3619242b1803d04c6038466989fb0a2e0bb201ec94b007a1c1c1e7867d116607940e3403d8db2181c4a58083008202e425e95130ffe370c9258770805300d436c800b004e0014014803d01060bdc19d82ef0fa218f4a8d804107e20e9c9e695db01721c4ca4291048053009c002800b005200d436c8167017601440ac86bd05de3a141e780830172099c00e83b30bfe546c60983868177038427183cb07aa02bc380951b082e020c1cb83ff0a3100d6014800b004e001405d80f702ce00d407084e307960f540578701082e020c28c808710660e5ca8d83e1083d00d60138005005200d207bc035067502ee014800b004e00140b2803505e2038450880af0e02020c28c81d301730bfc03bc0bb105d018e0de83d502ca285a01ec70106ad00a601381a300c6003401480b900ee00e401e93e90daa042a05cc00d05fe0a1c08581530172017403bc43700ed02e606d85970aa61b248dd402980c6003405c810b27d24e6407b812f00e608ac01c843b0052219c1b083c281730bbc03180b925aa073621b808302e902e6006805d25aa09ac2cb855321fd018e031803d0172068c0e68323139907360428063007a02e4ae981a304d6075c0e883230399075e88080b71e3d07460f181d1206107368b790e9039a410a0d1c00b034601aa03bc143087601dc04183cf02d9074e13e910112c61cb4882403585de074c3a391010e5a00d4163910483a70f3c17f826b0e560ab415781c303931cb475d80b31e45070e18a8eb6806b1d1474281d32061009e01382d30e8e0b4c971803500c601ac01e80b90daa068e2828507171e068c324801c81732e3c0d180e0806b003401393e925c6042c1778dc51dfe00d405c960721fd00d601a8fb71b863bfc8809031017207740e190fe804f009c16992e30392574c0fc41c9804e0b4c97181f905de370c0eb828922020b6c16381c8851355143059481061e1edc24e86ae83f31b941bc850083af37146e18fb70072528c88081dd0392070e0fc90e8804f01cc01395d30072003408d810a82eb10ec0a1410b85ce108a013c2d300e64b8c01394c51f4a09a408580e10f765622085c59b0c7604bc0a180e70a620632013c2d300e64b8c0ba94b70ee609a401380bd1a5e1edc085812f2bd60632085c0e1001a108c0b583ee81c30a240e1402782ea1dcc13494b705a64b8c7db8e8521fa0604414880d1b863edc03987bb0f6e009c0a094df0a920632013d10721fa009c7ab955502160d24070417585a6075c06d850d0d16075c06d850d02ea142c26386d282eb181c3058175037a0fbc87f42d3879e09ba0ebc1d7018202f475a429182c20d4a11bc7330e5a4402109cebb236e13748e342079cce413c26e90528273143414880da821f512c09c40d38dba4faa020c08301a6003431b863d0c0e192ca8d87d1021e22f4103814303fa189c09882d300822214056946b115a08dc10984211d423db482280bd021643ac1f8826b23b20a22109c62705e6084c10d82710d5e2cdc9ba42d3917a07f4103800d05a6079c1fb81e885a7050c09886070c92003427c8505046e0194aea803d084241148bc8f0f016e43ac130826b212a0c441138fd8846f00340f341e99e1e02cc750418d82da247411b410f83d2050430386490c96546c04180d3001a18dc9b481e727be0fdc087864304d6063405784bd0a32105c14d8087290a20bc07382e90f821eac169834106960bc48cd886c86830f141d4883306010b4e1a0838d05a60014399917285a70b4c23b8238871b44e43999136868306bc87b42e98f6a1132169ce2b07a641dc399909a84730e3419a8833065906363e8800d0c7a07f420290952aa245ac89783f107a60564112410f801a0fdc9ef81e70c961f44a8d8637021e07f4202818d024d043e04180af0a320a6c158810f046e05b20f4c1410c961f44a8d808301a6003431b8cb30102079c9ef877b0c5e1eac3da898101b2049e31e82d30839034e0068637026a1ebc069951b024e0d0404192d9026a088c91d89df28d1049e3d7812681a71ebc006863701a6049e9ef8b3281a74b6400680d303221c14111923b0c222af40934191841e16e2093d2d9026a07a438240d381061ebc31b82e901a616442a483bc81a700344f4808325b21d6c06d87af026a193406986dd0fa212c411c83e507ee064409389df010248ec111933c824f020c96c82e9026a14c40f380cf024e098499e419181064b64174875b026a20fc36c85250a62) (q (ReplayFast.packedGroup 6 0x4aca024c0490016301402e804f01c60192027c049180a01742214049809212c427e846522a2192417b4049809e50ec005859b00921a6494385af1bd6017c19183930dba027408f81cf05ee15648ce91690d6615ca02fc00b00be09ea024c04f0f86572402787c3009201ac27c86dd05ed01262d8804f0016020c230803f01ce08ac28c80492876017c259801d01b61f0431487a70f861f4400586dd0b22158438589ab05e607041c5807909c2248ca28406d86ce0c4a027cbc509da13e400594c50cbe0124a1d804f0f76497c03f93bb013a01b403783f70b8e3f947b98343005501be301859b0bd64eec00e406d8f764eec005865f00fe180c2cd81e70bd60072027c04f0016079c23e811f0aee4a22027c6030b76166c027811f00da21941cc879480db002c1fb806d05e201bc13790ee80df160c3ea406d80160c041e28583230e3f6c8b6918d0cf61b1420a404f801611f4301859b023e00ec0274049801609c4024404f801609ea024d2b300924b4c02f925f08850126a2987c30053034c17b400b8e0e0124005816d0052081403682f707ae0bac03d800d00f200a4024800b02da00340f7807b0d7601c402788fd117a04bc33689e90f820974268951b0f5619ec3b9808500de4a4416781bf035e499435086cb11c623243bc875f21c241d412990d680f70124005828e80e316740029101049a429a036c00b017201262ab81cb00523e9400581b90f6e285404e800d0c964ec2014c00b012e00a402487b70e0e06e2024c09700160122014c0970016071403680970022002c05e87b10fde01c43ef8935049200343458029030605cc79a864b00f500a69a885d500520082036c0970016027417b8a150f6201b405ec7af04e61ef204bc011001632cc3b981cb033a02f404b40b98f7e1f0c3d687af0cda071a04bc0b3031101e6131814a806b05940ac8267044a509c123400b8e0e002c0068637079e03ac03c80cd0616072c04b86711f4a181c01a921b0f6e193a04bc0cd061603ac0d18097036a2f1204bc01102fa143406d8e7b049e092a03cc0eb03460ce40e181c9040206f406d92b301720042005c00b0fbe1dcc7d2843700f202741e780eb034604740878339038607240bb8201037a395495980b3012d04761e7831d1e6205dc10080b31ca9043e06680eb03461edc124869705f24dbc1eb8b9e801703ac49a800b070a0bf2005c09d01d6068c087811d00160c7208ec2f711ad043e00e8be705f903ae1e7810f016a24d4124811d02821a4c34a80eb001a530cab540eb8d2a165c2c99231098a48ac075411d821e092434986950d2e0bf405a83cf2b5a04742cb8593098a48ac04e801d272a0bdc1fb90db0636171a08ec2490d261a5c38488bd001a56b41148f390325043e08e826d023a1f7c6418773021d04760a28147116624d43ef81d1001a3e9421b8079023a050a0e8c2f70289051e3368145028e4dd417b800d061905163e180190cda05120e4d0bb2402094c8dd41c392720ce20d1c1a30b12036a0dec939052906d6953830b17d901be097863b0286032c7d2880100521ebc03741a385fa158c0d193cf05e9068e2b181b50346131449a82490d161a54286822b29923e920d1c563034613143b988b30c72158c4a2855a836b0a9c15484fa8347131431c83cf0346080410182df0baa20720d1c3cf0402080c286419b8bfe0ecc3628c12832f163406d4037806e46b47f38333227d064e00c8126822708cc08940ef87d20d7c1b183af01de0a320c2c0bd01663c120c1c1fd080a066a0b9c09105c6066a0b8c5170e36554c04993b882bb182c06d4153899a4652094cecb0055044e066816c81ef06d40948ba310d6395a05dc135080502e673d8253132e47da04bc50d01b638e426f84d91c6d0246207819280df040c14d406781720012008c06f00ce02ec00880f7127204e41e781eb037e003c012406f83960042033c01100ce1a5c3c34067817603dc008893902720bf415982752b860c241e781eb037e00141bb80671d6639dc7338eb7092e1a040b986e100de1a9ca3688312592221c461822d0eba0f344e2866d25223af472187010959019e05d801101ee24e409c83cf03d6570c17e827506120014059837680a301e425440118176004402882af05f9014602880bb00220c243ee827707ce025a028c0bb00220c2407b81390e56570c03382fd056601443d186e90f0e4dac49a87090d261c842a38441247a18f400680af01b6081c04880531ca23adc71a8ebd28da20c436188c912c20572048c01907e2098c36181c280a303dc05d806700220c240028277052e1d246f088dc804b0a4c04840118e0e009405a80f70022009409c821300a2036a008c02502a603dc05d81131d6639dc34486e3016a3adc17e86a3079e24d4384824904ea1a4c75e817103e60fac15582ad1d3e3ac49b58e35064201bc74a89c5069e00420b8c113004a02ec07b8153016a092434983cf037e1c2417e8eb3005a1a2473382190ee638d41428197070619ca0aec31f1d29044e01280f7022602d409c411381ee044c3b980b31e35044e01280b50226036c26e8316822703dc028c9350fbe02d4010877300f22c74303864b0a1e175c028402582a603dc05d800504ee0a7412890a302ba42bc12a809704ea0f3c0df8025000a094434182ad08161d240198de128e6) (ReplayFast.packedGroup 6 0xb5c69492711d46227c411882903a24abc439852f0a521c9420980c307b60f64403861a816b00b47568e9f1c9e0d140058011016a3a8415982ff037e0b04414887308260f3405f8e7503a20f4c2c18e931d4a072c10c8373053502fe00880b51d420acc05f82fe816b00b47568e9f00ae3aa472783450016004405a82ff037e0b04414887308260f4473a80bf839e119c10c40b59d3e002c00882a9056a39d471983d1257614b202bc00b04de0042016c011001609bc754802d1d4e015c73a80b50e5a1d0c7558ea500a202fc6968d2b018353940be40bf802234b474f8d2b079a0f441e98ea11d2602fc17b82b30536152c3238374816b00b47538ea90e823aba02bc00b04c20042016c02d013a0bdc757402d8d1a004401680b50f7e130c37887ab0d56109a016c02d018218f4005876d1a5a34ac3e887bb0f6a191c7548057064e252c1ef81970d5e003404185250c5e53942bb812f006a0fc202bc02d0016004474f81bf0406393c341841502960d0c72092eb24be0f34751928d082100b6060868d0016004401693b5064e1aac35881bf04063aac73282611c9e39d42ca927110460604751402d8182065c06a81c7005a0064757402d80220bfc06080d51d461a340058e9f0f763b6c02b8ea90d0211a475082a50562062c0e28e4f108200b4444914b0955071e751800b002206fc10182f303ee393c1fe8e6503023aac4118595034f098473a40c19d4a16240ce40119d06069c0088eab01821ccc75440c181823a940d380111d563a0c74f82ef05e20bac93882711d46393c34481c71d5a0d1420a40c181823a0a0d3c1a71d06030475241a79d06069c0e982eb04e1069e753821d01ee069a0e9ce831d4e1d1475441a79d06047439c8eab034e0b2449f80af001a03820e8ce9f049e20b43f9826f0e063aa20e7c3090021072e0e58e331c9e39d474f824f002249c475182ff037e07dc1138e648397570c008ce830022072c11f80b71c66153c99b41cb80223a0c74f86431d5209641328e750d2201443558d2d1a5610f4a7282cb0f8205f494e83d31d25069e05b8e3280233a0c752874b1d521d4c75787bb0ac63a940d38e830022190c0e540119d063ab474f8e4f00221a1c1a282ef05e210520e5c74b1d51069e7528ead034e3aa474f89391c9e0d1412d85831d5a069c7548e9f1c9e0c2473a870311de1afc94b8275058207260df82fe838f1ccc39e8ea90f763aba0e2ce331cea1c9475541c3866e0e720e0c2090f261c9c0cf404faa2e013c2278222837b4dc41c041bb8ffe05f20c7c0f9031d043e087817c837312e406341b5801a343207ac0f901ea01920d4c2bd0f821df403f85410df201f417141a7801609ba0d1c2e50531067621f86488307199433081ba82fb067419a878502fa00640c18225117a02bc08380d7082e0cb428c8087047202841978461075651341b8419d82ca05f2072c0e50092036a0c1c15902fb060c0ce800d02f906760ce81828237041c08d419d82d60cb40b5832f0c7a10646018371013a1604a6388cf249a22f406b931d0669060e0c18a6714de067419587db0c7a002c3c2857113e622f404180d70a32021c4198a690142291423083a5289a29aa0cec32b082e10ac05789f28307060c195418f80f217a20c4c0e90c0a111441e83c30c5a17720c1c16b02fb0ca40be816514d905f60be8b0318be300c66c8329013a33743c283a5117a333c06b944c82fb057c1944179820e10ea0bbc0db2a92037a0b9c4470ab501f615e807c813310b404c40ff81fe35fa0b8c56b02e1052e0bc8e9e828f07ec1e1414583be2a62008c897002104fe1d89108826f002c3fd411f8016156205ac0b504dd04761788424822b002c219410f80161d6a083c00b010503fe005813681db002c3fb40eb89a212c206dc51101b5039628480da81bf142c06d40d589ee036a069c4f901b5033627480da817b12bc06d40b989ea036a04bc50301b5017602e80da810b180c06d40798992036a03ac00b01d901662659410809f08bc2014029851601640ef8ba8801f00a49f5869d012a4b4c02792b30c0601d40f3800f0ed601e407280dd0c4204fc09e80ff2c2d01e60058541046a08bc26393cb01fe27947b7400f801609c4014804f03ce01e400793eb2566180c34e8075001615642bb8f6e801f003c17b407b8c56050a03cc61f0c4201c63e0806ba4be050a007c0490d3a4fac959804f0052025496981bf03da07fc007800b0c6e079c2bb961704f5003e005827104ca55dc31e81e70716179c140878f06da156421e87d10f8202bc13d876d024e553c21782cd0e1601e4007804100be059420389f280bf0fc411285ff0f522cd2020c15f02b20fc2014d2b300824b4c366800b27d61a742ac80df0051010602f804f27d61a74024800b0082156403587bd0c3e4facac992b30c0601d4969821b03521adc0d584b703b2041a035c69d27d6002c020855900be012492f92d3043606ac2214041a7d64acc301804124be4b4c03585d1088501ae024805f00824b4c10d93eb24be4acc274806b05ee49ac023844280d701ac10d406fa33221b43998745232501ae35b807f0bbe179c3da8115166e069c1bd80d480831a7402f80490082190c3e0843d0d6e086c0c74041a7d64acc32187c10c3e0bdcac9800b01061204020405f801609aa027d3eb0b0a)))) (q (q (ReplayFast.packedGroup 6 0x2e402b85c9030a07a202bc00f000606fc0108043005a00440cb8637019a02e40c282ab021a18dc02b81ad00b210dc13d806505d20eb40c94059827a545a02bca8d0809011ea74817c8087004401080b926a100ce0088021032e18dc05c800f298a09a41378083006624da001c021005a00440cb80d3001e020c001804707fa0fb49ef804300b222f496c80ad0122015a02cd25f0196090c056805900af3ca40598ec6808700840418011032e18dc06a80cd01a602e4007805700c6010c10782e306ea04d45b1933c80c7247410e94e506d60a6a02bc0110042065c1fe80b926a2020c31b80d3001e0bfc08e891d02da3a3c12194e5048a02cc34c87b527f219a40d48f02808f004405c802126a2020c0cb8637001e011a001c011017200849a88083032e18dc0078003008f277c02b826f008d015ea62859b29c9011e43f80570067166c0c681410f7616ea001c011017200849a88083032e18dc06a80cd01a6003c019816d00060ff40d0847308d201bc0cf836b16c60704097877a80071b9400180668067004401082ff017200b40cb80d5019a034c0078043008e0ff40198165114d016620b8a8d012100ce05682f102ca057c4fd89ed28c21c5c4578f331c7a3bac791884d028a11a401982a0808f05945cd4043917a032c92f923b0f820a6c4ca882b279900b6006802080534f7411d4021805200b401080631806042a010c02d002202f42cd80cd01a602e402c802103ce15dc2c9863917fa17a417b878d00e90086008802d01a6003c06a85930c72086405e859b019a02e40108131028210dc4428c81008e04140d58b370bd10086008802d01a6003c06a85930c720864041859b0042033405c806b0a92010c442862f08c2029c07e8b130b320dec42b406b802200b4069800f0172033402c827b0286041492f83f705ee049a02cc0e91eba0622016d30505ee4e9a010c00f00d6004406a8021005a034c15c8217057a00a40ca810a805b008400880d301aa003c0358059042e0aec01680cd0b26158431493050d2a1a643e040598b2600b400894c5260a1a64066805926be158202cc029004208c415f805880d700a41798021054e0a941188058805b0084130801101aa003c05c80d3005200841198231017a01ac2c9807b006e085c016407b8022164c05c8021046608c405e806b019a0ae42b0862b028609a492f935e80e301fc3e0406b8952164c38f81808043004406a80d3001e00842c986390a8e1c7c03582f3139e05b402b86950b3610f432a406b8042164c38f871d0a8e18e400880b900d6166c05e843d00fe537c2dd406b8052003c010893f00ae0acc041805982ae042a02bd4c502d90086014802105e6015c07a810a80af004406680210b261584315802905e6015c982802d80d600b202bc011019a164c2b086950d324d7a010c059059e003c0b694c50d2a044c00880d501a602e40418057139e069421b802108c2109c2dd87652aba106a02bc00f02da5314014802d001e05b404e801101a61eec02b4059801e004405c80d302da531406a805900e20b0c10b827b0052027c085407180e605b404e82cd008611842dd87bb222647b439c91f480b3003c00880b9082e016403d807102da0b441668083298a010c23085bb0f76022a038c2f30052105c9b5807101ea05ba038c07b0b26004406685610c5218ac137807080f7016420b80290022034c05f893f0e8d01660078011017201ec080811302da1a5449f94c500a2164c02c81818c7210f403f89a5028216ea080c07b082e00a405fc2f3056a4dac0b7923902aa0404032407b80f6105c04e80bf0b260bcc0148417021603d429940bf801e004406a80b902da0b441668083298a010c23085bb0f76421c8688739219101ee20b807a8053004406a80d3001e06fc05f88d90e560bfc01482a90566048416c807b87a24dac0be402980220354069800f017e23640df82ff0e5600a403d82a705620b6409083d102534b640be412185f639241988fa880f7004401480cd00f503d60528592817f02fc00880cd03920abc156802900f7164c03d8560817f004406a80d3001e060c00780110172034c06680d5005202fc07a8120817f11fc07b836f037e0842014c1bf0022035406680d30172003c01482ef02520bfc07b847f030202fa094c0290022033409482ad055e497c2c985610c5209bc3e04129825200a40df801101aa033406980b9001e03dc23f93df030b0dbc1084183872206066e88d6103be3492094c0e9005206fc04e801101aa034c007925f260a0bdc1e38183025100a604e801101aa034c00782f70051052e19181b6824f02740458fe5038600aa05fc36f295900de3158131081100b6ac4806280231c3c00886950929004600886990929004607586010b76125433280bf0cb649c4073859b001e562c0418065126e061c266923b001a18dc0be831f00220bcc016898103ce0dac0488036805b1f44006863d024d004620683930646004401688650de5049e20e8163047a50aa05fc00f01d6125434c808324e218042dd89370fa2039c00680490486121c20d882f0646219409340b5807202aa02bc18519d1000e00189650e8d01560ac83f8805b1b1c02a8e9b1d6e0f4c73e401180160044135800b0022069c02b8ea9016a3aac3988ea50e5a3a9c0168ead1d3e393c1a2800b0022) (q (ReplayFast.packedGroup 6 0x274083812902c208540dd80af06a2105c3c5815b261a0e9c2f680d506d1010602680330c7a003413f801902520fc41aa80cb0f0a105c61f84b508960e9a01fc0db0006031a01dc04d087e0064a214039809a160c2c983ed07fa4832019c04d0076006401c863d021200cc01f80410f0a56a420e404180320104133403f82b2090201dc04d001600e40198109117a035c06584170076112c029803f096a54c40bf828c807f013445e844b01d6032c097800b0b06041c1ae881b02fe028413c83010e2a128c63780d112c63b3a01dc04d117a032c20b80d7025e160c00c8033020e00ec1ae83b7103618d42f985170e261b0404388b9113222c445585371896249437d876d18b6016201dc04d117a032c20b812f003200cc083878500760ebc162881a807701343c288bd0196105c0978019020e56a440d8087068100e602680190066059c0fa835f0f0a56a41814033809a166c083800b003200cc09780af1036050c20b808701ce035441783ed006a316c4918925118e22ac2b48167076e0fcc1be85ff17ae1b743b680f4806b04bc0a18107103602bc31d802d037601b403480b88067042401a803b020e04a4230802d01da009c2cd800b0c6e180436e80c1000602143be804f016615dc14f807f011601d4019851f01060dd201ac00b00321ea401a80d30dba00fc13d8003010a028c3b6815904ce0fe41c385ff0e262cd201ac109007600e42cd800b0c6e1b7449b827b00060214a83876d0f761ed40a0862f00a200fc01a80090aee06b40a98083009500d600b800b020e00d41198261036201c201ac01905aa06b401a403f80161b74001808502121db431e801902b20154133805f0e2a088201dc0bd000100e605d80490032166c0058109018618dc30086dd126e530ca83827b00761db43dd87b5028200e401f862f0102196c47580710f1e00d401740818212065c22480810f660b5c0ac80e104ce066c1c340c381a602ee083812f0286039c115881a809b030c00580cd025e038c0578107077e105c40d804d0776544c14c81a3096a10fc0ce85630006065c48680ab20ce1af405d404d819a030c0718107025e002c40d8087077e1e1406e83570bfe02bc20b8019117a035c078839f0fea10fc0ce85630006065c1e495870e26242440887cd26b20444026892481c7030c06e80f706ad033606180cd01bb0374a8f83e881bb030c00683b90b160274a6388cf249a0374061800d077222f417080d7263a0efa061c0ff018602740b581651512041c0958c0327d222f42c981b501c610ec619822b008a30e408085751a2504060ae81768187040407f82f1001a059400580c3047a15bc51c817f1509030e080800d02ca03fc3c2812f020e22f440d80870016032c20b82f10fc210fc0ce85630006065c54284f10e26185440288f5124a030c3ac804d9156013435e81b90a8504060068165151503fe0af816b163e003466940fd8d7a504a07bc167077103d6001808481bb05841e040cd86ae05641e0408591e2530c387808481233e9400140838cb601e2035c02704c201ba034c0cf242a14c40664021801a101c0348021081e01ac10581ff041a07cc7588fe7234e413433f86a7181e0d340f3406b880e09ac0354069880e09bc00280af0022105c135800d27be020c45e863705e201a400c80dd2c06024408b91490e5a03dc6b4816501e903de1d183a501eb1c5452040dd810612f4097881b001a4f7c057820b041a0db4407956b036603740758139043e191c0ed40918f5602443da914d1fea0c948bb40dd887e065c22380e481b3111c2c94007ab12001c3bf82f7023d0356073818681a7059c00040cd8cde1da45cf40018002095a05fc42b085227b2000c09d077200040fa40bd82c2059c10a40bb80f2031a02fc3cd00bd00d61e68034809f013c0be40b9817605f2017c02f02f902ce0c8817c815b114c0be40a7879a10e2046c08d02f901a61e68068813f03740be4091879a2602045c54102f901ee1e6831880ef0f341fa407589ce05f2037d33d02f901b65b1817c80d70f3419f4067827605f2031c45102f9016691d817c80af54e40be404382d205f201ec0ff02f900ce21a817c805b1ebc0be4027826a05f2010c3cd05c500461e6829a80130f340fe4003801e004406980d5005a000c019800901060084013816d045e03640708f35042e0adc202819e804f000c1798009010600b403b80e080430024001802d00420bcc5f380e08043003c0018033004200f4004802d002203540698217015e0382010c2b3057e05b2004c0330006004406a80d3001e0024010817d007a23641598026807b0abc0cc402791b21cac16c82a907a20482010c009002206fc0198003005a0354069800f045e05b4157814a8013003c019801101aa034c004802705b2008401680cd017200f42cd862527f21f0201ec1bf036e18dc1b58210804f00240018417004e176c2ec859f0c4a189c0a8816902864a4401e40278022034c06a8021001e002420b81b7037e000c0168637019a02e4013822f07f601b410840278e5623640be83d104c20482004c1bf004200cc01680110c6e035406680d30172003c00481a1030a03da004c1bf008600cc001801101aa0aac15180570c4a189c0bd8009080205f41e8802680af008400182ab001e0ab40df802d002218dc06a80cd01a6) (ReplayFast.packedGroup 6 0x1af400786c30035003e0018a41151e1ea4053400d80061ea40048a41014e2a3a004c06f00da000c48680811475001e00281072bb64f340dd9513117a01bc31d8003003a112c2a68549030e168406782cb00a601f4003800b00420bfa003c063027e1ed43239107132a06ba002c06f00060bdc0dd80052212018c02840058016001400e82f7037604bc9e680a10136153c0a1813704de0bdc3df87ab0006014423080630f021904012400585ee06ec081806d0b26001422a814d007a097a002c06d2386387c037911b025e18ec0aa8c8d00e60a9c0ea40038082002c01e800d013a01b40048005002e03e4003801302ba01e401f86bd001e000c2c993fd02562c9c5738b2b0a720052007c15d001a05dc06f958901d2003c00f83590245004e003800d00260b840318440800f001407c8017007a0034003870f003a004c033825f0069004e006870f003a00f45738b2324b22c9c075804c800f001400b800900da00f4006815d00f2004c08080df2b1203a4003800f003e4d9c09140138016001403c800902ba00fc35e803d001a0274001859327fa04ac5938ae70026035c595801580ea17c40258775189e2d1a009c00b00064ff4006859300f2057401f802701f20054092809500263d7402b809f05fe21bc13482428027002c03c815d007e03e409280950052002c31c807902ba00fc0c780c1028e152448b400582f204a40bc800d007a046c573800900c600143878038800b002c083896b12d201bc036801d01a243fc7bb8b230152008c78e806504c209bc018808901260314852800500262114a4c403980160574058800980124fa426988bc8013002401e800d00924ff45938ae700da017402d870f00ee2aac034807a8013002c02a803d001a01249fe8b2715ce01bc036843700722ab40048b230b2601340308aab00d245b4877806305fe00b4046400980aa03ec006803d15ce01bc31c801d00121c3c04b8def17fa045417b8b2b0146011a02ac00b007a00345738af500be18e400e870f00ba0184555803900aa0304031808a80ab148402a40a580c645b202fc049001a00f457393fd164e2c8c2c9804d00bd01ee02491b12306018c08c8128809b01d42f78077014a01ec02683470b4d001e0068006800315f4000402180420002057c0bf000101361b2804c814f12fc02640a583c2013204cc0990001028e16e8000812330fc026408f98020002045c395000102165dd8000810724c400040819066013203fd529009901ee967804c80ef128c02640758c6a0132038c633009901be178800080db160c026406b82ca0002034c3a10001018e203800080970e9400040378fc2000200ec03700960074000804d009600dc031809b117a035c225816b02ca294406a8a910c6a523454a4063806e05cc2908518803b067400e404b806e111c0ae804b01be017e02e800b0399015621b8174809700dc0ae84470e1a552407240378002012c01b82e1001a54ea025c001009a00dc006809d008204ac92c816b164e12645954037800201342c182f10082002c0258037076a22f41cd817f082e059436e939101d614c463780cf00a6034402a84a309ba53445494055800246c488a840700d5014e0008163047a294a028c00102d6294201bc04d00020104025812f0016160c083814302d605942be881b030e035407580a5019e2a4451f84a3006e46c4130840700dd012e00e800102ca01340008a0113de1f8424c86dd13f901060af8000807b05ac00040398b42019201bc04d094601342bd80eb05ca1c3c88a4033844600f200dc43f007d002638780d88003013402080330032160c000800906d2006c1a98161298e0854466812f108621dc03b885904fd006e0268001006600241b480190082006c45e80cb01ae105c01b827f2a2601dc490924d1b26112c08383a70a320ffc1aa4037809a006c45e80cb082e035c000803300120da400c80410f5221dc25f8921029e0e9a004c0330002006401c835300960134019800100720d4c01b800901ce0104a89880f279a09fc3c1853102e20e9a01cc0370012039c0198001008205840288215074e040c5db8186806f00cc0008037042a006c14840378082002407380cb0022041c417401b80020064019804a801300040198143026604bc10a816106a61b7404895068003547c02680410032160c0298001298e23344218877119e226c0288161020e18d400687a905ee00241c3822104ce51443858037009a002c0a185150035002602680410032160c0298001298e23344218051001a015401c4001801a006400482f7000204bc42c8039825600e2004c00d0016006402081f1014e1e2c9b8843104ae00244918927025a03cc73587eb0292023c05b8283060601ec18290d906b60bcc1c7810a80ab0064020812f27d2216405281bc80a70034020835f02c20144120812b075d014602686330a2e14f2025c63d07e10106025800d004e0104005802d0252013c056404b808200cc00c810f017a0fc2020c04d0082012ca8f812901ae160c028871500a6000401ac04d0b0604ac1fe85931c3600d2029c04d0082012ca8f8129020e10ec00580d70b06014404e816100a60904095806301dd014e0268583298e15e4469815d00ba01e447d80fd007d014604e8283051a058c927827880970134019804106a615fc319827f0e2a))) (q (ReplayFast.packedGroup 3 0x160008003008200dc50040018032002c000817f020e14640008087021e22f40658417000a01bc00180c900fe2a3c0518a4c8003000445e80cb082e041c0028003002214640438007016a02ac02280090d7a003432d86c30c92298401d8a8e801b002c00d400980060024064807f151d001e08388bd0a3200b4065801d030e16844734001800e00140978143000202b417b80328003001401e8003152a5004097814314be001c51f810700da003454880d503ce164c0528000801b00f4001809914a1001e01e810f000601bc54a82f7014600aa002c00b000a544c0dd93cd2bb6041c0438417000e419c0558045001a) (q (ReplayFast.packedGroup 2 0x162006c0410002000c5008785001227ec00289ed015e0242004c01d0ac6010400080031402001400489ed01060214225892713fe235403887e28013002c003802d000601040008a01011a023c3c2801d0ac618e4002806f007a27fc22586c30bf64d2c37d802f00b1001e02080010006280403780a313dd) (ReplayFast.packedGroup 1 0x35800b00de01040018001001227ec0038027005a00140068043082e21a409486fb009e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41496 : (runProg 6 (evenMask 217) (s41496,get4 s41496 0) p41496).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1954 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [38, 59] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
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
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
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
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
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
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6681 := (m.poolC false [51, 57] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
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
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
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
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h63 h66 h70 h72 h78 h81 h90 h94 h102 h120 h124 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s41496 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3386,Z7466,(R u1 Z3 1)⟩,⟨Z1027,(R Z4934 u124 124),Z7833,Z1027⟩,⟨(R Z1516 u94 94),(R Z5512 u90 90),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6584 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3619,Z7574,(R u65 Z239 65)⟩,⟨Z1154,Z5024,Z1154,Z1154⟩,⟨Z1647,(R Z5632 u90 90),Z1647,Z1647⟩,⟨(R u49 Z2528 49),Z6818,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u107 Z556 107),Z3843,(R Z7655 u94 94),(R u107 Z556 107)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5262,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1880,(R (R Z5793 u102 102) u124 124),Z1880,Z1880⟩,⟨(R u56 Z2750 56),Z7114,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z906,Z4336,Z7746,Z906⟩,⟨Z1408,(R Z5387 u124 124),Z1408,Z1408⟩,⟨(R u8 Z2064 8),Z6348,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7267,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3472,Z7488,(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z1051,Z4956,Z1051,Z1051⟩,⟨Z1577,Z5537,Z1577,Z1577⟩,⟨(R u109 Z2321 109),Z6672,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z344,Z3677,(R Z7597 u94 94),Z344⟩,⟨Z1173,Z5198,Z1173,Z1173⟩,⟨Z1731,(R Z5669 u124 124),Z1731,Z1731⟩,⟨Z2575,Z6840,Z2575,Z2575⟩⟩,⟨⟨(R Z613 u80 80),Z3882,Z7681,(R Z613 u80 80)⟩,⟨(R Z1306 u81 81),(R (R Z5289 u102 102) u124 124),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u109 Z1931 109),Z5976,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2834 u120 120) u127 127),(R Z7141 u94 94),(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z967,(R (R Z4440 u90 90) u102 102),Z7768,Z967⟩,⟨Z1424,Z5426,Z1424,Z1424⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6414 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3076,(R Z7414 u94 94),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3521,Z7520,(R u65 Z125 65)⟩,⟨(R Z1091 u81 81),(R Z4976 u124 124),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1593,(R Z5574 u124 124),Z1593,Z1593⟩,⟨(R u16 Z2454 16),Z6754,(R u16 Z2454 16),(R u16 Z2454 16)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z3722,Z7621,(R u16 (R u8 Z373 8) 16)⟩,⟨Z1190,Z5217,Z1190,Z1190⟩,⟨(R u43 Z1801 43),Z5712,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2639 56),Z6857,(R u56 Z2639 56),(R u56 Z2639 56)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4087,(R Z7698 u94 94),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1323,Z5328,Z1323,Z1323⟩,⟨(R Z2020 u47 47),Z6118,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u56 Z2851 56),Z7196,(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z990,Z4556,(R Z7785 u94 94),Z990⟩,⟨Z1456,Z5449,Z1456,Z1456⟩,⟨(R u43 Z2213 43),Z6456,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),Z7432,(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z187,Z3579,Z7542,Z187⟩,⟨(R u70 Z1124 70),(R Z4999 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R Z1624 u127 127),(R (R Z5605 u90 90) u124 124),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u113 Z2506 113),Z6793,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z485 u14 14),Z3793,Z7639,(R Z485 u14 14)⟩,⟨(R u8 Z1209 8),(R (R Z5239 u90 90) u102 102),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1858,Z5755,Z1858,Z1858⟩,⟨(R u49 Z2688 49),Z7038,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4220,Z7725,(R u16 (R u8 Z786 8) 16)⟩,⟨Z1387,Z5352,Z1387,Z1387⟩,⟨Z2048,Z6302,Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7240,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z1006,(R Z4664 u124 124),Z7803,Z1006⟩,⟨Z1481,Z5474,Z1481,Z1481⟩,⟨(R u107 Z2237 107),Z6496,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u56 Z3282 56),Z7450,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3397,Z7475,(R u1 Z9 1)⟩,⟨Z1031,Z4940,Z7838,Z1031⟩,⟨Z1524,(R (R Z5518 u90 90) u124 124),Z1524,Z1524⟩,⟨(R u107 Z2275 107),(R Z6597 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u8 Z304 8),Z3635,Z7578,(R u8 Z304 8)⟩,⟨Z1158,(R Z5031 u102 102),Z1158,Z1158⟩,⟨Z1669,(R (R Z5640 u90 90) u124 124),Z1669,Z1669⟩,⟨(R u49 Z2532 49),Z6823,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z565,Z3858,(R Z7659 u94 94),Z565⟩,⟨Z1275,(R Z5269 u102 102),Z1275,Z1275⟩,⟨Z1884,(R Z5808 u124 124),Z1884,Z1884⟩,⟨(R (R Z2783 u102 102) u120 120),Z7120,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R (R (R Z930 u66 66) u81 81) u90 90),(R Z4360 u124 124),Z7755,(R (R (R Z930 u66 66) u81 81) u90 90)⟩,⟨Z1412,(R (R Z5394 u102 102) u124 124),Z1412,Z1412⟩,⟨(R u56 (R u8 Z2068 8) 56),Z6364,(R u56 (R u8 Z2068 8) 56),(R u56 (R u8 Z2068 8) 56)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z7399,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7496,(R u1 Z43 1)⟩,⟨Z1065,Z4960,Z1065,Z1065⟩,⟨(R u63 Z1581 63),Z5544,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u109 Z2325 109),Z6688,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z348 u72 72),Z3683,(R Z7601 u94 94),(R Z348 u72 72)⟩,⟨Z1178,Z5202,Z1178,Z1178⟩,⟨Z1754,(R Z5681 u102 102),Z1754,Z1754⟩,⟨(R u49 Z2588 49),Z6844,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z617 u80 80),Z3886,Z7686,(R Z617 u80 80)⟩,⟨Z1311,(R Z5300 u124 124),Z1311,Z1311⟩,⟨Z1949,Z5989,Z1949,Z1949⟩,⟨(R (R Z2838 u120 120) u127 127),Z7149,(R (R Z2838 u120 120) u127 127),(R (R Z2838 u120 120) u127 127)⟩⟩,⟨⟨Z971,(R (R Z4460 u90 90) u124 124),(R Z7772 u94 94),Z971⟩,⟨Z1428,(R Z5433 u90 90),Z1428,Z1428⟩,⟨Z2177,Z6422,Z2177,Z2177⟩,⟨(R u63 (R u45 Z3121 45) 63),Z7418,(R u63 (R u45 Z3121 45) 63),(R u63 (R u45 Z3121 45) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3534,Z7526,(R u65 Z130 65)⟩,⟨Z1096,(R Z4982 u90 90),Z1096,Z1096⟩,⟨Z1603,(R Z5589 u90 90),Z1603,Z1603⟩,⟨(R (R Z2483 u80 80) u110 110),Z6780,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨Z429,Z3738,Z7626,Z429⟩,⟨Z1194,Z5224,Z1194,Z1194⟩,⟨(R u107 Z1819 107),Z5720,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2648,Z6861,Z2648,Z2648⟩⟩,⟨⟨(R Z750 u47 47),Z4100,(R Z7702 u94 94),(R Z750 u47 47)⟩,⟨Z1327,Z5334,Z1327,Z1327⟩,⟨Z2026,Z6138,Z2026,Z2026⟩,⟨(R u56 Z2855 56),Z7203,(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z994,Z4572,(R Z7789 u94 94),Z994⟩,⟨(R Z1464 u124 124),(R Z5456 u102 102),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u43 Z2224 43),Z6464,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u63 (R Z3234 u47 47) 63),Z7436,(R u63 (R Z3234 u47 47) 63),(R u63 (R Z3234 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3589,Z7556,(R Z191 u66 66)⟩,⟨(R u70 Z1131 70),Z5005,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u16 Z1628 16),(R Z5611 u90 90),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2511 113),Z6798,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3803,(R Z7643 u94 94),(R u78 Z498 78)⟩,⟨(R u56 Z1216 56),(R (R Z5244 u90 90) u124 124),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z1864,(R Z5762 u102 102),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7078,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u16 Z796 16),Z4233,Z7732,(R u16 Z796 16)⟩,⟨Z1391,Z5364,Z1391,Z1391⟩,⟨(R u56 Z2052 56),Z6312,(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u113 Z2937 113),Z7247,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z1014,Z4921,Z7809,Z1014⟩,⟨Z1489,(R Z5482 u102 102),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z6528,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3318,(R Z7454 u94 94),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3432,Z7479,(R u1 Z16 1)⟩,⟨Z1035,(R Z4944 u102 102),Z7847,Z1035⟩,⟨(R (R Z1543 u14 14) u62 62),(R Z5524 u102 102),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,⟨(R u45 Z2301 45),Z6612,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3649,Z7587,(R u8 Z309 8)⟩,⟨Z1162,Z5042,Z1162,Z1162⟩,⟨(R (R Z1675 u80 80) u94 94),Z5657,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2552 113),Z6828,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z589,Z3862,Z7665,Z589⟩,⟨Z1280,(R Z5274 u124 124),Z1280,Z1280⟩,⟨Z1888,(R (R Z5825 u102 102) u124 124),Z1888,Z1888⟩,⟨(R u63 (R u56 Z2792 56) 63),Z7132,(R u63 (R u56 Z2792 56) 63),(R u63 (R u56 Z2792 56) 63)⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u90 90),(R Z4392 u102 102),Z7759,(R (R (R Z934 u66 66) u81 81) u90 90)⟩,⟨Z1416,(R Z5409 u124 124),Z1416,Z1416⟩,⟨(R (R (R Z2098 u72 72) u102 102) u120 120),Z6380,(R (R (R Z2098 u72 72) u102 102) u120 120),(R (R (R Z2098 u72 72) u102 102) u120 120)⟩,⟨(R (R Z3047 u124 124) u127 127),Z7405,(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3500,(R Z7503 u94 94),(R u1 Z89 1)⟩,⟨Z1071,Z4967,Z1071,Z1071⟩,⟨(R u63 Z1585 63),Z5553,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨(R u45 Z2330 45),Z6735,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z352,Z3707,Z7606,Z352⟩,⟨Z1182,(R Z5209 u90 90),Z1182,Z1182⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z5690 u124 124),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,⟨(R u113 Z2605 113),(R Z6848 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4063,Z7690,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1315,Z5316,Z1315,Z1315⟩,⟨Z1964,Z6005,Z1964,Z1964⟩,⟨(R u56 Z2843 56),Z7162,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z981,Z4496,(R Z7776 u94 94),Z981⟩,⟨Z1432,(R Z5438 u90 90),Z1432,Z1432⟩,⟨Z2196,Z6434,Z2196,Z2196⟩,⟨(R u109 Z3150 109),Z7422,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3555,(R Z7533 u94 94),(R u8 Z158 8)⟩,⟨Z1102,(R Z4986 u90 90),Z1102,Z1102⟩,⟨Z1610,(R Z5593 u90 90),Z1610,Z1610⟩,⟨(R u49 Z2490 49),(R Z6784 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3760,Z7631,(R u65 Z446 65)⟩,⟨Z1198,Z5228,Z1198,Z1198⟩,⟨Z1837,(R (R Z5729 u102 102) u124 124),Z1837,Z1837⟩,⟨(R (R Z2675 u120 120) u124 124),Z6868,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4112 u124 124),Z7706,(R Z773 u80 80)⟩,⟨Z1362,(R Z5341 u90 90),Z1362,Z1362⟩,⟨Z2034,Z6168,Z2034,Z2034⟩,⟨(R u56 Z2859 56),Z7221,(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z998,(R Z4612 u124 124),(R Z7793 u94 94),Z998⟩,⟨Z1468,(R Z5461 u124 124),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z6474,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3264,Z7441,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3601,Z7562,(R u1 Z213 1)⟩,⟨(R u70 Z1140 70),Z5012,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1636,(R Z5618 u90 90),Z1636,Z1636⟩,⟨(R u113 Z2516 113),Z6805,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3817,Z7647,(R u43 Z522 43)⟩,⟨(R u56 (R u8 Z1221 8) 56),(R Z5250 u102 102),(R u56 (R u8 Z1221 8) 56),(R u56 (R u8 Z1221 8) 56)⟩,⟨Z1870,Z5769,Z1870,Z1870⟩,⟨(R u113 Z2718 113),Z7091,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4263 u90 90),(R Z7737 u94 94),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1395,(R Z5374 u102 102),Z1395,Z1395⟩,⟨(R u8 Z2056 8),Z6320,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2956,Z7255,Z2956,Z2956⟩⟩,⟨⟨Z1019,Z4925,Z7813,Z1019⟩,⟨Z1504,Z5489,Z1504,Z1504⟩,⟨(R u43 Z2245 43),Z6548,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3326,(R Z7458 u94 94),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3439,Z7483,(R u65 Z27 65)⟩,⟨Z1039,(R Z4949 u124 124),Z1039,Z1039⟩,⟨Z1573,Z5532,Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z6652,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z340,Z3671,Z7593,Z340⟩,⟨Z1166,Z5194,Z1166,Z1166⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5664 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2556 113),Z6833,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z605,Z3868,Z7676,Z605⟩,⟨(R (R Z1301 u81 81) u90 90),Z5280,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨(R u45 Z1898 45),(R Z5844 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u63 Z2801 63),(R Z7137 u94 94),(R u63 Z2801 63),(R u63 Z2801 63)⟩⟩,⟨⟨Z958,(R Z4412 u124 124),Z7763,Z958⟩,⟨Z1420,Z5422,Z1420,Z1420⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6404,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3070,Z7410,Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3506,Z7512,(R u65 Z115 65)⟩,⟨Z1082,(R Z4971 u102 102),Z1082,Z1082⟩,⟨Z1589,(R Z5561 u102 102),Z1589,Z1589⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6742,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z3715,Z7616,(R u16 (R u8 Z362 8) 16)⟩,⟨Z1186,Z5213,Z1186,Z1186⟩,⟨Z1784,Z5708,Z1784,Z1784⟩,⟨(R u113 Z2617 113),(R Z6852 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u109 Z659 109),Z4076,Z7694,(R u109 Z659 109)⟩,⟨Z1319,Z5321,Z1319,Z1319⟩,⟨(R Z1969 u6 6),Z6012,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R u56 Z2847 56),Z7191,(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z985 u81 81),Z4528,(R Z7781 u94 94),(R Z985 u81 81)⟩,⟨Z1439,Z5445,Z1439,Z1439⟩,⟨(R Z2203 u110 110),Z6446,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u126 Z3189 126),Z7426,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩⟩,⟨⟨⟨Z165,Z3572,(R Z7537 u94 94),Z165⟩,⟨Z1110,Z4993,Z1110,Z1110⟩,⟨(R Z1620 u127 127),(R (R Z5600 u90 90) u102 102),(R Z1620 u127 127),(R Z1620 u127 127)⟩,⟨(R u49 Z2496 49),Z6789,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z469,Z3767,Z7635,Z469⟩,⟨(R u8 Z1204 8),(R Z5235 u90 90),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1849,Z5738,Z1849,Z1849⟩,⟨(R (R Z2679 u120 120) u124 124),Z6872,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u16 (R u8 Z782 8) 16),Z4208,Z7710,(R u16 (R u8 Z782 8) 16)⟩,⟨Z1382,(R Z5345 u90 90),Z1382,Z1382⟩,⟨Z2043,(R Z6198 u94 94),Z2043,Z2043⟩,⟨(R u56 Z2865 56),Z7230,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z1002,Z4652,Z7797,Z1002⟩,⟨Z1474,Z5467,Z1474,Z1474⟩,⟨(R u107 Z2233 107),Z6482,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u63 (R u56 Z3272 56) 63),Z7445,(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3610,(R Z7569 u94 94),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1150,Z5016,Z1150,Z1150⟩,⟨Z1640,(R (R Z5625 u90 90) u102 102),Z1640,Z1640⟩,⟨(R u49 Z2523 49),Z6810,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3828,Z7651,(R u107 Z547 107)⟩,⟨Z1238,Z5258,Z1238,Z1238⟩,⟨Z1876,(R Z5780 u124 124),Z1876,Z1876⟩,⟨(R u113 Z2726 113),Z7103,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z894,(R Z4304 u124 124),Z7741,Z894⟩,⟨Z1400,(R Z5379 u124 124),Z1400,Z1400⟩,⟨Z2060,Z6332,Z2060,Z2060⟩,⟨(R Z2968 u62 62),(R Z7260 u94 94),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨Z1023,(R Z4929 u102 102),Z7822,Z1023⟩,⟨Z1510,(R Z5500 u124 124),Z1510,Z1510⟩,⟨(R u43 Z2249 43),(R Z6572 u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3339,Z7462,Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3388,Z7468,(R u1 Z4 1)⟩,⟨Z1028,Z4937,Z7834,Z1028⟩,⟨(R Z1517 u94 94),(R Z5514 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2270 107),(R Z6586 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3620,Z7575,(R u78 (R u70 Z281 70) 78)⟩,⟨Z1155,(R Z5026 u124 124),Z1155,Z1155⟩,⟨Z1656,(R Z5633 u90 90),Z1656,Z1656⟩,⟨(R u49 Z2529 49),Z6819,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u107 Z557 107),Z3847,(R Z7656 u94 94),(R u107 Z557 107)⟩,⟨Z1254,Z5263,Z1254,Z1254⟩,⟨Z1881,Z5797,Z1881,Z1881⟩,⟨(R Z2759 u62 62),Z7115,(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z907,Z4344,Z7748,Z907⟩,⟨Z1409,(R Z5390 u102 102),Z1409,Z1409⟩,⟨(R u56 (R u8 Z2065 8) 56),Z6350,(R u56 (R u8 Z2065 8) 56),(R u56 (R u8 Z2065 8) 56)⟩,⟨Z2999,Z7285,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3488,Z7489,(R u1 Z37 1)⟩,⟨Z1062,Z4957,Z1062,Z1062⟩,⟨Z1578,(R Z5539 u124 124),Z1578,Z1578⟩,⟨(R u109 Z2322 109),Z6674,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z345,Z3679,(R Z7598 u94 94),Z345⟩,⟨Z1175,Z5199,Z1175,Z1175⟩,⟨Z1742,Z5674,Z1742,Z1742⟩,⟨(R u49 Z2576 49),Z6841,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z614 u80 80),Z3883,Z7682,(R Z614 u80 80)⟩,⟨Z1308,Z5293,Z1308,Z1308⟩,⟨(R u109 Z1936 109),Z5978,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2835 u120 120) u127 127),(R Z7142 u94 94),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩⟩,⟨⟨Z968,(R Z4444 u90 90),(R Z7769 u94 94),Z968⟩,⟨Z1425,(R Z5428 u124 124),Z1425,Z1425⟩,⟨Z2155,(R Z6416 u94 94),Z2155,Z2155⟩,⟨Z3077,Z7415,Z3077,Z3077⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3522,(R Z7522 u94 94),(R u65 Z126 65)⟩,⟨(R Z1093 u81 81),(R Z4979 u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1599,(R Z5578 u124 124),Z1599,Z1599⟩,⟨(R u16 Z2455 16),(R Z6755 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),Z3724,Z7622,(R u8 (R Z376 u6 6) 8)⟩,⟨Z1191,(R Z5219 u124 124),Z1191,Z1191⟩,⟨Z1807,(R Z5714 u124 124),Z1807,Z1807⟩,⟨(R u56 Z2645 56),Z6858,(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),Z4088,(R Z7699 u94 94),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1324,Z5329,Z1324,Z1324⟩,⟨(R Z2021 u47 47),Z6120,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u56 Z2852 56),Z7197,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z991,(R Z4560 u102 102),(R Z7786 u94 94),Z991⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5451 u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u43 Z2214 43),(R Z6458 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7433,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z3581,Z7543,(R (R Z188 u66 66) u72 72)⟩,⟨Z1125,Z5002,Z1125,Z1125⟩,⟨Z1625,(R Z5608 u90 90),Z1625,Z1625⟩,⟨(R u113 Z2507 113),Z6794,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3794,Z7640,(R u78 Z486 78)⟩,⟨(R u56 Z1210 56),(R Z5240 u90 90),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1859,Z5756,Z1859,Z1859⟩,⟨(R u49 Z2694 49),Z7069,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u16 Z787 16),(R Z4224 u102 102),Z7726,(R u16 Z787 16)⟩,⟨Z1388,Z5358,Z1388,Z1388⟩,⟨Z2049,Z6304,Z2049,Z2049⟩,⟨(R u113 Z2924 113),Z7241,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z1007,Z4676,Z7804,Z1007⟩,⟨Z1483,Z5475,Z1483,Z1483⟩,⟨(R u107 Z2238 107),(R Z6498 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u56 Z3284 56),Z7451,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3403,Z7476,(R u1 Z11 1)⟩,⟨Z1032,Z4941,Z7840,Z1032⟩,⟨Z1530,Z5521,Z1530,Z1530⟩,⟨(R u107 Z2277 107),(R Z6598 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u8 Z305 8),Z3639,(R Z7579 u94 94),(R u8 Z305 8)⟩,⟨Z1159,(R (R Z5033 u102 102) u124 124),Z1159,Z1159⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5644 u90 90) u124 124),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨(R u113 Z2549 113),Z6824,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u16 Z576 16),Z3859,Z7662,(R u16 Z576 16)⟩,⟨Z1276,Z5270,Z1276,Z1276⟩,⟨Z1885,(R Z5817 u102 102),Z1885,Z1885⟩,⟨Z2787,Z7125,Z2787,Z2787⟩⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z4372 u90 90),Z7756,(R (R Z931 u81 81) u90 90)⟩,⟨Z1413,(R Z5400 u124 124),Z1413,Z1413⟩,⟨(R u56 (R u8 Z2069 8) 56),(R Z6368 u94 94),(R u56 (R u8 Z2069 8) 56),(R u56 (R u8 Z2069 8) 56)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z7401,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7497,(R u1 Z44 1)⟩,⟨Z1067,Z4961,Z1067,Z1067⟩,⟨(R u63 Z1582 63),Z5545,(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u109 Z2326 109),Z6690,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z349 u72 72),Z3684,(R Z7602 u94 94),(R Z349 u72 72)⟩,⟨Z1179,Z5203,Z1179,Z1179⟩,⟨Z1755,(R Z5682 u102 102),Z1755,Z1755⟩,⟨(R u113 Z2602 113),Z6845,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z618,Z3934,Z7687,Z618⟩,⟨Z1312,(R Z5304 u124 124),Z1312,Z1312⟩,⟨Z1954,Z5990,Z1954,Z1954⟩,⟨(R Z2839 u127 127),Z7151,(R Z2839 u127 127),(R Z2839 u127 127)⟩⟩,⟨⟨Z972,Z4472,(R Z7773 u94 94),Z972⟩,⟨Z1429,(R Z5434 u90 90),Z1429,Z1429⟩,⟨Z2178,Z6426,Z2178,Z2178⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7419,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩⟩,⟨⟨⟨Z139,Z3540,Z7527,Z139⟩,⟨Z1097,(R (R Z4983 u90 90) u102 102),Z1097,Z1097⟩,⟨Z1604,(R (R Z5590 u90 90) u102 102),Z1604,Z1604⟩,⟨(R (R Z2484 u80 80) u110 110),Z6781,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u65 Z434 65),Z3756,Z7627,(R u65 Z434 65)⟩,⟨Z1195,Z5225,Z1195,Z1195⟩,⟨(R u107 Z1827 107),(R Z5722 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2652,Z6863,Z2652,Z2652⟩⟩,⟨⟨Z764,Z4101,(R Z7703 u94 94),Z764⟩,⟨Z1331,Z5335,Z1331,Z1331⟩,⟨Z2028,Z6140,Z2028,Z2028⟩,⟨(R u56 Z2856 56),Z7207,(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z995,(R Z4580 u124 124),(R Z7790 u94 94),Z995⟩,⟨(R (R Z1465 u90 90) u124 124),Z5457,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6466,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u63 (R Z3235 u47 47) 63),Z7437,(R u63 (R Z3235 u47 47) 63),(R u63 (R Z3235 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),Z3591,Z7557,(R (R Z193 u66 66) u72 72)⟩,⟨(R u70 Z1133 70),Z5006,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1630,(R Z5612 u90 90),Z1630,Z1630⟩,⟨(R u113 Z2512 113),Z6800,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),Z3806,Z7644,(R (R Z509 u66 66) u90 90)⟩,⟨(R u56 (R u8 Z1217 8) 56),Z5247,(R u56 (R u8 Z1217 8) 56),(R u56 (R u8 Z1217 8) 56)⟩,⟨Z1866,(R Z5763 u102 102),Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z7079,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4235,(R Z7733 u94 94),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1392,Z5368,Z1392,Z1392⟩,⟨(R u8 Z2053 8),(R Z6314 u94 94),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2942,(R Z7248 u94 94),Z2942,Z2942⟩⟩,⟨⟨Z1016,Z4922,Z7810,Z1016⟩,⟨Z1490,(R Z5483 u102 102),Z1490,Z1490⟩,⟨Z2242,(R Z6536 u94 94),Z2242,Z2242⟩,⟨Z3320,(R Z7455 u94 94),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3433,Z7480,(R u1 Z18 1)⟩,⟨Z1036,Z4945,Z1036,Z1036⟩,⟨(R (R Z1544 u14 14) u62 62),Z5526,(R (R Z1544 u14 14) u62 62),(R (R Z1544 u14 14) u62 62)⟩,⟨(R u45 Z2306 45),Z6614,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u8 Z310 8),Z3653,(R Z7588 u94 94),(R u8 Z310 8)⟩,⟨Z1163,(R Z5044 u124 124),Z1163,Z1163⟩,⟨(R (R Z1677 u80 80) u94 94),Z5658,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2553 113),Z6829,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z593,Z3863,Z7666,Z593⟩,⟨Z1292,(R Z5277 u102 102),Z1292,Z1292⟩,⟨Z1889,(R (R Z5829 u102 102) u124 124),Z1889,Z1889⟩,⟨(R u63 (R u56 Z2795 56) 63),Z7133,(R u63 (R u56 Z2795 56) 63),(R u63 (R u56 Z2795 56) 63)⟩⟩,⟨⟨Z936,Z4396,Z7760,Z936⟩,⟨Z1417,(R Z5418 u90 90),Z1417,Z1417⟩,⟨(R (R (R Z2099 u72 72) u102 102) u120 120),Z6384,(R (R (R Z2099 u72 72) u102 102) u120 120),(R (R (R Z2099 u72 72) u102 102) u120 120)⟩,⟨Z3063,Z7406,Z3063,Z3063⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3501,Z7505,(R u1 Z91 1)⟩,⟨Z1072,Z4968,Z1072,Z1072⟩,⟨Z1586,Z5554,Z1586,Z1586⟩,⟨(R u45 Z2331 45),Z6738,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3708,Z7607,(R u16 (R u8 Z358 8) 16)⟩,⟨Z1183,Z5210,Z1183,Z1183⟩,⟨(R (R Z1780 u66 66) u102 102),Z5693,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,⟨(R u113 Z2612 113),(R Z6849 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4064,Z7691,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1316,Z5317,Z1316,Z1316⟩,⟨(R Z1965 u6 6),Z6006,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u56 Z2844 56),Z7164,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z982,(R Z4504 u124 124),(R Z7777 u94 94),Z982⟩,⟨Z1433,(R (R Z5440 u90 90) u124 124),Z1433,Z1433⟩,⟨Z2197,Z6438,Z2197,Z2197⟩,⟨(R u109 Z3151 109),Z7423,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3557,(R Z7534 u94 94),(R u8 Z159 8)⟩,⟨Z1104,(R (R Z4988 u90 90) u124 124),Z1104,Z1104⟩,⟨Z1612,(R (R Z5595 u90 90) u124 124),Z1612,Z1612⟩,⟨(R u49 Z2491 49),Z6785,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3761,Z7632,(R u65 Z449 65)⟩,⟨Z1199,Z5229,Z1199,Z1199⟩,⟨Z1840,Z5732,Z1840,Z1840⟩,⟨(R (R Z2676 u120 120) u124 124),Z6869,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨(R Z774 u80 80),Z4192,Z7707,(R Z774 u80 80)⟩,⟨Z1365,(R Z5342 u90 90),Z1365,Z1365⟩,⟨Z2035,Z6174,Z2035,Z2035⟩,⟨(R u56 Z2860 56),Z7227,(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z999,(R Z4628 u102 102),(R Z7794 u94 94),Z999⟩,⟨Z1471,Z5464,Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z6476,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z7442,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3602,Z7565,(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1143 u94 94),(R Z5013 u102 102),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u16 Z1637 16),(R Z5619 u90 90),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2518 113),Z6806,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3823,Z7648,(R u43 Z531 43)⟩,⟨Z1228,Z5252,Z1228,Z1228⟩,⟨Z1873,(R Z5771 u124 124),Z1873,Z1873⟩,⟨(R u113 Z2719 113),Z7092,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4268,(R Z7738 u94 94),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1397,Z5375,Z1397,Z1397⟩,⟨(R u56 Z2057 56),Z6326,(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨Z2960,Z7256,Z2960,Z2960⟩⟩,⟨⟨Z1020,Z4926,Z7815,Z1020⟩,⟨Z1506,(R Z5491 u124 124),Z1506,Z1506⟩,⟨(R u43 Z2246 43),Z6552,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3328,(R Z7459 u94 94),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,Z7484,(R u65 Z28 65)⟩,⟨Z1040,Z4952,Z1040,Z1040⟩,⟨Z1574,Z5533,Z1574,Z1574⟩,⟨(R (R u45 Z2312 45) u47 47),Z6662,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩⟩,⟨⟨Z341,Z3672,Z7594,Z341⟩,⟨Z1167,(R Z5195 u90 90),Z1167,Z1167⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5665,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2557 113),Z6834,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z607,Z3875,Z7677,Z607⟩,⟨(R (R Z1302 u81 81) u90 90),(R Z5282 u124 124),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨(R u45 Z1899 45),(R Z5854 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u63 Z2807 63),(R Z7138 u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z959,(R Z4428 u90 90),Z7764,Z959⟩,⟨Z1421,(R Z5423 u102 102),Z1421,Z1421⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6406,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3073,Z7411,Z3073,Z3073⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3512,(R Z7513 u94 94),(R u65 Z116 65)⟩,⟨Z1083,Z4972,Z1083,Z1083⟩,⟨(R u63 Z1590 63),(R (R Z5563 u102 102) u124 124),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6743,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u8 Z363 8),Z3716,Z7618,(R u8 Z363 8)⟩,⟨Z1187,(R Z5214 u102 102),Z1187,Z1187⟩,⟨(R u43 Z1789 43),(R Z5709 u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2626,(R Z6853 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u109 Z660 109),Z4080,Z7695,(R u109 Z660 109)⟩,⟨Z1320,Z5322,Z1320,Z1320⟩,⟨Z1996,Z6028,Z1996,Z1996⟩,⟨(R u56 Z2848 56),Z7192,(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R Z986 u81 81),Z4532,(R Z7782 u94 94),(R Z986 u81 81)⟩,⟨Z1444,(R Z5446 u102 102),Z1444,Z1444⟩,⟨(R Z2204 u110 110),Z6448,(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u126 Z3195 126),Z7429,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨Z175,Z3574,(R Z7538 u94 94),Z175⟩,⟨Z1113,(R Z4994 u102 102),Z1113,Z1113⟩,⟨(R Z1621 u127 127),(R Z5601 u90 90),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2497 49),Z6790,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z475,Z3769,Z7636,Z475⟩,⟨(R u56 Z1205 56),(R Z5236 u90 90),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1850,(R Z5740 u124 124),Z1850,Z1850⟩,⟨(R (R Z2680 u120 120) u124 124),Z6873,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u16 Z783 16),Z4212,Z7711,(R u16 Z783 16)⟩,⟨Z1383,(R Z5346 u90 90),Z1383,Z1383⟩,⟨Z2044,Z6296,Z2044,Z2044⟩,⟨(R u56 Z2866 56),Z7233,(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨Z1003,Z4656,Z7798,Z1003⟩,⟨Z1475,Z5468,Z1475,Z1475⟩,⟨(R u107 Z2234 107),Z6484,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z7447,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3613,Z7570,(R u65 Z231 65)⟩,⟨Z1151,(R Z5018 u124 124),Z1151,Z1151⟩,⟨(R u16 Z1641 16),(R (R Z5626 u90 90) u102 102),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2524 49),Z6812,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u107 Z548 107),Z3829,(R Z7652 u94 94),(R u107 Z548 107)⟩,⟨(R (R Z1250 u72 72) u120 120),Z5259,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1877,(R Z5789 u102 102),Z1877,Z1877⟩,⟨Z2734,Z7107,Z2734,Z2734⟩⟩,⟨⟨Z898,(R Z4320 u90 90),Z7742,Z898⟩,⟨Z1401,(R Z5382 u102 102),Z1401,Z1401⟩,⟨(R u56 Z2061 56),Z6334,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R Z2971 u62 62),(R Z7261 u94 94),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z1024,Z4930,Z7825,Z1024⟩,⟨(R Z1513 u94 94),(R Z5509 u90 90),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u43 Z2250 43),(R Z6578 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3351,Z7463,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3392,Z7473,(R u1 Z5 1)⟩,⟨Z1029,Z4938,Z7835,Z1029⟩,⟨Z1518,(R Z5515 u90 90),Z1518,Z1518⟩,⟨(R u107 Z2272 107),(R Z6588 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102),Z3632,Z7576,(R (R (R u70 (R Z296 u66 66) 70) u72 72) u102 102)⟩,⟨Z1156,(R Z5029 u102 102),Z1156,Z1156⟩,⟨Z1658,(R (R Z5635 u90 90) u124 124),Z1658,Z1658⟩,⟨(R u49 Z2530 49),(R Z6820 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3848,(R Z7657 u94 94),(R u107 Z558 107)⟩,⟨Z1255,(R Z5265 u124 124),Z1255,Z1255⟩,⟨Z1882,(R Z5799 u124 124),Z1882,Z1882⟩,⟨(R u126 Z2769 126),Z7117,(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨Z908,Z4348,Z7749,Z908⟩,⟨Z1410,(R Z5391 u102 102),Z1410,Z1410⟩,⟨(R u56 Z2066 56),Z6354,(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z7286,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R Z7492 u94 94),(R u1 Z38 1)⟩,⟨Z1063,(R Z4958 u102 102),Z1063,Z1063⟩,⟨(R u63 Z1579 63),Z5542,(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u109 Z2323 109),Z6678,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z346,Z3680,(R Z7599 u94 94),Z346⟩,⟨Z1176,(R Z5200 u102 102),Z1176,Z1176⟩,⟨Z1748,Z5675,Z1748,Z1748⟩,⟨(R u49 Z2578 49),Z6842,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z615,Z3884,Z7683,Z615⟩,⟨Z1309,(R Z5295 u124 124),Z1309,Z1309⟩,⟨(R Z1939 u102 102),Z5982,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2836 u120 120),(R Z7144 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z969,(R Z4448 u90 90),(R Z7770 u94 94),Z969⟩,⟨Z1426,(R Z5431 u90 90),Z1426,Z1426⟩,⟨Z2175,Z6418,Z2175,Z2175⟩,⟨Z3078,Z7416,Z3078,Z3078⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3524,Z7523,(R u65 Z127 65)⟩,⟨(R Z1094 u81 81),(R Z4980 u90 90),(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1600,(R Z5587 u90 90),Z1600,Z1600⟩,⟨(R Z2456 u47 47),Z6758,(R Z2456 u47 47),(R Z2456 u47 47)⟩⟩,⟨⟨Z406,Z3733,Z7623,Z406⟩,⟨Z1192,(R Z5222 u90 90),Z1192,Z1192⟩,⟨(R u107 Z1815 107),Z5718,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u56 Z2646 56),Z6859,(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z724,(R Z4092 u102 102),(R Z7700 u94 94),Z724⟩,⟨Z1325,Z5330,Z1325,Z1325⟩,⟨Z2023,Z6124,Z2023,Z2023⟩,⟨(R u56 Z2853 56),Z7200,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z992,Z4564,(R Z7787 u94 94),Z992⟩,⟨(R (R Z1462 u90 90) u124 124),Z5454,(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u43 Z2222 43),(R Z6460 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 Z3220 63),Z7434,(R u63 Z3220 63),(R u63 Z3220 63)⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z3582,Z7544,(R (R Z189 u66 66) u72 72)⟩,⟨(R u70 Z1127 70),Z5003,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1626,(R (R Z5609 u90 90) u102 102),Z1626,Z1626⟩,⟨(R u113 Z2508 113),Z6796,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z489,Z3799,Z7641,Z489⟩,⟨(R u56 (R u8 Z1211 8) 56),(R Z5241 u90 90),(R u56 (R u8 Z1211 8) 56),(R u56 (R u8 Z1211 8) 56)⟩,⟨Z1862,(R Z5758 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2700 49),Z7071,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u16 (R u8 Z794 8) 16),Z4228,Z7728,(R u16 (R u8 Z794 8) 16)⟩,⟨Z1389,(R Z5360 u124 124),Z1389,Z1389⟩,⟨Z2050,Z6306,Z2050,Z2050⟩,⟨(R u113 Z2928 113),Z7242,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z1008,(R Z4684 u124 124),Z7807,Z1008⟩,⟨Z1487,Z5476,Z1487,Z1487⟩,⟨(R u107 Z2239 107),(R Z6500 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3306 126),Z7452,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3417,Z7477,(R u1 Z12 1)⟩,⟨Z1033,Z4942,Z7841,Z1033⟩,⟨(R Z1540 u14 14),Z5522,(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 Z2299 45),(R Z6600 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u8 Z307 8),Z3641,Z7582,(R u8 Z307 8)⟩,⟨Z1160,Z5037,Z1160,Z1160⟩,⟨(R Z1673 u94 94),Z5653,(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u113 Z2550 113),Z6825,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z577 16),Z3860,Z7663,(R u16 Z577 16)⟩,⟨Z1278,Z5271,Z1278,Z1278⟩,⟨Z1886,(R Z5818 u102 102),Z1886,Z1886⟩,⟨(R u63 (R u56 Z2789 56) 63),Z7126,(R u63 (R u56 Z2789 56) 63),(R u63 (R u56 Z2789 56) 63)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z4384,Z7757,(R (R Z932 u66 66) u81 81)⟩,⟨Z1414,Z5403,Z1414,Z1414⟩,⟨Z2080,Z6370,Z2080,Z2080⟩,⟨(R u107 Z3041 107),(R Z7402 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7501,(R u1 Z45 1)⟩,⟨Z1068,(R Z4963 u124 124),Z1068,Z1068⟩,⟨Z1583,Z5546,Z1583,Z1583⟩,⟨(R u109 Z2327 109),Z6702,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z350 u72 72),Z3686,(R Z7603 u94 94),(R Z350 u72 72)⟩,⟨Z1180,(R Z5205 u124 124),Z1180,Z1180⟩,⟨Z1756,(R (R Z5684 u102 102) u124 124),Z1756,Z1756⟩,⟨(R u113 Z2603 113),Z6846,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4056,(R Z7688 u94 94),(R u45 Z634 45)⟩,⟨Z1313,(R Z5314 u90 90),Z1313,Z1313⟩,⟨Z1955,Z5992,Z1955,Z1955⟩,⟨(R u56 Z2841 56),Z7152,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z979,Z4476,(R Z7774 u94 94),Z979⟩,⟨Z1430,(R (R Z5435 u90 90) u102 102),Z1430,Z1430⟩,⟨Z2179,Z6428,Z2179,Z2179⟩,⟨(R u126 (R u109 Z3139 109) 126),Z7420,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩⟩,⟨⟨⟨Z141,Z3543,(R Z7531 u94 94),Z141⟩,⟨Z1099,(R Z4984 u90 90),Z1099,Z1099⟩,⟨Z1606,(R Z5591 u90 90),Z1606,Z1606⟩,⟨(R (R Z2485 u80 80) u110 110),Z6782,(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩⟩,⟨⟨(R u65 Z437 65),Z3758,Z7628,(R u65 Z437 65)⟩,⟨Z1196,Z5226,Z1196,Z1196⟩,⟨(R u107 Z1828 107),(R Z5726 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2664,Z6864,Z2664,Z2664⟩⟩,⟨⟨Z767,Z4103,(R Z7704 u94 94),Z767⟩,⟨Z1360,(R Z5337 u124 124),Z1360,Z1360⟩,⟨Z2029,Z6148,Z2029,Z2029⟩,⟨(R u56 Z2857 56),Z7216,(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z996,(R Z4592 u102 102),(R Z7791 u94 94),Z996⟩,⟨Z1466,Z5458,Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6468,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u63 (R Z3236 u47 47) 63),Z7438,(R u63 (R Z3236 u47 47) 63),(R u63 (R Z3236 u47 47) 63)⟩⟩⟩,⟨⟨⟨Z194,Z3598,Z7558,Z194⟩,⟨Z1134,Z5007,Z1134,Z1134⟩,⟨(R u16 Z1631 16),(R (R Z5614 u90 90) u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z512,Z3810,Z7645,Z512⟩,⟨(R u56 Z1219 56),Z5248,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1867,(R (R Z5765 u102 102) u124 124),Z1867,Z1867⟩,⟨(R u113 Z2713 113),(R Z7086 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u16 (R Z800 u14 14) 16),Z4236,(R Z7735 u94 94),(R u16 (R Z800 u14 14) 16)⟩,⟨Z1393,(R Z5370 u124 124),Z1393,Z1393⟩,⟨Z2054,(R Z6316 u94 94),Z2054,Z2054⟩,⟨Z2946,Z7249,Z2946,Z2946⟩⟩,⟨⟨Z1017,Z4923,Z7811,Z1017⟩,⟨Z1492,(R (R Z5485 u102 102) u124 124),Z1492,Z1492⟩,⟨(R u43 Z2243 43),Z6538,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3322,(R Z7456 u94 94),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z7481,(R u65 Z24 65)⟩,⟨Z1037,Z4946,Z1037,Z1037⟩,⟨(R (R Z1545 u14 14) u62 62),Z5527,(R (R Z1545 u14 14) u62 62),(R (R Z1545 u14 14) u62 62)⟩,⟨(R u45 Z2309 45),Z6618,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z320,Z3654,Z7589,Z320⟩,⟨Z1164,(R Z5048 u124 124),Z1164,Z1164⟩,⟨Z1678,(R Z5660 u124 124),Z1678,Z1678⟩,⟨(R u113 Z2554 113),(R Z6830 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z594,Z3864,Z7667,Z594⟩,⟨Z1293,Z5278,Z1293,Z1293⟩,⟨Z1890,Z5838,Z1890,Z1890⟩,⟨(R u63 (R u56 Z2796 56) 63),Z7134,(R u63 (R u56 Z2796 56) 63),(R u63 (R u56 Z2796 56) 63)⟩⟩,⟨⟨Z941,Z4400,Z7761,Z941⟩,⟨Z1418,Z5419,Z1418,Z1418⟩,⟨(R (R Z2100 u72 72) u120 120),Z6400,(R (R Z2100 u72 72) u120 120),(R (R Z2100 u72 72) u120 120)⟩,⟨Z3065,Z7407,Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z7507,(R u1 Z100 1)⟩,⟨Z1076,Z4969,Z1076,Z1076⟩,⟨(R u63 Z1587 63),(R Z5556 u124 124),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u45 Z2334 45),(R Z6739 u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3710,Z7608,(R u8 Z359 8)⟩,⟨Z1184,Z5211,Z1184,Z1184⟩,⟨(R Z1781 u66 66),(R Z5695 u124 124),(R Z1781 u66 66),(R Z1781 u66 66)⟩,⟨(R u113 Z2614 113),(R Z6850 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4068,Z7692,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1317,Z5318,Z1317,Z1317⟩,⟨(R Z1966 u6 6),Z6008,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R u56 Z2845 56),Z7165,(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨(R Z983 u81 81),Z4516,(R Z7778 u94 94),(R Z983 u81 81)⟩,⟨Z1434,Z5443,Z1434,Z1434⟩,⟨Z2201,Z6440,Z2201,Z2201⟩,⟨(R u126 Z3185 126),Z7424,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3559,(R Z7535 u94 94),(R u8 Z160 8)⟩,⟨Z1106,Z4991,Z1106,Z1106⟩,⟨Z1615,(R Z5598 u90 90),Z1615,Z1615⟩,⟨(R u49 Z2492 49),Z6787,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z455,Z3762,Z7633,Z455⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨Z1841,Z5733,Z1841,Z1841⟩,⟨(R Z2677 u120 120),Z6870,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z775 u80 80),Z4200,Z7708,(R Z775 u80 80)⟩,⟨Z1371,(R Z5343 u90 90),Z1371,Z1371⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,⟨(R u56 Z2861 56),Z7228,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z1000,(R Z4632 u102 102),(R Z7795 u94 94),Z1000⟩,⟨Z1472,(R Z5465 u102 102),Z1472,Z1472⟩,⟨(R u107 Z2230 107),Z6478,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u63 Z3270 63),Z7443,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3608,Z7567,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1148,Z5014,Z1148,Z1148⟩,⟨Z1638,(R Z5620 u90 90),Z1638,Z1638⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6808,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3826,Z7649,(R u107 Z542 107)⟩,⟨Z1229,Z5253,Z1229,Z1229⟩,⟨Z1874,Z5774,Z1874,Z1874⟩,⟨(R u113 Z2720 113),Z7095,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4288,(R Z7739 u94 94),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1398,Z5376,Z1398,Z1398⟩,⟨(R u8 Z2058 8),Z6328,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2962,(R Z7257 u94 94),Z2962,Z2962⟩⟩,⟨⟨Z1021,Z4927,Z7816,Z1021⟩,⟨Z1507,Z5494,Z1507,Z1507⟩,⟨(R u43 Z2247 43),Z6560,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3335,(R Z7460 u94 94),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3465,Z7485,(R u65 Z30 65)⟩,⟨Z1041,Z4954,Z1041,Z1041⟩,⟨Z1575,(R Z5534 u102 102),Z1575,Z1575⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z342,Z3674,Z7595,Z342⟩,⟨Z1168,Z5196,Z1168,Z1168⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5666,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2558 113),Z6837,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z611,Z3880,Z7678,Z611⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z5286 u102 102),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R u45 Z1904 45),Z5970,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2829,(R Z7139 u94 94),Z2829,Z2829⟩⟩,⟨⟨Z960,(R Z4432 u90 90),Z7765,Z960⟩,⟨Z1422,Z5424,Z1422,Z1422⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6410,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3074,Z7412,Z3074,Z3074⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3517,Z7514,(R u65 Z117 65)⟩,⟨(R Z1089 u81 81),Z4973,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u63 Z1591 63),Z5567,(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨Z2435,Z6745,Z2435,Z2435⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z3719,Z7619,(R u16 (R u8 Z370 8) 16)⟩,⟨Z1188,Z5215,Z1188,Z1188⟩,⟨(R u43 Z1792 43),Z5710,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2628,(R Z6854 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u109 Z663 109),Z4084,Z7696,(R u109 Z663 109)⟩,⟨Z1321,(R Z5324 u124 124),Z1321,Z1321⟩,⟨(R Z2017 u47 47),Z6110,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u56 Z2849 56),(R Z7193 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R Z988 u81 81),Z4536,(R Z7783 u94 94),(R Z988 u81 81)⟩,⟨Z1445,Z5447,Z1445,Z1445⟩,⟨(R Z2206 u110 110),Z6450,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),Z7430,(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7539,Z176⟩,⟨(R Z1121 u6 6),Z4996,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨(R Z1622 u127 127),(R Z5602 u90 90),(R Z1622 u127 127),(R Z1622 u127 127)⟩,⟨(R u49 Z2499 49),Z6791,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z480 u14 14),Z3773,Z7637,(R Z480 u14 14)⟩,⟨(R u8 Z1207 8),(R Z5237 u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1853,(R Z5744 u124 124),Z1853,Z1853⟩,⟨Z2681,Z6875,Z2681,Z2681⟩⟩,⟨⟨(R u16 Z784 16),Z4215,Z7721,(R u16 Z784 16)⟩,⟨Z1384,(R Z5347 u90 90),Z1384,Z1384⟩,⟨Z2046,Z6298,Z2046,Z2046⟩,⟨Z2893,Z7238,Z2893,Z2893⟩⟩,⟨⟨Z1004,(R Z4661 u124 124),Z7799,Z1004⟩,⟨Z1477,(R Z5470 u124 124),Z1477,Z1477⟩,⟨(R u107 Z2235 107),Z6486,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u63 Z3274 63),Z7448,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3614,Z7571,(R u65 Z232 65)⟩,⟨Z1152,(R Z5021 u102 102),Z1152,Z1152⟩,⟨(R u16 Z1642 16),(R (R Z5627 u90 90) u102 102),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2525 49),Z6813,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3830,(R Z7653 u94 94),(R u107 Z551 107)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z5260 u102 102),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1878,(R Z5790 u102 102),Z1878,Z1878⟩,⟨(R u56 Z2737 56),Z7108,(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z904,Z4324,Z7743,Z904⟩,⟨Z1404,Z5384,Z1404,Z1404⟩,⟨(R u8 Z2062 8),Z6336,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u126 Z2978 126),(R Z7263 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z1025,Z4931,Z7826,Z1025⟩,⟨(R Z1514 u94 94),(R Z5510 u90 90),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u43 Z2251 43),(R Z6580 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3357,Z7464,Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,Z7474,(R u1 Z8 1)⟩,⟨Z1030,(R Z4939 u90 90),Z7836,Z1030⟩,⟨Z1520,(R Z5516 u90 90),Z1520,Z1520⟩,⟨(R u107 Z2273 107),(R Z6596 u94 94),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z300,Z3633,Z7577,Z300⟩,⟨Z1157,(R Z5030 u102 102),Z1157,Z1157⟩,⟨Z1660,(R Z5638 u90 90),Z1660,Z1660⟩,⟨(R u49 Z2531 49),Z6821,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z559,Z3854,(R Z7658 u94 94),Z559⟩,⟨Z1258,Z5268,Z1258,Z1258⟩,⟨Z1883,Z5802,Z1883,Z1883⟩,⟨(R u126 Z2778 126),Z7118,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z922,Z4352,Z7754,Z922⟩,⟨Z1411,(R Z5392 u102 102),Z1411,Z1411⟩,⟨(R u8 Z2067 8),Z6356,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u43 Z3009 43),Z7398,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,Z7493,(R u1 Z39 1)⟩,⟨Z1064,Z4959,Z1064,Z1064⟩,⟨Z1580,(R Z5543 u102 102),Z1580,Z1580⟩,⟨(R u109 Z2324 109),Z6681,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z347 u72 72),Z3682,(R Z7600 u94 94),(R Z347 u72 72)⟩,⟨Z1177,Z5201,Z1177,Z1177⟩,⟨Z1749,(R Z5677 u124 124),Z1749,Z1749⟩,⟨(R u49 Z2579 49),Z6843,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z616 u80 80),Z3885,Z7684,(R Z616 u80 80)⟩,⟨Z1310,Z5298,Z1310,Z1310⟩,⟨Z1944,Z5984,Z1944,Z1944⟩,⟨(R (R Z2837 u120 120) u127 127),Z7147,(R (R Z2837 u120 120) u127 127),(R (R Z2837 u120 120) u127 127)⟩⟩,⟨⟨Z970,(R Z4452 u90 90),(R Z7771 u94 94),Z970⟩,⟨Z1427,(R Z5432 u90 90),Z1427,Z1427⟩,⟨Z2176,Z6420,Z2176,Z2176⟩,⟨Z3105,Z7417,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3525,Z7525,(R u65 Z128 65)⟩,⟨Z1095,(R Z4981 u90 90),Z1095,Z1095⟩,⟨Z1601,(R Z5588 u90 90),Z1601,Z1601⟩,⟨Z2478,Z6779,Z2478,Z2478⟩⟩,⟨⟨(R u1 Z414 1),Z3735,Z7625,(R u1 Z414 1)⟩,⟨Z1193,Z5223,Z1193,Z1193⟩,⟨(R u107 Z1818 107),Z5719,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u56 Z2647 56),Z6860,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u16 Z732 16),Z4096,(R Z7701 u94 94),(R u16 Z732 16)⟩,⟨Z1326,Z5333,Z1326,Z1326⟩,⟨Z2025,(R Z6134 u94 94),Z2025,Z2025⟩,⟨(R u56 Z2854 56),Z7201,(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z993,Z4568,(R Z7788 u94 94),Z993⟩,⟨(R (R Z1463 u90 90) u124 124),Z5455,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨(R u43 Z2223 43),Z6462,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R Z3232 u47 47) 63),(R Z7435 u94 94),(R u63 (R Z3232 u47 47) 63),(R u63 (R Z3232 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),Z3585,Z7552,(R (R Z190 u66 66) u72 72)⟩,⟨Z1128,(R Z5004 u102 102),Z1128,Z1128⟩,⟨Z1627,(R Z5610 u90 90),Z1627,Z1627⟩,⟨(R u113 Z2509 113),(R Z6797 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3800,Z7642,(R u78 Z492 78)⟩,⟨(R u56 Z1214 56),(R Z5242 u90 90),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z1863,(R Z5761 u102 102),Z1863,Z1863⟩,⟨Z2705,(R Z7073 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u16 (R u8 Z795 8) 16),Z4232,Z7730,(R u16 (R u8 Z795 8) 16)⟩,⟨Z1390,Z5363,Z1390,Z1390⟩,⟨Z2051,Z6308,Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z7246,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z1009,(R Z4700 u124 124),Z7808,Z1009⟩,⟨Z1488,(R Z5478 u124 124),Z1488,Z1488⟩,⟨(R u107 Z2240 107),Z6502,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R (R Z3315 u120 120) u124 124) u127 127),(R Z7453 u94 94),(R (R (R Z3315 u120 120) u124 124) u127 127),(R (R (R Z3315 u120 120) u124 124) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3418,Z7478,(R u1 Z14 1)⟩,⟨Z1034,Z4943,Z7842,Z1034⟩,⟨(R Z1541 u62 62),Z5523,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2300 45),Z6610,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3642,Z7584,(R u8 Z308 8)⟩,⟨Z1161,(R Z5039 u124 124),Z1161,Z1161⟩,⟨(R (R Z1674 u80 80) u94 94),Z5656,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2551 113),Z6826,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z582 16),Z3861,Z7664,(R u16 Z582 16)⟩,⟨Z1279,Z5272,Z1279,Z1279⟩,⟨Z1887,(R Z5823 u102 102),Z1887,Z1887⟩,⟨(R u56 Z2790 56),Z7129,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u90 90),Z4388,Z7758,(R (R (R Z933 u66 66) u81 81) u90 90)⟩,⟨Z1415,(R Z5405 u124 124),Z1415,Z1415⟩,⟨(R (R Z2096 u102 102) u120 120),Z6372,(R (R Z2096 u102 102) u120 120),(R (R Z2096 u102 102) u120 120)⟩,⟨(R u107 Z3045 107),Z7403,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z88,Z3498,Z7502,Z88⟩,⟨Z1070,(R Z4966 u90 90),Z1070,Z1070⟩,⟨Z1584,(R Z5548 u124 124),Z1584,Z1584⟩,⟨(R (R u109 Z2328 109) u110 110),Z6708,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩⟩,⟨⟨(R Z351 u72 72),Z3688,(R Z7604 u94 94),(R Z351 u72 72)⟩,⟨Z1181,Z5208,Z1181,Z1181⟩,⟨Z1771,Z5687,Z1771,Z1771⟩,⟨(R u113 Z2604 113),Z6847,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4061,Z7689,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1314,Z5315,Z1314,Z1314⟩,⟨Z1960,(R Z5994 u94 94),Z1960,Z1960⟩,⟨(R u56 Z2842 56),Z7158,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z980,Z4488,(R Z7775 u94 94),Z980⟩,⟨Z1431,(R Z5437 u90 90),Z1431,Z1431⟩,⟨Z2195,Z6430,Z2195,Z2195⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7421,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩⟩,⟨⟨⟨Z156,Z3553,(R Z7532 u94 94),Z156⟩,⟨Z1100,(R Z4985 u90 90),Z1100,Z1100⟩,⟨Z1609,(R Z5592 u90 90),Z1609,Z1609⟩,⟨(R Z2486 u80 80),Z6783,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R u65 Z440 65),Z3759,Z7629,(R u65 Z440 65)⟩,⟨Z1197,(R Z5227 u102 102),Z1197,Z1197⟩,⟨(R u107 Z1830 107),(R Z5727 u102 102),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2670,Z6866,Z2670,Z2670⟩⟩,⟨⟨(R Z772 u80 80),Z4104,Z7705,(R Z772 u80 80)⟩,⟨Z1361,(R Z5340 u90 90),Z1361,Z1361⟩,⟨Z2032,Z6160,Z2032,Z2032⟩,⟨(R u56 Z2858 56),(R Z7218 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z997,Z4604,(R Z7792 u94 94),Z997⟩,⟨Z1467,Z5459,Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z6470,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u63 (R Z3237 u47 47) 63),Z7439,(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3599,Z7560,(R u1 Z206 1)⟩,⟨(R u70 Z1137 70),(R Z5009 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u16 Z1633 16),(R (R Z5617 u90 90) u102 102),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2515 113),Z6803,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3813,Z7646,(R u43 Z519 43)⟩,⟨(R u56 (R u8 Z1220 8) 56),Z5249,(R u56 (R u8 Z1220 8) 56),(R u56 (R u8 Z1220 8) 56)⟩,⟨Z1869,Z5768,Z1869,Z1869⟩,⟨(R u113 Z2714 113),Z7089,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4244 u124 124),(R Z7736 u94 94),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1394,Z5373,Z1394,Z1394⟩,⟨(R u56 Z2055 56),Z6318,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨Z2949,Z7251,Z2949,Z2949⟩⟩,⟨⟨Z1018,(R Z4924 u90 90),Z7812,Z1018⟩,⟨Z1503,Z5488,Z1503,Z1503⟩,⟨(R u43 Z2244 43),Z6546,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3325,(R Z7457 u94 94),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7482,(R u65 Z25 65)⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨Z1572,(R Z5529 u124 124),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6620,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z326,Z3656,Z7592,Z326⟩,⟨Z1165,Z5193,Z1165,Z1165⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5663,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2555 113),Z6831,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z599,Z3866,Z7673,Z599⟩,⟨Z1296,Z5279,Z1296,Z1296⟩,⟨(R u45 Z1892 45),(R Z5840 u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u56 Z2797 56),Z7135,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z957,Z4404,Z7762,Z957⟩,⟨Z1419,Z5420,Z1419,Z1419⟩,⟨(R (R (R Z2101 u72 72) u102 102) u120 120),Z6402,(R (R (R Z2101 u72 72) u102 102) u120 120),(R (R (R Z2101 u72 72) u102 102) u120 120)⟩,⟨Z3067,Z7408,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,Z7508,(R u1 Z104 1)⟩,⟨Z1077,Z4970,Z1077,Z1077⟩,⟨(R u63 Z1588 63),(R Z5560 u102 102),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6741,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3712,Z7612,(R u16 (R u8 Z361 8) 16)⟩,⟨Z1185,Z5212,Z1185,Z1185⟩,⟨(R (R Z1782 u66 66) u102 102),(R Z5699 u124 124),(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,⟨(R u113 Z2616 113),(R Z6851 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4072 u90 90),Z7693,(R u109 Z657 109)⟩,⟨Z1318,(R Z5319 u102 102),Z1318,Z1318⟩,⟨(R Z1967 u6 6),Z6010,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u56 Z2846 56),Z7166,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z984 u81 81),Z4520,(R Z7779 u94 94),(R Z984 u81 81)⟩,⟨Z1435,Z5444,Z1435,Z1435⟩,⟨(R Z2202 u110 110),Z6442,(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u126 Z3186 126),(R Z7425 u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩⟩,⟨⟨⟨Z161,Z3564,(R Z7536 u94 94),Z161⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨Z1619,(R Z5599 u90 90),Z1619,Z1619⟩,⟨(R u49 Z2495 49),Z6788,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z459,Z3763,(R Z7634 u94 94),Z459⟩,⟨Z1201,(R Z5232 u124 124),Z1201,Z1201⟩,⟨Z1847,(R Z5735 u124 124),Z1847,Z1847⟩,⟨(R Z2678 u124 124),Z6871,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z776,(R Z4204 u90 90),Z7709,Z776⟩,⟨Z1381,(R (R Z5344 u90 90) u102 102),Z1381,Z1381⟩,⟨Z2041,Z6190,Z2041,Z2041⟩,⟨(R u56 Z2864 56),(R Z7229 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z1001,(R (R Z4640 u102 102) u124 124),(R Z7796 u94 94),Z1001⟩,⟨Z1473,Z5466,Z1473,Z1473⟩,⟨(R u107 Z2232 107),Z6480,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u63 Z3271 63),(R Z7444 u94 94),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3609,Z7568,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1149,Z5015,Z1149,Z1149⟩,⟨(R u16 Z1639 16),(R (R Z5622 u90 90) u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2522,(R Z6809 u94 94),Z2522,Z2522⟩⟩,⟨⟨(R u107 Z545 107),Z3827,Z7650,(R u107 Z545 107)⟩,⟨Z1232,(R Z5255 u124 124),Z1232,Z1232⟩,⟨Z1875,(R Z5776 u124 124),Z1875,Z1875⟩,⟨(R u113 Z2725 113),(R Z7098 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z883,Z4296,(R Z7740 u94 94),Z883⟩,⟨Z1399,Z5377,Z1399,Z1399⟩,⟨(R u56 (R u8 Z2059 8) 56),Z6330,(R u56 (R u8 Z2059 8) 56),(R u56 (R u8 Z2059 8) 56)⟩,⟨Z2966,(R Z7259 u94 94),Z2966,Z2966⟩⟩,⟨⟨Z1022,Z4928,Z7819,Z1022⟩,⟨Z1509,(R Z5496 u124 124),Z1509,Z1509⟩,⟨(R u43 Z2248 43),(R Z6570 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3337,Z7461,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3467,Z7486,(R u65 Z32 65)⟩,⟨Z1044,Z4955,Z1044,Z1044⟩,⟨(R u63 Z1576 63),Z5536,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2320 109),Z6670,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z343,Z3675,Z7596,Z343⟩,⟨Z1172,Z5197,Z1172,Z1172⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5667,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2574,(R Z6839 u94 94),Z2574,Z2574⟩⟩,⟨⟨(R Z612 u80 80),Z3881,Z7680,(R Z612 u80 80)⟩,⟨(R (R Z1305 u81 81) u90 90),(R Z5287 u102 102),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R u109 Z1930 109),Z5972,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2832,(R Z7140 u94 94),Z2832,Z2832⟩⟩,⟨⟨Z962,(R Z4436 u90 90),Z7767,Z962⟩,⟨Z1423,Z5425,Z1423,Z1423⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6412,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3075,Z7413,Z3075,Z3075⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3519,Z7516,(R u65 Z118 65)⟩,⟨(R Z1090 u81 81),Z4974,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u63 Z1592 63),Z5572,(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u16 Z2451 16),Z6747,(R u16 Z2451 16),(R u16 Z2451 16)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),Z3721,Z7620,(R u16 (R u8 Z371 8) 16)⟩,⟨Z1189,Z5216,Z1189,Z1189⟩,⟨(R u43 Z1793 43),Z5711,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2633 56),(R Z6855 u94 94),(R u56 Z2633 56),(R u56 Z2633 56)⟩⟩,⟨⟨(R u109 Z664 109),Z4085,(R Z7697 u94 94),(R u109 Z664 109)⟩,⟨Z1322,(R Z5327 u90 90),Z1322,Z1322⟩,⟨(R Z2018 u47 47),Z6116,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u56 Z2850 56),Z7194,(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z989,(R Z4544 u124 124),(R Z7784 u94 94),Z989⟩,⟨Z1447,Z5448,Z1447,Z1447⟩,⟨(R u43 Z2212 43),Z6454,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),Z7431,(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩⟩,⟨⟨⟨Z177,Z3578,Z7541,Z177⟩,⟨Z1122,Z4997,Z1122,Z1122⟩,⟨(R Z1623 u127 127),(R Z5603 u90 90),(R Z1623 u127 127),(R Z1623 u127 127)⟩,⟨(R u49 Z2505 49),Z6792,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z484 u14 14),Z3774,Z7638,(R Z484 u14 14)⟩,⟨(R u56 Z1208 56),(R Z5238 u90 90),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1856,(R Z5753 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z6877,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4216,Z7722,(R u16 (R u8 Z785 8) 16)⟩,⟨Z1385,(R (R Z5349 u90 90) u124 124),Z1385,Z1385⟩,⟨Z2047,Z6300,Z2047,Z2047⟩,⟨(R u49 Z2902 49),(R Z7239 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z1005,(R Z4663 u124 124),Z7800,Z1005⟩,⟨Z1480,(R Z5473 u102 102),Z1480,Z1480⟩,⟨(R u107 Z2236 107),Z6492,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u56 Z3281 56),Z7449,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3616,Z7573,(R u65 Z233 65)⟩,⟨Z1153,Z5023,Z1153,Z1153⟩,⟨(R u16 Z1644 16),(R (R (R Z5629 u90 90) u102 102) u124 124),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2526 49),Z6814,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u107 Z554 107),Z3831,(R Z7654 u94 94),(R u107 Z554 107)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5261,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1879,(R Z5791 u102 102),Z1879,Z1879⟩,⟨(R u56 Z2746 56),(R Z7109 u94 94),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z905,Z4328,Z7744,Z905⟩,⟨Z1407,Z5385,Z1407,Z1407⟩,⟨(R u56 Z2063 56),Z6344,(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R u126 Z2989 126),(R Z7264 u94 94),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z1026,Z4932,Z7832,Z1026⟩,⟨(R Z1515 u94 94),(R Z5511 u90 90),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u43 Z2252 43),(R Z6582 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3382,Z7465,Z3382,Z3382⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41496 ok41496)
