import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s22912 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139647641436176) (lf 57349) (lf 57349)) (node (lf 1062944631225090188) (lf 116010423418930) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 778263) (lf 8781695107665167712298) (lf 778263) (lf 778263)) (lf 13872496543863466033208)) (node (node (lf 9597722763) (lf 136350985551916) (lf 9597722763) (lf 9597722763)) (node (lf 11437260579666500304918) (lf 91268860657676) (lf 11437260579666500304918) (lf 11437260579666500304918)) (lf 16980353237) (lf 3473693)) (node (node (lf 1220629) (lf 1116987273641295900) (lf 1220629) (lf 1220629)) (node (lf 12953575585) (lf 7674593213570546450452) (lf 12953575585) (lf 12953575585)) (lf 15503777959) (lf 3539297)) (node (node (lf 8412526040113757855906) (lf 8265006128515753967656) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912858267791) (lf 1071986464424575084) (lf 114912858267791) (lf 114912858267791)) (lf 1144046262788374734) (lf 16644595832))) (node (node (node (lf 1409359877) (lf 9297933711458680799248) (lf 1409359877) (lf 1409359877)) (node (lf 532521) (lf 16376389748) (lf 532521) (lf 532521)) (node (lf 9076798002143725928598) (lf 8781695112063214223410) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523849851)) (node (node (lf 774698310208405636) (lf 131954281152576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 136901614280873) (lf 101164465455116) (lf 136901614280873) (lf 136901614280873)) (lf 123709890896033) (lf 3359031)) (node (node (lf 10671579283) (lf 927851479636181020) (lf 10671579283) (lf 10671579283)) (node (lf 1630279) (lf 9002839851673342902292) (lf 1630279) (lf 1630279)) (lf 136905372803273) (lf 3424633)) (node (node (lf 2751782921) (lf 8265069185507607035956) (lf 2751782921) (lf 2751782921)) (node (lf 53331750412305) (lf 6789203550022498926628) (lf 53331750412305) (lf 53331750412305)) (lf 132507124990184) (lf 756694358199435294))) (node (node (node (lf 13221798021) (lf 16912449564) (lf 13221798021) (lf 13221798021)) (node (lf 1089970077883973778) (lf 104462731952136) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 761883) (lf 129754720993336) (lf 761883) (lf 761883)) (lf 16980599029)) (node (node (lf 113810124955787) (lf 123159530176596) (lf 113810124955787) (lf 113810124955787)) (node (lf 16845889707) (lf 936836692953399310) (lf 16845889707) (lf 16845889707)) (lf 1892547) (lf 3408201)) (node (node (lf 86441664369572064459407374) (lf 1117024657037197340) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 128106595147913) (lf 134150351650836) (lf 128106595147913) (lf 128106595147913)) (lf 1941613) (lf 3408255)) (node (node (lf 128104447402121) (lf 9150539929242110165056) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085524113) (lf 130852890460196) (lf 123709085524113) (lf 123709085524113)) (lf 112434676543674628493180980) (lf 1144021519816441908))) (node (node (node (lf 79791760605864921497911300) (lf 105564391079976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 134702591025331) (lf 738678309214519308) (lf 134702591025331) (lf 134702591025331)) (node (lf 1663131) (lf 130855843250256) (lf 1663131) (lf 1663131)) (lf 9408965512754617893054)) (node (node (lf 114909770817679) (lf 774706000279355420) (lf 114909770817679) (lf 114909770817679)) (node (lf 8523358271) (lf 738678309751390228) (lf 8523358271) (lf 8523358271)) (lf 15638241445) (lf 3424597)) (node (node (lf 1008911880453079184) (lf 7822284265248361283614) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436383245) (lf 1044928582776586282) (lf 5436383245) (lf 5436383245)) (lf 1135037413930598572) (lf 11275624488)) (node (node (lf 24741897609229) (lf 9372026969911710318676) (lf 24741897609229) (lf 24741897609229)) (node (lf 102762974726246480931749908) (lf 129753513033766) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 9150688575524852891828) (lf 1135039060579942512)))) (node (node (node (node (lf 1335429) (lf 864770297587531792) (lf 1335429) (lf 1335429)) (node (lf 909355) (lf 1004396186398179364) (lf 909355) (lf 909355)) (node (lf 103367511432038938879508502) (lf 129753781469226) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 136905775554793)) (node (node (lf 11476787339) (lf 109963242962996) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 7231889365801174908940) (lf 1515577) (lf 1515577)) (lf 1040479) (lf 3408159)) (node (node (lf 98966046916740) (lf 1008905279020367900) (lf 98966046916740) (lf 98966046916740)) (node (lf 1614019) (lf 6789167512429386874900) (lf 1614019) (lf 1614019)) (lf 108807751488355205487820840) (lf 3211625)) (node (node (lf 335911) (lf 9297969755648862617644) (lf 335911) (lf 335911)) (node (lf 8191291231262545068174) (lf 16375873652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 62129856946281) (lf 17047249022))) (node (node (node (lf 2483200005) (lf 9371954874934276915216) (lf 2483200005) (lf 2483200005)) (node (lf 925761) (lf 76974940848136) (lf 925761) (lf 925761)) (node (lf 8120901717) (lf 129754318340146) (lf 8120901717) (lf 8120901717)) (lf 2072827)) (node (node (lf 94567463469188) (lf 113263120072776) (lf 94567463469188) (lf 94567463469188)) (node (lf 136351858458792) (lf 107761535320076) (lf 136351858458792) (lf 136351858458792)) (lf 1013431976714764448) (lf 3375425)) (node (node (lf 1269899) (lf 1135017065582231580) (lf 1269899) (lf 1269899)) (node (lf 13490512007) (lf 104463537258516) (lf 13490512007) (lf 13490512007)) (lf 9150666052579048063176) (lf 3539321)) (node (node (lf 2751766537) (lf 9298167918430513791028) (lf 2751766537) (lf 2751766537)) (node (lf 7584096337) (lf 7010591500505180471332) (lf 7584096337) (lf 7584096337)) (lf 132506990739664) (lf 954870333990141982))) (node (node (node (lf 2617319431) (lf 98966650126366) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864371) (lf 129751499767816) (lf 64325255864371) (lf 64325255864371)) (node (lf 614427) (lf 9003074061943710777406) (lf 614427) (lf 614427)) (lf 16980484317)) (node (node (lf 927828394321764490) (lf 139652204838996) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2072769) (lf 91268994875406) (lf 2072769) (lf 2072769)) (lf 1990851) (lf 3391821)) (node (node (lf 105014031999119) (lf 1144052852273938460) (lf 105014031999119) (lf 105014031999119)) (node (lf 8560226109437932765320) (lf 828752502127525924) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8389500973) (lf 3539327)) (node (node (lf 128105521160329) (lf 9298167925027583557696) (lf 128105521160329) (lf 128105521160329)) (node (lf 1080978823360086160) (lf 8560090982201348735014) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 139104664576213) (lf 1135014321366990912))) (node (node (node (lf 92918464454791) (lf 123156577386536) (lf 92918464454791) (lf 92918464454791)) (node (lf 134702322573461) (lf 1071944681640542220) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321749) (lf 134155988795496) (lf 6510321749) (lf 6510321749)) (lf 3514795)) (node (node (lf 114909770817673) (lf 927828389891653660) (lf 114909770817673) (lf 114909770817673)) (node (lf 516127) (lf 828750302298963988) (lf 516127) (lf 516127)) (lf 16443547845) (lf 3359063)) (node (node (lf 319523) (lf 9298023791147809767454) (lf 319523) (lf 319523)) (node (lf 12249052440094292082700) (lf 828760198708920370) (lf 12249052440094292082700) (lf 12249052440094292082700)) (lf 8523751535) (lf 13087703092)) (node (node (lf 7315234853) (lf 1004396184787566604) (lf 7315234853) (lf 7315234853)) (node (lf 121510330671253) (lf 8707664936990316838954) (lf 121510330671253) (lf 121510330671253)) (lf 8523817079) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 1080943082922541072) (lf 1335431) (lf 1335431)) (node (lf 516111) (lf 14161362986) (lf 516111) (lf 516111)) (node (lf 2023641) (lf 101167015591986) (lf 2023641) (lf 2023641)) (lf 136905641107641)) (node (node (lf 1155085) (lf 131953475846196) (lf 1155085) (lf 1155085)) (node (lf 4362543145) (lf 6789203536828359393292) (lf 4362543145) (lf 4362543145)) (lf 2089183) (lf 3522847)) (node (node (lf 954862087049461892) (lf 900825483422728220) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 5704851525) (lf 6789203541226405904404) (lf 5704851525) (lf 5704851525)) (lf 136905372803303) (lf 3457393)) (node (node (lf 1035920284480454790) (lf 7379562419573154644020) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1712209) (lf 9002758795676143108132) (lf 1712209) (lf 1712209)) (lf 7584194665) (lf 105564055535644))) (node (node (node (lf 10000343173) (lf 12080021532) (lf 10000343173) (lf 10000343173)) (node (lf 7583834157) (lf 6125057697579801018376) (lf 7583834157) (lf 7583834157)) (node (lf 15101272277) (lf 8560172056890246201400) (lf 15101272277) (lf 15101272277)) (lf 2056435)) (node (node (lf 43432789811215) (lf 136352864600136) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564843) (lf 8781713105571002810380) (lf 1564843) (lf 1564843)) (lf 106994141370981130044981282) (lf 3522881)) (node (node (lf 1279072873654468620) (lf 1135020364117164060) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1646665) (lf 114359142055956) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 3391869)) (node (node (lf 7046897705) (lf 7600959383852160712768) (lf 7046897705) (lf 7046897705)) (node (lf 62128917192721) (lf 9002839860469435924516) (lf 62128917192721) (lf 62128917192721)) (lf 16443662515) (lf 1144021518340046878))) (node (node (node (lf 13355786375) (lf 116558836432926) (lf 13355786375) (lf 13355786375)) (node (lf 31339638464533) (lf 78074720927756) (lf 31339638464533) (lf 31339638464533)) (node (lf 1810643) (lf 8560226106682844512324) (lf 1810643) (lf 1810643)) (lf 14093884496544902398014)) (node (node (lf 1140957193) (lf 139653010145376) (lf 1140957193) (lf 1140957193)) (node (lf 12953493677) (lf 8707718964792682594318) (lf 12953493677) (lf 12953493677)) (lf 7047258181) (lf 3359055)) (node (node (lf 8191210140627843072142) (lf 6641602572536254922782) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1663051) (lf 11007164452) (lf 1663051) (lf 1663051)) (lf 139104396091621) (lf 900827137522073616)) (node (node (lf 1044936279962468488) (lf 8855392028460266979400) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1728707) (lf 9002839861568947552294) (lf 1728707) (lf 1728707)) (lf 136905641205973) (lf 1135017070347386952))) (node (node (node (lf 110510650499205) (lf 139649252048936) (lf 110510650499205) (lf 110510650499205)) (node (lf 134702591025317) (lf 6567779557548658819084) (lf 134702591025317) (lf 134702591025317)) (lf 761941) (lf 3293453)) (node (node (lf 936836693155233928) (lf 1116979577059786780) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12953575583) (lf 10738630676) (lf 12953575583) (lf 12953575583)) (lf 7449944167) (lf 3391835)) (node (node (lf 1400995) (lf 8855392005370522796062) (lf 1400995) (lf 1400995)) (node (lf 12249124504285802430476) (lf 12751994942) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 132507192090831) (lf 13423370312)) (node (node (lf 95119232770189) (lf 14161117196) (lf 95119232770189) (lf 95119232770189)) (node (lf 8117540287063797563540) (lf 8707691958588081111082) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 17114800375) (lf 105562780467216)))) (node (node (node (node (lf 1597579) (lf 7084261372214724771856) (lf 1597579) (lf 1597579)) (node (lf 368681) (lf 14966734898) (lf 368681) (lf 368681)) (node (lf 2023647) (lf 107764085456946) (lf 2023647) (lf 2023647)) (lf 1121531563521802424)) (node (node (lf 3020136461) (lf 109964048269376) (lf 3020136461) (lf 3020136461)) (node (lf 66524279119913) (lf 97865930522636) (lf 66524279119913) (lf 66524279119913)) (lf 12986944728738600517712) (lf 3326245)) (node (node (lf 10671546503) (lf 1080969471201902620) (lf 10671546503) (lf 10671546503)) (node (lf 1026937276696404162) (lf 7010591491709087449108) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 132506789388489) (lf 3309941)) (node (node (lf 2751782949) (lf 9298023803242437673012) (lf 2751782949) (lf 2751782949)) (node (lf 5436465169) (lf 7010528450110397169700) (lf 5436465169) (lf 5436465169)) (lf 132507192107217) (lf 116561319460892))) (node (node (node (lf 11074117765) (lf 14227767324) (lf 11074117765) (lf 11074117765)) (node (lf 7583834129) (lf 6789149491433807593480) (lf 7583834129) (lf 7583834129)) (node (lf 16711950553) (lf 8707908139066776682552) (lf 16711950553) (lf 16711950553)) (lf 1711436586065756268)) (node (node (lf 113809185431691) (lf 131955220676686) (lf 113809185431691) (lf 113809185431691)) (node (lf 2056371) (lf 134149814779916) (lf 2056371) (lf 2056371)) (lf 1876163) (lf 3260741)) (node (node (lf 10551960965571011592206) (lf 1080987063388209180) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729259970569) (lf 8781713109969049321492) (lf 57729259970569) (lf 57729259970569)) (lf 16846282987) (lf 3506557)) (node (node (lf 92919941079177) (lf 8265069192104676802624) (lf 92919941079177) (lf 92919941079177)) (node (lf 132506252353743) (lf 114360215797796) (lf 132506252353743) (lf 132506252353743)) (lf 68727597867061) (lf 1134999476013858856))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (node (lf 11363716797751741530132) (lf 6789068428839538032652) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2056415) (lf 130855037943876) (lf 2056415) (lf 2056415)) (lf 1148555360443678942)) (node (node (lf 88520417992845) (lf 138555109113976) (lf 88520417992845) (lf 88520417992845)) (node (lf 138551351476396) (lf 7674728318260832927758) (lf 138551351476396) (lf 138551351476396)) (lf 6778560549) (lf 3490127)) (node (node (lf 123708011454623) (lf 9150395795362336374814) (lf 123708011454623) (lf 123708011454623)) (node (lf 1053955576127045770) (lf 801734202898137130) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1135039063399416036) (lf 1335324)) (node (node (lf 1417261) (lf 8855446078252865290324) (lf 1417261) (lf 1417261)) (node (lf 64327135043605) (lf 114360350015526) (lf 64327135043605) (lf 64327135043605)) (lf 139104664330421) (lf 1144030866671910996))) (node (node (node (lf 900812293645844612) (lf 113261241024556) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 9002839869819446395028) (lf 9002749775282748817420) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 761885) (lf 3293461)) (node (node (lf 10403094675) (lf 1008898681950502940) (lf 10403094675) (lf 10403094675)) (node (lf 139650863194270) (lf 8707601874500905631764) (lf 139650863194270) (lf 139650863194270)) (lf 15638257831) (lf 3440993)) (node (node (lf 88255274378863047984037892) (lf 9371954882630858309662) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929432590) (lf 13154648132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773485263) (lf 14228676692)) (node (node (lf 11611185293) (lf 1062965520469164052) (lf 11611185293) (lf 11611185293)) (node (lf 729159) (lf 8560172049193664806954) (lf 729159) (lf 729159)) (lf 1144050661371822310) (lf 123154966773776))))) (node (node (node (node (node (lf 1106053) (lf 711647907975233552) (lf 1106053) (lf 1106053)) (node (lf 352295) (lf 122607493185586) (lf 352295) (lf 352295)) (node (lf 974919) (lf 9003056036550084984874) (lf 974919) (lf 974919)) (lf 113643491687329514818043960)) (node (node (lf 10403029131) (lf 138550008840236) (lf 10403029131) (lf 10403029131)) (node (lf 11437512784544570687526) (lf 6567806579146423091212) (lf 11437512784544570687526) (lf 11437512784544570687526)) (lf 138553499295956) (lf 3490077)) (node (node (lf 46732801187861) (lf 1135001672419213340) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953526433) (lf 8707610881700160389140) (lf 12953526433) (lf 12953526433)) (lf 1908841) (lf 3162467)) (node (node (lf 8412490009117514285188) (lf 9371900844932887904296) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405666967695) (lf 15839002732) (lf 131405666967695) (lf 131405666967695)) (lf 1144046262788341966) (lf 16912769148))) (node (node (node (lf 2483101701) (lf 7084360451406527102992) (lf 2483101701) (lf 2483101701)) (node (lf 335889) (lf 6567671468958578475016) (lf 335889) (lf 335889)) (node (lf 1777753) (lf 127555295051826) (lf 1777753) (lf 1777753)) (lf 17114833147)) (node (node (lf 79174300680324) (lf 136352327729216) (lf 79174300680324) (lf 79174300680324)) (node (lf 136902151184553) (lf 104463000387596) (lf 136902151184553) (lf 136902151184553)) (lf 123709622460577) (lf 3424567)) (node (node (lf 10671579275) (lf 1008916274136809500) (lf 10671579275) (lf 10671579275)) (node (lf 5302198343) (lf 101165002326036) (lf 5302198343) (lf 5302198343)) (lf 136905372803241) (lf 3449251)) (node (node (lf 7046766631) (lf 8265096207105371308084) (lf 7046766631) (lf 7046766631)) (node (lf 6510223433) (lf 8707664933691781955620) (lf 6510223433) (lf 6510223433)) (lf 1085498367919587536) (lf 878307491057238046))) (node (node (node (lf 7231862348606289805445) (lf 17046683676) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1482805) (lf 7674728314962298044424) (lf 1482805) (lf 1482805)) (node (lf 680011) (lf 130854232637496) (lf 680011) (lf 680011)) (lf 16980599021)) (node (node (lf 711647915559436422) (lf 131955623329876) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1126004372394033306) (lf 1071944681774759950) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 1990891) (lf 3424585)) (node (node (lf 88521357582479) (lf 1135039055815114780) (lf 88521357582479) (lf 88521357582479)) (node (lf 128107132035269) (lf 747687708834709540) (lf 128107132035269) (lf 128107132035269)) (lf 8389533805) (lf 3441023)) (node (node (lf 101716168319113) (lf 9298113881832055013440) (lf 101716168319113) (lf 101716168319113)) (node (lf 132505178546321) (lf 134151425392676) (lf 132505178546321) (lf 132505178546321)) (lf 139104933028083) (lf 900827140743299136))) (node (node (node (lf 9740205152082650513412) (lf 109962437656616) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12148170917) (lf 765699906978791436) (lf 12148170917) (lf 12148170917)) (node (lf 2056347) (lf 134154378182736) (lf 2056347) (lf 2056347)) (lf 3285391)) (node (node (lf 88520417976457) (lf 810734797835190300) (lf 88520417976457) (lf 88520417976457)) (node (lf 4362592287) (lf 747685509006147604) (lf 4362592287) (lf 4362592287)) (lf 16443613413) (lf 3473749)) (node (node (lf 1008911880453079184) (lf 8265006123018195828766) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7315529741) (lf 1062942981286101034) (lf 7315529741) (lf 7315529741)) (lf 1135039063399366828) (lf 13087604776)) (node (node (lf 59926403964965) (lf 1004392886252634124) (lf 59926403964965) (lf 59926403964965)) (node (lf 134704738771141) (lf 134151559610406) (lf 134704738771141) (lf 134704738771141)) (lf 9298262528114529304756) (lf 1144046259834699888)))) (node (node (node (node (lf 1597573) (lf 900799095143366672) (lf 1597573) (lf 1597573)) (node (lf 516135) (lf 1062972118612672548) (lf 516135) (lf 516135)) (node (lf 1777875) (lf 134151828045866) (lf 1777875) (lf 1777875)) (lf 136905775554745)) (node (node (lf 13624270987) (lf 113261777895476) (lf 13624270987) (lf 13624270987)) (node (lf 4362543157) (lf 8707628891700623392780) (lf 4362543157) (lf 4362543157)) (lf 778271) (lf 3440927)) (node (node (lf 116558232961156) (lf 1080962874132037660) (lf 116558232961156) (lf 116558232961156)) (node (lf 1630403) (lf 8707628896098669903892) (lf 1630403) (lf 1630403)) (lf 108807456308923179341512744) (lf 3309929)) (node (node (lf 127004935774343) (lf 8855392013067104190508) (lf 127004935774343) (lf 127004935774343)) (node (lf 8781650092566125297806) (lf 6272640672762163413028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584211053) (lf 107212987154460))) (node (node (node (lf 4630683653) (lf 10603446300) (lf 4630683653) (lf 4630683653)) (node (lf 925713) (lf 81372987424776) (lf 925713) (lf 925713)) (node (lf 6510288969) (lf 130853829984306) (lf 6510288969) (lf 6510288969)) (lf 17114816755)) (node (node (lf 94567664820356) (lf 116561655005256) (lf 94567664820356) (lf 94567664820356)) (node (lf 136352328261800) (lf 8781587004781436207116) (lf 136352328261800) (lf 136352328261800)) (lf 1013431976714698912) (lf 3408193)) (node (node (lf 1279038238836817932) (lf 1144024264971190300) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15503843527) (lf 7674728321559367811092) (lf 15503843527) (lf 15503843527)) (lf 9150666052579048063144) (lf 3187075)) (node (node (lf 7046766629) (lf 9298239976024551850036) (lf 7046766629) (lf 7046766629)) (node (lf 6510223377) (lf 8560118002699601379364) (lf 6510223377) (lf 6510223377)) (lf 1990771) (lf 1080971123556745246))) (node (node (node (lf 9597689991) (lf 105563719991326) (lf 9597689991) (lf 9597689991)) (node (lf 29140480991253) (lf 130851011411976) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007643) (lf 129755123646526) (lf 1007643) (lf 1007643)) (lf 1139548161054703836)) (node (node (lf 927828394321764486) (lf 131956428636256) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1482925) (lf 93468018163726) (lf 1482925) (lf 1482925)) (lf 1990819) (lf 3440973)) (node (node (lf 8191075032088930599054) (lf 7084306415907579953182) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8560262138234951729288) (lf 855774099891798052) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627) (lf 13087408144)) (node (node (lf 828755251310133384) (lf 9150666030031676768320) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1080987069898670224) (lf 8707664934791293583398) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 139104933028069) (lf 1144021520621748288))) (node (node (node (lf 110510650499207) (lf 131952670539816) (lf 110510650499207) (lf 110510650499207)) (node (lf 12416622757) (lf 10738565132) (lf 12416622757) (lf 12416622757)) (node (lf 794717) (lf 130857722298476) (lf 794717) (lf 794717)) (lf 3293449)) (node (node (lf 720655664502898824) (lf 954849988058529820) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1040447) (lf 882793497827508244) (lf 1040447) (lf 1040447)) (lf 16443547813) (lf 3408215)) (node (node (lf 417827) (lf 9371810767442782191646) (lf 417827) (lf 417827)) (node (lf 12249124497688330010636) (lf 1098976176351641650) (lf 12249124497688330010636) (lf 12249124497688330010636)) (lf 7584211023) (lf 12886237248)) (node (node (lf 7315234829) (lf 950363984375562252) (lf 7315234829) (lf 7315234829)) (node (lf 134705007206549) (lf 9002812842170206535722) (lf 134705007206549) (lf 134705007206549)) (lf 991351) (lf 92368640737296)))) (node (node (node (node (lf 1597575) (lf 1116971880478375952) (lf 1597575) (lf 1597575)) (node (lf 2886000655) (lf 14966669354) (lf 2886000655) (lf 2886000655)) (node (lf 1777815) (lf 8707718984583891894322) (lf 1777815) (lf 1777815)) (lf 136904835801273)) (node (node (lf 24740957921293) (lf 136351522422836) (lf 24740957921293) (lf 24740957921293)) (node (lf 8120705081) (lf 8560090967907697573900) (lf 8120705081) (lf 8120705081)) (lf 1826975) (lf 3195173)) (node (node (lf 116560313360516) (lf 927847081589604380) (lf 116560313360516) (lf 116560313360516)) (node (lf 97926681115941660810297348) (lf 8707664924895688933396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 136904835915977) (lf 3482023)) (node (node (lf 1035920284480454790) (lf 7822284277342989189172) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5436465225) (lf 91270471270436) (lf 5436465225) (lf 5436465225)) (lf 7584194641) (lf 107215269134364))) (node (node (node (lf 11074084997) (lf 12885426204) (lf 11074084997) (lf 11074084997)) (node (lf 7583670289) (lf 6789140484234552836104) (lf 7583670289) (lf 7583670289)) (node (lf 14564368585) (lf 107764488110136) (lf 14564368585) (lf 14564368585)) (lf 2056427)) (node (node (lf 5301739535) (lf 138551887888456) (lf 5301739535) (lf 5301739535)) (node (lf 1564827) (lf 9003074034455920082956) (lf 1564827) (lf 1564827)) (lf 1892581) (lf 3547567)) (node (node (lf 10478164980977407000588) (lf 1008922871206674460) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874311) (lf 8707908119275567382548) (lf 57729796874311) (lf 57729796874311)) (lf 16846266603) (lf 3416479)) (node (node (lf 7046766601) (lf 8265042170506912530496) (lf 7046766601) (lf 7046766601)) (node (lf 123709085573321) (lf 101166076067876) (lf 123709085573321) (lf 123709085573321)) (lf 9224480056519836713138) (lf 810740302842593320))) (node (node (node (lf 11208351879) (lf 123155906297886) (lf 11208351879) (lf 11208351879)) (node (lf 64325255864357) (lf 720657313635139596) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810635) (lf 8707800059272789360708) (lf 1810635) (lf 1810635)) (lf 14093884496544365527102)) (node (node (lf 5435957261) (lf 136355548954736) (lf 5435957261) (lf 5435957261)) (node (lf 16980123829) (lf 8781505941087655018510) (lf 16980123829) (lf 16980123829)) (lf 7047258149) (lf 3408207)) (node (node (lf 8191210140077751713934) (lf 8855211861385427648542) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 647243) (lf 765703206855852070) (lf 647243) (lf 647243)) (lf 132507057823917) (lf 1080971122617221136)) (node (node (lf 1044936279962452104) (lf 8855392031758801862734) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1990867) (lf 101166210285606) (lf 1990867) (lf 1990867)) (lf 136905641205941) (lf 1144024269602144328))) (node (node (node (lf 110512261177481) (lf 98967589650476) (lf 110512261177481) (lf 110512261177481)) (node (lf 12148056213) (lf 6789140486433576091660) (lf 12148056213) (lf 12148056213)) (lf 8389369941) (lf 3375377)) (node (node (lf 936836693155217544) (lf 1134993975837704220) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 17114341567) (lf 6272631656766815633428) (lf 17114341567) (lf 17114341567)) (lf 7047274535) (lf 3318163)) (node (node (lf 1466531) (lf 9150539910550412492830) (lf 1466531) (lf 1466531)) (node (lf 100949364644900102929465414) (lf 936856485370658884) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203907735783) (lf 13825761358)) (node (node (lf 130303739125925) (lf 14966423564) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002018649834406036) (lf 9002839863767970807850) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16712130791) (lf 109960827043856)))) (node (node (node (node (lf 1335443) (lf 9150296708473952649232) (lf 1335443) (lf 1335443)) (node (lf 532525) (lf 1062972119954849848) (lf 532525) (lf 532525)) (node (lf 2023623) (lf 8560226096787239862322) (lf 2023623) (lf 2023623)) (lf 9187586568371679461560)) (node (node (lf 80999653353768227677749252) (lf 113262583201856) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 66524816023593) (lf 8560117989505461846028) (lf 66524816023593) (lf 66524816023593)) (lf 1585320401457348696) (lf 3211569)) (node (node (lf 86871553228934) (lf 1116998268757737500) (lf 86871553228934) (lf 86871553228934)) (node (lf 954873085387358340) (lf 7231952420594004721684) (lf 954873085387358340) (lf 954873085387358340)) (lf 132506789388457) (lf 3252619)) (node (node (lf 22542605918217) (lf 9371810779537410097204) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 8707628904894762926116) (lf 53331750412361) (lf 53331750412361)) (lf 132507192074449) (lf 131954482479132))) (node (node (node (lf 13221601413) (lf 15033171996) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835160998084624) (lf 8560036922513145774088) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 16711885001) (lf 8781695115361749106744) (lf 16711885001) (lf 16711885001)) (lf 1711436586065756252)) (node (node (lf 87420906365063) (lf 136353267253326) (lf 87420906365063) (lf 87420906365063)) (node (lf 1400987) (lf 7010429358823966933006) (lf 1400987) (lf 1400987)) (lf 1876131) (lf 3293509)) (node (node (lf 10551960982613777399830) (lf 1117015860944044060) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 99135754527527676485877828) (lf 9003074038853966594068) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040943819) (lf 3539325)) (node (node (lf 128104447402149) (lf 8855365002464456196160) (lf 128104447402149) (lf 128104447402149)) (node (lf 123709085573265) (lf 127554355527716) (lf 123709085573265) (lf 123709085573265)) (lf 66528305913909) (lf 1144006675268616232))) (node (node (node (lf 7305658333200028598407) (lf 139648580960286) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11363716797751741415444) (lf 8707529812508821061644) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1826971) (lf 8707908152260916215888) (lf 1826971) (lf 1826971)) (lf 1148555360443547838)) (node (node (lf 114908697059469) (lf 139654620758136) (lf 114908697059469) (lf 114908697059469)) (node (lf 1564735) (lf 9002947934765865107470) (lf 1564735) (lf 1564735)) (lf 15906709733) (lf 3539279)) (node (node (lf 123708011454609) (lf 9297969747952281223198) (lf 123708011454609) (lf 123708011454609)) (node (lf 7315480645) (lf 828755800662409258) (lf 7315480645) (lf 7315480645)) (lf 9298240007368016167084) (lf 1597468)) (node (node (lf 3020251173) (lf 9298167936022699835476) (lf 3020251173) (lf 3020251173)) (node (lf 102762974726248130400632900) (lf 9003056034351061729318) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9298276040563618513108) (lf 1080987068958376032))) (node (node (node (lf 900812294115631238) (lf 116559775957036) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 4228325427) (lf 90169349013516) (lf 4228325427) (lf 4228325427)) (lf 8389369885) (lf 3375389)) (node (node (lf 12013707411) (lf 1080956277062172700) (lf 12013707411) (lf 12013707411)) (node (lf 1581121) (lf 9002749779680795328532) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3473761)) (node (node (lf 99517413531813) (lf 9298275992726942973982) (lf 99517413531813) (lf 99517413531813)) (node (lf 100949364644899552838074382) (lf 1044949473497514064) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 140203773452495) (lf 15033720928)) (node (node (lf 15906218149) (lf 1062972117538930708) (lf 15906218149) (lf 15906218149)) (node (lf 974937) (lf 107763548586026) (lf 974937) (lf 974937)) (lf 2039929) (lf 131951059927056))))) (node (node (node (node (node (lf 1138821) (lf 756683904920027152) (lf 1138821) (lf 1138821)) (node (lf 516139) (lf 1728672) (lf 516139) (lf 516139)) (node (lf 581655) (lf 127554758180906) (lf 581655) (lf 581655)) (lf 13872496543862660726840)) (node (node (lf 11476770955) (lf 139649520484396) (lf 11476770955) (lf 11476770955)) (node (lf 11437512784544570687510) (lf 6789167508031340363788) (lf 11437512784544570687510) (lf 11437512784544570687510)) (lf 794719) (lf 3522845)) (node (node (lf 10182981059645083369476) (lf 864790088797028380) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115624272032) (lf 91269397528596) (lf 106115624272032) (lf 106115624272032)) (lf 66528037642313) (lf 3195235)) (node (node (lf 8412526037914533249156) (lf 7822230229749414133804) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405532717199) (lf 1099009161700474990) (lf 131405532717199) (lf 131405532717199)) (lf 1144045712696983758) (lf 16913031292))) (node (node (node (lf 4630585349) (lf 8264952072126085890064) (lf 4630585349) (lf 4630585349)) (node (lf 925737) (lf 7674476113383164837896) (lf 925737) (lf 925737)) (node (lf 6510288981) (lf 8781713126461723738162) (lf 6510288981) (lf 6510288981)) (lf 16980599027)) (node (node (lf 774698310208405636) (lf 138551351017536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565532881064) (lf 7674728317161321299980) (lf 105565532881064) (lf 105565532881064)) (lf 1013431976714764496) (lf 3506487)) (node (node (lf 1302683) (lf 1080973869248479260) (lf 1302683) (lf 1302683)) (node (lf 13893181639) (lf 8707718968091217477652) (lf 13893181639) (lf 13893181639)) (lf 132506789159081) (lf 3473785)) (node (node (lf 57727112241161) (lf 8855392017465150701620) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965257) (lf 9002812838871671652388) (lf 7583965257) (lf 7583965257)) (lf 132507124990160) (lf 900827138461597726))) (node (node (node (lf 1105927) (lf 92369580261406) (lf 1105927) (lf 1105927)) (node (lf 31339638579237) (lf 107761266884616) (lf 31339638579237) (lf 31339638579237)) (node (lf 679963) (lf 134152767569976) (lf 679963) (lf 679963)) (lf 16980549869)) (node (node (lf 7600770206283894702214) (lf 136353669906516) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1581237) (lf 10738581518) (lf 1581237) (lf 1581237)) (lf 1925315) (lf 3457353)) (node (node (lf 105014166282391) (lf 1135043453861691420) (lf 105014166282391) (lf 105014166282391)) (node (lf 8560262142083443769540) (lf 765702107344224292) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68727060930605) (lf 3473791)) (node (node (lf 128105521160357) (lf 8855446067257749012544) (lf 128105521160357) (lf 128105521160357)) (node (lf 132506252353681) (lf 93469628776486) (lf 132506252353681) (lf 132506252353681)) (lf 136905641320661) (lf 954870336271843392))) (node (node (node (lf 9740205152083120300038) (lf 113260972589096) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 99517816152213) (lf 828750301762093068) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956932425629850) (lf 129757942218856) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3318163)) (node (node (lf 114908697043081) (lf 864777994168942620) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523358271) (lf 765699907515662356) (lf 8523358271) (lf 8523358271)) (lf 15906676933) (lf 3490133)) (node (node (lf 123158188531856) (lf 8855301933377975222302) (lf 123158188531856) (lf 123158188531856)) (node (lf 7315431437) (lf 1098971778305130538) (lf 7315431437) (lf 7315431437)) (lf 1957999) (lf 11544059948)) (node (node (lf 59926403964941) (lf 950350790235832332) (lf 59926403964941) (lf 59926403964941)) (node (lf 134704738771093) (lf 6789203553321033809962) (lf 134704738771093) (lf 134704738771093)) (lf 9298276040562678857908) (lf 1144052856904466556)))) (node (node (node (node (lf 1138823) (lf 927820693310242832) (lf 1138823) (lf 1138823)) (node (lf 319503) (lf 14966620196) (lf 319503) (lf 319503)) (node (lf 1827033) (lf 8707691962986127622194) (lf 1827033) (lf 1827033)) (lf 136905641238745)) (node (node (lf 13624500363) (lf 116560312827956) (lf 13624500363) (lf 13624500363)) (node (lf 3825639465) (lf 9002776796880513089548) (lf 3825639465) (lf 3825639465)) (lf 1843423) (lf 3473695)) (node (node (lf 116560313360530) (lf 1135006070465789980) (lf 116560313360530) (lf 116560313360530)) (node (lf 1663171) (lf 9002776801278559600660) (lf 1663171) (lf 1663171)) (lf 108807751488355205487591464) (lf 3342697)) (node (node (lf 92370185240710) (lf 9150539918246993887276) (lf 92370185240710) (lf 92370185240710)) (node (lf 8781650092566125265038) (lf 6789149506826970382372) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7584211049) (lf 92369915805724))) (node (node (node (lf 4630814725) (lf 11274616860) (lf 4630814725) (lf 4630814725)) (node (lf 4362444841) (lf 765699906710355976) (lf 4362444841) (lf 4362444841)) (node (lf 8120967257) (lf 134152364916786) (lf 8120967257) (lf 8120967257)) (lf 17114816747)) (node (node (lf 1171471) (lf 123158724870216) (lf 1171471) (lf 1171471)) (node (lf 1116998273120764072) (lf 114358605185036) (lf 1116998273120764072) (lf 1116998273120764072)) (lf 1013431976446263456) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 1008919572671741980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893165191) (lf 9002893894868871446548) (lf 13893165191) (lf 13893165191)) (lf 7449976939) (lf 3219847)) (node (node (lf 57727112224777) (lf 9372062981116543303732) (lf 57727112224777) (lf 57727112224777)) (node (lf 7583965201) (lf 8707691955289546227748) (lf 7583965201) (lf 7583965201)) (lf 7852679219) (lf 1134996726899245086))) (node (node (node (lf 10134560903) (lf 109961766567966) (lf 10134560903) (lf 10134560903)) (node (lf 64324987412517) (lf 720654015100207116) (lf 64324987412517) (lf 64324987412517)) (node (lf 104576584825608356753915930) (lf 130854635290686) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089087)) (node (node (lf 927828394254614662) (lf 136354475212896) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 2072757) (lf 8560117990604973473806) (lf 2072757) (lf 2072757)) (lf 8929278100447367282850) (lf 3457357)) (node (node (lf 8191210140627843104918) (lf 7822176178857304195102) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769480) (lf 1062939682751217700) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057873069) (lf 89619861569552)) (node (node (lf 1044936279962468516) (lf 9298239982621621616704) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 696403) (lf 97867675353126) (lf 696403) (lf 696403)) (lf 139104933028053) (lf 927851487487967304))) (node (node (node (lf 110512261111943) (lf 136350717116456) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416622741) (lf 6125057699778824273932) (lf 12416622741) (lf 12416622741)) (node (lf 8389402717) (lf 134156257230956) (lf 8389402717) (lf 8389402717)) (lf 3326217)) (node (node (lf 936828446616682632) (lf 1008893184392282140) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8523341855) (lf 1062937482922655764) (lf 8523341855) (lf 8523341855)) (lf 15369543845) (lf 3424599)) (node (node (lf 1351843) (lf 9150512888952648220702) (lf 1351843) (lf 1351843)) (node (lf 12249124504285802479628) (lf 11946688562) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 8523735119) (lf 13087801408)) (node (node (lf 59926403915789) (lf 1004407179904008204) (lf 59926403915789) (lf 59926403915789)) (node (lf 134704470204565) (lf 97867943788586) (lf 134704470204565) (lf 134704470204565)) (lf 1040503) (lf 94567664025616)))) (node (node (node (node (lf 1204363) (lf 1134986279256293392) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 1062965522482430002) (lf 7449436199) (lf 7449436199)) (node (lf 2023635) (lf 104465550524466) (lf 2023635) (lf 2023635)) (lf 1121531563521933528)) (node (node (lf 1946296333) (lf 138550545711156) (lf 1946296333) (lf 1946296333)) (node (lf 8120639529) (lf 8707664920497642422284) (lf 8120639529) (lf 8120639529)) (lf 1843297) (lf 3227941)) (node (node (lf 253975) (lf 954868679756480540) (lf 253975) (lf 253975)) (node (lf 125908377215173) (lf 9002812830075578630164) (lf 125908377215173) (lf 125908377215173)) (lf 136904835915945) (lf 3506545)) (node (node (lf 126455045701766) (lf 8265006135112823734324) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510223439) (lf 6567806592340562624548) (lf 6510223439) (lf 6510223439)) (lf 13577312605488510992464) (lf 109964249595932))) (node (node (node (lf 13221568645) (lf 13422362652) (lf 13221568645) (lf 13221568645)) (node (lf 4362412049) (lf 8560027915313891016712) (lf 4362412049) (lf 4362412049)) (node (lf 16711885013) (lf 8560226100085774745656) (lf 16711885013) (lf 16711885013)) (lf 2072701)) (node (node (lf 5301854223) (lf 139651399532616) (lf 5301854223) (lf 5301854223)) (node (lf 1466539) (lf 129751768203276) (lf 1466539) (lf 1466539)) (lf 1925349) (lf 3178821)) (node (node (lf 1279072873654419468) (lf 1135023662652096540) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729796874309) (lf 8781695095570539806740) (lf 57729796874309) (lf 57729796874309)) (lf 15906726091) (lf 3441021)) (node (node (lf 57728185999369) (lf 8855337980866691924032) (lf 57728185999369) (lf 57728185999369)) (node (lf 132505178595529) (lf 104464611000356) (lf 132505178595529) (lf 132505178595529)) (lf 2007157) (lf 1008898686447255592))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (node (lf 64325255864341) (lf 6272559594774731063308) (lf 64325255864341) (lf 64325255864341)) (node (lf 2056413) (lf 114362363281476) (lf 2056413) (lf 2056413)) (lf 14093884494345342271550)) (node (node (lf 10035389073414974177288) (lf 138554572243056) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980123821) (lf 9002866869972572291086) (lf 16980123821) (lf 16980123821)) (lf 7852630117) (lf 3440975)) (node (node (lf 106113677910161) (lf 7822230222052832739358) (lf 106113677910161) (lf 106113677910161)) (node (lf 15772278987) (lf 828753601639153702) (lf 15772278987) (lf 15772278987)) (lf 139104396091565) (lf 1135014318145765392)) (node (node (lf 15772000427) (lf 9371900865823608832078) (lf 15772000427) (lf 15772000427)) (node (lf 1728659) (lf 104464745218086) (lf 1728659) (lf 1728659)) (lf 136905641074869) (lf 1080980471888609364))) (node (node (node (lf 756683911430455428) (lf 105564659515436) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16443154597) (lf 7010501415318493364236) (lf 16443154597) (lf 16443154597)) (lf 6241820701) (lf 3522833)) (node (node (lf 3422724115) (lf 1144001175226662940) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 6567779561946705330196) (lf 140200686117023) (lf 140200686117023)) (lf 7449927719) (lf 3375457)) (node (node (lf 1351717) (lf 9298113863140357341214) (lf 1351717) (lf 1351717)) (node (lf 100948774286038799349235726) (lf 1071964474192019524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192058063) (lf 13826023502)) (node (node (lf 11611234445) (lf 116009215361044) (lf 11611234445) (lf 11611234445)) (node (lf 9002984002601856041108) (lf 101166478721066) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783987) (lf 113259361976336)))) (node (node (node (node (lf 1597587) (lf 9371657637358869921808) (lf 1597587) (lf 1597587)) (node (lf 368657) (lf 14966784056) (lf 368657) (lf 368657)) (node (lf 1630359) (lf 114361155321906) (lf 1630359) (lf 1630359)) (lf 1121531562716496056)) (node (node (lf 95117487743115) (lf 116561118134336) (lf 95117487743115) (lf 95117487743115)) (node (lf 106115288703145) (lf 8707691942095406694412) (lf 106115288703145) (lf 106115288703145)) (lf 1585320401457348688) (lf 3506485)) (node (node (lf 1269787) (lf 1135012667535654940) (lf 1269787) (lf 1269787)) (node (lf 1026930679425286276) (lf 8560117993903508357140) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 136904835899593) (lf 3375481)) (node (node (lf 57727112241189) (lf 7822320306140008218676) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434569) (lf 9002776810074652622884) (lf 62127843434569) (lf 62127843434569)) (lf 132507057856721) (lf 138551552344092))) (node (node (node (lf 11074183301) (lf 16107044892) (lf 11074183301) (lf 11074183301)) (node (lf 1466419) (lf 93467615510536) (lf 1466419) (lf 1466419)) (node (lf 761931) (lf 8781713129760258621496) (lf 761931) (lf 761931)) (lf 1711436586065690716)) (node (node (lf 113809185431687) (lf 138552290541646) (lf 113809185431687) (lf 113809185431687)) (node (lf 2056363) (lf 9002677718788222386190) (lf 2056363) (lf 2056363)) (lf 1925351) (lf 3342661)) (node (node (lf 10551960982613777399822) (lf 1135030259721961500) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 99135164195684672269221896) (lf 129752305074196) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16040943787) (lf 3359103)) (node (node (lf 101716168335497) (lf 9150512907644345892928) (lf 101716168335497) (lf 101716168335497)) (node (lf 132505178595473) (lf 9003074047650059616292) (lf 132505178595473) (lf 132505178595473)) (lf 68727329169461) (lf 954870335466537012))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (node (lf 12416622771) (lf 9002677717688710758412) (lf 12416622771) (lf 12416622771)) (node (lf 2056403) (lf 127557308317776) (lf 2056403) (lf 2056403)) (lf 1148555359906676926)) (node (node (lf 88520417992841) (lf 139654889193596) (lf 88520417992841) (lf 88520417992841)) (node (lf 532543) (lf 114358739402766) (lf 532543) (lf 532543)) (lf 16443580645) (lf 3375445)) (node (node (lf 105563922088080) (lf 9371756724247253647390) (lf 105563922088080) (lf 105563922088080)) (node (lf 7315480589) (lf 882798996190953514) (lf 7315480589) (lf 7315480589)) (lf 1080994218402152620) (lf 10940039198)) (node (node (lf 3020251149) (lf 9371954912317672259668) (lf 3020251149) (lf 3020251149)) (node (lf 102762089264516544363790356) (lf 127554489745446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 9298276040563618513076) (lf 1144037461594194016))) (node (node (node (lf 900812294115631236) (lf 123156845821996) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 3825623079) (lf 7231871351402665394188) (lf 3825623079) (lf 3825623079)) (lf 15101305045) (lf 3391773)) (node (node (lf 12013723795) (lf 810742494416699420) (lf 12013723795) (lf 12013723795)) (node (lf 175926223028280) (lf 90169885884436) (lf 175926223028280) (lf 175926223028280)) (lf 16040911015) (lf 3490145)) (node (node (lf 95119098552453) (lf 9372080983420424912926) (lf 95119098552453) (lf 95119098552453)) (node (lf 131405666967755) (lf 13959954512) (lf 131405666967755) (lf 131405666967755)) (lf 9372026984762366017742) (lf 15033983072)) (node (node (lf 130303739076749) (lf 116009483894820) (lf 130303739076749) (lf 130303739076749)) (node (lf 729111) (lf 8560226092389193351210) (lf 729111) (lf 729111)) (lf 66528306077753) (lf 136349106503696))))) (node (node (node (node (node (lf 1204357) (lf 810727101253779472) (lf 1204357) (lf 1204357)) (node (lf 352271) (lf 1826976) (lf 352271) (lf 352271)) (node (lf 974871) (lf 9003074050948594499626) (lf 974871) (lf 974871)) (lf 13872496542763149099064)) (node (node (lf 13624254603) (lf 105565196386356) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544570589206) (lf 7010528436916257636364) (lf 11437512784544570589206) (lf 11437512784544570589206)) (lf 778319) (lf 3359007)) (node (node (lf 117110136283269) (lf 927840484519739420) (lf 117110136283269) (lf 117110136283269)) (node (lf 565315) (lf 6567806583544469602324) (lf 565315) (lf 565315)) (lf 66528037642281) (lf 3342691)) (node (node (lf 8412526040113556504708) (lf 9150395803058917769260) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125297862) (lf 15973220462) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1974385) (lf 17046986878))) (node (node (node (lf 2483134469) (lf 9150395787665754980368) (lf 2483134469) (lf 2483134469)) (node (lf 532497) (lf 9002641686692668473352) (lf 532497) (lf 532497)) (node (lf 5973385289) (lf 9003074055346641010738) (lf 5973385289) (lf 5973385289)) (lf 16980599019)) (node (node (lf 94567664820362) (lf 139650862661696) (lf 94567664820362) (lf 94567664820362)) (node (lf 136352328261812) (lf 8781532961585907662860) (lf 136352328261812) (lf 136352328261812)) (lf 8302034753247350751392) (lf 3350935)) (node (node (lf 1269907) (lf 1117002666804314140) (lf 1269907) (lf 1269907)) (node (lf 15503794375) (lf 9002866873271107174420) (lf 15503794375) (lf 15503794375)) (lf 136904835670185) (lf 3506553)) (node (node (lf 3825541157) (lf 9150593965840568942644) (lf 3825541157) (lf 3825541157)) (node (lf 5436416017) (lf 97867541135396) (lf 5436416017) (lf 5436416017)) (lf 132507124957392) (lf 927831144039825438))) (node (node (node (lf 1006706695) (lf 94568603549726) (lf 1006706695) (lf 1006706695)) (node (lf 31339638579221) (lf 114358336749576) (lf 31339638579221) (lf 31339638579221)) (node (lf 1007691) (lf 127556100358206) (lf 1007691) (lf 1007691)) (lf 16980549853)) (node (node (lf 927820697673220230) (lf 138552693194836) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1581229) (lf 6789140487533087719438) (lf 1581229) (lf 1581229)) (lf 1925283) (lf 3375437)) (node (node (lf 105014166282383) (lf 1144050653250650140) (lf 105014166282383) (lf 105014166282383)) (node (lf 7969930299079227113608) (lf 801730904363253796) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 7584194605) (lf 3506559)) (node (node (lf 128104447385737) (lf 9150593972437638709312) (lf 128104447385737) (lf 128104447385737)) (node (lf 1008921229322158224) (lf 6789203551122010554406) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 136905641320629) (lf 1080971125838446656))) (node (node (node (lf 9740205152083120300036) (lf 116559507521576) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 134702322573477) (lf 1062937482385784844) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 130857453863016) (lf 1810525) (lf 1810525)) (lf 3350935)) (node (node (lf 114909770817677) (lf 900806791724777500) (lf 114909770817677) (lf 114909770817677)) (node (lf 69823350956063) (lf 801728704534691860) (lf 69823350956063) (lf 69823350956063)) (lf 15906676901) (lf 3539285)) (node (node (lf 303139) (lf 9150449838557864919070) (lf 303139) (lf 303139)) (node (lf 12249124504285802479684) (lf 11409817642) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 69826572574799) (lf 12080930868)) (node (node (lf 3020201997) (lf 1004393985764278284) (lf 3020201997) (lf 3020201997)) (node (lf 134705007206597) (lf 8560090984400371990570) (lf 134705007206597) (lf 134705007206597)) (lf 2023543) (lf 9663905808)))) (node (node (node (node (lf 1204359) (lf 1008885487810871312) (lf 1204359) (lf 1204359)) (node (lf 909351) (lf 1062972119015325738) (lf 909351) (lf 909351)) (node (lf 1777863) (lf 9002839868166017318962) (lf 1777863) (lf 1777863)) (lf 136905641238713)) (node (node (lf 7453250302387237781643) (lf 123157382692916) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120639541) (lf 93467883945996) (lf 8120639541) (lf 8120639541)) (lf 1827023) (lf 3490079)) (node (node (lf 954862087049461892) (lf 1144013269854748700) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1613893) (lf 93468420816916) (lf 1613893) (lf 1613893)) (lf 108807751488355205353373736) (lf 3285391)) (node (node (lf 126455112851618) (lf 9372026947921477763116) (lf 126455112851618) (lf 126455112851618)) (node (lf 8781650092016033906830) (lf 8560036937906308562980) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7584211025) (lf 107213926793244))) (node (node (node (lf 9463472261) (lf 11543085084) (lf 9463472261) (lf 9463472261)) (node (lf 4362444817) (lf 10738532360) (lf 4362444817) (lf 4362444817)) (node (lf 8120901705) (lf 104465953177656) (lf 8120901705) (lf 8120901705)) (lf 2089211)) (node (node (lf 2080514063) (lf 131954818023496) (lf 2080514063) (lf 2080514063)) (node (lf 1564851) (lf 127552744914956) (lf 1564851) (lf 1564851)) (lf 843877) (lf 3506497)) (node (node (lf 1279072873654468628) (lf 1117005965339246620) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8486430125394151096454) (lf 9002947938064399990804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449960491) (lf 3375485)) (node (node (lf 3825541129) (lf 9372080995515052818484) (lf 3825541129) (lf 3825541129)) (node (lf 62128917192777) (lf 8781478931584518651940) (lf 62128917192777) (lf 62128917192777)) (lf 16577896691) (lf 1135014319085289502))) (node (node (node (lf 11208302727) (lf 113260301500446) (lf 11208302727) (lf 11208302727)) (node (lf 64324987412501) (lf 7674485122781442850828) (lf 64324987412501) (lf 64324987412501)) (node (lf 1827037) (lf 134153170223166) (lf 1827037) (lf 1827037)) (lf 14093884496544902529118)) (node (node (lf 1187857) (lf 138553498501216) (lf 1187857) (lf 1187857)) (node (lf 2072749) (lf 101164599672846) (lf 2072749) (lf 2072749)) (lf 7315726437) (lf 3490125)) (node (node (lf 8191210140627843104910) (lf 8264898036627138740254) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262142083443753096) (lf 1098968479770247204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 139104127639725) (lf 107212047613968)) (node (node (lf 1044928033423917192) (lf 9298276011418640646208) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1745107) (lf 8560118003799113007142) (lf 1745107) (lf 1745107)) (lf 139104933028021) (lf 954873085252239432))) (node (node (node (lf 92918464454789) (lf 138549740404776) (lf 92918464454789) (lf 92918464454789)) (node (lf 16443187381) (lf 6272631652368769122316) (lf 16443187381) (lf 16443187381)) (node (lf 6510321693) (lf 134156391448686) (lf 6510321693) (lf 6510321693)) (lf 3244301)) (node (node (lf 936836693155233932) (lf 1080950779503951900) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 8523341855) (lf 1098966279941685268) (lf 8523341855) (lf 8523341855)) (lf 1892455) (lf 3473751)) (node (node (lf 1368227) (lf 8265096195010743402526) (lf 1368227) (lf 1368227)) (node (lf 12249124504285399777292) (lf 12349341752) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 140203907735787) (lf 13423108168)) (node (node (lf 11611234469) (lf 1062972117002059788) (lf 11611234469) (lf 11611234469)) (node (lf 9003002018649834406084) (lf 8560118005998136262698) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130803) (lf 98965710602256)))) (node (node (node (node (lf 1335435) (lf 1143993478645252112) (lf 1335435) (lf 1335435)) (node (lf 7449436175) (lf 1062972119552196658) (lf 7449436175) (lf 7449436175)) (node (lf 1728663) (lf 8560172053591711318066) (lf 1728663) (lf 1728663)) (lf 1121531563521933496)) (node (node (lf 3020038157) (lf 139650057355316) (lf 3020038157) (lf 3020038157)) (node (lf 66524816023605) (lf 9002812825677532119052) (lf 66524816023605) (lf 66524816023605)) (lf 12986944728738600517712) (lf 3309861)) (node (node (lf 10671546515) (lf 1008911876090232860) (lf 10671546515) (lf 10671546515)) (node (lf 117111478853765) (lf 97866467393556) (lf 117111478853765) (lf 117111478853765)) (lf 136905372803301) (lf 3277173)) (node (node (lf 1384489) (lf 9150449850652492824628) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 6789167521225479897124) (lf 7583965263) (lf 7583965263)) (lf 132507192107241) (lf 116559171977244))) (node (node (node (lf 10000375941) (lf 13825064988) (lf 10000375941) (lf 10000375941)) (node (lf 7583834153) (lf 90169080578056) (lf 7583834153) (lf 7583834153)) (node (lf 15101272265) (lf 114361557975096) (lf 15101272265) (lf 15101272265)) (lf 14020088513050675347548)) (node (node (lf 87420906365067) (lf 116562057658446) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466523) (lf 130851279847436) (lf 1466523) (lf 1466523)) (lf 1990885) (lf 3195205)) (node (node (lf 1302559) (lf 1144030862041055260) (lf 1302559) (lf 1302559)) (node (lf 44535120437257) (lf 127553281785876) (lf 44535120437257) (lf 44535120437257)) (lf 15906726059) (lf 3473789)) (node (node (lf 101716168335525) (lf 9150485886046581620800) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858284177) (lf 107763145932836) (lf 114912858284177) (lf 114912858284177)) (lf 68727597867093) (lf 1116985077504344104))) (node (node (node (lf 11208417415) (lf 136350046027806) (lf 11208417415) (lf 11208417415)) (node (lf 64324987297813) (lf 6567707499954620760076) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810587) (lf 129755526299716) (lf 1810587) (lf 1810587)) (lf 115457101795695841518534718)) (node (node (lf 79724190736521) (lf 139654083887216) (lf 79724190736521) (lf 79724190736521)) (node (lf 16980025517) (lf 104463134605326) (lf 16980025517) (lf 16980025517)) (lf 7315693637) (lf 3457359)) (node (node (lf 123705863954577) (lf 8264952079822667284510) (lf 123705863954577) (lf 123705863954577)) (node (lf 13893197963) (lf 11141382182) (lf 13893197963) (lf 13893197963)) (lf 139104127590573) (lf 1144003925214478352)) (node (node (lf 1053936882281627786) (lf 9372081009808703979598) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1744981) (lf 8560172046994641551398) (lf 1744981) (lf 1744981)) (lf 139104664461525) (lf 1135023667417153620))) (node (node (node (lf 900799099506311300) (lf 109962706092076) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 134702322458773) (lf 8707601870102859120652) (lf 134702322458773) (lf 134702322458773)) (lf 1024093) (lf 3277077)) (node (node (lf 10134659219) (lf 864783491727163420) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 6789140490831622602772) (lf 17114325151) (lf 17114325151)) (lf 16040927463) (lf 3408225)) (node (node (lf 29140078370853) (lf 9371900839435329765406) (lf 29140078370853) (lf 29140078370853)) (node (lf 100949364644900102929465358) (lf 1098986071956291652) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140203907735759) (lf 14228414548)) (node (node (lf 15906218155) (lf 122606285127700) (lf 15906218155) (lf 15906218155)) (node (lf 9003002017000365523092) (lf 104465013653546) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783975) (lf 116557896908816)))) (node (node (node (node (lf 7158066364012550996100) (lf 8855211853688846254096) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 925741) (lf 15571083368) (lf 925741) (lf 925741)) (node (lf 2023575) (lf 8707908135768241799218) (lf 2023575) (lf 2023575)) (lf 1121530463204868280)) (node (node (lf 95117487743109) (lf 123158187999296) (lf 95117487743109) (lf 95117487743109)) (node (lf 136902151184565) (lf 9002839847275296391180) (lf 136902151184565) (lf 136902151184565)) (lf 1585320401457315920) (lf 3522869)) (node (node (lf 2080612379) (lf 1144019866924613660) (lf 2080612379) (lf 2080612379)) (node (lf 1026937276495052932) (lf 8707691946493453205524) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 136904835899561) (lf 3408249)) (node (node (lf 3825541159) (lf 8265042163909842763828) (lf 3825541159) (lf 3825541159)) (node (lf 62128917192783) (lf 93469494558756) (lf 62128917192783) (lf 62128917192783)) (lf 1085498367919587536) (lf 139651063988252))) (node (node (node (lf 13221666949) (lf 16643981340) (lf 13221666949) (lf 13221666949)) (node (lf 16308936883) (lf 101164197019656) (lf 16308936883) (lf 16308936883)) (node (lf 1007709) (lf 9003074058645175894072) (lf 1007709) (lf 1007709)) (lf 1711436585663037532)) (node (node (lf 113810124972175) (lf 139651802185806) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819194011) (lf 765699907113009166) (lf 12819194011) (lf 12819194011)) (lf 1990887) (lf 3375433)) (node (node (lf 10551960982613777367054) (lf 1144037459110920220) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 114912455614601) (lf 130851816718356) (lf 114912455614601) (lf 114912455614601)) (lf 15772246187) (lf 3383707)) (node (node (lf 128105521160359) (lf 9298086860234290741312) (lf 128105521160359) (lf 128105521160359)) (node (lf 132506252353737) (lf 129753378816036) (lf 132506252353737) (lf 132506252353737)) (lf 112434528969722038816768052) (lf 1135014320561684532))) (node (node (node (lf 40134926016521) (lf 98967321215016) (lf 40134926016521) (lf 40134926016521)) (node (lf 101716973740181) (lf 81373255860236) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056395) (lf 129756331606096) (lf 2056395) (lf 2056395)) (lf 1148553160883421374)) (node (node (lf 114908697059465) (lf 756691601501437980) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592287) (lf 134149948997646) (lf 4362592287) (lf 4362592287)) (lf 15638241477) (lf 3391829)) (node (node (lf 123158188531870) (lf 7379562407478526738462) (lf 123158188531870) (lf 123158188531870)) (node (lf 7315529797) (lf 936842191719497770) (lf 7315529797) (lf 7315529797)) (lf 1135039063399415980) (lf 13087522846)) (node (node (lf 7315234859) (lf 9298239993616737894484) (lf 7315234859) (lf 7315234859)) (node (lf 102762974726248130400632852) (lf 9003074048749571244070) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9298276040563618382004) (lf 1144037463741677664))) (node (node (node (lf 2885787659) (lf 131952938975276) (lf 2885787659) (lf 2885787659)) (node (lf 4228276263) (lf 8560036924712169029644) (lf 4228276263) (lf 4228276263)) (lf 16980386013) (lf 3440925)) (node (node (lf 7748434236364146507923) (lf 1080958476085461020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575609) (lf 6789149498030877360148) (lf 12953575609) (lf 12953575609)) (lf 16577781927) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 8264952085320225423400) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 131405666967751) (lf 15570567272) (lf 131405666967751) (lf 131405666967751)) (lf 1080995317913796814) (lf 16107724912)) (node (node (lf 15906218125) (lf 122606553661476) (lf 15906218125) (lf 15906218125)) (node (lf 974931) (lf 114360618450986) (lf 974931) (lf 974931)) (lf 13872496543863466164312) (lf 138548129792016))))))
set_option maxRecDepth 524288 in
private def p22912 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x369e225843f025d0fce1e783f29b4b0ff41fd82869b470f3421481030b7611d41ef47118e261c42675c41319d536862f985110c29367e21086150a420cba6cecd9d10e90fce2e683f29b3b088442e4d9783120a1a64ac3b51929338e2458ce28e6318046cb8730992312246484d9b9b1e180268ec4891a3933de31085b919ed366604a812c8b9317242664ce9885a32042dd8ce89a5b121423686211a59365e399871e9b2b1a0c37f87389923324409d4d7d892235f26c9c383019136462468d6e9b1f143438f4d8d8b7618026c5c5e91a1133de242842d08da33da350c73f0d413626695871c8dd31cfc37484089b0f17d42fb84cc9b0b112c6914d83891a0efc21b84a48d631acc3584d818e8a1b5e38986d69aff150c04a836c9afb188c32d4d7b85ba0bf26bbc48b1aed35e604a8a6a9ab3122c1768d589aef11bc24d86f50e7e1a1c6bac2e918f535ce04a8a669ae310b4237849a9a5b1944696849a9adf0f142554d6d89260bdc6424d6b885e1414302465389120bbc329449788560ebc24b4d69877a0e326b3c6211a45357e24485ed1abd35962098d3e9ac7152c313864a9a0b13840c04cd9825e3364682473d825e336439e4d3f892634fa6acc6211ab231ea6b0c419083e34fe1788c8487e712041f946fd8d521abc39f86ff0d0e1bf469f813a99930f3c66446918d661a426afc2eb0ca11a8e39186a29abb150c6364d5b8be617bc2664d59991e348a671cce30275355e39987310c7935563108d1a9aa71aa4357873f0dfe1a1c37e813b0882126a68dc2e11a3634926a8c49105ea0534231865a9a6f34dc343462b8c5a18ac2664d4f806e042400a80a89a9b0f4c31585b29a97124431782f70cc1352605f83889a8f0f3c1f9459388da121437a872f093a164c31e4d45879e0fba6a1c6ff0df901f623a8cdc80f701ec001807c99eb145c67a4d41891602bc09f4d3f87fa126a69ec5c70ba613322e5c5f10922170c2e586231a7933ee1e68cfa9a7b196469dc56f0ae6133269cc48519021bd439f868718f534d62448d349a6f1cfc37a4d058912341269ac49b0dea1cfc682c6870e7a3412683c47b1a0d347e2468d1e8247048c05b814a9a67320417e8d318dfa1bfc3574d2f8876148430e4d2d8dea34ae39f873c9a53188464086f50e7e1cf46914d278c42349624485ed05c21942691c4890bda0bb43284d0785ce341a690c5210b4d347e21a847d095134763288d1b8e7a1cfc68cc6a905f9194e2b486529a2f17b41708d089a2b17b46844cfd891a33f2689c3250699344664b863a9a1f1ccc3984d0d8e6a1b841ef46df8dbe1b0639986c08dc31c8c3704d0b879a10941ef850f19013426244862119be194439887330e81341e244862119be1cc439986890e82341609d84070ca1340e343873f0dea126a680c62f0be233fe24882f30cb533f621c8cec99f70f7c37087230cfe04ba67cc4f70cb133de31d849b192f325c3984cf58be2124428884cd0c5a15bc32c4cf3889618ea678c5b50c7533be2e185cb09991a3e37f868e8cfb1ccc33e4ced88fe12a2675c41f0c3133a63008ce78dfa1bfc3934ce585be321c671c2fd0d0e1cfc3544ce1892217c432d4cdf8c4218ea66ec11f190e04bc66dc68719b31cfc33d4563891a158a66bc5f119ab1754669c4350c3105e6016817889ff140427f8420832705bc280819299a300dc0544ccf810a0282666c26d05591c5e0ff87168d371a6c3494cbb89f232ea055c64509c61582053c0a7000a02aa665c4e90bb9117e207841108bd332623e83f2998f10ec293861a8e2f00dc054871705b1331604180a88d771bcc35d4cc38c8a0b62660c0fb197f00dc0844cbd860e0f641894c9f807e0fb4088419380b2064a30fc03f193d185e30b84110c3d049e0948127003d32ee02981948e3313c42c685088e2f192432180828e1f32d42b046b982da00f413981868ccb199438c431f86120c7a33bc6b90e1e1c5a331c0f50d72198c33b8104997305b401c81f902fd1a6e396869a8e0f05b402084ed0309199e25886670e0d32de2ac8cb58a6614d42324cb382da13ac2d88187000e0902658c5b10bb932be29b81d68cf30c2402084ed0639199633286788ce31bcc338471b82da010427681828d2b1c6c34a4cad8a7a075a2b1c47d0862129a2afc55f096a158a655c73f0d0d32a6272864a8197102434587230dd90326064800d0195316e1d2850518b5329e39087230d59117e24684a30cb2117c1c346c58e261b12652c48d086e0f042534a358346066451a4ca3891a10e42544c95891e3252650c53d0afd18c6319863109990d3e64581530653048c00f4327864e0ca40ca4349869e103c1a44c9f86120fb4274831e8a7314ec29c8464993b02cc427450f8dee143639986de895f143c257850c811f048c0474c9b8dc21c8c33f4c998cfa325e39986f68db30d4c1b446698cd21b62649c437091a0ecc64984530949100620384010ca13256192838c99270c9424683b30711160e317865c8b03160c25e858099231944647c68f0dfe1d1a646c53f08c9322e08b812102a5322626e8528990f122c08f8c82990b04940a64c8385be31ea640c485084a11a424d4c7f914631f6145889298f7045409d4c7988d60eac1b440838106021c2324c77898e12d401e818698eb03ec1204c7382ce05e2638c0370145) (q (ReplayFast.packedGroup 6 0x3ab636787469d571b6c348813c9d5319ec65586d11d4f39d409c4ea58b160db2751c0af02793a8626e8c891d3f12fc2ee4e9d89d20c6274dc525077e0d3274cce8f1d2f326424d4e959a86126a749ca07084137461478dd09c2319f46878e109d23111c1b64e8f823e04ba746cd4309393a2e2f785b2863700ec18d4e89864637da334c469084a0e8c18886689d0f02cc1ba4e858be218726ebc5f11bad3a0e69b82609d03188c73fc5f10cb139f618883dc954b02545524e7b8bda385273cc51f099939de276831e99d317ac67446fb8dae1bea73ac40506e939ce1ca8df69ce3112409c4a35886228d2737c437077e12b2736c30f0b6a3512735c4311b8539a629186169ccf1b5c3a286549ccb366c1ef40a580760c72040c0810149398e20f814c9cc3148c15086169cbf16d41ed4e5d8166035272dc36d1cb31b343404e578a4e147c18e4e4b8abe029c2a18e4a9cab0bdc7264e5380ee394600781089c9f175415086189c9b18bc32d4e4b812a2ad2724c65b0cb20b6c2b2813f06ee391e36b868c9c8b18a42324e43880e1802720c037014138f63688d2b1c7938fe6d185bb1b3538f61b98e3b888e193a71cc44b0ca138de6558d2b1b0b361463d4e35899a0d542b883869c6734ac17586509c63005408446df8dbe0f6a044c089195938be2f486509c5b15b432a43858a720e141ac4e2b8bd234b2714c32306e91bbe28486ef0e11389e21c84a49c4b06540e74e23824a054a710c6210c6d387e32184649c3b1bd465581389bdf01cc21d85271bdd386e6c083728e2b1b34371466987ba143437b82608b2b0dcc2ca86690e291b0619d86c106cd386608b801e9c2f17a470ac6210ca1384e092814a9c23369c31d45e589d20c722efc5e5096e177a34dc439095908ee639869b0475383e22483749c1b098428783de81ff045c07f4e0b89fa0652704c5690ca9381e21b84a49c0b137c18e4dfb9bf617fa701c47d08621292700c5430b2937fe1a983749bfb010427681869bf7100c19d4df98c4619626fbc35306e537d629386169b5700fc18e4d718ad20bac32a4d698ace0dca6a9c5270691194e31086529a17137c18c4cfb864a0d1251ac47d09511cce272831c8e5b00c401a83f080a30144210472b872e150c391c36706e61b4436343ef879e0fba390c47519f512162428d528dfb121437e46638492198a1a7c493069d1c4e2f68daa8e1b11a46854705891e35a20bcc4d902f11c0e23d8cde8dff12146b846f383fe02a2359c1a1146904f6245813c893f121424f4313860e0c4a1bac48706e90f7e1e683de87b70f341ed43e1879a0f8224ec4850939194624486508283122c0a04139891604e209fc48b027d193e244864e8caf122432b437b890e0dea1bcc48706f10dce243837286ef121c1bb469f8d661a7a341c6ff0d051bbe39686ee8d6f1cb435b46938e5a1a4a366c7130d991bb639186ec8de31c8c390444d8e661132364c7330d911a9e353870c8d7b1a9c35e466b8de619aa258c72b0e0612c2377c70509611136378844c88131bbc20446ed8dda1022375c6eb0811125e24284968933045409dc48b02750986242849881fb09842d880fd0481195624486549907122c6414cf9892233e26f9c15b1b2133b62488cec997705bc65d4cb384ce32ca193c16f064d160e2488582830f05b40c3418582da061218cc309063116ce1e985b281ff0f5407f418182da06020c1c16d030505fe0b6817e832b05bc0ca44ab891a12aa254c48d0951129e24684a6894b1234252419182de06420c7c16f031d06360b7818c87ef0f3c1fb43f1879e0fc21fac3cf07e90d66186835886370c2418d431d86120c721c4c48f071112b624684ac865f0c2c19741d782e2075a1c5c48f07150e1e2478386871b123c1c6438f891e0e3a330c4910cc1196624886588cbb124432e424182e6090263ac17318e9054624981508297124c0a54c85892632120a6c4930299053e249814e8cb7124432d465f8922197a6f8c62319c135362fa8d4c9917124c64541538926054a6f7c325076e0d326f6c55f1bd7150c5c14de9801e043a6f3c43b1bcb148430a4de39b12180267cc5f719f1048e24981229a1b16f46864de1891a10ec1df84ac9bab16f46ea4ddf8e721b3e37f86ce9a1b0f3423d8d0c9bbb1b9439c4ddb8b6a185a6ecc3230db20cf4360c6c10d91343631d81031a19375e30c861d0b8e33d26c7cd8f0c0502ee05b80bb003d375623d8cfa8937121424d4dd3823e35d26e8c5eb0c01373e2a186369b9b047c6ac47318bd2188423d85b90e6218ea6e5c71f0bfd37261758d2c9a0b09b4152462782da3412312c6270c4a1332361c7230d85152e2a8854a8d0b1acc3424dc788fe35ba2a5c54b0999371623f8d829b8712346764dc185360bf269acd3507fa0fec6484d6f891a055c6b74d4989260c941db8d4887bb0f341ee4dbf812a04c21f7c3ef062a15726dec48d095212946ddc3c502b9366623c8d989b7304041f9c43507e533ee0818cfa9a0711bc08f8d029b6f17c430c4d038916340c6414db5820604ba6d9c24f025d1cfe37a86878e7e1a1c6434cad82e232b263dc48b05da31ea6d6c46f023e122c6d68db18dea36be39f86871aeb122c6ba4dad885a126a372c6ff0dc919d635986748da31cfc3684caf82e232ba6d5c2eb1b2d36a630a8d4d19e9) (ReplayFast.packedGroup 6 0x45408f82ed1d9604ea6e9c391072a0e8c44588890aee14942d34ce9824a053a631ccab1ba5180e209841d069502f619680bd071104b6301812d18c60a2467445e189861782783c0731e0d04b609688389deb17b46964e3f8242045c0a64e098b7a1c3207fc12101fd1c96178814e8c0704b4199883a825b1c9409686030666047c4608da31b5e1b72392c60308de0ccc0968ef9023e36c424d412d8546180c7048725023e23146ba842508de1a24655867d0a1a1bd409683dd06c20982704c2a306662332301c60318c70a8c462872518c60a7416485df11b216f45a0460385120ccc3018ef90bd60bc4429885108de16ec704460385120ccc18186031c7d3bce28580610cd61c2a71fcef31df20b2471f4ef38c5e196c6b088509db700bc0514e9b86a60dda732c10315e138fe463873111910cce18183329c3310a471f4e09820639926c7c4371d3535a611588908e4b20fc08188c48e23046470c4333853a0a8c63183330e211c761d28353064635a2388c8c511261c442de82c911b11c46164883f112623140818f1686671c4478782a3053a0ccc38e88511a7e104c6e185df1a7e104c6e188c71d2e0a241638f1d10f623243988e010a9239bc2af8c6c8c07040c23a842905123bd2199c3330e223c3c151829d0512363c38e88c30bd61c9470088ab0a0a180c38f8d0f11860b24463847b0c7e1514163887a8e4b10dc6e1869c8e3b1c44787810308ea10a46c782891de50cce388811f1e1e318c151829d051239bc6c78e010e4a0ccc164862f05e6160c38e865b0aca15dc20884ad0722375445588b7022a0c8c1748eda9c0310a421788aa8e4b363c39887249b1f0b2474b472585921c762ef88c702062bba199c5eb1cde122c46488b5022a0f3421485bb08ea040c6d18d8f0dba1ba41918333117e3b9c1dc847f0bbe2cba388cf0f051220e421485bb0bd61c44737883508e23c32388c83d0bd63c3c41c85bb08520a8c14e82890e22210c300871d0e3e34ac6878725105634fc2098dc3108211cc66f472585da3822388c83d107216ec2148f1d10561c442828835086e370c25685df07820ecc3f388370162032456f47118bd6180c39287110c5e0bcc2c1865b0aca10446e184ad1c0221024eac56b13a93c7673184a91aa310442098d509e3710dc1e0834c9cc7115c22a82f51cc63c6617a865a9e2f177c5774f1585ea104432d4f0f9e1e0a8c14e82c90bbe3c4444a4f13886e0f042564f118b6e2e226c7c4291b1e0f7a787c29d111938061c88e009e1b0c446cdcd9b07b53c2e1ac84649db702d476d8140964f16f45934eb188e20c447584c63853a043234ec5df171118b6316866084b30f7c34e82588d2b318c60e824d177119be34a866e9e13152431e4f078a4a0f0c1a44a8d83b6079c5464f0581ee046a6f4c0031bd13c0e01e8f0189d6061a77fc56918993be62168ef89dfb00fc18f4d898caa36243024efb887e126a77cc429118122b62128427115907f627381fd030d3bde2dd84711cc93bd62dd8ef38bd63992778cddd19bd378e3108de30ca13bbe3008eed99ce0982775c00503ad3ba61888eae9dcf0ee42554c91888210fc64841d583aa133234ec6e50d393b1e21b84a89d2f16ec2dc88c69a530c941da834c90f311bc2168e968d1f0b7c08a848505f90b4e169887a8a1f3b541a242d385a620bc43a84750a1e056c0ac887f108e1a3c4418d2910f222126bfc09506222aa243ccdc510ee109c23f848b079a045463d85ed0d121a2c28686ed064621e41dc8e271afe2202694c159108e056c3f68ec711023b9c2dd8d288d1f1fb423a868f110216dc773c5eb0852045424583cd1a821a24345850d0de21bb41ed8321061e0c4443b8437077e0d1428185250c060a5442e4d41822a3502347c115023e122c23a83cd1a02221431082ed18f617b4344868b0d1e11343a3835106a6195c43c856507720e1c19083250dda109c43b4ee38cfa04c275cc2e9015e2b5a287c87505923ae2089c50f1b450436089800702193ae675c8ee310fa37244414ee5887614841a24ee3905e21d443e88851a02220464086f70a1a368c16288729dc333d430b4edf89f206521d8ce6910b90b4e43d8875076220bc0ac884705a622146e7cc7b0d1e1d1c17685ed1c110b4e6e78ec7110217ac214847505a621cc08185bb051e39926e7c15b0fda373c4414e4b9a1e18ea6e7c5871c9535fe6d18d2880db01b400f43b190ea0b241d84d2985a621ca1d8c82f1a523b7c43d887510fa220c64086f71a1e1b2423a8847110205542db87ed0762373c2238d7e9dbf3ae443a887d110634046e488849dbb18846864d29905e34a443d847510fa220c44085b719021bdc68785430c7d34a643d887510fa34a44414edb9c8e0de276cc08503ad3b5e71b86f49dab00d418f4ed3861a1192768cce719013b3e23482609d9b15dc1c34ecb9a6e3202764cc8f0ca93b1e1808df09b9317b46e44d299a5234044424ec589ee18aa6afc6211abd3b0e20f81529a830ba46a04499995612626c2c53f011a075a352c6a50d461a3c3a18d849d8300e40c34ebf89c614c42664ebd9a56194a738c0b11ce20dda75dc0b101a93ae643d842510f93ade35e86988af715ec2bc84cc9d573aac1bc4c7b823e31ea75ac11f02753ace0588e289d630f6c38a83709d5f11c436c871507b5))) (q (ReplayFast.packedGroup 6 0x366a3cbc4291b191b7e1e684710899019e3cb8799003d019636f833a8003019400080668f5b1eb43d7801e9b3710bc23883110b76366a7d0c5f504813e5e2a18505074a0d4c19185949da30f0c76844a78776129c207841307121186230814a9cfb11c473e4dbf88f236fa706c2a31f2d35c62f68d7088d311a47064e8f9df22312727c4351c9d341e2378e8e86af047c68340c186ae03027a3c0851e8d3e7e21c8db682f3059c0bc4e79886239e278ec1591e393c0e13b8f029ecf11fc7134e99847e353269ac29319c934362148d0c8faf040c3eb45f78c420b9c69a43858bee17d43158d3b0cb9022e232808b07091c8e1a987228e570d4c23b872a9a1b37542258d0c8faf11a42128e988f7f0d4c7b347bd8fae1ef42db87be8faf16ec2dc87d69d5b0e5c7564f9d886211f46a24afb86120c2c26084b9086e0f041a2834700e614aa51dcaf51642091457d4a318ad615b43f146b394621acc5c781a914753e6e3288f99880e04ea7cbc52303a10afe15f84649f2b076c0f48bf09f271a1409947cd872a0e8c3e64ecd877a3b327c8ca9d03be2a12766c30d06163b32772c30906163b927c7c43507e13e3608d842080fb040c03e4f8b95ce09345704f8986221f127c3c7d306221f6205cc0b906ae0e2267dcf610ab214cc32c43b5876a33ea73cc47d07e118fe28a8e788c7318e421f863e9e7b11bc79e49ed823e27b276bced709393e16272831e9f07000c00280cc9ee30bec7b84f6d89263db27c0c04f00e9283e199850893df139c2b0418389c200e40c149e9941e27a40f189ee941f07840f68a0e9413278c50481e51415284e0f58a1a82c703740b149f393e607745094f7589c2071c0198182838307047ba4f7f8cd61a5a7bec9610622257a7bdc4fd031d014e029818c9ef3013c0c84f77809e06327bac04f09f206427b9cc8f0cad3dc6503848d0926057a337c66f01353dbe237842b1e793db60af8a0693db188469a49e793ce082c4f64f6b8b1a13c42854ecf87da3bf2696c4251d9d2c9e2f684251a590a0e0818b2685030a0c20382809ed3009c6394f6786460e6c1ba4f658b6209020a4c14902860c127b1cf6304a2091c5d14f63975a092c6064f618a6215627afcaf116a209445b74f5d96622ee41288c369eb710d424085cd1a890306060808e9d770e6475d4eb1884e3ac27acc4db09c618527abc42b073609827aac42b093d38f62158323073615b424f8e3d0de93d4e02986609e9b0fe420282611a6e04ea1b9ce670c9e0fec20182610df60dca733c7450e8e1b5c6a1837307f2098238ec5670e3a17b47334f4783e200e40544a318356068c0d98a309e73006400580a89c1b10947064f2789d6060212dc5bb04b53b8e09682a899530a741544bd19dc61a225dece8302711a7e5e38bd1049e2bfa2ebc4810bae32a46a2425b9b46040c373869f04b52e765ce81df177929e653c81eb17793c561268b409ddb29ec0f58bbe9c6729ac6d7cb8303ca2d9a607c24516a12e965fb81db03be07745da8c4b03fa2a8a302ceed0c092e56237811f1d1e36bc33d4b15974e07a46144b119622077c0ed8ba296232fa40f48b9495eb2c4458a8ba504aa2bd258ac25304a22c52588cc0f1622095c5d04dd383ba076c5384d759506079c5ca4d6989ce06026a4c037022104d623c8099026504ae095844102690a7679c8f27053a0a8c449842d1aea2124164889508da38cc44b82f51a92115422b8e631e3219740aa841f0aca126c3f781530dea0eac05686d11d36222c2bb8d689a9335d414e88491c66225c17a8f391e4e0b2444a846d0546224c2f5842d0ed21d9c09682891a9222447a6851b1ba6098437a86f90da21bc430085b51e8e13946a2862f1e293d1e2d085a90aca15dc4458e9b06a602cc1b987ef06460f0c4444d4988da10b47a386f70df21b2437886011ad616d444484331a8a0c3c1d4854306ce0dc41a88353111635243f78095106138ce14e82a311260b2444a85eb0c423d4c71986f49ea70a7416488951e723c9c23682a3112610b424d4f51890215442eb864a9e9f0ddc21e82609e9b3d3432e865f0bee18aa7a6c56f0ae6361c3158f189e970bd405d4f4988d63d1e1d482608887110c3764f4588d6126a7a1c03d07ed3cfe01e804107e13cee26084c50afd3cd625d8009099604242ee8d468cc306542fb84fd0cc135d614e8f391e4e3cfc2368f3b085a126c37a8cab1e6a35d27a0c0b5027d3cfe14e82c91129324608a85eb085a0bb46488f3d9dae126a4c4c5430a8e2622694c4331a513cee14e82a311253ce60968f3788fa10c42544f35823e20c2756c3530ace0db4756864e9e6737344244f318b623cbe27185dc9e5735147958d4689530c0c2544f2d9a8e351407d8f2b807e0422764c2ed1d9231ea794c3c30a4a0d32793c29d111d3c9627f81949e471b1c3688e9a869f322c7908153069e118419683889e43107408c838906ae007a1c6c38d0716107423081529e3f14d41ac453d83ae14f429b85a4807700dc01d83f09c3715b419183531c36195a05dce3f01753c5e26d81ce817702ec194ce3f02a2053c08c832880df15b4626406980de01a400f41fd807207f267fc62f19fd3b4603980f086671a9c34c412d853a0a8c164812d06660a24449888f111a225477c85eb0b6e3b443004f0f823e3c366d88c809d97) (q (ReplayFast.packedGroup 6 0x26c61cf89b09a9b0a3c2f58e188227044c6404ced8852040c1478ef6991f323c0a04ca588d6399a196c32d0de9318e1ca8e9b0df6098238fcd4d1a750a562f582951b2d0dd604883748b2b002400d810885573d54155905508fe318c65288a111320e942828ced114e165444d83bb0ac61c7a2cac505074a0d4c19185670b2a151c167887499db11fc652889918c6228428283a50c4633b451a84ab082222741dd86590d8a226c2b285b506a60c8c32585410b29415682a8f551b5a227a82bc6231ea20e1282acf5510650fde6a383f7086619e21c2c3850cb526ee1cd89ba8533218414c8886a0a72d440cc8b569b2334746c882fc991303ec01e81108a5333e42948c890c95414614b8830a09f08a410d887e9eab0a4c15585fb16de0b3415345e587e217946a34e7386463d5437a86d11ce50a6e14b829b10bd066e5178b5103362d5a826c11505be04fa1bac0eb01e602b41c883749b231aac33e8da698c711fc6c8435b841a2d5a155c2ab06b6229219ec32307260cf21adcc63209a0aac44e85b706b62284362904e86b716dc1558833023e0f141ad88a7202e39bc25584111132115432c85650aee333c44d435b891618841ad504f9e262262826ca3518c51b061a986c0a097196474c8d3a9b2f04541748d96a09313942718d4498c70aac44f8c63055620ca823c5b91ba1411636d869102710cb6368832ca087410481d8e591d21410623d9040a003106c2088525200141062a4903b207f365431e4c63885a407c63186f48e4f1c9c6a19024a07b15040f58f90a06f16dc36242ab852640dc7da82ab16fb08a446a42ab9f6a0bec2fd8e6f146a2dbc15582271166231c3ff831116fa2de48098b82a07711e404c8130a06f40dc7da88cea06f40dc81cc73f0dfd40de7da88408d5b1ab417e503183122d5a7dacd3520623ed441d4fe58a863f9281ac2891a3940ce17c8b7096fb150451a8e6f078a2df42d4835f0a360c645bc500b80e603ca667c311199e3a2231bc03b01450d9e1b3900b0c6d40c669a90311cde28d441a8839062216dc5bc8e9d171140c669a902f845220f2816c45f0aee0ee42298455070e106c32c502b8a8611ec04a83ad02623eae34086850d9a1cec7d54e8987263a22814c227204f08a43fd436986a639641b45025885a407a811c3c10ac540860e18cb8994f329c17e501f88da126a80ec46d1ddf10b477746ad8d5a338a1bfc37f0841332e1f88ccb1a8d3ed623b842d1f691efe05a87bea03711dc31e844706cd344e1878d12a0330f0c2d44ea981620d4c75481309f670b8c721c5b9052e3ecc17e86ad8d5a0ff472146078a0a10bc3788607080635aa7dac49b0dea32ac35082931f69405e1e284ac8d8b0e943624e5b812a396c6df49398a8624e27dac5eb05be04547da4fff885a0a4c3474ccf9ffe333a80ac311199d1b1623883110a0a1b12806c3532019333e214847107b507c60f88cce98a33144809c4e506311b1621786c4a02302d41ba4dfb88ee3c2260acc151652092c5da4b738772380a38fcb7311391b8e2a38a668d8b0f6c371850d0d8a1c7c6fd453f8a7e0d62807c3990db1390e3788e4296e70c445b946c186461b021b7cddf06dd40361cc83749dcf402c1b74eb3874e0d4c7594cc988623322736c4031bed344e0808e7896f710c401d8fea8a1f025c55a432587660c9421b850f1a25181e37886c30c0e39b419d4b7396e6342c5bd445f8aee0ee4773845f0949402e18785b51f39402618783668c0317ac14986008a53136c29446df86a61b7a803c5b70c75401617e8ce30d56112c6ab4e1785de385a7dac13f041a0a1a7d9c4771f690cb61cb80b51f65016e196805aa0070e5c05a81411c8e3eca800c07306993ffe36b86e29ffb12ec26585dc9d3f12cc74f4ffb897213242ee4ff9832a0cac27e838e9fcf12cc7f34ff7898213242fc8fa69977072c65d81d29cef010473b4ff58b3219627f9c03d03093fc601e8fcc9fdf19e47ce4fed831a063c02b84fe9fd710c466485e51cf10dc66958d7086d70dac21e83709c0b3fac27284650c6615621a1c3431c09097e07d825f04813fae27285350ab13fa62a18c409fcf12f42ac4fe58a92263a7f1c3bb06b13f8625a84c30bb93f7e05883749fbb359c797404b809601d27edc8c9062222d261ec4b50986176a61ccc390b1a30f27ecc1cd1f72074a7ebc24516253f565c3858d16fd3f4e20684649fa316c47dd4d67896e130c2ac435b86b6359a733c353072a15b473386549f9f0e5424f4fcd89ce061a7e5c5490c713f261cc8e489f8f13ac0c2435b86b61d0256bc2e915ad3f1617985829f873a5c44a4fc18a9a1332710c5b70a9238827dfc549012e0db277ec4e51df93ef619280b886b7343c2868477085216dc1ed835b0dbd3eee27585dc8c5b138c7b0862d0ab10d6e1ad86369f73013c0ca45e1896a17821f7c43307dd3ede14788909f6b0bf467186ab0896343c2dc863a9f6715ac74d4d13886e0ecc6894fb186a602c409c8faf9c8e0dd27d6c2e719c6112c68e4fab8c7a3a4621f8e9080db10dc1d98325068a0d3401a806c9f5316e42a186389387270c2dc85b71325270e4cc85bb13853e9e18583d108413e967d283951241027604e809f003d3e961c983a312593e8e55c824d1531301e6198c4106ca2a825cecb9d03d2076c6034d8d8bd2) (ReplayFast.packedGroup 6 0x15245b084e1030e090c13180f516b1018e85c8b450a8207640198f7516c2133c6d78eb700c606e45a9820d157e035c040406383b200cc8518b651b5e3adc7ba8b610e3605fc5ae824304c609cc1358b5915ca2d6c2d6802b0bfa16fc19a8b5f01ca4292023c36514c500060318001008e033c0408abea173078c5b350b783b213ac7608e32a16b025c04c87e6a16719147f08560a16317f45ad50af900e16e440a50ada15a298c0ed8a60a15b079c0ee8b44a157429c53581dd16cd42a6261856087c71ae413a90a30bc63e3c1f18f3ea14f076405350a583b236bc0538eb6a14709d47804eb794ce077c53144d989b20c4c75b81788dbb1b7473e4f4380823d0a388c71108410dd6191835306ea1b627dfc3531f7d36a62f88da89bb714846ed4de38b6e17a46f14f0988f63c22850c48107e617347ad864b007e1cca84fc15f05551b7636e86d11d11427616d909b8be2393284cc15b19453b9e0ad8a349bbf377c31e46738d021a14366873b0c7a18e42238ee6894f025425386731d75425e21c8159095942562f88cc6a12705646e1500f88f2025480750918c4239b2847c48108c917de08f85f6a11b32ac75a508b8cf619f469586f70ca20fec24d50898ada2e1a203c11f05ce04c433d8cab1a563ad42038e149dd310bc2db8ee89d53047c04a83991d51421e253867aa10b024c0984ea385c63a8a29dc2e519490d6629d8358a1070ff480f508189be18527f9c43b069936262758ff289170b942b685e91b11110e23985b71b150dee34686d70d16122c19180b508860dea83fc5cf1cc141f61498d1a92e70914613495b92e6256a4bdc17302e20b0a4bac97312b1256e83e895a92e725d44bd85bd12e525d62dc85bb12e941f62db89549387270c4e789c10b7a265a3cbc5e90f2d41b6173811f0c4234742038ce2a02302545284df799b61c926dac28b19c91c9623a8db48a5711bc66e423f899a14ac31885c7047e3a2a327c1590e49172e23f85ca88071b446958df70806193a4c5c5490a86262a7fac28b05f93a5617b8df09c5710b471546ed87f63a5236dc5b50e051b5605a81611589172e2e58f66888b122c36a86db0dda1a442224d7b852635ea7f5c5ed05c236427d7c5f11ca9172e31185f11fea172c3254e398be241b2200c6a908021bf469583fb1c713dfe09b815c9e9b19ec36890108e5b11f43968fea9def136c30b465f8be2197a33bc1d90ab916fe1ec8cbd0cee16fa5a7c24b049e2d3a0c8c1930322015c2104e139c260be2703c58b170d01860128f7f00c119960ab8f128b8302d408a813e82970f0470341218242052a253c6d11956047c77b436988f233247ce8101061e0da409541838776129a09ec0b505c604f47a68fae820b07e40c140f581ea0f642d681050cca170283dd07b04a2092c608507b9646091458b507995e2092c5b6426984d231d2304c4dd0c12177283bc00f002a031a7c9c58d0b2231aa373cf930dcd387608f8e1d09393dfe7bf81788c0b10b4302501d8b7217ac80e50758cfa1bdc24e4bbd823e10b42378bbc99e316e480e4c4799e233222ffc2f7024a39342c1841f0112054a24bc42d0a0a125c67385fe94832f540d181a10332311c5208bb520e700cc0c2c4e1030941c61ea83cf0221387e3248e1e9ea308246024c5d8b1e163462e45c989023d442e4864a9fe709dc7f9506f8742417a761cda302061b9c342812a8cc3022c76141198cc23d4c08c815286ef1b446958376a0b317cc2f784cd19de4162736cd2b0da215b4736864e9f1f178c7c785dc84e309c47e3506583563da25d5cbab03462e3257bcaf7049e2ec2830c2fb052631fa143c5ed050d411623583ab09393d3e24086230c9538ee5a08c4504a22f0a6c0c0f9021132a61e783d30bc50de665482a686ef0de41bb84031c75129e05f84a702ae114c22b8389083a052a222c445028110f61d08e710dea419421e4405827e04f420284070892112c1bd8d810cad3a961d090611cce1bd47a7413986a60e640588479012a047c09c90450d121b24752506d8c5e19620f9c1f31f993a367468d70a0d70f1434d506987f63422833c46f09353d3e09f813d07fa3d3a738c6d1195639c2733c68d1cce1b5c1fc8378887b127424f843d20cd417e236849c9c8f383c37a8e469dc73b8c15344a782ae129a800c3c3200139f62138e7c9b3f36846cf4f3580363cd22fbc46d0bed386e1c98e1a9e43045c7904dd9872637627efc5b10bc5391e05883a120be127c220843d07f204f47238fdea0cf0ff4822506588821272822c0b1208a0dda831c32106f541861d08e0ea0bf0e8424e8e0f0de93bee21d85210c2a185c80082a48d1f0a2c3474e4b99c60bf42258e4b0d551216291861c88030b9c35486af090a34ac6a18efb08014176310828b1a3534de69b849ca0b7138c2f14a4f8c4218f24ddc0d1149d26d62f88db70c2a148c15249b1936226ec4da49b1875e26c2746ce8d0e8d416628b86169c1f1b4465580b1027e04f42028e0e9cdb0e5473650098a82402282ac28f110d3ef614b8896876f0edc7de41f1807207c2769c3d11da5325e64b863c9eab14941a24ea78da232ac22584471d4d39c60588e71080a0de27a7c44104c13bde1a980b11d4d399e3468cab0dae1bd47a74e1981ce16a26d8c32b0e09365e08f846f1b6209824ddc3af1375)))) (q (q (ReplayFast.packedGroup 6 0xf2e24a83cb00260064062877515561d2a56ec4950796004c00c80c50eea1d2c1d08d01155602c43d58af50f612aae1d08adc8f8b1e0473387c505921e123e2c7811f5e399c3ba874b07421254184800b061600647ab87c908d63d6c3e280a30f26109404a82610dee1c043648675201e3e243e1843b155614841a5805d1cb92aae3e58775098a13041e5857d0f8e159c5554f57844e1d2a7aac09502553ade2938074955b0d945564e6d874211b424e90910de9399e7d7846d0eea1e243108eb71cda1bd2202c0b50ada0bbc7338404827b047c09e4e4787420ba47234e2d85c238b27a4c1250c9d2b4e2b682eb15a53b7e12082c29dab15542d047d18b6e1f42769c5b717313ad67a486fb1d113a1e184800b003a39e47ce85d902112b7e0588ade8f330c247018c5506221e62741c35306463a1a2b1c3c502ae158a6e5ce791e063e725ccc63b1a1e372a57bc309061610dc1df8f5495eb1dd426284c10b0e159c2be83cb18c1118e17a8462947728ec57a8249049a2bda543c39b1b2d29d65438b9903ba29d25b4ce831d691eb61288b688f530c24005801d0032004c3d48f5b0f591ade05886b69d8b159c3744ebf8b7a345a75bcf57093a1dc41c8839f1dca1dfa754c67d207539de1df8ee49ca711fc71ac4391b791f661e18ee48f3b0c243ec8f5b0fc9019e184800b003a006400980671eb61e7270dc3090016007473c8f9d0baa04226f6c4391bab17c46ea4deb8c522ec26eace55065136ee23c8cdc9b5f0b8477a4bb1892604947694a3b95ea28ec123824b1761071e0e3907293db0bbc4f6445d88ba11642104a8783ce076c5434a8594e62a140f18a9c9b3312046a24d7985920b1c2af4d6581ce029a683c5531f811cae01e827302fd1bae21c86148dd30c8c188872a84e3070c13846bf94e6076c54244f584ea3f1a204d01f07f6385219ec48707260c8c1e6847106221bac37484090d921afc36b833c82d305a427a8666997b3d8c58f4ca589860902029c85d05e21d940aa8053206132661048c3a991b072c76f81d298d7159c2014bcf8a4616a25e3c5ed16cb0bac6524b4591062d645a28b5e8e8b1d145b0c6d71d112d160ab837510ea371c5a24b5f96b2220c5af837510ea089c3f64b5f8fda0564113887496bb0a4c4404b5b8c5242825acc8830592211c43a8883105e36d416688728a53188c2944b53821a2c8a5a2c22910fd2b360ac8a34957f39dc0e745c18b824112531c095208a326409546a59a864112143c1150d4a0a1a242c4390909129e1cc84a6949b188483e4903872e150c3108a4f1043159c201872e903f21dc763881f08fe240c5268f13014e35e44104a4d8b0e11fc6f649038b0e11fc2af8deb1205207e40f8e6f11fd207e7378f13014e35e440f4a39821a2bc2519c3b9095928b62a18c6a86eb35946e1433d867a01741ba471b82ae41aa385c5ed05d6386a35ed0871b3113a621c8d83077e1484697847d0c2e106c27446b7812a2932336c5b7199d19ae79f8f008cc72f3c566821317dd18960b7816d039913a61a28ff309d23b522fec41b0bde38d2032c42706220e4c19180648277047c6838cdb0275170664c8dbe8b7f323416145b1971a092c5e342698b6209a2285c5f30a221872276c2751e4d135e2d48ebf0b4d133e51c81991465010624083cf1eb617341f9861719a60c2426f803f0b2a10642f985ef1b021334312804088c70554182445f8062394a194c013003a046c7d3426b83562f3a0dac2e90b8105462f8865f1d8a196a087c031021d053e0a8814f083e118c78c4053831e014c0c684c100060ca20d9c11f1ba9041623c8ea881eb28d46dd8e0281030efc70140638b8a34ea023c45f0aee115473f4041996a192a015c5491129008626f80a48003077c0108b5b00022d7426b90b9168a15040ec826b0056070c0e28a2d1b5e2d840408eb7008203d2015c26b1972011a010c00116ba135c031833121722d142a081d9005604145b2802102fe060401e803309c22b945168b6104aa06d442f4105804242da020c70915ca00e40d9402ba1722d140008b5d09ae018c1988021032e15040ec8daf1d6e00e48518b651d8213845b085910bfa12bc38486b700562b942858a2d00e64292015c02b19790086082827300562b92000d0b9168a076427680410e36061c0108b5b000228b40dc84cf16a500060108b5b21722d1402081d90002428c5b24021a1722d1402081d909da09ac0c34001a1722d1402081d909da1c6c0cb8063066215042df8b53037636bc5b08eb70b2217f425786b90e162b943358021000116fe85c8b45008207642768187099f09f41318b5883671adc285410584e609d45728b65197a09d45b283d904c609ac5ac866316b5018e0318a2d21722d142a081d91b5e3adc26781050e362d845ae83390366218a267c1d921722d142a08daf1d6e00e48518b6509aa018c5168197099e1ae413984e109da2d845ae83390b22142c35d870b01ea42c4257450b804a0ce418983d70222005466844cfa1722d140318a2d15ca020433c8b5c810300840cb81d921722d142a08daf1d6e00e48518b6509aa0f6404086bb0d7a1c2c33680f516b6198c0008b590672098c5b084e11d8103d60cb81b7038a2d4c5b084f30672164428540818042076485c8b450a8236bc75b803921462d9426a8cbd0672) (q (ReplayFast.packedGroup 6 0x642fd807515f6031425c85b7065a3f147b08adf1aba1d4a196c05d003a044409b85fb086e123426484c10bf20ca209cc3091f3a17ec03a8afb0fee1f5408ec115027104463ad807700ba1dd43b883091f3a3804088877907260c241888eaf16ee02540ad874a82231de42db8784818f10b41a983951f9e1bd436880b51cea2ef203bc0c700ee18d400e81370eea0bec08883731b8a0474196837707e20e441678b59045e1d441a9903b06463d321f8c47f02ba12aa1bbc77500ee04446e283c51c061dc4184839318aa0c443bc432d9b8a1e541c9832d0e9e0f143cc432d87260c8c1b9811d022a3ec2088c019003a04dc00980cd05f601743ba909f05f604dc36a407780ba007403b80c702220dcc08e85fb0bd6320c149868b0de20cb43cd82391ad61d3c57d8794865b017400e8d35018d044611487da818f0b243b64077803a017416480770f8e40e43cd40778592007402e842d0eea0e7c7ff8d970f25007600e81110ef900763af81250032004c00e80c706ee1db200ec3f106ee1dd402e875f00ee0cb420f812506e617ec57d8f3b1a9628c400e87c90f8e3e5c3e1401d8bf6132425c801d0bb60b142028b8487e301743af8077065a104c80b875f024a0ddc00c80130eda031e063864e86ef01743af83f1024a0dcc1bb43f18ebe01dc1e8c41f1ca90cb620f812506e605141968e4d06ef1e14526878880ef1d7c00c801300ee0bdc6b68e2302ae031a03bc75f00ee0cb469f876c865b05643b6407780ba17ec3af84931fee10c421b837702ae128c005801300ee1d7c092837300ba1e2426485fb0972176c3ba8309098a13042c2856d149631bc6308c59066e0cb21bbc05d0bf61d7c2498ff70862108c0928373190a1e1416d87890526378c3bc41118ebe04441bb815505e20f4402e87750032004c0638e23083e39543b885eb1c7a1e2213bcd4504ee0fc21bbc3d105e233a40568d611caa017421687750f9a1e2424f86f50ada0dda00ecd3f08260f1c00e440585921ef21e8c05d07a217ec1e38433003b0b14184800b003a04247fd83f487a3017421687751f9e1bdc3ad87790a1a368c1628768822304443af43c7890237aa088c1110f1201743ba876d0bd214ea196c7d10f9d04463178bb108ce0bdc092805d085a1dd472a865d083e15940a980ad18c502c6172844280eb10dc184800b0616004c7378af7077e0d1c0ad807480bb01743af8781065a10e4246811101620f1c6ea87ca8797056c83543c78f0234043c480b18f020f1c1e584a7080a11cc0058013065a01dc250801901460174062877507a2291c3a580b11375129e00c847300260174062864d0eea15b43ba84a7016a2b0a253c4c509821612239c32d0f020f2c3268775098a13040ad906b0afa4222202c32d0796101421ec15b1e25101619683c708fe12e426287811cee156432684c10afa01743ba800b0032004c06280a3080a10f42b3879b0d6e1d4a21ec30917022dd41b28a68880b10e4184800b0616004c250840487a310e4184800b0616004c1c8869b02b60f44202c3451d6e0d1a1e8c39907261d421e3c3c7079704443b643c78eb60cb43c083c721321d2a1e3c00b065a1e04009805d0032426406287750162028c8084373891a0c341e8847f1c8904f62398ebe82231dd405a82fb0f020cb421c848d0222375400984c1003201740668775098a161417c8ad30f3d04463ba80b505be0bec64386910e920444693813d0f1104463c0832d0872123402e81111baa006400980cd0eea1314260858505f22b4c3f241118026130400c805d019a1e043ba83090016131400e8f5b059a044409e858505f22b4c55d879d02061f0209ec32d091a37b43c040d585da17b47b98c7a80bb01743be80d50f0204f43a58e1b0612002c00c875b0efe1de473b80a31afe1dc209ec13d01aa08e43a5413d81aa0cb43b680190026031c7a440d58f021dd406a813d065a33f438d875b08f21dfc4818784865b01743be413d80ba055c3be40d581aa3ebc3c040d580ba1e043ba84c5098212e43ef871b02ae1f8c2be8cfd0fca15642b58a2c80bb1e0402e80d51f5e1e2206acbc70ee901763c0805d01aa04f43ba839508d61d7c68087c7093a1bd465580b5209904f63ba83950ebe035420287e281ab1dd41ca846b0ebe0cb424e405d80ba1e043ba87d90f9a035409e83731c7215b43d843a18c4237ea1b9c7750f0201743ec87cd01aa38e43ec837308563f3c37a86d10f7d04f609e8e730fb238e41b9c4050fa504f63ec813c81ab1f643e687750aca035409ece730f4903563ec87cd0eea131426080d51a02161206ac5651ce611ac1a987d901aa04f43e140d59ce61e5202ec7810eea1d2c3e2805d016603542b2877507420dcc2f88e4d05b63a943d78e9b0df641ba1b9c5650eea0e8421e87af0f62188403340d5874203543d78e39080a1f9206ace6d1c8e38e43d8406788d60d4c1b9405d8796004c00c80c50e9612543ba830906161e8c1e3843b0a420d2c02e80b30c6a0e8403387a908d610943c58261012a1c0433a80d480cf18d43c784a700cd1e3e25383a11a5a1bd43808e710cea159475d80971daa1e3a3d1c30907423b943d180b115b22b041848f5b092a058468084051f0d1e8e31a8309001600643d487a50622028c552878a87971dd43a58add079602c43d582390f45) (ReplayFast.packedGroup 6 0x33ac82c84cd1c460abc2e1432b817e06bc1de832a8b4b0b3c05f8af9150a1e0c0d783bd01da01a47bb877d10ba0cae1c68705055e106c195854b0b49217615285750ae22bcc14c86bf10ba067c3bc4af399de185c2cb873715e52a1605f83bd0aee0bdc1c6478395f21e0c3b5876584361d923c1c2cf0ed61d9c3c3905d0f051d86148876083cb07945f88a8503c22eb2230c0bf003e3c8423080bc95f3055402e4299853231fa57bca571a9129e61e7803b1989030e53c8a7103d2030a53cc245049229e23e9c7d318222e9c1298c2c94e329c40f58ba295eb1cdc3bc4af3833e217256fcb8904ae2bc23e9c7d31766093462247339ba635d22a8c5511eb6356c01f8de70e6528de001800d0151012602484f31de50c2e70585a6838301a40e741af861a0c2a0d4c1a917aa08145e241a98406082c5fb41a7959e084c5e9419f833e06a40e081a703322f4a0cfcbb3035e067c51b81c117252b7642e8ad983522ecc0d78a36835306a40d38a3e95a70a8c30b4ac391e23d04497438991261484444430b86160e2400e46df872a24ba243c4870dbd128e1d184a2955707f45558fcc94af005452b4ac1896a161255dc3cf211d2ab665c817f155700cc075464383d230222d9ca61173d152e32286430a950e261de83888a9716cc2a546e7820611d43738da2954b2e840f48c0c86d70e94188836a94cf0004533800116c5299e0ed8b4c86ef0ddc5a681e714cd19ae2408dfd0cd63662545c103119129de53b8b0917e6093c5f24a7794ee2c341238bea94ef09541248b0694df07740ef8a5a94d33f343a54a6183b6077c5df4a5d83b6079c5474a139f2a284a52cc2051769295e00380a894272e5c0ef8bac941713740ef8af893c7282c50989e294ab07a47b18fd719791e8e83d87a315f9286e0f48a95048a2a72509c1e9142e091450d4a0b942629540f58a0a94ab09140f68a16946307a459e4a2d810a33424ddca7b03ba2e7a4c6c0310211261e2888cee8143038c050498583d62eb24b9ce3b12e6094c12a8afc92e72c8c12b8bb28fcb138435c47e389d63b023bec03302fd137658581e915e5136677681e903ce2ad224bc79d1b023c2a226c5eb092d0d2e26e834a880f340415443ff8622219a1aec2e71c2a0ffc310848908f6047c3be84070d12343c226835d09b11df608f877c894f129c63d43858c5e0e123f0c387071215940568c8f0cad1f7e1d6854306d91f6e0ab8cfc8fb30eac69681030dee19f47aa47d58dee4112204cd2b1a8610223e9c24504922f0a094c1d71b0a04a423247d196862d2c13f8b4683cb2a140f281ed172d198620a86608f9f10ec2f88de48f9b11ec70847cb9f3a36ac66447c987721a6a3e3cc9b1cf91f16697843b054a09bc30a47c389a606b463947c190760ea441e45c38b8616ca3dfc43508411ef627381fb0d711ec6237907502550db6224844b1bbe0db23d7ce8f1df2109446647ad9e5604323ccc79916e11eae2188f2a8f5319ec1fe908c8f4b000c72847a39766091c5d3479f820622723cec0051c611e6e7dd8fee871f10d43cd40138616007432780130aee0e3a3cdc4df0ba21852393c42d0b721c9c6e84799860630ba26fc4df09ba35123cac5f108723e7c26e861c8f2710c4665478f89f60cba3c5c78b001e06523c5c109000606523c0c14b02b9061601e81848eff139c78b477d85ce3e6470a46ed85fa347437686ae8ef307340d8885c8eeb0b2c43a404f83a6013c7054771837a3e023afc0351f0903960728200821f0f3c1ea826d021d1d562de85b913191d4e4c385b7130900de01b90708033191400c475188163f4a3a7c1d903be1ae452a474ba07a3e440ee8bf08e6f1cdc0f381eb03ba2e6a39bc72d14ee076c545472d83be07a453740c384a625ca00cc4e31951004e009801901850d7e605821517c50b061608aa918aa0d8c62b42c18582317c1b08ab485830d7c55642bf85820afa24fc49f08da325a35fc6bf03ce07745cb46fb86323a7484046eb8b6e4052189c3390625100617384008dab05547a546bd88de3872088c4770221136623d8a4e80cb11c4032414f85ea053a016c02d09b11ade218872c8ceb079c832437582b20dd2304c5f10dd514fe2d7860884e300cc138408d811a14fa327cecd003917e600e8d9e8bb70f0c77d457d8c5e412a29dc4771c41133e24a8fa4853701cc794429985360a62264c47d16f51306139803d0211129e66d8dbe894711bc5b4447388f211cc2248447207e36fa239c479012a0db472d86cd08961cdc31e4467812a11dc33e8d0f1b7e04ac2258101188d110e08f90848277045409d437783d207ac53041a183420ddc5a141a18342067c26744058496093c5e14377834e2d52135cbad03d629ca0d8c1b10332067c5d541b18362069c13541b1971a06c45c7437384fe2e82196c537015504e678a8afc823b296452e824914ad04461cc8fbe818f092c3d640c596ae083c5c340759ada107c6a5405d85e202fc674401d80ea1db402e801d1a6a1d6a03bc621208101d63ba805d003a1d6c03a80c70ef901d603b805d0bf6132425c80750bb63b9c2648077097201742fd80750bb600743ad8775061239e40808e030722047c35e874a80eb1d6c03b801d00ba17ec3ba811100ea2bec062875500ea04743f040c58eea017400e80770eb6044409c8013026e))) (q (q (ReplayFast.packedGroup 6 0x4dc6de84510fc21dba3b9c2fb008e007421c85f11c7239542b785731b7a1d7469e84510f5d1dbe023801d087213a47cf8e851bae16d4281877300ca1dba3f0c26f0f5f17c472a8047003a10e424886091d3233d4008801b023617e2186c16516dd042e343810b0f5e0bec09b815f07ae043473287e10512426c16d830c8fc318bc73f85770be234bc456807d111e222c54388888f5f042c1eb810d0be20bec72a815f15e2040c42447658516223a186cd33111d06861eb810d05f6057c424810305162ba2085c6870342042c09b8e390ade15cc1868d3d05961d92085c1370be20f5c7268e99061a0b6c0858289054234cc11088688217042c77041a183421a1a186c30d00251e7e688901e84f30a44434410b82e6002400d816d021609e20d0c5f11caa393416d81a105121e7a3d4c42510a51e7e6998852834338e42bb801d0be20bec72a815f0ae615bc0d086170eba34f20d0c5f11a5e38e42bb801d0ae615bc72a85170a463dec0d08d3d0af90686008800902da1e8403c81a08e4b040c36e4721823e1c943d487208c5718ac73f478385ba34ca3c0cd950c711d560818e088987130c2bf46879f5e1a1a045c48301151d4e6da888e8e631094681470b990e01f4346888b16c22222343c6870e0b08a442a4687823e1a1c392903b04522244165887e8d0f1a1c33d46a58452232a2d2c8c50d4a169469a88508a37154c28d85a88dc718d41678b448d4b23142d286610d4a230437f87010d8f1ac46bd46a58d4a232415f81570d67089c3fb46a5949a231c6e382cf0fee08bc43d469f80e6363c19381ce8cc71e0476346618b4a194e11488c28b4b017444e456992e2159c4bb451987520e8c4e8440f8a4605ec7ec438d92de0e344ed44078d4a1d1a096cebd0e5d017641c805d025a101c78e812505e205641ba88c9029a39bc4638621082622ac25683b90e1622da203c85100ba04b4203811f0cc222dc81688c9094e1fda203c11f02b60b246f983c507963c4c4638453080e12b446288ab1192103c21185e90c42146416d81150e161f8445b4519860a0b1414487311119064e2a985190b5104b6461812d032601740ac8375058e1fdc04a855f014e16944c58d72825b01740c98f1d030616042b4815905e232142098f4906ea12b406d8149058e35e4096805301321a7c55841938592064a2b4c6630ada15a44e9419380ba230c0c9822b0fed064e42888c3118e150c23c86b3119218840c986528d67056c203469f9316151c4ef466393aa2782203c2f3060a0b1409684068cc304143fb45b186460e4c05a8eaa8b4b157c05386e3168915c62f88f5919f5017641c82c900b9159e1d48e8c88d70bac551405d890611ac46088c7057a232402e87f70a4b411437a84f59a56357a02ec5ed02aa01745b288b688e7150c1d6847288d723044638851023e37344648d010f5e35da230cd0f0cfa40ec2258f088807231c6e688c887ff1cbc6958e1687a313dc30e438d9b9a27721b8c0d309390d9e6738600869f36d44d2433788de27b2195c3710e5d0c2e16385fe857f0f446b642bd8c5e09de092849305ee39543308582842f0ffc43141b1811a0afa0d7c67904ed069e23e84311d42137c3e541a38c42348c0c9cd570e8103c62b3862108ee150c1a984030d8e1cbc1b340ef8ad215ac4eb40ed857a027e15d808d08c9027625d8ffd0f9501ae2188fdd20921f2a034c18109c23c9c30a40618aea36c202dc7550ea501160cf885e805f1e7c4194021817e00841de81af150a1e0c23080f1005e03ba010c0bf15f22a143c181af077a033c18582d903b201ac0c9805b10be01a407681ff03f20274022809f03a614940108c33186e28fc5d9833700c1027e5e782a680b701ac57c830b05b202fc5428783035e0ef40d1806901da016c04f81ff037e38620d1c86110de4174438419380d60c2c05f8af9150a1e0c0d782890326027c034819f8516218204fc2d9017e0ef407681f905b202fc0d783bd01da027c1a7810903330abc3d14193851201ac57c830b05b202fc5428783035e0ef40c1885f00d203b40fc809f03a60d3c29182db20c231fc4cc89951c56266a035c1a705220ef405f81af15f22a143c1830b05b2065c0c9805b131a038c152832b00d6067c1c68571055e068c0cc8ac7175e085c5cb41a38b622bfa0cfc1c70066065c1a782af09ea198c0d1869e80b702fc076809f013a3c8402d406b834e02fc0cb819315f20a9418582d900d602f60cf81b080d7065c5428783017e06bc1de8183098207e40768033003e0d3c27a80bd00d60b6c22983f7111e0bf43578d4308d634cc24e83a31339069e05f819703262be4152832b06160b645428783035e0ef42d284c103f203b4019834f09ea0abc3598887034e29da359c28d110d169605f819703262be42d241939ef6064c38245a5832e0a940d88197054a067a1c6c197017e06bc1de834f071a027c7bd85718402165c0d8432b95f20c2c16c80bf150a1e0c0d783bd03ee07d40f782b501da263403482a50b52067c15287a310bd0c2e05f83bd059e0c2c0eb8d850ae20e2a185c2cf15f22a143c180bf035e16940718a37003e00e41de82cf146e0cac64682a70a460c2c0e7432b859e02fc0d783bd054a0cac2ba85711ef62b7442e80ab0b2e3344359897310bd21761528629142616a414c89870a2e) (ReplayFast.packedGroup 6 0x404166889705160b7417e86ab0cfa04ac04c82cf110911a67d78047090a11a44688479112e0b741458ff50d521abc3508d43093612740d08da5072a062445f8def10e111a646484350baa234446e84690a460a8410b861b110a400423086f70341085e29182a1042e186a242cfaf11890fe6110886e87bf34c47fa41a188de126c21588b482d305a434c4061845e2d12023c227034201841fc8047133a209a023c06107f2068402382e71126086c4d28881059e2362023c061090a0f5c086804705f60f7c030885687bf31fc1ef44858206224a207c10119b90fe6030821b0edd0f7e0ab82a715d104860908020808f0f7c02382e51a660fe40308c7c808f011c03083df07f226b4145878287f30f7c0d0842500c20b8477a877287bf018446641a1808e018446d4193890a39a42f385b51a1101f608f89db190d01860c9898700c2011c0d0807d07f20bec72982cd07bd0fe614482fb1ca6214c192c2e11a6501f642d811f05f601f464388970d120b5c83f867d207636720d0c19300c2011c0d08325051241b408a807d190e225434582a10d461c4c43743258512355442c41a190b601f444b82a108d1064e4c38061008e0bec0c983251ca60b340d083df9d9601f4447432590b601f416688968327011c0308193064a0f7c6e683e18e4221ba1efc8591aaa0f761488844864b216c18cc11f05be278408a8ce28327011c4c380610632064c39882fb019e05741eb8e6911a213a474e83d71fb62de218cc319008e0184398849506490c664c380470632064e4c3852300c211d41728325087213a473484850a1618942da85e70bde342429181930f0a0f1426b4325808e1ea44e943198a460f5c1928755087239a4242850b063217bc5e785e309ce3f62192c8d11cd2171c2e985230872142c18c8625081e2f3c2b084c509ad0c661e28800842f17cc2074061930e018410b8f6707720e446e286350e360b3c1668b5f216a277423a87f30fea1fbc213831102061b6438a83dc83270fe40c94235884e3b7210bc98700c21c6c21c83df042e064c11a82fb054a18841f085b50b7a186442f85e705c20a4468e419387ae148c18c84e9077e0a246aa87ff112a02542f682e102062774095867b0d0216a42d381931a561b342a08565064a195c45e83991d210c6618c87ff1166225404a81030f8e04aa18cc3e10b6a0c6473442178e36085c51b84e906330a246aa42178e360fe410b85b507c208d63ff823510dd085e38d83f900f611d410b87ff116621bc04a842706220e9c02f8dd9117a0ee452342178e3618841eb86d1012a355414486170a2e0c643708291042d1b8655482cb014d1b464e887ea8cff18844e843f98872148c73082a10b6a174c30e850b0c4a0f843ff8785116602542138311074e3abc43488bc87c311d468b43df930e018438d8439008e11d41eb82fb11ba200404a8787021a275444b812b0b7a19ec33f86d10dc20f7c73e83e107f222d418784e9077e14841da8349054a22fc0de8399201a083458047878e361f642da85d30f0e09bc2744787900202543c4878708720f5c45a8fdb08d2109c1d3852305423abc30e850b117e21a61dc85fc8fb33984234c22110e101864c38061008e11a43ec8c810dea34ac37b867d059a21a40818d25089640ec167887290d3320437b867d0dea34ac4eb47d9859e086c43e4469859a2344212889713aa0f5c086847505f60a2c33487d9116a20042ed85b508d209641ca823d117e03fc1db80208eab237444b875511a10186030804713de267443449ef91ba23443aa886880c30184023835513de28de11387fe93df349c3a38d431902168e11387f886ab089c4004061808e261c51b85ed05c228fc4678c810dea34ac7168655044222f42b2886f077a02fc1c58523054201841aa85a3081e27bc7ec4a3f9a4e1d1c6a18c8104360b2c43e4a37843627b6165888493c30a444384987808e261c11488d7133a224416b904e93bf17b476449dd845e2d7a4edcea90d111cc6398885a93af369c69247cd82061f324eac103112d274e1708859023e34e446747a99b9a1ea443f49d18522346a0e5c16f02da072a4d2c4750b7a41a476e44899de20f7a065c5ed091231ec08a80ca933b040c456498796fa261c4c5d05d209e08a41658890930f011c462c22911ad22b61458fea90ff214c42d8daf10b121a644b8895111e0b84593485d86460e4c3688dfe8f9b16f43e6426384c61cda3f0c57719291c861488ce4808f011c390889302060bec153906107ae2d4a3b9c2cd11b11c86023872110ae321c344867d023e1dca3d7c8bb020a1ff23b9d03b0edf0b2c4404721808e1c8415f8157044e1ff2392c22911a51c861eb8721021a011c17d9061054e224c081807d10ae0b7417b8b188e43011c16e88cd1a66086c1658b5c8e170bdc2c14687817e114672a82f7083e388a085c2f700cb049416140478d0e042c21c804708a21c9403282fb0c5e39fc2b2909b05b626d415285b50e42222c0da80b5020a0d4c385868d0fde1b5c1c4d06305350196343810b0e4a114484d82db008e10e47cf8e850b6a140c390838900ca222a392c45105f61dbc3178e7f0aca011c21c85f107ae39543928327854a3784290815d05363c1c0398327157d1dbe3178e7f0aca011c2748faf0e4b21244268725109d114621c82fb0ee6)) (q (ReplayFast.packedGroup 6 0x114006804700c601840c9816107e60404295885b115a21220c9c16107e604043a98957115a25e20b0cf5b06120fcc2e68481086a17c46f88e810c463d3c1c786150a6233e415785c30b2a1332030c06302c2064c237806112ee0b840cd416180c637c416d8161033611bc030c061069d066e237897112aa0ea41ae416184522762031c06302c2066c11c83f3020214aa11cc85b10aa08de23785668337018c0b0846f0336232446183a91dad066e237856882c317c40b083f304da33520b0c06302c2230c11b886682c311bc2e782a1212a36dc28c842304c21bd46558c8710a1018e03188d110a6373c465406391820fcc1368cd6802317c471c80630f9d00360238045001a004411c819b02c2168c237811f05f60f8484d829105b61bf47fa8766852310d424885f11c7226d4194806282c3066c11c82fb02c20bec3f4836f086a12442f88e39136a0ca40d085770b8a032469d8ac501661e9a031c1a100c5066e0cd8850847308e4148838d06e311bc08f8c870d1219f40988cab0dea0dc21c6cdb50fdd0a463a982398fd208e442a4011808a003402380110521064608f85c0802300440c8835108de17dc76b83ab0ffd0d4632683de8323004442c8851086a214c23487e8802306440cd835108de004408f85c1100100462ea8435079e3dc42f88329034215f4008801b023617e42bb8e7f08aa103c6a3435187f2175421a8f710be20ca40d0877b0af9066e08f87f70b8223020c8c2fb02c2214442981910c3220720c8c5d5086a0f3c7b885f10f9e0ca40d08e4f1b4201ec0c8819b0af9068621a85d10a2e1852006c045034200341a8838d06de0f863a983dd0bee36d444a43dd9b6a225a1b7c85b10b2417442443198a9202648208f0908920dba0d0c00d008a0d441c6848307ba06842c783e10bee0c622c7d0011c9d06860d088dd1ede22ca0d0c5f70e7e06821eec8590b260e341ee858e8b270e347279001109a10ac43f458f9aaa216a26bc4610ded120e022800d06a20e3442983df919e047c6ac88d0871b0bec1c68e390ae615dc32785f1092210d41e7815f136a17142e88d3b0022005c00d80cd023610841978d2f1da20a921c6c64f0be2124421a83cf0baa185428b857d0022006c08d85f90aee38e20cdc16d03361e821aec3df09390d4602282910e0a08a46da889085231a94237804505220d441ae88dd11aa277c2c78ed686bb17dc46b823113d90d4616588550462211a148c0450d4a003438285d50452321c6728cab05120a4437a886b20ce425421588ae842f21446da888c842711ec08f906d06ae0d7412a873c832725bc6da89a2801b011c02286531ee20bec0c9815f090638e42bb85f10c5e196c50281b105662d9c0458465158a0d640068e0b04262d5a0c9c38d10a223242fb88c680c30ea469b8c86808b011c0228217032601841a1c3f31d0e135a030c7f70c6a0b3c0304193808e011410b8a3703260d0c814862108fa360c17285930b6a0d422c9c47d08721f2c26f838f0c2e179c81a4485a0ee322a1b4cd130255064e1a18653118e11e41708d550cfe0a240c98866868712142c9847d1f5e237423d847311ae389c6c18391077222d404a88bf06d216d474186d30cfa343c6798dbe820f11f42ea8cc91f3a041c713834304da185a1a8c47b1a2d085e1a88045008e085c2e382e10fee230482287010d623fd4117888d05ae21ea234d04508d2298c37b830f0202343c36d83f4842f011451b804506a2011c2d1846f0cae10d43108d1720ba16d411390290fde1b4410b821b0fd9195e3fb88c1208a1bd46958d27118d11a604a90450b821bdc22486c918f10d4602280470d6611a432b83f309260f3c3148125090211941a88f5b061e0404340809518f239640954681878e3a543ab83ee8caf0f1c74a87dd07dd11a602380450d6611a47d785930c33025423c8435208a298c37b81010cfa1b246878dbf0892112c63c830f07ea16d431d88dc8b273ebc40044699f5e0fe6113882884f302543ef902a808b011c234827900890e2e1c588bc84f3055c0c187db0e3609e4811898b117a23541c5c8b3062b0b8438e42798fb61c6c4c588c6808b11a402386190b8e0c5413c838b008a0fe21c5c2e10bda11bc1c588951fea1aa43578d2b1a8638b424d88bd085637bc459438b85c211bc6aa8d1720ba3bd414485b5085608a444488912002331a022c2fb1aaa19fc022431584f20b942ea84350bda0e2c14482910b2621bc3b0876304523724435842b10c634bc29083c3083617cc1a28b65062a17f443245938baa10d472785930452235410b821b1105164e17286211a4e3bd4695842b0b26086c32b8217200221da32bcdf5115d0e2e2f6846f05fa35546c886a90d5e04046958d431a8e38b432a849d08a622f42b28391017e0e2a13cc279119e1d946aa4279886a17544678d5504f208a410d88cb042e21f22e3c3c70b8d02e605c80208c33186446082e10bda22343298ff516ca1aa435788b71a56350c05f86551e8a15942158c951155186616688c705c211e44608d270cfe3bd43a3842b1a8612741ca88b710ce37bc455446988d21864312c1571469186e1e79049196d186602384859f5e2322234c0471f5e121423445c787e6135e166859507df0fcc2e68481079e124c092862916b6192c1678cb50aa20fba242c8c907e6) (ReplayFast.packedGroup 6 0x8d41a8805d1a9a236a1bac37510b50d4611a8acd10b5085e25487d28327064c1bd88d1042e0d421cbc24f04aa0a121bdc6e306f5020e1e7808286f7064c1bd839687bb38dc33d437b86f60b1c6e68882872f064c1bd82c711090e2e77388011c060ee408288be86f708d408f800d1ab2229211ac00d114d03c61cb80f08327064c371821790fa003416a889e8327085c43e82171106064c0068875110a211c43981591a3e207c11a805c8327220c4408885032621ca10bc2c7042e096e006889e84b311ec6c54217858e085c006884b001a22944518887114e11ec31085ed05d638543a08d0f0f9a18f444e84670fe21c6c2a188a0842f0b1c00688a5110e229c0c9c47b0b720bac68a417b86da40ea0bac58d1781011e79887a2802710bc1bd400d84360034009887d07ba1c04358825a801b05ec023800d05ca0f7438086b102e905ee0098047001a0a4c6aa82cf119d003600682cf008e004c17d813702be3ed408f88cf07ba1bd41558cab1d461ffa006c2cf001905d614982fc801b0b2c0098047001a0bec14982a702ea04940bd82db032618bc08c82168327225c46e872711a105ee00982fd185e1abc17b8d4307ba23420bac85310b21c9c42440ef9d3a404c3254013802603bc31a821b168903be167801384b203bc0094063885216dc24440138806018c009825910b223540c186650715004e12c82e500c6011c009800d0b4a10a420185e902ea225442c8183052622f42458e2d0a061d243588dc110de086c5a2817b0d3e064c459440384b2011c009800d0162169212cc40304b1096e6bd804680c7089c03187fe84b3018c11388dd0ffe21640f6c157057d078e2a2878104ed018e0f180470b6e10a403141e3802600342d2417583c618d40238013001a16942148475020616ec14b8259047a096c0ba8243021a3b0c7718b21059e19145a281ed1979078e0238013001a169408185bb052e090c08682fb0bbe0a9c590409f8c5229ec3228ab503c6027c547401388d2004c167904e88d3011c149801305f60034234445f88be1ada051c43108fa00ec051879d099111a6218847d094a2dcc6e180f50c6a0f3c24681250c520b341678465054e35945a2866b011a1afa033c39500cd112623b890288870a1c4ba440f83d61cb2189c4d10625100e69a8046821718bc08543f983ea28b21f1c0230f850cb60fb832c84cf099c7e843e189a619d21efc05d12290f7637f8046801b17ec006438f8ae615bc2bb801d09990e3623b867286e311dc7d5436f8be617f21aec197148100de01b871686af10ac75a435589d60f8a193c4e321650b861c98ee8850f17ec4ad427788f6110a009c013146906be23d827910a903be023829304ed020e04186368027011c14980ef002623740d7885904ef0b9c14341af81de055c51b40ef8026011c52680ef008e34d442d40ef808e055c52683548027004c317847d05f609dc07a40638c021b1c3944013844e0d5c8138e0308fa10c424683cf02ae052c1dd80e700c606bc165855f00262d1407687368027018c23e8431035e0b2c2af801301de047c193898f1fca0b82077c4d912a5004e03182cb1c060e44009811f064e22142a182e080c7011c2fd847d034e01ac031858111aa03bc7c98c66842737f46e540639c060e44031889110aa084c46b4063808e004c19388971f7a22fc45a8fa900c61cd2009c01310b50d5e23e82fb06ae0af40ae435782ae011c69a870480c711f4218839d0c0d011e023800d00c616921a7c0b312d9018e1138062865311f415e41938ada1d147164063832600343fe862500c5064e03182fb01ea064a143c287041e277a136c26d04de3322193c47b023e0b9c1ab86210b6a33240808cd885c311ec04c867320750a4601d8f3f04010986092862f05ee25ec1e39056845b1bdc82f406380c6003410d82cf1101018e006806311b60b94466846f05f6236431086ed043622041658c7e80c7018c17d826102be08b2130c2dd0436003417d82f711020b2c63f8239854e30ba116c22d001a215c1b887fc845b11bc00688570e42047c643886d0d1232ac33e86f50262126c24e842b01220e4480588b0842f082c5e94193801a1c92031c00d119901162e68192808317c40d085c500c5004e078884e801b011c022800d002601020cdc11f094d004e00982fb01ea394c428864d0805018e69d8e3880270bec07a88c900c6066c17d84391b7a115422980f5205a42740098e7f0aca15bc2b98217045a0c9c274422d823e22ac2d888b6842f1ddc69e406383360bec07a8063042e08844c142179f3e0a24672419b85f603d442840638a46182446440618c6216fc2664041801a018423e804505f6018c0cd821719fa3d9c2e683f31eb6198c020815d0f5600fc15280e9001e0c7472b86790966389210bc22d042e08e46da89aa8473321c34887491a4e235a116c217045a321c34887491b6a35c44d7422d9b9a0f7210bc47d079e123417d85f12136328c1c78e030cc605741dd80e719f606c417d8dbb020239e433c820105b1066e03081070019018e022870480c3011c329400d801a01840cd8062832710d46d084811ac6064c1f9419b9eb60c2421a85cd1b4212046b183f3059a16540c9c5510c521722031c00d00c20114023806280fb091c5b64063842e0bec16b907f1b3a01f4116894c80c3))))) (q (q (q (ReplayFast.packedGroup 6 0x17e468e82fd0fee18a4225843f088e1aac35686c90b6a3e74804864a81630f7c04b87e70cca055c51a85eb0162243c49b85631b3624aa058c66502ae28d425583ff092a02c41bd84dc8163055c51a80b08957055c6e18413024611fc2558a35024a18a43a88fe30bc214d432543ff921a24744948949126a0a5c6c643df858a0ffa1c5c2fb07be16dc214847719be1cbc39c8d2b0dca0f6c70b838a87ff20cc0c9c2cb09c9025e30c8193058e033c0c983ff014e18ec32982c908fa10c470185fd077e20bc2a48097156a412419387ca8bfb033c05385fd0c6d194e164884087ff18641ff434391260d0c75888b087ff0ffc41f463b858a064a1ffc19305920ffa304c5a51d8622521ffc6191086064c02e84710c12210431085b707fd18260c98609108216dc34e81591055182623882fb019e0b4405388410c4216dc31d87390dca1bac30482d3103d182604b86088c6f157c13a8ab48c33164c0c944dd80c624741ef84711de21372304c54915722ad461e80aa863309d43044193844e228c11380cf092a229c419806308f2025416682cb114a21d4053827914d622840ae8319032518262af850e8baf175c3e54607801a4142300c00d108117f604b882e8bf30a5c1738ca70f2d17de4a2800d139d173e498800d137d170e4b4800d11e517062f884390c1209bc30e426d84da335a2d8c49500c5168e77185df112a3f0c2b481031641165616880628b271254162806288f700344214437801a20e21dac2f90585096653486be832717ec23d84c9085216dc453819304b21c0c28182db0e721b3c37283db061e0c4444c83bf086e0d141da841d1136321408881570fe1163e4b0800d11d515f640c800d100515ae4af800d11cd0ffe1ff863a81e3229c452889b01e2229c4528899113a3b1444d4569851e22522b3d05518fd158e147890e8abb27044db837513790cee19d8323113515465a78b6b04ae2d1a29dc543114914ae4e185df021a2c8228ccdcd109504b609683688347068c40b43758ad61ba21b6c6c91a1e406a1b4c54306e90c662b187f1012a11ec31082cb10ea0c641b683688a2f018c41940b1801a02c441c450788ee345a27ac00d1006201c1738e4289e70034420884310560b9c72182cb10611396006821b105d13763758910899316941ef44bd801a1f9a21dc4b3097a1582189c0250625012e03d804b087600d41a244a9886a171430a44a789c63bda251c1d903ad100e21584a280a313dc201404d809a01420c0c18102fe12d4775449b805e221a1f1c00d10790cce27984d30a120ccc7b441ad89a606b450783e289170f3c3df44699222246c1ef8ccf122508a611484688913171466942238446089c1108804844723dc11188088907124c38844699022089c48c4023804619bc1f140a589ca029219ec4270679119e2f68fac88070e0c6504229845608a440443dd8732383c68c43b7993a1fa21c6c0af016a20321c5c8e7062223aa1bdc91b0b6e0f7a1bac477149d0dc62a1896884eb09d447f8549128509d62a18547168909ce49c893c84b709d413983f683c72b840f48aec832717a43108ed2826b282c0ed84dc82670fac65a406d83ce2612031c06d00c604cc0c982c9119e11ec2a4809f8c42027c31e4131896e42a204fc4f50e5d01de08487a280db096c031c1330326027c164806300da373444a406d80ee07640368ee707960174086855f035e040c59e406d83b2029c85a813100ba0434081806c826327c421c848d03b211f410984a914f62a841228a9909b20adc824870e80ef047c0988077112904c61b881d91dce029c85a81d9042628d453d83031542094c26c83271571018e164806280db076485a81e280c70764098805d021a018c036855f026a2e0c0d7c5470a92235209ac15b026901b60ec83cb014e42d452f8103112a212431081591e923c2473787c9015a1cbc444885d1115018e02e8475021a07642ef81af06ea157c03188950ece224c3b488491122262431085e90b6e10a412c8099206e2e6475682db156622242818507111638fc05383b700da217a031c1d90abe11d4081834300c6151c59d43758bbe043402e8e6f06a2225444988890a763774375437180ba177c086835182062d041a1c5bd1d2e2362031c8d500c6234a0d7c15910922164686885682f7212476e8858826b056442c81af0fd104c677390b5146a380c0ac839110b211ec2a4836d02f5027e0998193013e047c23c809907ba04c204fc193026a027a10bc5470a92273209ac1d9001a212c4438135021a00bc10b8cfd05b1085e00681d902ae1fc404981e3814e297a09ac3430269027e0c98133001a212c45188870bd2027c676889c813f04d473581d9086219ac0ab800d0fe2024c21883cf08fe12340ec81250c52175c053809f1142151c55a8cb50ab9027e21886290bae0f3c23f848d1b8a2dcc04f87ca826b076416c4133832604d4468823502660b2446e4133846a026444b811f08f6078c02e8a8b0265078e11a83510872225c0ec847d03c616d47ce8f2d1bfa085a1a8c2350592236c44b823511ba16e40f185df151604345a041e39dce0e2c40081e311ad04ce2de835102650db62a4838c86a31a1439d8fca826b225c0c988d1046a0dd446e835106f60174081847b10b6425c1c880990a920dc41b6813486f7347c0ac885a86a3) (q (ReplayFast.packedGroup 6 0x2b5a057c09507be00d437180af102a202440382930bf63ecc16e80b30af902be0578228817717ec153890520aa00bc29540af87be0b6401a85fb205a02ec06480cb015e0354482891d122617ac08a85b907320ba406d8911085e0c8c2228eb281b70efc04085df15b5035614982e307ba173c72189068197089c47240bb806a18bc15f8e5505ee049415e870b0bea25ec250838f0a36088a059c2f70471025604a80b303b2029c3f381d905920c6204ac0b30176025440440bb816602ec119891881770254059c0bb006a40b40658d0105923f14409892f128a15941cc80b301e1032e01a80bb205a00740ec83df05b2032c117891b0f22172a065d02d003a1d342e58812817717ec01a902d03b20f7c05d8f1d05e60b24064821d10062054857838d0a920ba4568832715a902ee01a821b205a07641ef82d91012244c23f8dc5042e0d4c2f580b3057a244471488e5085e0c8c08a82e9088902c61888471052d025e28283a518a2316a04ac231045e204203dcb7906ca2e0a034c83f108220e441b866d1069017e21885d90bad00d606a884301aa02540348097006a017c05880bb0d3628d467e805d01b6037c0658097006a025402f80b101761a6c67e80db146a0174188829f05a201ec2af827518ad037e51a805d0d3633f440a88f3077624c42f681150679036e1c8880b125224941dd862106d2208449040cb81960eec0ab890b1d8a241a065c157100d02ee058805f00d200d4164815b102a200c4088477019502c602f8097006a0f2c3f3405f819e025401a82c9016220d402f883101b620f42a1815700ba117c05182c70175036e01a80b1012a20d4034882b01be20dc5b980da81bf3acc36986c902220b1c41740db806a017c4188095106a02c40ab805c8177157c31b80d11491025606d80bb012a00d421e8495059216541bd40db817600d421e87e68197150c0d140bb81aa02c43108095006a20f41d683690a861cbc6358837076635e462f40b18ca600d204ac035012e39bc18184e880d3025c01a843902b2424c51a805d00d2025421e81830e36237445a88bf06ea235a04ac0b100d200d40ac8097146a017484b8391087202ec06d8a330196017c40088b5112e235c04a85bd0a863ac206dc0bb016201a401a809702b228d402e90970722032c06d8801116a3f6c45f8897012a109c2de8eae81b701a401a82d1110a087440040cb812e10e401a80692126237205dc0b100d200d404b8159146a017421c9093066239bc4008095058e0b144ea810d019502c6421806980be00d40ac8a35021a017c0588183003a00d421e809702b2328c22b8455146a425c21c82c71e9234fc6b082f101b6037c37d897b0176052402182a300d103c67918110816302c406ac49500be018a065c0a70abe207c0d78a5a816300d402f809702b228d421c80b121260174420883102ae20d2058c7e7006a0b1c01a809702b239bc19884392126029c18c881e80f73a74685861680bf0b1401ac13d006a0b342d84035827a0034453813d092a00d4031404b9a16404c2d44035827a003404b803500962294425812d1141012e00684391b7a03d4229804b078a0c54452884b11322274310811f18f6109c1e680d50d12032c2b2848706420e1c44d404b801a212c0cd87f0806b04f400680350096060c33280f11141012e09e800d0fe20b2c05380b0806b04f423c800d012e10e438d8107006a22643b5876d113a1fc41888427012a0e9c02585231cc20a842da85d30c3a3abc44d83b906dd012e44c87f1074e2274213831100f6218402f8dd911360ee4512831b148500d604b81070e3610e41df84e90a420a8413787c51b42106c1a2834d006a1d7c025831f0b3e324c560413d908620cc04b813d09363d9c1dd84390fb611fc6de814b0892137417283a11a311376145883087430b9471b83a088930b3409e43a191de15ac38e88e8827b210c09e8832862b10e438d80f5078a13a429082a10f8a106c1a28f1b0ebe406209ec49b062a0e8426e84490776380c09e44dd81ea04f609e884087430b2c18a8841105620bc71b872f074111262248840862b025c24d86650e36060c26e893112520c544a144dd83061122255c10107e600ba224c837089220f224dc7e7044e20ca0abc47702ad085e1d38399124104f6418813d107102c643a855f042e143a04bc0970b2602c2223c00d1145025e058800d012e228a1f8c3d7001a126a1edc39306220f5c36e8b2b0aca342c809859e846b003444c40978162125403182cd092a02c403182c5012e08d40584097892a02c403182c5012e1254058806307b60fc400685a51c0628d423e825b078a0ffe07382cb10ea157c26c43f18c4211e480387390dca003437588990cca14621edc0b1071700344524097892a02c403182c5012d0dee2af80a70fda06bc85a8ab4812f02c400680970fe102c6058883e852f0c8c39141578622109c2de8ef107b502c605882c90162025c0ab8ee70fcd055e0ab80b1012e1f9c421843d071621020abc3df0162056451a8f491a7e3b8c0a440b187be025c0588157052e11fc0a5837b01ea20cc31a83e3059e08c45a2437b908620cc2f4860706f60b9c68e844b0d5a20c42dd883886f7238c4738d9b11d50a5e1ef80b105b21254279851682af200c40b8809100e0b9c2f484f5052e205423f83f10722) (ReplayFast.packedGroup 6 0x17404085df021a0d44448822b0fdd0206162805f80d200d402f8095013a02043ed816121360b6c00684790196025c44e409d812a01a401a805f0096003404e80a30ace0a9c05d40a388fe052c317800d0cc204341f882350622159c15380ef1635027604a847f00be01a400680350dc60b3c15e8567054e0264053815d14c90256034803500be012c16c808103da025484d82b30562426c16d862f1cfe10e42b884790166032c04b800d1139025e08f83f1025e126433d4095801a159c15380970cc2380c23e83c100d602547f4838a812f00341eb83f10a55017e1668069001a00d404b805f04da227202fc06900be111a04bc069012e047c040847900be012c006803507ae111c21c85f10b8215c428188a10a76027437d8899074a0c442138c5307761b0444d409d8ed61db428e815105b6144c3158527114208fc2bc81152006226a04bc08100be012c0348035012e028c136809d0b1d028e00689670c4a198204bc08100be012c034800d006a0f5c04b84390be215c405186fb013a25947be837118ad028e034800d0102199442540979396259c2fb866503061572040c04b00d20034450822b0fe1017e0258035010204dc04b866108fa028c311866300bd028e0258069012e198451a8e0308fa096c00683ff0096025c3308a351efe020204bc42907ae01a404081370bf6012c0068035014602bc31a847f05ae198c5a28529013202542a38899074a0c44282836b012e1b2c1dd86c3067502be0348081023e012c006838b0b6e228429d86390e721a0c81d8774814701a402582cd001a0e2c45084730fe102060258069001a0204330884b065200d2040c069001a0204425809d83da00d204ac00d11410206034804b001a02044b2857d059a11d413c85c281030b34034800d0eea012c01a81d9014e157c2ff82630215012e0588035015e025405180d5205a0074040804b016200d403480af012a40b402e810d013a0f1421e8893117622c408183da813b01a4057810d012a017402580b1006a028c06a8f1d205a1ebc4ac8103013902c604a8035087217c484d80db1c71027606485df1036110c1a78abc809700d403480af012a028c06a902d003a17ec0258081946a10c423e8ee70101012e2fd862f1e3a40b402e810d0bbe02741e2815b087a012c80b84110cb21594058811f0b4616dc06f81030dce2cbc1b08b2c81bf222c667888881630a1c4278ccf1099027621485fb021a02742d181b30fde0414445409d819217ec2ef810d050e0edc424810315790206040845f013a0c0c1808385096612dc26f879b03a6063c1638778812b01a400680b101ea227403480b1012a02bc01a902d001a111c84d82db109603b444d811f022a02d46fb814081630254034800d11463ebc01a409580d2003401a85fb0162025426440b1806a01a4057800d014621d42fd83d7021a0fc4317800d054e159c295847f1b8a15543258e9d16360c4444c40af858a028c034800d0ee9028e01a80b11a0202c4057803500d2037c051810705e603c402e85df021a236444982e90505041e08f8099205a03c402e86e70c12222c1708105111210f43f740f19f8a15bc67f84150c5e076424680f0814700d40588f1d0146215a06fc2c90161028e0348035016202bc67f82f31f8a104420a856f013218bc78e81d9205a0074246875d10920e14761805d08fa3b9c10980810146412406f40f19c0611f477382130102028c2cc80df82521cda058c035015e076416c847f057a38d4034800d114601a401a80af03b20b6404c80df023e003407686e7016103b6006888681bf11fc15e80cb801a212a057c2c5059a02ba058c095113902be01a8069013240b400680af023e11e4006889b016a0ba408a8bd1028102be81688a5109607b4228870b11361fc40568565073203c204ac47d057a03d2043c989188101a604382c9012a021c773815b07be00d43178069087217c41e5909b1cfe1a6c17f83bb0f2a3e7c30e85e319f2130a034cee700ba10f44188069107e20f474b86c5106901a6317843d1dce056c8169017082219642b28068810f025405780871ece0eec1c883df006a18bc73f856508fe052c0b08835107220dc1888e89084e11c405886d30a82143472f864a810f00d40438095015e11fc0a5852907be0a9c065891b120a415448c891101761414086802f1639032e05780870dc608c441e40bb859e1b8c23f80350c5e12341e78e03086219ac53c83bb01da1afa043c035205a02bc04a847f1ade36f42088d7d07be18bc205848d1bf206c42b98565078a3d9c07a864f02961b8c16782b3055e3b8c3a88359000a005c043854b0c9616d4780846909ba0792057c09507be00d4057902f106502ce24683cf1c0611f41e083bb0a720a4424b85e4815f07b4317902d078a380c05784390be239fc2b2882b022a18bc419883706a602d40da8e490d1a08841c986d7105a0e2441a40af907e02ec418882b05be390c4204095806a025405780cb0165036e18082ff0d36166c30e40cb858e340448040b38fce08a405780350c5e40b4059838d022a089c48d89130be2036a059c0350166032a06dc3531f9102ce7d7883e815f025405780b301ab18d416a8b4481670f7c01a80af1e3a17ec04a82c705e623f45a285b9051e02cc2af827518da310479b85de81672384816838d0192))) (q (q (ReplayFast.packedGroup 6 0x2be1748956814f20b4112883c813b0ba4201406f87522502028c62f00a201ba04bcdcd1109024e31c85b502020fd4187836c811b2d1c1238b4881170174787808b058a017400e808d02061c342dd885681170b24045408d803a2122045cd01058a0174212801d02f600744ea895d1c1225f2022cc0f16d90076040808b008a0a9c0a5801d092a0c32045cfaf011a022c24a801d001a01140b280810fe2229c4518cf7114a052c15382cf10ea024c0538a64811b022c24a801d001a01140b280810ed6229c04688a5095603bc51c408d808a003400e85250fe1022e022800d0102221a037c2f51e3219742bb84851f4201ba03ac1951c1901be185810a808b020400e804505e2426c037808b00ea0b24163821d00e1022e040801d008a0bc484d806f0592236404e82c7110101d6040801d008a0bc484d806f043a0b1c439406f859201ba038c727110501be3ff87ef00a71c9c3fe40458592014c022806f11ba1c9c46d406f808a014c04085ed00de23642b488d9085a1bfc37c86f11ba21bdc33e86f51a561a8423782eb1c5e19542258db3041e0a02037c01d0a4a33dc3fe40538592014c00e87ff058e08744414053808a014c239806f058e01c404e888480e30bc403882eb01962dc43cc870306060a342da83b080e3007404980a708d501be00e80ba80a70bc400e880100a61fec6e482eb0856032c3cc87f30e060a246ed4053803a20042378543015d011600e80810fde225c2928894803b01143438045003a003403780531146353444e80710166098439388a480e30074006889b024a01bc02988a31a9a22742f5808102960114317849308de025c1cf889919e23bbc21988a50b6a120455d8f2d011a042a037c081003a03b2029cfaf008900760408045003a014617a909b02aa38fc164862f0c9e118c7318f19029e35441548ee30bea02dc7a98f2b1e6a3eec29f81c0803b014c040804505ea426c0aa8e3f059218bc249846f092a049403a8d6d15f233a44bd85650826105c20e801d00de1b5404580df01720c5c0388603068e13dc028857f194a042a06fc8d311aa3edc80e40b98172037c14785eb19e2025c45940df86ae22c205cc8bd117622a42dc844c80df0ea406f40538102011417a909b06f2118a022c0b900a601bc040800d114e17b4175804511461bfc37a86f71a5619f432882cf089640ec43a4045801a1db43b58887008a12ac44e870d0cd216d42ed8898817302e4029846f001a229c45286210bda0bac6e48e7b0196422c1fe87430e8e337c31e86a31a860e5c82f8363025502e604080ed00a7056c040806f02aa02e4164805311ba22fc08b88db085a411c6738fce822f05541788305058e0a8c442821910e1014e0aa808101720b240298bc7117a33dc45d405382aa34fc20b841305e233a404080b909260c1416382a31fda045c029856d05d631340448ba4822f2194175835c81730ef4090841d022e02e2090c0bf024604820adc081112e2be45e3888a80df003403788a1046e229a04bc3af0a0a1812037c2f1058e2be42c0815b11ae025c03788b882b716040ad821f1109056e1758efe82b3067419940f183d603c20abc081198500de040803682a3003426e414ba0c2159a0a4c08100c504f60408326825f01742c7412d8bde12a208cc5ef0911044604082d88033020400c4107810232e2024c1a5009104160408aac81eb18cc2df40f18e9e103a077c3c707dd037e1ca88b88177235c3fd8097080e39ea04bc2eb11ad0206166808081070b9c05d40818106003404088408107020416288a48103020c040809681070b14040808281b723d4006896a8103036c040847b0102036c16288a681b70b2c272846d05960b1443a8549149e0bac06540d594ba26ea065c72f08121ce2064c963001a23b205dc6a9080232ac6958441087e3e6a059c3e3114102c60af8b70815f0cac5274099801a025e01a883a8103064c1628080812b11b43cf40818102025404b80b1114a20cc425811f013222840578f0d1139026608f82cb10ea151404c83a9208502be2f885d5086a068466b87cf1a0a097405740b19f5e0252057c3f506120c740048da8812b02543ba4097858a020416282cb10ea025441980970baa22747d78f0f1095025e730821f1141025616280950bee025c04a8600812f18bc0578095006a0b144e4891d1b5a25a204ac097012a20fa051c03502bd025e05181250c5e0bdc04b40a3858a028c04a803502be3ed441540a381460254162803500d618bc47280af85ee049404bc119012d028e0518095058a00d40b28809204a1bd46558d41057e2392051c095058a00d448b409d88c21f5204ac00d012a0b14451409785ee07642ff81a8812b017c1628083801a020601a889e80d704dc84f400180022e0a034c1dd1811017e26b902480972a840f58c40806b017c01a8d0100be0b24041804b11a6236402f8543058e020402f806b1dce00d4034808300ba10f40ad888119fe026420884ad07220d0a041c06900be01ac0408ee70bbe017408685a300be3b9c02e815b1e2101ae02f82c9006a017c025848d012a0f3c7018a35086211f41818301010218bc041865b0cba106c2fa87930f4a025c1d9838306fa3fe403581a70f36119416382bb15e9025e3ce83cf07920d6423280f91e56263464f834b0bb9025602f804b00d2) (ReplayFast.packedGroup 6 0x9440b7415d9062225444b801d1e65039e073815d06060b1c02d81e9170505761818b50826b0204163805b026a0c0c0ae8376826b0b1c02d808101ce04d20b7c16f176505766a781e281cf021c158830503360b1c07341358e6e353c09a400b80160572030c00b00c1004600580108083002c02041b380161c7a0d3c00b1ab506860058384833f002c6834199801636a20bbc00b0b91050e005863e824f002c093412d801615ea065c00b1b0d031e0058630803f002c00f40b9858e0682053c24300c5023e146819e808f26c44d989b9073a2712021c1b3008e10d40214047838204b4043811103f6020402340438016070427181b3010200242e280430a6202e42664043825a021c08881fb0332010a02ac3cf07ce3812021c65f010e06cc0e085c509c60f3c096811103f607dc0ff80811fce156429a80c71f1e113c02187a3010200d40d38165011d010e01a87a3056e02040d38155014e14fc02a8043011f05dc7b2404381ba010a02acc8b1ec9010e0408009006a010c56c808f083a054c05f805501c20cbc6a98f5d019623e2047c00b0842120c0a1808e814f187420f8c8502a6037465d80a6834f057c7af40c7810e04b408881fb0f460adc0e081b3079e0f9c7028493034d02360e580c70119072e5738ae9048a2b820e0c12d010e04440fd8972836704b4043811103f602044b987a3035f138c7ef412d810204b40864133892218b4159861a825b002c0e08435035e021c08881fb03ee02040048617025a129c30e84191ab631d429881b302650706043811103f602046b38fdd18ea1f4a0d9c2b3036606d6617820517e906ce0d88245185608245f641af9ace06ba0d8cb9f04122f020d7c00b010231d426d8087022207ec0fb80091fce18c40d782c308ae04943e98f2f20b618340d3c087006a057c0d341af810231d4043811103f60acc0d7413381020064099905a835f02043e98f2f20b618341f5861b143a28341228a18822f2dbc08b8b50834f021c08881fb140e2dbc5a8861b048a0adc5b641a598162c3c1ec8bfa834728440ee89f0834342b402d41779c7e0abc07f41738016142c683410381021e74163810281e3077c0b9824701e105ce0f58a82810f0b1c043805b059206ba076c2c701da016a075c74b01d6091c0bb417182e605c4606824f187d05c60b98255048e309a075ca9503ba2fa2043c0eb02e2021c6bc8081058e0c0c0d08c4103462cf478186b918da12dc1248c751851068e04082c700b609541238c6d18521f8c15a80691569068616482c7035e016a0bbca6f161505ce59d8b1304922c7a0b8c2c70102016c10f8890821329c40f38a94810f35e408480811122021c16380810592262409cc2c700b62efc0ed8c09056a0ac458a827b1895021e0848d790102224409c82c701020b24043413982120b1c04082c9112226246bc8303170504266bc8139021205be04082c700b613646a787a3056a16cc1288134827335e4163805b06060004163808100b635e426c8d4f06060ad409c41099af20b1c02d8a1317660ad4084416d8606299a09ccb1516a2092c51840c394e2030c57e410994aa0fe40f38a1a8187091c13540bd86060dda036c0c3154a01b454f824d14e5006e0f08bb28013006c004876a8143155402d407796a22db41268b88803700343ac4017880a04e2004c2c9003605b40b780090f66005c1819052802f006c00487b302da05bc05e400980360a7416381cb00ee00240b6805b02e20482004c009002e028203bc16d058e016c0b880d480370b1c02d84cb02e205b425d817302ee006c03b87330342068c12682a30bba2a3203bc1770996002400b84bb00ee0a8c2ee86f3021101de00d8177058e002400b83050142072a00dc16d003600240b982ff00ed068e0b6816f039a0b1c02d84cb098e05c400484bb02e61cdc39982590ab6091413e82490a4617745c841a182e205b40b7817314ea1ccc13f8b8b03ba29b20bbc2c700b605b40b78173034606940bb81a106061f420d2c1a3006a1ee43da878d003a1e8419b87270f76426c3db41a3806a0b1c02d81a304321ed417982f10f1a1eec19b87a0834708643dc4109858e016c0b8816d003600240b98b11173a093c0848134834305b40b7817302ee0a345d48373171904fe35486af1956350c841813e833b2fd40ef8c4083270aac4cb4183932a0034484400b80160b240c9400b83260b1c79c82c70016131425c85610306066e16384d900b5064e3b6800d0eb5060e040818682f70b7c7254097885a0d9c812408381060b9c17e4071a0f22d4202dc071105e003443a805b0592220c680801d110a37344234071806a21f202dc18302f620bc0388097001a220c16985df00b62e22038c07110f9060e0388635168a21f2038c17b105e003443a801d1102060c4a882c900e1060e4178dad110105ee417800d058a21d204bc09702f621d477387ec812f025c423817b159a21d20bdc00d105d025e417817b012e2d120bdc22710ea0bcc7e28431019e11f425281371b263ae20aec17103a9056e0fa8ed882ab0074031414f93d22822095c8792075048e48f82ef11c904865a881db16cd039e07380850a79045e1298b8880cf1884033410398ee075a076c1eb14d503ae6bc8b8281bf10ac41a40cb875223ea05dc0eb01e60e0406640b98be60f4205bc01d0fcd)) (q (ReplayFast.packedGroup 6 0x183c7b080bf00522cdc2c68b3e817f05d45dd40298052092c5f68a99184601fc33783e080ab00443228016808f0abc01a826101ce0594057849300860204093864509c603f40d782b71962054c7d7860f01c2037405f805501160d2462e8581008d049e00f81d303c6004409d8205173e049c58740e7815e007c02181e30022039c08a412784ae302a073c0fd056e0abc0a640af803e010c0f18011010200d4130815f00e22bc45a88257171219142718cb10c1e02ba062c5511f162bba04cc20516cd01ce04c8073001a2e544a5407391be004c47b403f8c8a02047ee401f808602040048261021a0a9c1528435003e191409c81ed1eb6069c01f8e570c29007e0408043021a0984153843500e61e94004801f08ae03e409387ad00620312039cd6704bd007e130808100860a9408683cf0f4a00d400f80e702be124c03981d303c600447f381950efe3d840ae80df81be0d7c1268bed042a2f32073c1e30022031403b40df9856093463740c584c2020402182a5054e1e940f1860f039e3f9c0ca401f8102043413083cf03c6004401a801f02ca281c03b807389c60fac65b401f8102010c13082a5054e150401a8073003e057c7d7815501bd007e0f1801100ee02040218261054a1e743d280090062007c07b81bd021a0a9c21a84e30c160fac06281330926039a023c04718c104ce130808100860a9c305843502660be2062c1d30102002416180c708ba13ec06240438022075c021415d973e2f0410a8b9282a3123c1bf4141943228341268a20827f091461b409d97f23b3c6014017802e2e9c04e8c2c8277313c5da8257165104de008811595be2d42057c2af09c63d842c18fd5011502b65dc8b310496307204ec257162d026601a894f00262602023c047001a09aa049c9fd13ea092c500408393fe27dc1258a0280df01c4008405f97da0934605401380220a2c02f8083002611ea02fc01300220a2c08a800d006a119c49f405197c62e4c1268bcc8027004c0068011006a014402f893b1f66075c49e405f8026075c7ff805100220a2c16f800d05f617dc23682fd0d1e1abc09f842b1a8602b4493849d00de1f8436f4051810218bc00980110516045416f800d001200d4671844103ae014449e900502f616d42de8933086a09cc1368ce080a30b7c008828b022a0bf43578d430d521a846718441001a020400480350d1e127421183fb050a08f402880930f81014616f8011051634cc21b40138132004414582df00a234cc009405180220a2c04c808308f5004e028800d002620e4040816080a3004414580991ffe01440068083128d014602880991ffe0044145811505be04dc006868f05fa10ac3548cab209a02b449387e11585014604c8fff001a08c44a0401385f60442008c081006a00440c18011010200d448480631a02269c04380510026255a028c08100a1004e09b80350022020413082c913523f1467f89090aca15dc2f380af023e04544d080b502821a2434580130cfa1a8c4cf8277052a2094800897e8023017c1378081013a017c040826f120a017c040826f00220644411409d84f20542008c05f04ea007401a815f0021024e0208198802309d400e8151010209bc02f80111e1e264a008c275003a054402f826f0102064c09d8275003a054402f826f010200440498b94802304540048011013a2642049c05f010205841378999086a22441d4822d1a1e0ea42a18092827709d400e815100be09bc040899b02ba09f413d83f302020bb409d427d84ea00740a8805f04de02040c9427b84de017c0408993133609d4212801d1e7a054213ac27500bf0204418827b1a02098416480811126017c44a427b85920576040815c84f30074482427584de0204482426f81020034418426d855e06620a8c081109104a60a8883281eb03d4094426b84d624b41ce892284d70ebc1cf892084c7069c24540df9076037c420901f08da1bdc6878a4f1085076648b891f123a244c48880df0c420e6c24f404989a20ce402441739532297c1278ab881cf10d430d40b3816600d40b988d501ce235c46582c51122340439388d282e70f8c16488a081cf1934045c83d0166039c045817311ae0bb46e68c91027623546dc88d282e7039c00e885482630764098405b82e6016a005c00b00b50986163805a84bb076421d418183b2060212dc1d91c810966148805a84a70764657424383b21df211fc1d915ed08e60ec8a56846f0764555410583b2041211ac1d90fc908ce0ec87e28253076409440e581ca016a0cfc19f00b508be0ec872a84570764313422783b2428a112c1d906a9088e0ec84ec82af07640ab413d83b204f2055c1d9015508860ec8dfc843b0764760421983b2361210bc1d91e01084e0ec8fcc840307647f8408983b202220ffc1d9195907ee0ec8d6883f3076478141f783b2353a0fac1d919a107be0ec8cb283db153c02d41e583b231da0f1c1fb00b505f60be805a830f07640c341e183fe016a0edc1f900b5075e167805a83ab07d402d41d383ee016a0e5c1ef00b505fe0ec817e8383153402d419b83b2157a0b7c1d90ac102a60ec80a882db080402d41398aae016a09ac55300b504460ec811081cf00d4465402b858e016c073816d01ce0b2409a82c700b6284c040802b027104d609a82c700b6039c0b64135858e016c07381351426) (ReplayFast.packedGroup 6 0x2047b2804300e101360088081131a020c049804d0236108419f81510f1d013e02b81cd0032013c2d040578086015c01a8261056a0abc0144045808a2dba02bc0570a461454306851f00860064040800900b604342e283eb0286031c00582591b02017c0458a07170614e4703405f892214e473f405b8c1e010c008808d039606ec02d807d16dd016e571820315c9016600680131055015e28f808103ae32a2028c0510b16164459a8c21048e30ea028cc3900a2091c599858d1671014660f858d1849010e13080a2803f08441028aca8033098401a801f02be00640e98029813202c200fc019003e04d40408009005206840aa40298032007c09a80a10a8202040048261034200a401fc8410022417442140298102055401a891f123a245c236809e804f02041524023866e229200cc2af003e009c0f081e3003216640148023007e187c0214023804600a40f081e3003e070409a801900a2015c0e981b080af020400480110b2e166427e81b30b0a29ec34a8057037a3de202bc361176e3bf46948daa80a30064014801f03c6078430f80270b32010e53d8bb706c22ee2013c01903a6078c0d840238032074c0f18b9304062e7a00cc02903c60064281802700ae073c1308043199a17ec011801f0b0e0784008805102b23e8a02bc0270086008c00c8029003e161c0f080810022098402f8057054e065c26985fb032a13bc0d685090e121a4c7b4805a80af04d40e0800904c2016402b8de90316067c1538e8b08b2098a02fc08104c20a940214027804e010c01480310ee2019401181d30022080c02f40658046078c0288010804f009c01181e11f46004202dca27049a288a013c0190356033c01184d3003e161c0e98011004e3da411d8697001a19c404d807f00bd010e0f18023007f1f4c008402380b600fc014801f0c3e006426980a10b0e074c0f0808100ca008c2778e9f09fa17ec28487090d263da45448209154d008e00f806500b600fc014861f0032161c0e981e10022019c0c78c590b32134c0218bfb155231540de807f004e034c522823b001a008a033c20917f5019602d803f0102007c00c84d302ce02840e98011060e05e434c86a700ca13c438c8f6b0bf60ce474f8f2f0b56199c2978a3d17da3de412281bd17e9019601f81790d2e1aec02d8081003e00a430f801901420784008808f0bf63a7c2ef83d7031e00b41898065066a019a047c03f02f21a64353805b003e00a430f801909a6161c0f080110a1212bc2778339066a063c03280678b32010c0de8a4680cb00446158a4b048a06f4621405b807e00a430f801909a6074c0f0806500b6020400f80a11e5e16ac0f180190a06019c0e68261007e00a430f84d303a6078400880430b32023c5e98c3317ea310c18381790a5e05a2033c08100ce09841534067805200640f081d30c3e00fc03284d300b5019626987090d2605e47b48a7d04062a2202dc5fb003e161c04080090a1213bc0cf85c5021900fe0d58019807e016c00c801100ca09346344065807e016c6114019807e016c014801f03a60784008861f0032019c1228be700ca16641048c2080cf30c454d8bef06c230d42cc8c9880cb306c5498361182d006600c803f00b600a400f80a103a60204004826100ce0274032805900ae062c0cf85af084218441f285de80cb09840e9803f013a00640328411083e3c92032c03f003e02840408065032a3a7c27e8e3880cb09840e9803f00b6027400c801f01420204056806505f2065474f85010c2210840a28b7e815b007c09a81d30102002406384fd1ea2319a032c1d300ca09840e9803f013a00a400f80190142020416180f9032a3a7c28086111f190276249849108b2116c1da406780320274033818c813b104420c8fec80cf015c02c801f026a0284040806720b6177450f848a80cf12fc0c7405b803e020400484f9033e0f4c01481e30022098402d87d3028206fc7f686131999016e130801f0b3a00a40f080810022187c021860f037e0ab2021c09d027e307201fc029003e074c0f08011007e010c2cb805b0c3e019c04ec09d048a2a641b08c18813b30cc1b08aa080cf0204130860f054d016e06f8010808700fc01481e10022010c5e48a7f049a2f6c30f836117ad010e01f8029003e04d40e9801100860d841018be7049a0272021c1e1155d00fe01f801f0b3a2f6400f85970b3a074c630821517fd00fe5ee801f03a6080c1078bfd0b323002014c0af00523ebc0214029807e020400f80a100b6416c25f80af0bf6010c07f81c10b0e074c0f181e100220984033860f017e038405680cf00522e7c1048bc10b0a030401040e195fa2c3c52f8b3700fe009c0ac83e1160a1a5c7dc86711456034404d40bf81020552033c7a30021016e00f80af0102002401f85c5033e144413081e3014216d402184350032016c1528faf00ce169c2a080ad07860ef40aa8493002200d403881d901d2073c27f814505ba3052056c011006a059403840678aca166427d85750022020401a8155015a019c01a80bf127a141c49f40bf899e0eac1ca829b1019019e48f891d122e019c48940af83c609840088081008f0a9c3d140438022098401a815f03c601c201fc1e3002e004200fc047015e074c04082610216022c0aa822903c6007c008801709c6033c040815500aa010c0e981e1007e)))) (q (q (ReplayFast.packedGroup 6 0xd40af8015021a02a45784015802a0164419402d806a057c008802d07e6028408a402d806a057c21a8011010202ac5bc8f5b022200640058b8300ee0d946608a6a802b10d41eb803502be004404080150202028c0cb8063007a2d440558b791eb6044400c802d17060e8c1b287b0807b00d40af8081098200f407d8b6d015e085c00540af80222e241248b6f036e2d5c10590328147005404080a3030a362405740a3806a004404080b104d20a9405140b1806a057c0088081054a045a00ac3f3001a00d400a889e815f0a9430b40ad810207f401c8e1881570fb41f48f2d00ed015e02b8010814f192465a40a18222002a041c265191100fe0408155007e20ca02fc011001a029c02f80a10105026e0f2809a81530164017401d9066007444f40a58022278c15a814e8147057c0224039807213840c340a1823e04aa02fc91b00be270204fc28b051e246a04bc035001a004c47880c9012e170a04ec035122e003c48e4095806a271c00785f680eb05c40f580950239017e0068011006a017c03a896680e70624039409b8f3a128a02dc4d9004a016c04d8ab701120ac45288211154500960f581dd181200440018c6d004a00f415a8056804b07ac040822118ae000c636801103ba30240c3817f09c20ad46328c290492310402181b7149200945f0409b89b2016c55a858b0a5a0204008800304422ae455484d5060e02740cb809b030e138415a8aaf153213c40b582490b5a2a8437784b1038616ec35a83131451026e008803d01350276008822f01370ad40b940998186079c0f48a9d048a042204ac095152e091c54f409584aa093c548409382e206dc04a809317be082c6244095964a082c5814093849e2f2c1058c12811f0714115408d810e0442041c011006a258c4b388e5022604ba03ac7d7138d00a631482b1056a00a202ec5830cb614c406540579852093c59e405397da2c3c1278c0a80a30214054404d80a20134400405180a2086c3f8803500221fe402b87ff1a02014a02bc7e7001a0b243f8405184c212f43f8404d809a015c16487e70ffe00740284057809a02dc3f480130fe1013601a864d0292203a012c0d1043e0092025c0750096098406a8057060201d402680810592098409880831e5e097400484e7030e080411080c7011a3d0c02e81dd0349023600384571dbd020e1648057010201d4025826103360c0c06a81fb000639a2026c05700960c0c550808304c202340408187000e0b2409887bd0022012c120804c811b139c041c075009601fe06a826080eb14dc03a8261059205ba03ac0570606138c2738011056a1f4a02bc0570a6e0984164816f09c6139c00882b500ed015e02b804b0171015e040808700960984109803300ae42ac0798237077a3e0a02bc2c904c20204109800709ce04c40b7853305e2049476f404b810207f400c801103ee01d402582b5065a28ea025c075010200640fb81fd002225cc0438019059204c48538075010207dc0fe801100ae3f8427185330a62012c0528f8f08ae01fc1618301011901fe00c82c90262020403ec239048101d603e832d00e901f61818081003207dc0fe813680eb0bfc04382c9003204c48538239010207dc02b8fe109c614cc298804b1eca029416184571f1d01a6853826080cf094c00281f280970f0c69040498096048a012c0250091015e055801880a337343f4404b85f60b8c17280da8007019c088808700ca02040fc800300ae012c14482270066001411982230022148c0e881ef01d60a240dd81ff0b420144059406780ae012c1448081046600440fc864500ce07bc10c80ea80cf191c320864500ae012c040823303f207bc144801101d6019c15d8465142e091c4fd4067942a091c4fc406580ae012c0408233044e07e403282671fc204f414480050022128c075406580960204164814a80af015c02580810466004427581ef01e1017e48d801d138d015e15a804b010208cc0fc801103d6013654c824714bd012e02b8111000602041198223009a012c0db86410c8e017c15a805f05620194625820b17c1019603280f503d6279410589ea80cb07ac4f3405f80b607ac034405b951e077c55a405780960c0c04082330006013e53581eb1705012e04082330096000e02b82270066000c027822280af19140cd404f8c8a04f40ab825d00e9013622b804d0c8a04c4112404d809a0aec04082330e960c0c719404d810208cc092803502be0aec71940438386090a020c03502c900a615d80f48047192c240823e801f004413087271145002e02c803504c2227c130884b001602cc0148057008600640088b7f17061f5c2c4889d170e17142e68023001d00a61308832804700d444f85b501020024008846f0166212c45287d7113a1744096889b073e02d424e86bd0dea0ff47538094802b212c007c023114d002e005817d09d6076c1308043003202040048011001e01040868059005e2bb45298365063e2baa007c00b0086072c13082f9006a00a2005c0570086006402786110c1616a42d0804d001e005400580190b4216a40088e0b039e016c15a807080b705b40728eda80170f540038015001e0984040800901f604346c080f70b8a01042e88151019a384c00584fb1d25002e063800b0585013602b8019009e16842d4860b0c22010c0408f65009a073c27e878b0022) (q (ReplayFast.packedGroup 5 0x77c6364031809600f41304019803200e401882610606010a01ec0030b66298432140318022006401e8031007200fc07180708087000c090403f855e006401e80e301ae02040178ac5055a06f41ad403d8006020401e82af005e0ab40de81a8807b00640208039006201ba01cc0812041006600c80030102098402180d4806300c40408039054d00ee07180408073020400182610606010c09040318006020401882610546090c01d4031807a043c01880810072006465f87a5021a007407b84350be218542108341007d006604082a50006070c00c403d84e200f415180468033035400c40478102043400e802f05ee00b201ec271000602040138261007707dc06a403989220072012c0250122000c06a80250122000c00cc01902d900960488081006600a400c80250e0e00e416080e900f500e60488033005209840208081012200cc0148019004a1c1c03d4025812200cc0148003037200945e2820d15962d9c06e8261008100a6040821300b5009610181dd0372000c10381a915922d5c1308035028e058a00bc05303ba05ca001c00303ae000c13082b1005e020400881cb056a011c040800304c20ac401782a700060ac4130802f010200942ef83ed003207540a58c06800700e400b81570072000c01484d88073005c0124029802e0094014801701020ac401785e102b500a61e780390c8e014401d840d005100e608880178096005c01c8003017a00e40018017009e0204004801105920ad415882bb014a0264086808d079e04641f584350ba2142c0304017809e005c001802b00b2000c15a8085007901660018085060607d415a806e809f00e403284d9007202041648fe102b500f6008825b0f4500e601c82b5002200f405e806c807b00e415a8011007a02140fa403f839201e201eca3b0606031201cc02504c2020401c808f007e022401e403f8b42021a01ec02500720c0c130803f020a00f201fc03f004a00e418182b5056200447a380ed012500fe0818024807b09840f8804e80730204012826105920ad41588011060a023401c8075046a1684130879d03fd00e605681f0802f009400b803904c20ad4008803d0c2e08d403a403d804a005c04082610546060201cc2610102041c01c8ad2802f009415a82610022005c1fc84d8804b0ac40178081007a072c04d803d039602040338025007a0ad40088f4702e500f615a80110fa60204153402fa136007600a801d0b8e00fa00ec015010200d40aa801d005e0a2441d8839064a210a017c081021a00bc00a815502522c8a00ec015006a0072017c011005e020400a8155006a20ec41c884302520c9200ac0110102) (ReplayFast.packedGroup 4 0xc4119821d096e08e400180110482014a018c01f007900ae04081f6803f000401a801f1eda00da00fc0010222191404081fd0046000c0088055055e04ec01580d9003d00ae0008111010207f43228136802f000c00b80108003008c043804b0056016c05680008047008c01882610096016a018c041004600645358a2f01a20132011c069004500061308003010200040fe80428047000c040803502ca008c01881db03fa0002018c01101023d7c03882af004b00bc153402381021e7463840198022020400c8031004a008c019803b19820112019c011004600643d180330032000c5fa82af040a30ba019c011004600643d1800300662e7c1578a58806700441288003161e008c00c87a3055e08145944023804a0064001808103b607f40ce802503b602040e38003004600cc0ef8c048047004401281db010207f4119803904aa09240188b3d1852044415c80228067004401281db010207f4119803904aa092410e84b5096600c4001800903be16445878bed02220ae40418f4f02ee022a012c031003200940018081151e2a8401f8033038e080c54081b91f8e185c14c403f804a00645508011010229ec128824514be2a6407d898c8063000c018807f00620984019802880630984853803104c202040fe800301c6000201cc0031816))) (q (q (ReplayFast.packedGroup 3 0x1400981d7013900160008261000a00d4011800d000e01ac4b14007801a0004130800f000e075c2e140079b5a0016000800d04c2075c04a4001803e016c0008035000a001c0af801f0006020410090ac800f001400f8001022202040048011021a120407782bd02aa027c153800301021d2c5508bf50402006a002c001002e0abc01782b7003e0444314802300060204004802b0c9219140d189f301aa2e940538e1f0052139c1fb8005000e017433b8f1f0042017c024402b803e016a00bc01f0002044402d8645002d007e040801f005600c41198033006e00e40ef8056806f0204018821d096e01f2019c02b0102) (ReplayFast.packedGroup 2 0x9840408024800b000413080230032020401a8005002a17c40af84910c5e1964502800715e204343ce87a5086a382c7828b57084201cc01681db0175001e0008261006a00140af802f055e2db4008824f048e2e245b7800b004d001600081d700020984002883f0022001c47285c30b72025a003c00104c2)) (q (ReplayFast.packedGroup 1 0x6d2002c007000200141308003010200240a58bf5040e2b3c0a38b6e8013000400282610011001e000800504c2020400382a700130bdc00e40078002) (ReplayFast.packedGroup 0 0x413080030102001c002802f0296))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22912 : (runProg 6 (evenMask 217) (s22912,get4 s22912 0) p22912).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h94 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s22912 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4750 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1144 u88 88),(R Z6250 u16 16),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2221 43),Z7624,(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u65 Z221 65),(R (R Z4963 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u27 Z1381 27),(R (R Z6958 u64 64) u128 128),(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u109 Z2361 109),Z3455⟩,⟨⟨Z459,(R Z5099 u78 78),Z459,Z459⟩,⟨(R u94 Z1654 94),Z7209,(R u94 Z1654 94),(R u94 Z1654 94)⟩,(R u113 Z2617 113),Z3764⟩,⟨⟨Z931,Z5377,Z931,Z931⟩,⟨Z2029,(R Z7392 u16 16),Z2029,Z2029⟩,(R Z2837 u87 87),(R (R Z4112 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4811,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 (R u23 Z1206 23) 24),(R (R Z6712 u64 64) u128 128),(R u24 (R u23 Z1206 23) 24),(R u24 (R u23 Z1206 23) 24)⟩,⟨(R u107 Z2241 107),Z7724,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z294 u78 78),(R (R Z5017 u12 12) u76 76),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1454,(R (R Z7000 u64 64) u128 128),Z1454,Z1454⟩,Z2476,Z3572⟩,⟨⟨(R u109 Z657 109),(R Z5158 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1784,Z7255,Z1784,Z1784⟩,Z2671,Z3860⟩,⟨⟨(R u24 Z995 24),Z5633,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z2058,Z7434,Z2058,Z2058⟩,(R (R Z2888 u88 88) u128 128),Z4190⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1304 u91 91),(R (R Z6862 u64 64) u128 128),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u45 Z2301 45),(R (R Z7765 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u94 Z3191 94)⟩,⟨⟨Z341,(R (R Z5042 u12 12) u76 76),Z341,Z341⟩,⟨(R u93 Z1507 93),(R Z7062 u16 16),(R u93 Z1507 93),(R u93 Z1507 93)⟩,(R u113 Z2513 113),Z3653⟩,⟨⟨Z750,(R Z5187 u78 78),Z750,Z750⟩,⟨Z1873,(R (R Z7292 u64 64) u128 128),Z1873,Z1873⟩,Z2734,Z3882⟩,⟨⟨Z1025,Z5776,Z1025,Z1025⟩,⟨Z2093,(R (R Z7487 u64 64) u128 128),Z2093,Z2093⟩,Z2971,Z4468⟩⟩,⟨⟨⟨Z164,(R (R Z4942 u12 12) u76 76),Z164,Z164⟩,⟨Z1337,(R Z6917 u16 16),Z1337,Z1337⟩,⟨(R u109 Z2326 109),(R (R Z7841 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3263⟩,⟨⟨Z388,(R Z5058 u78 78),Z388,Z388⟩,⟨(R u27 Z1579 27),(R Z7173 u16 16),(R u27 Z1579 27),(R u27 Z1579 27)⟩,(R u113 Z2552 113),Z3710⟩,⟨⟨(R Z827 u78 78),Z5271,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u38 Z1956 38),(R Z7327 u16 16),(R u38 Z1956 38),(R u38 Z1956 38)⟩,(R Z2785 u102 102),(R (R Z4058 u12 12) u76 76)⟩,⟨⟨Z1101,Z5859,Z1101,Z1101⟩,⟨Z2180,(R (R Z7563 u64 64) u128 128),Z2180,Z2180⟩,Z2996,Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4758 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 (R u23 Z1152 23) 24),Z6300,(R u24 (R u23 Z1152 23) 24),(R u24 (R u23 Z1152 23) 24)⟩,⟨(R u43 Z2225 43),(R (R Z7629 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3080⟩,⟨⟨(R u65 Z232 65),(R (R Z4982 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,Z6964,Z1413,Z1413⟩,(R u45 (R u43 Z2394 43) 45),Z3462⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R Z5122 u78 78),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7217,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2650,Z3794⟩,⟨⟨(R u27 (R u23 Z941 23) 27),Z5441,(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z2044,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2044,Z2044⟩,Z2841,(R (R Z4120 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4897,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 (R u23 Z1210 23) 24),(R (R Z6730 u64 64) u128 128),(R u24 (R u23 Z1210 23) 24),(R u24 (R u23 Z1210 23) 24)⟩,⟨(R u43 Z2245 43),(R (R Z7729 u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z5022 u12 12) u76 76),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1463 u76 76) u91 91),(R (R Z7021 u64 64) u128 128),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,(R Z2484 u128 128),Z3614⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5163 u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u107 Z1819 107),(R (R Z7271 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2675,Z3864⟩,⟨⟨(R u24 Z1001 24),Z5645,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u38 Z2063 38),Z7445,(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R (R Z2892 u88 88) u128 128),Z4232⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4924 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1311,(R (R Z6880 u64 64) u128 128),Z1311,Z1311⟩,⟨(R u45 Z2310 45),Z7813,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u94 Z3204 94)⟩,⟨⟨(R Z350 u87 87),(R (R Z5046 u12 12) u76 76),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u94 (R u93 Z1549 93) 94),(R (R Z7094 u64 64) u128 128),(R u94 (R u93 Z1549 93) 94),(R u94 (R u93 Z1549 93) 94)⟩,(R u113 Z2518 113),Z3672⟩,⟨⟨Z767,(R Z5192 u78 78),Z767,Z767⟩,⟨Z1886,(R Z7297 u16 16),Z1886,Z1886⟩,(R u38 Z2754 38),Z3886⟩,⟨⟨Z1035,Z5781,Z1035,Z1035⟩,⟨(R Z2098 u102 102),Z7517,(R Z2098 u102 102),(R Z2098 u102 102)⟩,Z2978,Z4584⟩⟩,⟨⟨⟨Z173,(R (R Z4947 u12 12) u76 76),Z173,Z173⟩,⟨Z1343,(R Z6929 u16 16),Z1343,Z1343⟩,⟨(R u45 Z2330 45),(R (R Z7848 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3337⟩,⟨⟨Z397,(R Z5066 u78 78),Z397,Z397⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z7178 u16 16),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,(R u113 Z2556 113),Z3716⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5275,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u38 Z1965 38),(R Z7343 u16 16),(R u38 Z1965 38),(R u38 Z1965 38)⟩,(R u23 Z2796 23),(R (R Z4072 u12 12) u76 76)⟩,⟨⟨(R u24 Z1108 24),Z6052,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2199,Z7584,Z2199,Z2199⟩,(R u43 Z3005 43),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4764 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u23 Z1156 23) 24),(R (R Z6446 u64 64) u128 128),(R u24 (R u23 Z1156 23) 24),(R u24 (R u23 Z1156 23) 24)⟩,⟨(R u107 Z2229 107),(R (R Z7696 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3094⟩,⟨⟨Z247,(R (R Z4987 u12 12) u76 76),Z247,Z247⟩,⟨(R u27 Z1418 27),Z6982,(R u27 Z1418 27),(R u27 Z1418 27)⟩,(R u109 (R u107 Z2420 107) 109),Z3467⟩,⟨⟨(R Z510 u78 78),(R Z5148 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u38 Z1742 38),Z7238,(R u38 Z1742 38),(R u38 Z1742 38)⟩,Z2659,Z3829⟩,⟨⟨(R Z985 u87 87),Z5608,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2049,Z7409,Z2049,Z2049⟩,(R u24 Z2853 24),(R Z4150 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1216 24),Z6779,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u107 Z2269 107),Z7749,(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z309,(R (R Z5026 u12 12) u76 76),Z309,Z309⟩,⟨(R u94 (R u93 Z1494 93) 94),Z7031,(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u49 Z2505 49),Z3619⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z5176 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1837,(R (R Z7282 u64 64) u128 128),Z1837,Z1837⟩,(R u113 Z2708 113),Z3874⟩,⟨⟨(R u24 Z1007 24),Z5754,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z2069,Z7451,Z2069,Z2069⟩,(R u113 Z2928 113),Z4252⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4931 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1321,(R (R Z6900 u64 64) u128 128),Z1321,Z1321⟩,⟨(R u109 Z2314 109),Z7818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u24 Z365 24),(R (R Z5050 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u94 Z1556 94),Z7148,(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u49 Z2525 49),Z3680⟩,⟨⟨Z775,Z5209,Z775,Z775⟩,⟨Z1890,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1890,Z1890⟩,Z2771,Z4016⟩,⟨⟨(R Z1040 u88 88),Z5803,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7529,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2986,Z4616⟩⟩,⟨⟨⟨Z180,(R (R Z4951 u12 12) u76 76),Z180,Z180⟩,⟨Z1348,Z6935,Z1348,Z1348⟩,(R u45 (R u38 Z2334 38) 45),Z3378⟩,⟨⟨(R Z404 u88 88),(R Z5070 u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u93 Z1601 93),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2576 49),Z3735⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5299,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u38 Z1969 38),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,Z2816,(R (R Z4088 u12 12) u76 76)⟩,⟨⟨Z1127,(R (R Z6098 u64 64) u128 128),Z1127,Z1127⟩,⟨Z2203,Z7593,Z2203,Z2203⟩,(R u107 Z3031 107),(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4774,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 (R u23 Z1202 23) 24),(R (R Z6532 u64 64) u128 128),(R u24 (R u23 Z1202 23) 24),(R u24 (R u23 Z1202 23) 24)⟩,⟨(R u107 Z2236 107),(R (R Z7717 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u38 Z267 38),(R (R Z5012 u12 12) u76 76),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1428,(R (R Z6991 u64 64) u128 128),Z1428,Z1428⟩,(R Z2457 u16 16),Z3496⟩,⟨⟨(R u107 Z556 107),(R Z5153 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1778 u102 102),Z7249,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2666,Z3848⟩,⟨⟨(R u24 Z990 24),Z5615,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u38 Z2053 38),Z7415,(R u38 Z2053 38),(R u38 Z2053 38)⟩,Z2869,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1221 24),Z6796,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u107 Z2274 107),Z7759,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z330,(R (R Z5038 u12 12) u76 76),Z330,Z330⟩,⟨(R u94 (R u93 Z1499 93) 94),(R (R Z7036 u64 64) u128 128),(R u94 (R u93 Z1499 93) 94),(R u94 (R u93 Z1499 93) 94)⟩,(R u113 Z2509 113),Z3637⟩,⟨⟨(R Z746 u16 16),(R Z5183 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1853,Z7287,Z1853,Z1853⟩,(R u113 Z2718 113),Z3878⟩,⟨⟨Z1018,Z5769,Z1018,Z1018⟩,⟨Z2083,(R (R Z7478 u64 64) u128 128),Z2083,Z2083⟩,Z2959,Z4306⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4935 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1330 u30 30),Z6907,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 Z2320 109),(R (R Z7831 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3258 u128 128)⟩,⟨⟨Z381,(R (R Z5054 u12 12) u76 76),Z381,Z381⟩,⟨(R u94 (R Z1571 u78 78) 94),Z7152,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,(R u49 Z2532 49),Z3686⟩,⟨⟨Z813,Z5244,Z813,Z813⟩,⟨(R Z1939 u102 102),(R Z7321 u16 16),(R Z1939 u102 102),(R Z1939 u102 102)⟩,(R Z2781 u102 102),(R (R (R Z4050 u12 12) u76 76) u78 78)⟩,⟨⟨Z1095,Z5853,Z1095,Z1095⟩,⟨Z2175,(R (R Z7556 u64 64) u128 128),Z2175,Z2175⟩,Z2991,Z4692⟩⟩,⟨⟨⟨(R Z191 u76 76),(R (R Z4959 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1357,Z6944,Z1357,Z1357⟩,(R u45 (R u38 Z2338 38) 45),Z3418⟩,⟨⟨(R u65 Z437 65),(R Z5083 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1623 u87 87) u91 91),Z7198,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u113 Z2605 113),Z3760⟩,⟨⟨Z906,Z5306,Z906,Z906⟩,⟨Z2021,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2021,Z2021⟩,Z2827,(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u94 Z1138 94),Z6218,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u43 Z2212 43),Z7613,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3047 u91 91),(R (R Z4746 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4751 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 (R u23 Z1149 23) 24),(R Z6252 u16 16),(R u24 (R u23 Z1149 23) 24),(R u24 (R u23 Z1149 23) 24)⟩,⟨(R u43 Z2222 43),Z7625,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3076⟩,⟨⟨(R u65 Z225 65),(R (R Z4964 u12 12) u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u27 Z1382 27),Z6960,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R (R Z2381 u78 78) u102 102),Z3456⟩,⟨⟨Z478,(R Z5100 u78 78),Z478,Z478⟩,⟨(R u94 Z1663 94),Z7211,(R u94 Z1663 94),(R u94 Z1663 94)⟩,Z2628,Z3765⟩,⟨⟨Z932,Z5407,Z932,Z932⟩,⟨Z2032,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2032,Z2032⟩,(R Z2838 u87 87),(R (R Z4114 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4828,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 (R u23 Z1207 23) 24),Z6720,(R u24 (R u23 Z1207 23) 24),(R u24 (R u23 Z1207 23) 24)⟩,⟨Z2242,(R (R Z7726 u64 64) u128 128),Z2242,Z2242⟩,(R u109 Z3134 109)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z5018 u12 12) u76 76),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1457,(R (R Z7015 u64 64) u128 128),Z1457,Z1457⟩,Z2479,Z3575⟩,⟨⟨(R u109 Z659 109),(R Z5160 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1789 43),(R (R Z7256 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2672,Z3861⟩,⟨⟨(R u24 Z996 24),Z5638,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R u38 Z2060 38),Z7440,(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2889 u88 88),Z4216⟩⟩,⟨⟨⟨Z87,(R (R (R Z4920 u12 12) u76 76) u78 78),Z87,Z87⟩,⟨Z1307,Z6863,Z1307,Z1307⟩,⟨(R u45 Z2306 45),(R (R Z7767 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u94 Z3193 94)⟩,⟨⟨(R Z347 u87 87),(R (R Z5043 u12 12) u76 76),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u93 Z1518 93),(R Z7065 u16 16),(R u93 Z1518 93),(R u93 Z1518 93)⟩,(R u113 Z2515 113),Z3654⟩,⟨⟨Z755,(R Z5188 u78 78),Z755,Z755⟩,⟨Z1875,(R Z7293 u16 16),Z1875,Z1875⟩,(R u38 Z2748 38),Z3883⟩,⟨⟨Z1029,Z5777,Z1029,Z1029⟩,⟨Z2094,(R (R Z7488 u64 64) u128 128),Z2094,Z2094⟩,Z2973,Z4556⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4943 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u94 Z1338 94),(R Z6919 u16 16),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u109 Z2327 109),(R (R Z7842 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3324⟩,⟨⟨Z390,(R Z5060 u78 78),Z390,Z390⟩,⟨(R u23 Z1580 23),(R Z7174 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u113 Z2553 113),Z3712⟩,⟨⟨(R Z828 u76 76),Z5272,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u38 Z1959 38),(R Z7328 u16 16),(R u38 Z1959 38),(R u38 Z1959 38)⟩,(R Z2786 u102 102),(R (R Z4060 u12 12) u76 76)⟩,⟨⟨Z1102,Z6044,Z1102,Z1102⟩,⟨Z2195,(R (R Z7566 u64 64) u128 128),Z2195,Z2195⟩,Z2997,Z4720⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4759 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u23 Z1153 23) 24),Z6336,(R u24 (R u23 Z1153 23) 24),(R u24 (R u23 Z1153 23) 24)⟩,⟨(R u107 Z2226 107),(R (R Z7632 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3082⟩,⟨⟨(R u65 Z233 65),(R (R Z4984 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u27 Z1414 27),Z6967,(R u27 Z1414 27),(R u27 Z1414 27)⟩,(R u45 (R u43 Z2395 43) 45),Z3463⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z5123 u78 78),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7223,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2651,Z3799⟩,⟨⟨Z972,Z5495,Z972,Z972⟩,⟨Z2046,Z7398,Z2046,Z2046⟩,(R u24 Z2844 24),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 (R u23 Z1211 23) 24),(R (R Z6763 u64 64) u128 128),(R u24 (R u23 Z1211 23) 24),(R u24 (R u23 Z1211 23) 24)⟩,⟨(R u43 Z2247 43),(R (R Z7731 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z5023 u12 12) u76 76),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R (R Z1464 u76 76) u91 91),Z7024,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,(R Z2485 u128 128),Z3615⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z5164 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1827 107),Z7272,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2676,Z3866⟩,⟨⟨(R u24 Z1002 24),Z5648,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u38 Z2064 38),Z7448,(R u38 Z2064 38),(R u38 Z2064 38)⟩,Z2893,Z4240⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4927 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1315,(R (R Z6882 u64 64) u128 128),Z1315,Z1315⟩,⟨(R u45 Z2311 45),(R (R Z7814 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z351 u87 87),(R (R Z5047 u12 12) u76 76),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u94 (R u93 Z1550 93) 94),(R (R Z7106 u64 64) u128 128),(R u94 (R u93 Z1550 93) 94),(R u94 (R u93 Z1550 93) 94)⟩,(R u113 Z2519 113),Z3674⟩,⟨⟨Z772,Z5198,Z772,Z772⟩,⟨Z1887,(R Z7299 u16 16),Z1887,Z1887⟩,Z2762,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z1036 u88 88),Z5783,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2099 u102 102),Z7518,(R Z2099 u102 102),(R Z2099 u102 102)⟩,Z2983,Z4588⟩⟩,⟨⟨⟨Z174,(R (R Z4948 u12 12) u76 76),Z174,Z174⟩,⟨(R u94 Z1344 94),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7850 u64 64) u128 128),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3357⟩,⟨⟨(R Z400 u88 88),(R Z5067 u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z7181 u16 16),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2557 113),Z3718⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5276,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u38 Z1966 38),(R Z7351 u16 16),(R u38 Z1966 38),(R u38 Z1966 38)⟩,(R u23 Z2797 23),(R (R Z4082 u12 12) u76 76)⟩,⟨⟨(R u24 Z1111 24),Z6070,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2200,Z7586,Z2200,Z2200⟩,(R u43 (R u27 Z3009 27) 43),(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4765 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1160 23),(R (R Z6448 u64 64) u128 128),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u107 Z2230 107),Z7708,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3098⟩,⟨⟨Z261,(R (R Z4988 u12 12) u76 76),Z261,Z261⟩,⟨(R u27 Z1420 27),Z6987,(R u27 Z1420 27),(R u27 Z1420 27)⟩,(R u109 (R u107 Z2421 107) 109),Z3489⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z5150 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1755,Z7244,Z1755,Z1755⟩,Z2662,Z3830⟩,⟨⟨(R Z986 u91 91),Z5611,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u38 Z2050 38),(R (R Z7410 u64 64) u128 128),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u24 Z2856 24),(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1217 24),Z6783,(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u107 Z2270 107),(R (R Z7753 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u23 Z310 23),(R (R Z5027 u12 12) u76 76),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u94 (R u93 Z1495 93) 94),Z7032,(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,(R u113 Z2506 113),Z3620⟩,⟨⟨(R Z696 u30 30),(R Z5178 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1843,Z7283,Z1843,Z1843⟩,(R u113 Z2712 113),Z3875⟩,⟨⟨(R u24 Z1008 24),Z5756,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z2080,(R (R Z7452 u64 64) u128 128),Z2080,Z2080⟩,Z2942,Z4262⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4932 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1322,(R Z6901 u16 16),Z1322,Z1322⟩,⟨(R u109 Z2315 109),Z7819,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u24 Z369 24),(R (R Z5051 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u94 Z1558 94),Z7149,(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u49 Z2526 49),Z3682⟩,⟨⟨Z776,Z5218,Z776,Z776⟩,⟨(R u45 (R u38 Z1892 38) 45),(R Z7307 u16 16),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,Z2773,Z4036⟩,⟨⟨(R Z1041 u88 88),Z5839,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7530 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2987,Z4620⟩⟩,⟨⟨⟨Z186,(R (R Z4953 u12 12) u76 76),Z186,Z186⟩,⟨(R u94 Z1350 94),Z6936,(R u94 Z1350 94),(R u94 Z1350 94)⟩,(R u45 Z2335 45),Z3392⟩,⟨⟨(R Z405 u88 88),(R Z5071 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u93 Z1602 93),Z7189,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u49 Z2579 49),Z3756⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5300,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z2017,(R Z7377 u16 16),Z2017,Z2017⟩,Z2818,(R (R Z4094 u12 12) u76 76)⟩,⟨⟨Z1128,(R (R Z6100 u64 64) u128 128),Z1128,Z1128⟩,⟨Z2204,Z7595,Z2204,Z2204⟩,(R u107 Z3033 107),(R (R Z4742 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4781,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 (R u23 Z1203 23) 24),Z6556,(R u24 (R u23 Z1203 23) 24),(R u24 (R u23 Z1203 23) 24)⟩,⟨(R u107 Z2238 107),Z7718,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3102⟩,⟨⟨Z268,(R (R Z5014 u12 12) u76 76),Z268,Z268⟩,⟨Z1431,Z6996,Z1431,Z1431⟩,(R (R Z2458 u16 16) u64 64),Z3546⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z5154 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R Z1779 u102 102),Z7250,(R Z1779 u102 102),(R Z1779 u102 102)⟩,Z2667,Z3854⟩,⟨⟨Z992,Z5616,Z992,Z992⟩,⟨Z2054,Z7419,Z2054,Z2054⟩,Z2872,(R Z4176 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1227 24),Z6801,(R u24 Z1227 24),(R u24 Z1227 24)⟩,⟨(R u107 Z2276 107),Z7760,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z331,(R (R Z5039 u12 12) u76 76),Z331,Z331⟩,⟨(R u94 (R u93 Z1500 93) 94),Z7045,(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u113 Z2510 113),Z3639⟩,⟨⟨(R Z747 u16 16),(R Z5184 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1858,Z7288,Z1858,Z1858⟩,(R u113 Z2719 113),Z3879⟩,⟨⟨Z1019,Z5770,Z1019,Z1019⟩,⟨Z2084,(R (R Z7482 u64 64) u128 128),Z2084,Z2084⟩,Z2962,Z4310⟩⟩,⟨⟨⟨Z139,(R (R Z4936 u12 12) u76 76),Z139,Z139⟩,⟨(R Z1333 u30 30),Z6913,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u109 Z2321 109),Z7833,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3260 u128 128)⟩,⟨⟨Z383,(R (R Z5055 u12 12) u76 76),Z383,Z383⟩,⟨Z1572,Z7161,Z1572,Z1572⟩,(R u113 Z2549 113),Z3688⟩,⟨⟨Z823,Z5245,Z823,Z823⟩,⟨(R u38 Z1949 38),(R Z7322 u16 16),(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z2782,(R (R (R Z4052 u12 12) u76 76) u78 78)⟩,⟨⟨(R u24 Z1096 24),Z5855,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z2176,Z7559,Z2176,Z2176⟩,Z2993,Z4696⟩⟩,⟨⟨⟨(R Z192 u76 76),(R (R Z4960 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u27 Z1361 27),(R (R Z6945 u64 64) u128 128),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u45 Z2339 45),Z3451⟩,⟨⟨(R u65 Z440 65),(R Z5084 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1625,Z7200,Z1625,Z1625⟩,(R u113 Z2613 113),Z3761⟩,⟨⟨Z920,Z5310,Z920,Z920⟩,⟨Z2022,(R Z7383 u16 16),Z2022,Z2022⟩,Z2830,(R (R Z4102 u12 12) u76 76)⟩,⟨⟨(R u94 Z1139 94),Z6220,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u43 Z2213 43),(R (R Z7617 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3052,(R (R Z4747 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4752 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 (R u23 Z1150 23) 24),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u24 (R u23 Z1150 23) 24),(R u24 (R u23 Z1150 23) 24)⟩,⟨(R u43 Z2223 43),(R (R Z7626 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4965 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u27 Z1383 27),Z6961,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u45 (R u43 Z2383 43) 45),Z3458⟩,⟨⟨(R Z483 u12 12),(R Z5117 u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R Z7214 u64 64) u128 128),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,Z2645,Z3767⟩,⟨⟨Z933,Z5437,Z933,Z933⟩,⟨Z2038,(R Z7395 u16 16),Z2038,Z2038⟩,(R Z2839 u87 87),(R (R Z4116 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 (R u23 Z1208 23) 24),Z6725,(R u24 (R u23 Z1208 23) 24),(R u24 (R u23 Z1208 23) 24)⟩,⟨(R u43 Z2243 43),Z7727,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z296 u102 102),(R (R Z5019 u12 12) u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1460 u76 76) u91 91),Z7016,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,(R Z2482 u128 128),Z3578⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5161 u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u107 Z1815 107),Z7268,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2673,Z3862⟩,⟨⟨Z999,Z5639,Z999,Z999⟩,⟨(R u38 Z2061 38),Z7442,(R u38 Z2061 38),(R u38 Z2061 38)⟩,(R (R Z2890 u88 88) u128 128),Z4220⟩⟩,⟨⟨⟨Z88,(R (R Z4921 u12 12) u76 76),Z88,Z88⟩,⟨Z1309,(R (R Z6868 u64 64) u128 128),Z1309,Z1309⟩,⟨(R u45 Z2308 45),(R (R Z7768 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u94 Z3202 94)⟩,⟨⟨Z348,(R (R Z5044 u12 12) u76 76),Z348,Z348⟩,⟨(R u94 (R u93 Z1546 93) 94),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u94 (R u93 Z1546 93) 94),(R u94 (R u93 Z1546 93) 94)⟩,(R u113 Z2516 113),Z3656⟩,⟨⟨Z756,(R Z5190 u78 78),Z756,Z756⟩,⟨Z1884,(R Z7294 u16 16),Z1884,Z1884⟩,Z2749,Z3884⟩,⟨⟨Z1030,Z5779,Z1030,Z1030⟩,⟨Z2095,(R (R Z7500 u64 64) u128 128),Z2095,Z2095⟩,Z2975,Z4568⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4945 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1341,(R Z6922 u16 16),Z1341,Z1341⟩,⟨(R u109 Z2328 109),(R (R Z7845 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3326⟩,⟨⟨Z392,(R Z5063 u78 78),Z392,Z392⟩,⟨(R u23 Z1581 23),(R Z7175 u16 16),(R u23 Z1581 23),(R u23 Z1581 23)⟩,(R u113 Z2554 113),Z3713⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z5273,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u38 Z1962 38),(R Z7330 u16 16),(R u38 Z1962 38),(R u38 Z1962 38)⟩,Z2787,(R (R Z4062 u12 12) u76 76)⟩,⟨⟨Z1105,Z6046,Z1105,Z1105⟩,⟨Z2197,Z7578,Z2197,Z2197⟩,Z2998,Z4732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4761 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 (R u23 Z1154 23) 24),(R (R Z6348 u64 64) u128 128),(R u24 (R u23 Z1154 23) 24),(R u24 (R u23 Z1154 23) 24)⟩,⟨(R u107 Z2227 107),Z7693,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3092⟩,⟨⟨(R u65 Z239 65),(R (R Z4985 u12 12) u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u27 Z1415 27),Z6969,(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u109 (R u107 Z2409 107) 109),Z3464⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z5125 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7225,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2653,Z3800⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z5496,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z2047,Z7401,Z2047,Z2047⟩,(R u24 Z2847 24),(R Z4126 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1212 24),(R Z6766 u16 16),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u43 Z2248 43),(R (R Z7732 u64 64) u128 128),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u109 Z3145 109)⟩,⟨⟨Z300,(R (R Z5024 u12 12) u76 76),Z300,Z300⟩,⟨(R Z1465 u76 76),(R (R Z7026 u64 64) u128 128),(R Z1465 u76 76),(R Z1465 u76 76)⟩,(R Z2486 u128 128),Z3616⟩,⟨⟨(R Z693 u16 16),(R Z5173 u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1828 107),Z7276,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2682 49),Z3868⟩,⟨⟨Z1005,Z5651,Z1005,Z1005⟩,⟨(R u38 Z2065 38),Z7449,(R u38 Z2065 38),(R u38 Z2065 38)⟩,(R u49 Z2902 49),Z4246⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4928 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1316,(R Z6885 u16 16),Z1316,Z1316⟩,⟨(R u45 Z2312 45),(R (R Z7816 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3211⟩,⟨⟨(R Z352 u87 87),(R (R Z5048 u12 12) u76 76),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u94 (R u93 Z1552 93) 94),Z7132,(R u94 (R u93 Z1552 93) 94),(R u94 (R u93 Z1552 93) 94)⟩,(R u113 Z2521 113),Z3675⟩,⟨⟨Z773,Z5202,Z773,Z773⟩,⟨Z1888,(R Z7303 u16 16),Z1888,Z1888⟩,Z2764,(R Z3978 u78 78)⟩,⟨⟨(R Z1037 u88 88),Z5784,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7521 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2984,Z4596⟩⟩,⟨⟨⟨Z177,(R (R Z4949 u12 12) u76 76),Z177,Z177⟩,⟨(R u94 Z1345 94),Z6932,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u45 Z2332 45),(R (R Z7851 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3359⟩,⟨⟨(R Z402 u88 88),(R Z5068 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u27 Z1591 27),(R Z7184 u16 16),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2558 113),Z3719⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5295,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u38 Z1967 38),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u38 Z1967 38),(R u38 Z1967 38)⟩,(R u23 Z2807 23),(R (R Z4084 u12 12) u76 76)⟩,⟨⟨Z1114,Z6072,Z1114,Z1114⟩,⟨Z2201,(R (R Z7587 u64 64) u128 128),Z2201,Z2201⟩,(R u43 (R u27 Z3018 27) 43),(R (R Z4736 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4766 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),Z6518,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u107 Z2233 107),(R (R Z7711 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u38 Z262 38),(R (R Z4989 u12 12) u76 76),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u27 Z1422 27),Z6988,(R u27 Z1422 27),(R u27 Z1422 27)⟩,Z2435,Z3491⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z5151 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1771,Z7246,Z1771,Z1771⟩,Z2663,Z3831⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z5612,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u38 Z2051 38),Z7412,(R u38 Z2051 38),(R u38 Z2051 38)⟩,(R Z2861 u64 64),(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1218 24),Z6788,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R u107 Z2271 107),Z7754,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3158⟩,⟨⟨(R u23 Z320 23),(R (R Z5028 u12 12) u76 76),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u94 (R u93 Z1497 93) 94),(R (R Z7033 u64 64) u128 128),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,(R u113 Z2507 113),Z3632⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z5181 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1849,Z7284,Z1849,Z1849⟩,(R u113 Z2713 113),Z3876⟩,⟨⟨Z1009,Z5757,Z1009,Z1009⟩,⟨Z2081,(R (R Z7467 u64 64) u128 128),Z2081,Z2081⟩,Z2946,Z4294⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4933 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1323,Z6904,Z1323,Z1323⟩,⟨(R u109 Z2316 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z375 u16 16),(R (R Z5052 u12 12) u76 76),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1560 94),Z7150,(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u49 Z2527 49),Z3683⟩,⟨⟨Z811,Z5241,Z811,Z811⟩,⟨(R u109 Z1930 109),(R Z7310 u16 16),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2775,Z4044⟩,⟨⟨(R u93 Z1077 93),Z5842,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7545 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2988,Z4680⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z4956 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u94 Z1351 94),Z6938,(R u94 Z1351 94),(R u94 Z1351 94)⟩,(R u45 Z2336 45),Z3399⟩,⟨⟨(R u1 Z414 1),(R Z5072 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1608,Z7191,Z1608,Z1608⟩,(R u49 Z2588 49),Z3758⟩,⟨⟨Z883,Z5301,Z883,Z883⟩,⟨Z2018,(R Z7380 u16 16),Z2018,Z2018⟩,Z2819,(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R u94 Z1129 94),(R Z6170 u16 16),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2205,(R (R Z7596 u64 64) u128 128),Z2205,Z2205⟩,(R u107 Z3037 107),(R (R Z4744 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4783,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 (R u23 Z1204 23) 24),(R (R Z6568 u64 64) u128 128),(R u24 (R u23 Z1204 23) 24),(R u24 (R u23 Z1204 23) 24)⟩,⟨(R u107 Z2239 107),(R (R Z7722 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3103 u128 128)⟩,⟨⟨Z276,(R (R Z5015 u12 12) u76 76),Z276,Z276⟩,⟨Z1450,Z6997,Z1450,Z1450⟩,(R (R Z2459 u16 16) u64 64),Z3569⟩,⟨⟨Z618,(R Z5155 u78 78),Z618,Z618⟩,⟨(R Z1780 u102 102),Z7252,(R Z1780 u102 102),(R Z1780 u102 102)⟩,Z2668,Z3858⟩,⟨⟨Z993,Z5619,Z993,Z993⟩,⟨Z2055,Z7421,Z2055,Z2055⟩,Z2878,(R Z4184 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1254,(R (R Z6817 u64 64) u128 128),Z1254,Z1254⟩,⟨(R u45 Z2299 45),Z7763,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z333,(R (R Z5040 u12 12) u76 76),Z333,Z333⟩,⟨(R u94 (R u93 Z1501 93) 94),Z7051,(R u94 (R u93 Z1501 93) 94),(R u94 (R u93 Z1501 93) 94)⟩,(R u113 Z2511 113),Z3641⟩,⟨⟨(R Z748 u16 16),(R Z5185 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1859,(R (R Z7289 u64 64) u128 128),Z1859,Z1859⟩,(R u113 Z2720 113),Z3880⟩,⟨⟨Z1023,Z5771,Z1023,Z1023⟩,⟨Z2085,Z7484,Z2085,Z2085⟩,Z2965,Z4448⟩⟩,⟨⟨⟨Z141,(R (R Z4937 u12 12) u76 76),Z141,Z141⟩,⟨(R u94 Z1334 94),Z6915,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u109 Z2323 109),(R (R Z7836 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3261 u128 128)⟩,⟨⟨Z384,(R (R Z5056 u12 12) u76 76),Z384,Z384⟩,⟨(R u27 (R u23 Z1577 23) 27),(R (R Z7162 u64 64) u128 128),(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,(R u113 Z2550 113),Z3707⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z5246,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u38 Z1953 38),(R Z7325 u16 16),(R u38 Z1953 38),(R u38 Z1953 38)⟩,(R Z2783 u102 102),(R (R Z4054 u12 12) u76 76)⟩,⟨⟨(R u24 Z1098 24),Z5856,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2177,(R (R Z7560 u64 64) u128 128),Z2177,Z2177⟩,Z2994,Z4706⟩⟩,⟨⟨⟨(R Z193 u76 76),(R (R Z4961 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u27 Z1362 27),Z6952,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2356 109),Z3452⟩,⟨⟨(R u65 Z446 65),(R Z5089 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7201 u64 64) u128 128),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u113 Z2614 113),Z3762⟩,⟨⟨Z921,Z5312,Z921,Z921⟩,⟨Z2025,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2025,Z2025⟩,Z2834,(R (R Z4104 u12 12) u76 76)⟩,⟨⟨Z1140,(R Z6234 u16 16),Z1140,Z1140⟩,⟨(R u43 Z2214 43),Z7618,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3067,(R (R Z4748 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4755 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 (R u23 Z1151 23) 24),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u24 (R u23 Z1151 23) 24),(R u24 (R u23 Z1151 23) 24)⟩,⟨(R u43 Z2224 43),Z7628,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4981 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u27 Z1385 27),Z6963,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u45 (R u43 Z2393 43) 45),Z3460⟩,⟨⟨Z505,(R Z5120 u78 78),Z505,Z505⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7216,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2646,Z3774⟩,⟨⟨Z934,Z5440,Z934,Z934⟩,⟨Z2043,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2043,Z2043⟩,Z2840,(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 (R u23 Z1209 23) 24),Z6729,(R u24 (R u23 Z1209 23) 24),(R u24 (R u23 Z1209 23) 24)⟩,⟨(R u43 Z2244 43),Z7728,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z5020 u12 12) u76 76),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R (R Z1462 u76 76) u91 91),Z7019,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,Z2483,Z3613⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5162 u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u107 Z1818 107),Z7270,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2674,Z3863⟩,⟨⟨(R u24 Z1000 24),Z5644,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u38 Z2062 38),(R (R Z7443 u64 64) u128 128),(R u38 Z2062 38),(R u38 Z2062 38)⟩,(R (R Z2891 u88 88) u128 128),Z4226⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4922 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1310,(R (R Z6873 u64 64) u128 128),Z1310,Z1310⟩,⟨(R u45 Z2309 45),(R (R Z7811 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u94 Z3203 94)⟩,⟨⟨(R Z349 u87 87),(R (R Z5045 u12 12) u76 76),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u94 (R u93 Z1547 93) 94),Z7072,(R u94 (R u93 Z1547 93) 94),(R u94 (R u93 Z1547 93) 94)⟩,(R u113 Z2517 113),Z3671⟩,⟨⟨Z758,(R Z5191 u78 78),Z758,Z758⟩,⟨Z1885,(R Z7296 u16 16),Z1885,Z1885⟩,(R u38 Z2750 38),Z3885⟩,⟨⟨Z1031,Z5780,Z1031,Z1031⟩,⟨(R Z2097 u102 102),Z7512,(R Z2097 u102 102),(R Z2097 u102 102)⟩,Z2976,Z4576⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4946 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1342,(R Z6928 u16 16),Z1342,Z1342⟩,⟨Z2329,(R (R Z7847 u64 64) u128 128),Z2329,Z2329⟩,Z3328⟩,⟨⟨Z394,(R Z5064 u78 78),Z394,Z394⟩,⟨Z1582,(R Z7177 u16 16),Z1582,Z1582⟩,(R u113 Z2555 113),Z3715⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5274,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1964 38),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,Z2795,(R (R Z4070 u12 12) u76 76)⟩,⟨⟨(R u24 Z1107 24),Z6048,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2198,Z7583,Z2198,Z2198⟩,Z2999,(R (R (R Z4733 u12 12) u76 76) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4763 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u23 Z1155 23) 24),Z6436,(R u24 (R u23 Z1155 23) 24),(R u24 (R u23 Z1155 23) 24)⟩,⟨(R u107 Z2228 107),Z7695,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3093⟩,⟨⟨Z244,(R (R Z4986 u12 12) u76 76),Z244,Z244⟩,⟨(R u27 Z1417 27),(R (R Z6970 u64 64) u128 128),(R u27 Z1417 27),(R u27 Z1417 27)⟩,(R u109 (R u107 Z2419 107) 109),Z3465⟩,⟨⟨(R Z509 u76 76),(R Z5126 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1731,(R (R Z7226 u64 64) u128 128),Z1731,Z1731⟩,Z2654,Z3823⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z5505,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z2048,Z7406,Z2048,Z2048⟩,(R u24 Z2850 24),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4906 u12 12) u76 76) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1215 24),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u43 Z2250 43),(R (R Z7747 u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u23 Z308 23),(R (R Z5025 u12 12) u76 76),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u94 (R u93 Z1493 93) 94),(R (R Z7030 u64 64) u128 128),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,(R u49 Z2490 49),Z3618⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z5175 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1833,Z7281,Z1833,Z1833⟩,(R u49 Z2694 49),Z3873⟩,⟨⟨(R u24 Z1006 24),Z5652,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z2066,Z7450,Z2066,Z2066⟩,(R u113 Z2921 113),Z4248⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4930 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1317,Z6895,Z1317,Z1317⟩,⟨(R u109 Z2313 109),(R (R Z7817 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3232 u64 64)⟩,⟨⟨Z353,(R (R Z5049 u12 12) u76 76),Z353,Z353⟩,⟨(R u94 (R u93 Z1554 93) 94),(R (R Z7136 u64 64) u128 128),(R u94 (R u93 Z1554 93) 94),(R u94 (R u93 Z1554 93) 94)⟩,(R u49 Z2523 49),Z3677⟩,⟨⟨Z774,Z5203,Z774,Z774⟩,⟨Z1889,(R Z7305 u16 16),Z1889,Z1889⟩,Z2769,(R Z3980 u78 78)⟩,⟨⟨(R Z1038 u88 88),Z5786,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7526,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2985,Z4600⟩⟩,⟨⟨⟨Z179,(R (R Z4950 u12 12) u76 76),Z179,Z179⟩,⟨(R u94 Z1346 94),Z6933,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u45 Z2333 45),(R (R Z7852 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3375⟩,⟨⟨(R Z403 u88 88),(R Z5069 u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u23 Z1592 23),(R Z7186 u16 16),(R u23 Z1592 23),(R u23 Z1592 23)⟩,Z2575,Z3721⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5298,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u38 Z1968 38),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u38 Z1968 38),(R u38 Z1968 38)⟩,Z2815,(R (R Z4086 u12 12) u76 76)⟩,⟨⟨(R u94 Z1126 94),Z6088,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2202,Z7592,Z2202,Z2202⟩,(R u107 Z3028 107),(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4767 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u23 Z1164 23),Z6520,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u107 Z2234 107),Z7713,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u38 Z263 38),(R (R Z4990 u12 12) u76 76),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1426,Z6990,Z1426,Z1426⟩,(R Z2456 u64 64),Z3495⟩,⟨⟨(R u107 Z551 107),(R Z5152 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1772,(R (R Z7247 u64 64) u128 128),Z1772,Z1772⟩,Z2665,Z3847⟩,⟨⟨Z989,Z5614,Z989,Z989⟩,⟨(R u38 Z2052 38),Z7413,(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2867,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1219 24),(R (R Z6792 u64 64) u128 128),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨(R u107 Z2273 107),(R (R Z7758 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z328,(R (R Z5036 u12 12) u76 76),Z328,Z328⟩,⟨(R u94 (R u93 Z1498 93) 94),(R (R Z7035 u64 64) u128 128),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u113 Z2508 113),Z3633⟩,⟨⟨Z724,(R Z5182 u78 78),Z724,Z724⟩,⟨Z1850,(R (R Z7286 u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2714 113),Z3877⟩,⟨⟨Z1017,Z5758,Z1017,Z1017⟩,⟨Z2082,(R (R Z7473 u64 64) u128 128),Z2082,Z2082⟩,Z2958,Z4302⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4934 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1327,Z6906,Z1327,Z1327⟩,⟨(R u109 Z2317 109),(R (R Z7829 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3237⟩,⟨⟨Z380,(R (R Z5053 u12 12) u76 76),Z380,Z380⟩,⟨(R u94 Z1563 94),(R (R Z7151 u64 64) u128 128),(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R u49 Z2528 49),Z3684⟩,⟨⟨Z812,Z5242,Z812,Z812⟩,⟨(R u109 Z1931 109),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2778,Z4046⟩,⟨⟨(R Z1091 u87 87),Z5852,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2155,Z7547,Z2155,Z2155⟩,Z2989,Z4688⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4957 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1353,Z6942,Z1353,Z1353⟩,(R u45 (R u38 Z2337 38) 45),Z3417⟩,⟨⟨(R u65 Z434 65),(R Z5078 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1614 93),Z7192,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2602 113),Z3759⟩,⟨⟨Z894,Z5302,Z894,Z894⟩,⟨Z2020,(R Z7381 u16 16),Z2020,Z2020⟩,Z2821,(R (R Z4098 u12 12) u76 76)⟩,⟨⟨(R u94 Z1130 94),(R Z6172 u16 16),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2206,(R (R Z7611 u64 64) u128 128),Z2206,Z2206⟩,(R u107 Z3042 107),(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4809,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 (R u23 Z1205 23) 24),(R (R Z6688 u64 64) u128 128),(R u24 (R u23 Z1205 23) 24),(R u24 (R u23 Z1205 23) 24)⟩,⟨(R u107 Z2240 107),Z7723,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3104 u128 128)⟩,⟨⟨Z285,(R (R Z5016 u12 12) u76 76),Z285,Z285⟩,⟨Z1452,Z6999,Z1452,Z1452⟩,(R (R Z2460 u16 16) u64 64),Z3570⟩,⟨⟨(R u45 Z622 45),(R Z5156 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1782 u102 102),Z7253,(R Z1782 u102 102),(R Z1782 u102 102)⟩,Z2669,Z3859⟩,⟨⟨(R u24 Z994 24),Z5620,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2057,(R (R Z7422 u64 64) u128 128),Z2057,Z2057⟩,(R Z2887 u128 128),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1287 93),(R (R Z6847 u64 64) u128 128),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2300 45),Z7764,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z335,(R (R Z5041 u12 12) u76 76),Z335,Z335⟩,⟨(R u93 Z1506 93),(R Z7055 u16 16),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R u113 Z2512 113),Z3652⟩,⟨⟨(R Z749 u16 16),(R Z5186 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1870,(R (R Z7291 u64 64) u128 128),Z1870,Z1870⟩,(R u113 Z2726 113),Z3881⟩,⟨⟨Z1024,Z5772,Z1024,Z1024⟩,⟨Z2092,(R (R Z7485 u64 64) u128 128),Z2092,Z2092⟩,Z2970,Z4464⟩⟩,⟨⟨⟨Z160,(R (R Z4939 u12 12) u76 76),Z160,Z160⟩,⟨Z1336,(R (R Z6916 u64 64) u128 128),Z1336,Z1336⟩,⟨(R u109 Z2325 109),(R (R Z7839 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3262 u128 128)⟩,⟨⟨Z386,(R Z5057 u78 78),Z386,Z386⟩,⟨(R u27 Z1578 27),(R (R Z7172 u64 64) u128 128),(R u27 Z1578 27),(R u27 Z1578 27)⟩,(R u113 Z2551 113),Z3708⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z5268,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u38 Z1955 38),(R Z7326 u16 16),(R u38 Z1955 38),(R u38 Z1955 38)⟩,(R Z2784 u102 102),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨(R u24 Z1099 24),Z5858,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2178,Z7562,Z2178,Z2178⟩,Z2995,Z4708⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4962 u12 12) u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u27 Z1371 27),Z6954,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 Z2358 109),Z3454⟩,⟨⟨Z455,(R Z5098 u78 78),Z455,Z455⟩,⟨(R u94 Z1652 94),Z7205,(R u94 Z1652 94),(R u94 Z1652 94)⟩,(R u113 Z2616 113),Z3763⟩,⟨⟨Z930,Z5347,Z930,Z930⟩,⟨Z2028,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2028,Z2028⟩,(R Z2836 u87 87),(R (R Z4108 u12 12) u76 76)⟩,⟨⟨(R u94 Z1141 94),(R Z6236 u16 16),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2217 43),(R (R Z7622 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3073 u64 64),(R (R Z4749 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22912 ok22912)
