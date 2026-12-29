import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s30165 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 201065) (lf 16795500060732) (lf 3589)) (node (lf 14910510631) (lf 16520084232208) (lf 14910510631) (lf 14910510631)) (node (lf 10892384785) (lf 16522768597038) (lf 10892384785) (lf 10892384785)) (node (lf 16524813913294) (lf 14527775154232) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 26883461766) (lf 14182424550424) (lf 26883461766) (lf 26883461766)) (node (lf 5588619561984091158) (lf 8880500973279256) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 108231) (lf 7473132521691208) (lf 108231) (lf 108231)) (node (lf 8883537143515348) (lf 11700580406280) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 41758343) (lf 26221248570) (lf 41758343) (lf 41758343)) (node (lf 8471211551) (lf 23097530408) (lf 8471211551) (lf 8471211551)) (node (lf 117443) (lf 16247762769928) (lf 117443) (lf 117443)) (node (lf 57921) (lf 7331837491841038) (lf 57921) (lf 57921))) (node (node (lf 6587436553) (lf 21218475024) (lf 6587436553) (lf 6587436553)) (node (lf 5912387943877871624) (lf 12804923350060) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407669449) (lf 15349182918694) (lf 32407669449) (lf 32407669449)) (node (lf 198961) (lf 8389845784776742) (lf 198961) (lf 198961)))) (node (node (node (lf 83595) (lf 205173) (lf 83595) (lf 83595)) (node (lf 8737021457) (lf 17350626701328) (lf 8737021457) (lf 8737021457)) (node (lf 15192072721) (lf 8881879389356086) (lf 15192072721) (lf 15192072721)) (node (lf 15195230801) (lf 31733897276) (lf 15195230801) (lf 15195230801))) (node (node (lf 105133) (lf 14044987168798) (lf 105133) (lf 105133)) (node (lf 8668436843023510) (lf 14177439076382) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 31765065) (lf 7473270497516620) (lf 31765065) (lf 31765065)) (node (lf 33485089465) (lf 12250336224264) (lf 33485089465) (lf 33485089465))) (node (node (lf 81439) (lf 30107549760) (lf 81439) (lf 81439)) (node (lf 8740698681) (lf 27669322792) (lf 8740698681) (lf 8740698681)) (node (lf 27576869) (lf 15349981936654) (lf 27576869) (lf 27576869)) (node (lf 207763) (lf 7329778860313636) (lf 207763) (lf 207763))) (node (node (lf 5335924988247821320) (lf 32241635344) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 8177095005538440) (lf 17340426125356) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62248651) (lf 14523744937002) (lf 62248651) (lf 62248651)) (node (lf 205117) (lf 16378081343530) (lf 205117) (lf 205117)))) (node (node (node (lf 51726981) (lf 23128201232) (lf 51726981) (lf 51726981)) (node (lf 5480322201191731216) (lf 16513104891928) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 16520780028104) (lf 8741142436823098) (lf 16520780028104) (lf 16520780028104)) (node (lf 32408707761) (lf 16248990390376) (lf 32408707761) (lf 32408707761))) (node (node (lf 27690344070) (lf 30115938344) (lf 27690344070) (lf 27690344070)) (node (lf 48590489) (lf 17338547067934) (lf 48590489) (lf 48590489)) (node (lf 42523) (lf 8883531878035534) (lf 42523) (lf 42523)) (node (lf 66451179) (lf 7331424369671176) (lf 66451179) (lf 66451179))) (node (node (lf 22051) (lf 15420594372684) (lf 22051) (lf 22051)) (node (lf 11428729413) (lf 16517668303912) (lf 11428729413) (lf 11428729413)) (node (lf 60132005) (lf 29976715284) (lf 60132005) (lf 60132005)) (node (lf 205077) (lf 13078728570916) (lf 205077) (lf 205077))) (node (node (lf 8200149547) (lf 27669322768) (lf 8200149547) (lf 8200149547)) (node (lf 11688645606021706) (lf 8881053413451820) (lf 11688645606021706) (lf 11688645606021706)) (node (lf 6561611630827837484) (lf 16385210637354) (lf 6561611630827837484) (lf 6561611630827837484)) (node (lf 211277) (lf 16791205083184) (lf 211277) (lf 211277)))) (node (node (node (lf 70153) (lf 30089971216) (lf 70153) (lf 70153)) (node (lf 49112723) (lf 7049676660438040) (lf 49112723) (lf 49112723)) (node (lf 16796599297220) (lf 14596199980096) (lf 16796599297220) (lf 16796599297220)) (node (lf 13097123769017444) (lf 5992631513925640) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 11415071251) (lf 17065547159587) (lf 11415071251) (lf 11415071251)) (node (lf 33604335274) (lf 8739489411272734) (lf 33604335274) (lf 33604335274)) (node (lf 114383) (lf 14522662278152) (lf 114383) (lf 114383)) (node (lf 66450676) (lf 11426507803662) (lf 66450676) (lf 66450676))) (node (node (lf 5298136284355380230) (lf 17072546181216) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 54366919) (lf 14595931543592) (lf 54366919) (lf 54366919)) (node (lf 8671741968485542) (lf 14523474927652) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 204069) (lf 8174891259944998) (lf 204069) (lf 204069))) (node (node (lf 31856089765) (lf 27400372240) (lf 31856089765) (lf 31856089765)) (node (lf 11759150042745870) (lf 27669332014) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 8882986311862444) (lf 16795918460976) (lf 8882986311862444) (lf 8882986311862444)) (node (lf 221525) (lf 15967641958456) (lf 221525) (lf 221525))))) (node (node (node (node (lf 9739) (lf 209257) (lf 16386939738172) (lf 9739)) (node (lf 8468057615) (lf 16520352668688) (lf 8468057615) (lf 8468057615)) (node (lf 15192072783) (lf 17349552955438) (lf 15192072783) (lf 15192072783)) (node (lf 123505) (lf 16246164740152) (lf 123505) (lf 123505))) (node (node (lf 11286027) (lf 16518886776856) (lf 11286027) (lf 11286027)) (node (lf 25684176551) (lf 8881050729097240) (lf 25684176551) (lf 25684176551)) (node (lf 126687) (lf 8880507415730248) (lf 126687) (lf 126687)) (node (lf 60983) (lf 8174474916549640) (lf 60983) (lf 60983))) (node (node (lf 3361483273) (lf 14182433463354) (lf 3361483273) (lf 3361483273)) (node (lf 16545311) (lf 13766999693352) (lf 16545311) (lf 16545311)) (node (lf 118467) (lf 15346492262414) (lf 118467) (lf 118467)) (node (lf 32825953) (lf 8390117441460238) (lf 32825953) (lf 32825953))) (node (node (lf 14103629321) (lf 16513910193168) (lf 14103629321) (lf 14103629321)) (node (lf 28104298121) (lf 17065547160620) (lf 28104298121) (lf 28104298121)) (node (lf 17074703682788) (lf 14526159816742) (lf 17074703682788) (lf 17074703682788)) (node (lf 197939) (lf 7330466860392490) (lf 197939) (lf 197939)))) (node (node (node (lf 68101) (lf 199555) (lf 68101) (lf 68101)) (node (lf 6588486161) (lf 8455127409114136) (lf 6588486161) (lf 6588486161)) (node (lf 28105874121) (lf 14043757707322) (lf 28105874121) (lf 28105874121)) (node (lf 29676113) (lf 32807643196) (lf 29676113) (lf 29676113))) (node (node (lf 6316368399) (lf 15419376713758) (lf 6316368399) (lf 6316368399)) (node (lf 16257413687) (lf 7048715393062942) (lf 16257413687) (lf 16257413687)) (node (lf 56994505) (lf 8880645391555660) (lf 56994505) (lf 56994505)) (node (lf 33484550841) (lf 12662653087752) (lf 33484550841) (lf 33484550841))) (node (node (lf 19662099983374) (lf 33328787520) (lf 19662099983374) (lf 19662099983374)) (node (lf 17071673) (lf 33317477416) (lf 17071673) (lf 17071673)) (node (lf 30722629) (lf 15971275821070) (lf 30722629) (lf 30722629)) (node (lf 211867) (lf 11704338502692) (lf 211867) (lf 211867))) (node (node (lf 5372024291182269986) (lf 23102248976) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 104011) (lf 8458016311513132) (lf 104011) (lf 104011)) (node (lf 62772907) (lf 29975148586) (lf 62772907) (lf 62772907)) (node (lf 222127) (lf 8319477576945706) (lf 222127) (lf 222127)))) (node (node (node (lf 10231303) (lf 25007256592) (lf 10231303) (lf 10231303)) (node (lf 63005356) (lf 7048714587756568) (lf 63005356) (lf 63005356)) (node (lf 108115) (lf 14183076237376) (lf 108115) (lf 108115)) (node (lf 8495820645179568) (lf 16386969361516) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 10884489743) (lf 23128211500) (lf 10884489743) (lf 10884489743)) (node (lf 33334586520) (lf 12803045880862) (lf 33334586520) (lf 33334586520)) (node (lf 114379) (lf 8882982927523924) (lf 114379) (lf 114379)) (node (lf 17351060346042) (lf 8176261622958088) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 87715) (lf 14596220692558) (lf 87715) (lf 87715)) (node (lf 28642218693) (lf 27669332008) (lf 28642218693) (lf 28642218693)) (node (lf 27577927) (lf 29980392468) (lf 27577927) (lf 27577927)) (node (lf 214297) (lf 16239836559396) (lf 214297) (lf 214297))) (node (node (lf 14645746219) (lf 33855396880) (lf 14645746219) (lf 14645746219)) (node (lf 31864494789) (lf 8742240069410860) (lf 31864494789) (lf 31864494789)) (node (lf 34019333837) (lf 15348380230704) (lf 34019333837) (lf 34019333837)) (node (lf 221517) (lf 8386960908909616) (lf 221517) (lf 221517)))) (node (node (node (lf 9808650761) (lf 32263430160) (lf 9808650761) (lf 9808650761)) (node (lf 48588453) (lf 14039194304536) (lf 48588453) (lf 48588453)) (node (lf 45639) (lf 17344989535296) (lf 45639) (lf 45639)) (node (lf 33484564181) (lf 7329637663262728) (lf 33484564181) (lf 33484564181))) (node (node (lf 18977855382532) (lf 51150894) (lf 18977855382532) (lf 18977855382532)) (node (lf 16794286637) (lf 8739764289181726) (lf 16794286637) (lf 16794286637)) (node (lf 59093713) (lf 14523736024072) (lf 59093713) (lf 59093713)) (node (lf 63087) (lf 6697144399978510) (lf 63087) (lf 63087))) (node (node (lf 5299825684776764422) (lf 17349571573872) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 54365831) (lf 17344721098792) (lf 54365831) (lf 54365831)) (node (lf 15194165801) (lf 29973575716) (lf 15194165801) (lf 15194165801)) (node (lf 200999) (lf 8175441015762982) (lf 200999) (lf 200999))) (node (node (lf 6589011495) (lf 32241647632) (lf 6589011495) (lf 6589011495)) (node (lf 32132404935) (lf 33317486638) (lf 32132404935) (lf 32132404935)) (node (lf 8882986310277292) (lf 15349991373874) (lf 8882986310277292) (lf 8882986310277292)) (node (lf 210267) (lf 14319173532732) (lf 210267) (lf 210267))))) (node (node (node (node (lf 75397) (lf 207213) (lf 8177093504442430) (lf 75397)) (node (lf 5444222897855681550) (lf 16521157978128) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 15187876425) (lf 13768341880886) (lf 15187876425) (lf 15187876425)) (node (lf 15195757105) (lf 29980392508) (lf 15195757105) (lf 15195757105))) (node (node (lf 104075) (lf 11841668929566) (lf 104075) (lf 104075)) (node (lf 33200369319) (lf 8882974874460184) (lf 33200369319) (lf 33200369319)) (node (lf 8670640303869078) (lf 8880644854684744) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64874167) (lf 12112897269768) (lf 64874167) (lf 64874167))) (node (node (lf 40185481) (lf 16518895689786) (lf 40185481) (lf 40185481)) (node (lf 16539167) (lf 16515789248552) (lf 16539167) (lf 16539167)) (node (lf 120483) (lf 14523469160462) (lf 120483) (lf 120483)) (node (lf 31777345) (lf 24711819284) (lf 31777345) (lf 31777345))) (node (node (lf 7661177353) (lf 12079120) (lf 7661177353) (lf 7661177353)) (node (lf 31329718981) (lf 8738529217639468) (lf 31329718981) (lf 31329718981)) (node (lf 17074703681736) (lf 15972892725286) (lf 17074703681736) (lf 17074703681736)) (node (lf 213303) (lf 8597104265027626) (lf 213303) (lf 213303)))) (node (node (node (lf 9710085) (lf 211867) (lf 9710085) (lf 9710085)) (node (lf 15179471377) (lf 20413173784) (lf 15179471377) (lf 15179471377)) (node (lf 32401366729) (lf 16517668307002) (lf 32401366729) (lf 32401366729)) (node (lf 32409246441) (lf 16385215880254) (lf 32409246441) (lf 32409246441))) (node (node (lf 4865508142411944966) (lf 17339227109406) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8739115545) (lf 8456090287101982) (lf 8739115545) (lf 8739115545)) (node (lf 65389273) (lf 8459669873934412) (lf 65389273) (lf 65389273)) (node (lf 17144231342264) (lf 13074970474504) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 15281266961550) (lf 14045667956808) (lf 15281266961550) (lf 15281266961550)) (node (lf 17070641) (lf 15417615608872) (lf 17070641) (lf 17070641)) (node (lf 64344805) (lf 16383592684558) (lf 64344805) (lf 64344805)) (node (lf 206095) (lf 8315216164049956) (lf 206095) (lf 206095))) (node (node (lf 31590275755) (lf 15416273426448) (lf 31590275755) (lf 31590275755)) (node (lf 61710027) (lf 8458291189422124) (lf 61710027) (lf 61710027)) (node (lf 121453) (lf 15350794586154) (lf 121453) (lf 121453)) (node (lf 204101) (lf 8175442357940272) (lf 204101) (lf 204101)))) (node (node (node (lf 43848327) (lf 51150864) (lf 43848327) (lf 43848327)) (node (lf 91699) (lf 8737564460603416) (lf 91699) (lf 91699)) (node (lf 124627) (lf 17069305270336) (lf 124627) (lf 124627)) (node (lf 124531) (lf 6202225919532040) (lf 124531) (lf 124531))) (node (node (lf 18702447682062) (lf 14041901471788) (lf 18702447682062) (lf 18702447682062)) (node (lf 8202769947) (lf 14039999610910) (lf 8202769947) (lf 8202769947)) (node (lf 128715) (lf 8883534293954656) (lf 128715) (lf 128715)) (node (lf 32828013) (lf 8317823746088968) (lf 32828013) (lf 32828013))) (node (node (lf 10280714513697314) (lf 17345008171086) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 7473132551373956) (lf 33317486632) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64869095) (lf 31193878548) (lf 64869095) (lf 64869095)) (node (lf 213279) (lf 8177090014781476) (lf 213279) (lf 213279))) (node (node (lf 14645746213) (lf 24981304336) (lf 14645746213) (lf 14645746213)) (node (lf 16245767640260) (lf 24444431406) (lf 16245767640260) (lf 16245767640260)) (node (lf 32408717997) (lf 29976721456) (lf 32408717997) (lf 32408717997)) (node (lf 216399) (lf 8319478382252080) (lf 216399) (lf 216399)))) (node (node (node (lf 4758337233296296964) (lf 11222520970264) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 48325796) (lf 16513104904216) (lf 48325796) (lf 48325796)) (node (lf 36375) (lf 17345794844736) (lf 36375) (lf 36375)) (node (lf 34022484709) (lf 6203875186985992) (lf 34022484709) (lf 34022484709))) (node (node (lf 6565383) (lf 33337176110) (lf 6565383) (lf 6565383)) (node (lf 21732014455340) (lf 8458839066191902) (lf 21732014455340) (lf 21732014455340)) (node (lf 54887) (lf 29966235656) (lf 54887) (lf 54887)) (node (lf 64121) (lf 13075775780878) (lf 64121) (lf 64121))) (node (node (lf 30913938566) (lf 12802238984208) (lf 30913938566) (lf 30913938566)) (node (lf 14114132551) (lf 17070915889192) (lf 14114132551) (lf 14114132551)) (node (lf 6489131342348980264) (lf 16247770109988) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 216361) (lf 14315952306214) (lf 216361) (lf 216361))) (node (node (lf 8468586023) (lf 14183076237328) (lf 8468586023) (lf 8468586023)) (node (lf 7825252091006094) (lf 17344184225838) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195741743) (lf 16246163167282) (lf 15195741743) (lf 15195741743)) (node (lf 211297) (lf 16793084132412) (lf 211297) (lf 211297))))) (node (node (node (node (lf 75399) (lf 209263) (lf 8390123883911230) (lf 75399)) (node (lf 6589012497) (lf 17072526508048) (lf 6589012497) (lf 6589012497)) (node (lf 15187876369) (lf 17066889347126) (lf 15187876369) (lf 15187876369)) (node (lf 29679185) (lf 29985120316) (lf 29679185) (lf 29679185))) (node (node (lf 88715) (lf 26213908510) (lf 88715) (lf 88715)) (node (lf 33201942183) (lf 12528165343262) (lf 33201942183) (lf 33201942183)) (node (lf 31765077) (lf 8881881805275208) (lf 31765077) (lf 31765077)) (node (lf 31779385) (lf 8174887233413128) (lf 31779385) (lf 31779385))) (node (node (lf 56980121) (lf 26894700608) (lf 56980121) (lf 56980121)) (node (lf 25684438174) (lf 24979725352) (lf 25684438174) (lf 25684438174)) (node (lf 117349) (lf 14524542906382) (lf 117349) (lf 117349)) (node (lf 199555) (lf 31703726100) (lf 199555) (lf 199555))) (node (node (lf 14107828777) (lf 27400359952) (lf 14107828777) (lf 14107828777)) (node (lf 31327621769) (lf 14591636570156) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 16795915839526) (lf 29152811) (lf 29152811)) (node (lf 201017) (lf 13491852310570) (lf 201017) (lf 201017)))) (node (node (node (lf 43324037) (lf 221567) (lf 43324037) (lf 43324037)) (node (lf 15183667729) (lf 13764315336728) (lf 15183667729) (lf 15183667729)) (node (lf 32405562061) (lf 8458018190561338) (lf 32405562061) (lf 32405562061)) (node (lf 32409244337) (lf 16795923703876) (lf 32409244337) (lf 32409244337))) (node (node (lf 21243958406) (lf 42762280) (lf 21243958406) (lf 21243958406)) (node (lf 10981929802813464) (lf 12803044301854) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 65385113) (lf 8883531609600076) (lf 65385113) (lf 65385113)) (node (lf 128635) (lf 16236078462984) (lf 128635) (lf 128635))) (node (node (lf 115353) (lf 16519569137736) (lf 115353) (lf 115353)) (node (lf 101059) (lf 24981304360) (lf 101059) (lf 101059)) (node (lf 62245573) (lf 29974088724) (lf 62245573) (lf 62245573)) (node (lf 216337) (lf 8174890991509540) (lf 216337) (lf 216337))) (node (node (lf 8245948021818506) (lf 24441805840) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 14651005509) (lf 8739903607184428) (lf 14651005509) (lf 14651005509)) (node (lf 6561611630829422636) (lf 15972893773866) (lf 6561611630829422636) (lf 6561611630829422636)) (node (lf 213321) (lf 14317294483504) (lf 213321) (lf 213321)))) (node (node (node (lf 52240007) (lf 27691621392) (lf 52240007) (lf 52240007)) (node (lf 10774259677545490) (lf 12527362665496) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 15725791765) (lf 15420568410176) (lf 15725791765) (lf 15725791765)) (node (lf 65922739) (lf 8383657005292552) (lf 65922739) (lf 65922739))) (node (node (lf 6040083) (lf 15416291016748) (lf 6040083) (lf 6040083)) (node (lf 33738815147) (lf 16513910210590) (lf 33738815147) (lf 33738815147)) (node (lf 24422989) (lf 29966215176) (lf 24422989) (lf 24422989)) (node (lf 32815677) (lf 8601222870259720) (lf 32815677) (lf 32815677))) (node (node (lf 45435525) (lf 17070935568468) (lf 45435525) (lf 45435525)) (node (lf 101959) (lf 15420031537192) (lf 101959) (lf 101959)) (node (lf 62770887) (lf 32804497428) (lf 62770887) (lf 62770887)) (node (lf 220447) (lf 6486041387098150) (lf 220447) (lf 220447))) (node (node (lf 45438629) (lf 15418152481808) (lf 45438629) (lf 45438629)) (node (lf 11759150178276422) (lf 14181197181998) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 34019330765) (lf 16246162642992) (lf 34019330765) (lf 34019330765)) (node (lf 211285) (lf 16241715607602) (lf 211285) (lf 211285)))) (node (node (node (lf 20437077124) (lf 26212335640) (lf 20437077124) (lf 20437077124)) (node (lf 64057508) (lf 7895063669542936) (lf 64057508) (lf 64057508)) (node (lf 114393) (lf 17074673999936) (lf 114393) (lf 114393)) (node (lf 65399509) (lf 7329775102217224) (lf 65399509) (lf 65399509))) (node (node (lf 40185479) (lf 13770115551286) (lf 40185479) (lf 40185479)) (node (lf 17071671) (lf 8881876168130590) (lf 17071671) (lf 17071671)) (node (lf 6381115388755739682) (lf 14527762571272) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 62065) (lf 16236883769358) (lf 62065) (lf 62065))) (node (node (lf 7661178405) (lf 16513104883728) (lf 7661178405) (lf 7661178405)) (node (lf 14114132489) (lf 17347405463592) (lf 14114132489) (lf 14114132489)) (node (lf 33483510503) (lf 15348109172774) (lf 33483510503) (lf 33483510503)) (node (lf 207147) (lf 16789862905894) (lf 207147) (lf 207147))) (node (node (lf 14914708015) (lf 17069305270288) (lf 14914708015) (lf 14914708015)) (node (lf 107089) (lf 17070110579758) (lf 107089) (lf 107089)) (node (lf 32409245391) (lf 28368205880) (lf 32409245391) (lf 32409245391)) (node (lf 220075) (lf 16381571008572) (lf 220075) (lf 220075)))))) (node (node (node (node (node (lf 5637) (lf 202089) (lf 16248963387452) (lf 5637)) (node (lf 8468059663) (lf 17069842143248) (lf 8468059663) (lf 8468059663)) (node (lf 13040393801) (lf 17072526508078) (lf 13040393801) (lf 13040393801)) (node (lf 32275027150) (lf 15352408875064) (lf 32275027150) (lf 32275027150))) (node (node (lf 26883461764) (lf 14594741413912) (lf 26883461764) (lf 26883461764)) (node (lf 5588619561984085014) (lf 8739900922829848) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 126675) (lf 7895344989902920) (lf 126675) (lf 126675)) (node (lf 126583) (lf 6696731277808648) (lf 126583) (lf 126583))) (node (node (lf 48053911) (lf 13770116599866) (lf 48053911) (lf 48053911)) (node (lf 16545335) (lf 12530044393512) (lf 16545335) (lf 16545335)) (node (lf 117411) (lf 16385201724424) (lf 117411) (lf 117411)) (node (lf 49729) (lf 8388193296097294) (lf 49729) (lf 49729))) (node (node (lf 14105727527) (lf 12803044293648) (lf 14105727527) (lf 14105727527)) (node (lf 31325523653) (lf 23102250028) (lf 31325523653) (lf 31325523653)) (node (lf 33481411273) (lf 28363487270) (lf 33481411273) (lf 33481411273)) (node (lf 201009) (lf 6486041923969066) (lf 201009) (lf 201009)))) (node (node (node (lf 99979) (lf 207221) (lf 99979) (lf 99979)) (node (lf 15183667759) (lf 10878088920088) (lf 15183667759) (lf 15183667759)) (node (lf 6056784125626454032) (lf 8742241411588150) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 15195230769) (lf 31999188028) (lf 15195230769) (lf 15195230769))) (node (node (lf 27425576068) (lf 14182426123294) (lf 27425576068) (lf 27425576068)) (node (lf 94777) (lf 15414394376222) (lf 94777) (lf 94777)) (node (lf 23368217) (lf 7895482965728332) (lf 23368217) (lf 23368217)) (node (lf 33485083321) (lf 6908387267732488) (lf 33485083321) (lf 33485083321))) (node (node (lf 19657937923086) (lf 30115938368) (lf 19657937923086) (lf 19657937923086)) (node (lf 8740698673) (lf 28476202024) (lf 8740698673) (lf 8740698673)) (node (lf 30726757) (lf 14526153525262) (lf 30726757) (lf 30726757)) (node (lf 209815) (lf 8174203796737060) (lf 209815) (lf 209815))) (node (node (lf 87595) (lf 33317474320) (lf 87595) (lf 87595)) (node (lf 8177644761352328) (lf 7261747651579948) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62248619) (lf 14524550246442) (lf 62248619) (lf 62248619)) (node (lf 209815) (lf 16790399776810) (lf 209815) (lf 209815)))) (node (node (node (lf 69127) (lf 26217568272) (lf 69127) (lf 69127)) (node (lf 5480322201191206928) (lf 17062862802968) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 16522794081484) (lf 8881879926227002) (lf 16522794081484) (lf 16522794081484)) (node (lf 32407659185) (lf 16248993536104) (lf 32407659185) (lf 32407659185))) (node (node (lf 14177456166022) (lf 32255041576) (lf 14177456166022) (lf 14177456166022)) (node (lf 65368759) (lf 6556821374921758) (lf 65368759) (lf 65368759)) (node (lf 38427) (lf 8741145926484052) (lf 38427) (lf 38427)) (node (lf 66451131) (lf 8175849306094600) (lf 66451131) (lf 66451131))) (node (node (lf 26147) (lf 16520106008652) (lf 26147) (lf 26147)) (node (lf 5840188786643076100) (lf 17342305170472) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 28366627860) (lf 118375) (lf 118375)) (node (lf 206101) (lf 13491047004196) (lf 206101) (lf 206101))) (node (node (lf 14642600491) (lf 30089960464) (lf 14642600491) (lf 14642600491)) (node (lf 11688645605233732) (lf 8459665578967084) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 34020383467) (lf 16795916888106) (lf 34020383467) (lf 34020383467)) (node (lf 212301) (lf 6909217270168624) (lf 212301) (lf 212301)))) (node (node (node (lf 9804452357) (lf 30115938320) (lf 9804452357) (lf 9804452357)) (node (lf 63796915) (lf 8457051554477080) (lf 63796915) (lf 63796915)) (node (lf 29046973636) (lf 15420836846656) (lf 29046973636) (lf 29046973636)) (node (lf 13097123365570644) (lf 6203737748031496) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 11415071237) (lf 17065547171372) (lf 11415071237) (lf 11415071237)) (node (lf 33603544234) (lf 8880226900676638) (lf 33603544234) (lf 33603544234)) (node (lf 114335) (lf 15347295998984) (lf 114335) (lf 114335)) (node (lf 66450668) (lf 11701385712654) (lf 66450668) (lf 66450668))) (node (node (lf 5299825684777029154) (lf 17347415701600) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 60658375) (lf 15420568410152) (lf 60658375) (lf 60658375)) (node (lf 119401) (lf 15348108648484) (lf 119401) (lf 119401)) (node (lf 207141) (lf 12254362756134) (lf 207141) (lf 207141))) (node (node (lf 62218925) (lf 27669331984) (lf 62218925) (lf 62218925)) (node (lf 32132931275) (lf 28476211246) (lf 32132931275) (lf 32132931275)) (node (lf 8460567284127916) (lf 16797529073712) (lf 8460567284127916) (lf 8460567284127916)) (node (lf 210263) (lf 16242520913976) (lf 210263) (lf 210263))))) (node (node (node (node (lf 4650039322884967428) (lf 199021) (lf 16799258171452) (lf 4650039322884967428)) (node (lf 14914706983) (lf 17070110579728) (lf 14914706983) (lf 14914706983)) (node (lf 13040393745) (lf 17350626701358) (lf 13040393745) (lf 13040393745)) (node (lf 15195757161) (lf 16247775352888) (lf 15195757161) (lf 15195757161))) (node (node (lf 19682827) (lf 17064347627544) (lf 19682827) (lf 19682827)) (node (lf 25684176535) (lf 8459662894612504) (lf 25684176535) (lf 25684176535)) (node (lf 114327) (lf 7895482428857416) (lf 114327) (lf 114327)) (node (lf 65400563) (lf 8315212405953544) (lf 65400563) (lf 65400563))) (node (node (lf 7656974857) (lf 14594750326842) (lf 7656974857) (lf 7656974857)) (node (lf 8470158879) (lf 14041878648872) (lf 8470158879) (lf 8470158879)) (node (lf 118435) (lf 15346760698894) (lf 118435) (lf 118435)) (node (lf 32825921) (lf 22027454484) (lf 32825921) (lf 32825921))) (node (node (lf 7663276581) (lf 17063668104208) (lf 7663276581) (lf 7663276581)) (node (lf 31325523593) (lf 17340426116140) (lf 31325523593) (lf 31325523593)) (node (lf 16524007557320) (lf 15350793537574) (lf 16524007557320) (lf 16524007557320)) (node (lf 199987) (lf 8174891796815914) (lf 199987) (lf 199987)))) (node (node (node (lf 5509637) (lf 201607) (lf 5509637) (lf 5509637)) (node (lf 15179471401) (lf 8736602387921944) (lf 15179471401) (lf 15179471401)) (node (lf 30253883085) (lf 14181197185082) (lf 30253883085) (lf 30253883085)) (node (lf 29676081) (lf 15350799829054) (lf 29676081) (lf 29676081))) (node (node (lf 10611335695) (lf 16514593382430) (lf 10611335695) (lf 10611335695)) (node (lf 7664849433) (lf 7189452882466846) (lf 7664849433) (lf 7664849433)) (node (lf 65385173) (lf 7895895282591820) (lf 65385173) (lf 65385173)) (node (lf 33481405113) (lf 6908799584595976) (lf 33481405113) (lf 33481405113))) (node (node (lf 10066995192540174) (lf 33337176128) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 17071665) (lf 33855396904) (lf 17071665) (lf 17071665)) (node (lf 30722597) (lf 15972886433806) (lf 30722597) (lf 30722597)) (node (lf 201993) (lf 6696735035905060) (lf 201993) (lf 201993))) (node (node (lf 5372023466279846922) (lf 13766999693328) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 20748875) (lf 8739491290320940) (lf 20748875) (lf 20748875)) (node (lf 65918635) (lf 14525355555882) (lf 65918635) (lf 65918635)) (node (lf 198981) (lf 8601227433662506) (lf 198981) (lf 198981)))) (node (node (node (lf 10235399) (lf 26221245456) (lf 10235399) (lf 10235399)) (node (lf 63005356) (lf 7259820821862424) (lf 63005356) (lf 63005356)) (node (lf 43603) (lf 14595394670656) (lf 43603) (lf 43603)) (node (lf 16593399685296) (lf 16799283079276) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 10884489737) (lf 26217578540) (lf 10884489737) (lf 10884489737)) (node (lf 95803) (lf 7049677465744414) (lf 95803) (lf 95803)) (node (lf 128735) (lf 8883532683341908) (lf 128735) (lf 128735)) (node (lf 129661) (lf 8316999112361992) (lf 129661) (lf 129661))) (node (node (lf 91811) (lf 14596229081166) (lf 91811) (lf 91811)) (node (lf 30791799493) (lf 28476211240) (lf 30791799493) (lf 30791799493)) (node (lf 27577895) (lf 29981968404) (lf 27577895) (lf 27577895)) (node (lf 217369) (lf 16377276037156) (lf 217369) (lf 217369))) (node (node (lf 8200149541) (lf 24444431376) (lf 8200149541) (lf 8200149541)) (node (lf 54893253) (lf 8882977558814764) (lf 54893253) (lf 54893253)) (node (lf 34019333805) (lf 14524551819312) (lf 34019333805) (lf 34019333805)) (node (lf 210255) (lf 8598067143015472) (lf 210255) (lf 210255)))) (node (node (node (lf 9808654857) (lf 33328787472) (lf 9808654857) (lf 9808654857)) (node (lf 64320179) (lf 14176633782296) (lf 64320179) (lf 64320179)) (node (lf 45591) (lf 15421642156096) (lf 45591) (lf 45591)) (node (lf 65399539) (lf 8174062599686152) (lf 65399539) (lf 65399539))) (node (node (lf 18977856170500) (lf 30107549742) (lf 18977856170500) (lf 18977856170500)) (node (lf 21723960603692) (lf 8880501778585630) (lf 21723960603692) (lf 21723960603692)) (node (lf 30257295568) (lf 14524541333512) (lf 30257295568) (lf 30257295568)) (node (lf 61039) (lf 6908250634084366) (lf 61039) (lf 61039))) (node (node (lf 31052353159) (lf 17350645315704) (lf 31052353159) (lf 31052353159)) (node (lf 8106588688450694) (lf 15420836846632) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 16267907625) (lf 15349987703844) (lf 16267907625) (lf 16267907625)) (node (lf 202023) (lf 8597653483974694) (lf 202023) (lf 202023))) (node (node (lf 8468586027) (lf 33317486608) (lf 8468586027) (lf 8468586027)) (node (lf 32132404879) (lf 33855406126) (lf 32132404879) (lf 32132404879)) (node (lf 122479) (lf 14526162962482) (lf 122479) (lf 122479)) (node (lf 212315) (lf 15968447265852) (lf 212315) (lf 212315))))) (node (node (node (node (lf 83589) (lf 209261) (lf 8388199738548286) (lf 83589)) (node (lf 5444222897855679502) (lf 17070915889168) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10891858449) (lf 14592978747446) (lf 10891858449) (lf 10891858449)) (node (lf 29679209) (lf 28371355708) (lf 29679209) (lf 29679209))) (node (node (lf 44899979) (lf 13423424854046) (lf 44899979) (lf 44899979)) (node (lf 25683650215) (lf 8883524630278168) (lf 25683650215) (lf 25683650215)) (node (lf 111193) (lf 8458844703336520) (lf 111193) (lf 111193)) (node (lf 64868023) (lf 6697143594672136) (lf 64868023) (lf 64868023))) (node (node (lf 24870465161) (lf 17068651507770) (lf 24870465161) (lf 24870465161)) (node (lf 25684700831) (lf 17065547159592) (lf 25684700831) (lf 25684700831)) (node (lf 124611) (lf 15348102881294) (lf 124611) (lf 124611)) (node (lf 31769153) (lf 25517651988) (lf 31769153) (lf 31769153))) (node (node (lf 14107824677) (lf 24441802768) (lf 14107824677) (lf 14107824677)) (node (lf 31325522569) (lf 13766999703596) (lf 31325522569) (lf 31325522569)) (node (lf 120427) (lf 16246160021542) (lf 120427) (lf 120427)) (node (lf 214327) (lf 12667216490538) (lf 214327) (lf 214327)))) (node (node (node (lf 18098693) (lf 215423) (lf 18098693) (lf 18098693)) (node (lf 8737018385) (lf 12527360036888) (lf 8737018385) (lf 8737018385)) (node (lf 32405562063) (lf 17067426218042) (lf 32405562063) (lf 32405562063)) (node (lf 32409246417) (lf 16797532743742) (lf 32409246417) (lf 32409246417))) (node (node (lf 4866635141830415366) (lf 17343522076702) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 16257413673) (lf 8737565265909790) (lf 16257413673) (lf 16257413673)) (node (lf 59093657) (lf 8741144852742220) (lf 59093657) (lf 59093657)) (node (lf 8777846451450040) (lf 13487288907784) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 81561) (lf 14183098522696) (lf 81561) (lf 81561)) (node (lf 17068593) (lf 16517131430952) (lf 17068593) (lf 17068593)) (node (lf 61196997) (lf 16385203297294) (lf 61196997) (lf 61196997)) (node (lf 211217) (lf 12116655366180) (lf 211217) (lf 211217))) (node (node (lf 12804953031818) (lf 16515789248528) (lf 12804953031818) (lf 12804953031818)) (node (lf 54367883) (lf 8739766168229932) (lf 54367883) (lf 54367883)) (node (lf 16806894157) (lf 14527771484202) (lf 16806894157) (lf 16806894157)) (node (lf 206149) (lf 8316179847344176) (lf 206149) (lf 206149)))) (node (node (node (lf 52236935) (lf 26894700560) (lf 52236935) (lf 52236935)) (node (lf 10770410849977362) (lf 8878301950007320) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 108179) (lf 17344184225856) (lf 108179) (lf 108179)) (node (lf 30729779) (lf 9776435043336) (lf 30729779) (lf 30729779))) (node (node (lf 9575653213215752) (lf 14044990838828) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 16524801579) (lf 14177439088670) (lf 16524801579) (lf 16524801579)) (node (lf 33612735690) (lf 8883536441438320) (lf 33612735690) (lf 33612735690)) (node (lf 32827965) (lf 8388192490790920) (lf 32827965) (lf 32827965))) (node (node (lf 5263725831013024772) (lf 15421668114516) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8036082504795268) (lf 33855406120) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 61198023) (lf 31197024276) (lf 61198023) (lf 61198023)) (node (lf 215327) (lf 8389845516341284) (lf 215327) (lf 215327))) (node (node (lf 23801976485) (lf 13768878748688) (lf 23801976485) (lf 23801976485)) (node (lf 106063) (lf 14180660309038) (lf 106063) (lf 106063)) (node (lf 34020383437) (lf 15349990849584) (lf 34020383437) (lf 34020383437)) (node (lf 221519) (lf 8389847126954032) (lf 221519) (lf 221519)))) (node (node (node (lf 4758337233298133510) (lf 13421544225816) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 32797451428) (lf 17062862815256) (lf 32797451428) (lf 32797451428)) (node (lf 60951) (lf 16522768597056) (lf 60951) (lf 60951)) (node (lf 34022484693) (lf 6485350165793800) (lf 34022484693) (lf 34022484693))) (node (node (lf 14430743) (lf 33865660462) (lf 14430743) (lf 14430743)) (node (lf 97855) (lf 8740314044999710) (lf 97855) (lf 97855)) (node (lf 58983) (lf 15349980363784) (lf 58983) (lf 58983)) (node (lf 64113) (lf 13488094214158) (lf 64113) (lf 64113))) (node (node (lf 15829951136902) (lf 20417884176) (lf 15829951136902) (lf 15829951136902)) (node (lf 14114132549) (lf 17345794844712) (lf 14114132549) (lf 14114132549)) (node (lf 6489412817325690920) (lf 16385209064484) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 197931) (lf 15965226039334) (lf 197931) (lf 197931))) (node (node (lf 6589009423) (lf 14595394670608) (lf 6589009423) (lf 6589009423)) (node (lf 8389164252632206) (lf 16520084232238) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 29150767) (lf 16385212734514) (lf 29150767) (lf 29150767)) (node (lf 213345) (lf 14319978842172) (lf 213345) (lf 213345))))) (node (node (node (node (lf 83591) (lf 218023) (lf 8317831799152708) (lf 83591)) (node (lf 15179472429) (lf 17347405463568) (lf 15179472429) (lf 15179472429)) (node (lf 15192072777) (lf 17341768302646) (lf 15192072777) (lf 15192072777)) (node (lf 29679153) (lf 31193878588) (lf 29679153) (lf 29679153))) (node (node (lf 105099) (lf 13765814292510) (lf 105099) (lf 105099)) (node (lf 8668436978558102) (lf 12803044298782) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 23374361) (lf 8742243827507272) (lf 23374361) (lf 23374361)) (node (lf 16271069753) (lf 8315624722817032) (lf 16271069753) (lf 16271069753))) (node (node (lf 29173822089) (lf 27431573568) (lf 29173822089) (lf 29173822089)) (node (lf 50164894) (lf 16800808) (lf 50164894) (lf 50164894)) (node (lf 28627557) (lf 15349176627214) (lf 28627557) (lf 28627557)) (node (lf 201987) (lf 6203878945082404) (lf 201987) (lf 201987))) (node (node (lf 14105727497) (lf 27669319696) (lf 14105727497) (lf 14105727497)) (node (lf 31329718921) (lf 15416273436716) (lf 31329718921) (lf 31329718921)) (node (lf 28087851) (lf 16797526452262) (lf 28087851) (lf 28087851)) (node (lf 205113) (lf 14316489177130) (lf 205113) (lf 205113)))) (node (node (node (lf 51712645) (lf 21917347856) (lf 51712645) (lf 51712645)) (node (lf 5478632320136138768) (lf 14039194292248) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 32405562057) (lf 8458293068470330) (lf 32405562057) (lf 32405562057)) (node (lf 32409232049) (lf 16247781644368) (lf 32409232049) (lf 32409232049))) (node (node (lf 14177456166022) (lf 51150888) (lf 14177456166022) (lf 14177456166022)) (node (lf 10985779033828392) (lf 21223201822) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 47691) (lf 8459670142369870) (lf 47691) (lf 47691)) (node (lf 32831035) (lf 16373517940744) (lf 32831035) (lf 32831035))) (node (node (lf 58801304) (lf 17069324955720) (lf 58801304) (lf 58801304)) (node (lf 102083) (lf 13768878748712) (lf 102083) (lf 102083)) (node (lf 62245541) (lf 28364526612) (lf 62245541) (lf 62245541)) (node (lf 220433) (lf 8315628480913444) (lf 220433) (lf 220433))) (node (node (lf 16105366963338) (lf 24979725328) (lf 16105366963338) (lf 16105366963338)) (node (lf 5984586550283113540) (lf 8880641096588332) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6561189211801688108) (lf 16246161070122) (lf 6561189211801688108) (lf 6561189211801688108)) (node (lf 214345) (lf 15966568216624) (lf 214345) (lf 214345)))) (node (node (node (lf 43855495) (lf 27700010000) (lf 43855495) (lf 43855495)) (node (lf 49114803) (lf 8456776676568088) (lf 49114803) (lf 49114803)) (node (lf 6128983214411523140) (lf 16520084232256) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8813030826419378) (lf 18269349896) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 7088659) (lf 15419380383788) (lf 7088659) (lf 7088659)) (node (lf 33737762475) (lf 17063668121630) (lf 33737762475) (lf 33737762475)) (node (lf 32815701) (lf 15346490689544) (lf 32815701) (lf 32815701)) (node (lf 16807942717) (lf 19074656270) (lf 16807942717) (lf 16807942717))) (node (node (lf 60119717) (lf 16522781974624) (lf 60119717) (lf 60119717)) (node (lf 20746823) (lf 16519547359272) (lf 20746823) (lf 20746823)) (node (lf 62770855) (lf 15346766466084) (lf 62770855) (lf 62770855)) (node (lf 198949) (lf 12116923801638) (lf 198949) (lf 198949))) (node (node (lf 31855040165) (lf 16517668303888) (lf 31855040165) (lf 31855040165)) (node (lf 11757088458443790) (lf 15418152481838) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 34019330733) (lf 16247773255728) (lf 34019330733) (lf 34019330733)) (node (lf 212309) (lf 13081412925496) (lf 212309) (lf 212309)))) (node (node (node (lf 13764332424324) (lf 14040690628632) (lf 13764332424324) (lf 13764332424324)) (node (lf 93751) (lf 8739488605966360) (lf 93751) (lf 93751)) (node (lf 111303) (lf 17349552955456) (lf 111303) (lf 111303)) (node (lf 66448101) (lf 8174200038640648) (lf 66448101) (lf 66448101))) (node (node (lf 48050839) (lf 14044993460278) (lf 48050839) (lf 48050839)) (node (lf 17071663) (lf 8742238190362654) (lf 17071663) (lf 17071663)) (node (lf 118501) (lf 15352396292104) (lf 118501) (lf 118501)) (node (lf 62049) (lf 16374323247118) (lf 62049) (lf 62049))) (node (node (lf 5513169417) (lf 17062862794768) (lf 5513169417) (lf 5513169417)) (node (lf 5912387943877872708) (lf 17074673999912) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407670473) (lf 14523743888422) (lf 32407670473) (lf 32407670473)) (node (lf 208171) (lf 7331428396203046) (lf 208171) (lf 208171))) (node (node (lf 14911036943) (lf 17344184225808) (lf 14911036943) (lf 14911036943)) (node (lf 10892384841) (lf 17344989535278) (lf 10892384841) (lf 10892384841)) (node (lf 32409243343) (lf 29978818616) (lf 32409243343) (lf 32409243343)) (node (lf 221537) (lf 15970863194172) (lf 221537) (lf 221537)))))) (node (node (node (node (node (lf 5639) (lf 204137) (lf 16386402865212) (lf 5639)) (node (lf 14914706987) (lf 17344721098768) (lf 14914706987) (lf 14914706987)) (node (lf 15187877449) (lf 17347405463598) (lf 15187877449) (lf 15187877449)) (node (lf 32275025102) (lf 15971286831160) (lf 32275025102) (lf 32275025102))) (node (node (lf 71179) (lf 15419375140888) (lf 71179) (lf 71179)) (node (lf 25684176563) (lf 8880638412233752) (lf 25684176563) (lf 25684176563)) (node (lf 108183) (lf 8458294947518536) (lf 108183) (lf 108183)) (node (lf 62071) (lf 6907837511914504) (lf 62071) (lf 62071))) (node (node (lf 48049799) (lf 14044994508858) (lf 48049799) (lf 48049799)) (node (lf 8471207455) (lf 12804923349032) (lf 8471207455) (lf 8471207455)) (node (lf 120551) (lf 16795907975176) (lf 120551) (lf 120551)) (node (lf 32830049) (lf 8319473818849294) (lf 32830049) (lf 32830049))) (node (node (lf 7661178377) (lf 21223193616) (lf 7661178377) (lf 7661178377)) (node (lf 27030030985) (lf 15416273427500) (lf 27030030985) (lf 27030030985)) (node (lf 33483510473) (lf 29974100006) (lf 33483510473) (lf 33483510473)) (node (lf 203057) (lf 12117460672554) (lf 203057) (lf 203057)))) (node (node (node (lf 99987) (lf 203659) (lf 99987) (lf 99987)) (node (lf 15179472401) (lf 10878095211544) (lf 15179472401) (lf 15179472401)) (node (lf 6056785156821782544) (lf 8882978900992054) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 29678129) (lf 32002333756) (lf 29678129) (lf 29678129))) (node (node (lf 73231) (lf 14590448019486) (lf 73231) (lf 73231)) (node (lf 8739122729) (lf 17338547064862) (lf 8739122729) (lf 8739122729)) (node (lf 31765017) (lf 8458432923343948) (lf 31765017) (lf 31765017)) (node (lf 33484559065) (lf 7330599735944200) (lf 33484559065) (lf 33484559065))) (node (node (lf 19662099985430) (lf 32255041600) (lf 19662099985430) (lf 19662099985430)) (node (lf 17071677) (lf 30089960488) (lf 17071677) (lf 17071677)) (node (lf 28625477) (lf 15350787246094) (lf 28625477) (lf 28625477)) (node (lf 213919) (lf 8385310030842916) (lf 213919) (lf 213919))) (node (node (lf 7931188747) (lf 33855393808) (lf 7931188747) (lf 7931188747)) (node (lf 8177645701663880) (lf 7472853885685804) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 65920747) (lf 15349183967274) (lf 65920747) (lf 65920747)) (node (lf 211265) (lf 8316591358901290) (lf 211265) (lf 211265)))) (node (node (node (lf 3936775) (lf 51141648) (lf 3936775) (lf 3936775)) (node (lf 90796) (lf 17337741758488) (lf 90796) (lf 90796)) (node (lf 16522794081480) (lf 8742241948459066) (lf 16522794081480) (lf 16522794081480)) (node (lf 16593399697616) (lf 16386432490600) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 6581132809) (lf 23128202284) (lf 6581132809) (lf 6581132809)) (node (lf 33468804761) (lf 12528167971870) (lf 33468804761) (lf 33468804761)) (node (lf 63003) (lf 8881883415887956) (lf 63003) (lf 63003)) (node (lf 65922747) (lf 8386955540200456) (lf 65922747) (lf 65922747))) (node (node (lf 84643) (lf 17069861826636) (lf 84643) (lf 84643)) (node (lf 5840189336398889988) (lf 26862452776) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 28368203796) (lf 29151847) (lf 29151847)) (node (lf 211225) (lf 14315683870756) (lf 211225) (lf 211225))) (node (node (lf 8199099941) (lf 32241638416) (lf 8199099941) (lf 8199099941)) (node (lf 11688645606021700) (lf 8741140557774892) (lf 11688645606021700) (lf 11688645606021700)) (node (lf 32408721101) (lf 16797527500842) (lf 32408721101) (lf 32408721101)) (node (lf 215373) (lf 7331429738380336) (lf 215373) (lf 215373)))) (node (node (node (lf 5509489161) (lf 32255041552) (lf 5509489161) (lf 5509489161)) (node (lf 32664022707) (lf 8738526533284888) (lf 32664022707) (lf 32664022707)) (node (lf 32805858002) (lf 16520352668736) (lf 32805858002) (lf 32805858002)) (node (lf 13097123769010260) (lf 6485212726839304) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 18969802318852) (lf 26221245486) (lf 18969802318852) (lf 18969802318852)) (node (lf 8740173357) (lf 7473126884546590) (lf 8740173357) (lf 8740173357)) (node (lf 115297) (lf 14523467587592) (lf 115297) (lf 115297)) (node (lf 34022746348) (lf 6486038165872654) (lf 34022746348) (lf 34022746348))) (node (node (lf 5299825134215644166) (lf 17347424090208) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 52792967) (lf 16520084232232) (lf 52792967) (lf 52792967)) (node (lf 16267921993) (lf 15349182394404) (lf 16267921993) (lf 16267921993)) (node (lf 208165) (lf 12666679619622) (lf 208165) (lf 208165))) (node (node (lf 62216869) (lf 28476211216) (lf 62216869) (lf 62216869)) (node (lf 28105873039) (lf 30089969710) (lf 28105873039) (lf 28105873039)) (node (lf 8882986311850156) (lf 14524552343602) (lf 8882986311850156) (lf 8882986311850156)) (node (lf 214359) (lf 16379960391736) (lf 214359) (lf 214359))))) (node (node (node (node (lf 69253) (lf 200045) (lf 7331843934292030) (lf 69253)) (node (lf 14910508559) (lf 17344989535248) (lf 14910508559) (lf 14910508559)) (node (lf 15187877393) (lf 12806267106358) (lf 15187877393) (lf 15187877393)) (node (lf 29679213) (lf 16385214307384) (lf 29679213) (lf 29679213))) (node (node (lf 73355) (lf 17068642594840) (lf 73355) (lf 73355)) (node (lf 33201943223) (lf 8881875362824216) (lf 33201943223) (lf 33201943223)) (node (lf 126663) (lf 8458432386473032) (lf 126663) (lf 126663)) (node (lf 65400551) (lf 8385581150655496) (lf 65400551) (lf 65400551))) (node (node (lf 9857674860046344) (lf 15419384053818) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16543279) (lf 14179318126632) (lf 16543279) (lf 16543279)) (node (lf 124651) (lf 14522663851022) (lf 124651) (lf 124651)) (node (lf 32817729) (lf 22295890964) (lf 32817729) (lf 32817729))) (node (node (lf 6587435529) (lf 17338547059728) (lf 6587435529) (lf 6587435529)) (node (lf 31327621829) (lf 12530047020076) (lf 31327621829) (lf 31327621829)) (node (lf 17073763371208) (lf 15352404156454) (lf 17073763371208) (lf 17073763371208)) (node (lf 202035) (lf 8315629286219818) (lf 202035) (lf 202035)))) (node (node (node (lf 9703941) (lf 213919) (lf 9703941) (lf 9703941)) (node (lf 8737020433) (lf 8877339877325848) (lf 8737020433) (lf 8737020433)) (node (lf 32401366733) (lf 14593515618362) (lf 32401366733) (lf 32401366733)) (node (lf 15194169905) (lf 15972899016766) (lf 15194169905) (lf 15194169905))) (node (node (lf 10615529999) (lf 16518888349726) (lf 10615529999) (lf 10615529999)) (node (lf 16255315497) (lf 7259821627168798) (lf 16255315497) (lf 16255315497)) (node (lf 56994457) (lf 8458845240207436) (lf 56994457) (lf 56994457)) (node (lf 17144231350488) (lf 7331012052807688) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 41758351) (lf 33865660480) (lf 41758351) (lf 41758351)) (node (lf 8740172337) (lf 12806265531432) (lf 8740172337) (lf 8740172337)) (node (lf 26511909) (lf 16246153730062) (lf 26511909) (lf 26511909)) (node (lf 206089) (lf 7330053738222628) (lf 206089) (lf 206089))) (node (node (lf 5372024290913567754) (lf 14041878648848) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 54368971) (lf 8880228779724844) (lf 54368971) (lf 54368971)) (node (lf 61707947) (lf 15349989276714) (lf 61707947) (lf 61707947)) (node (lf 200005) (lf 12255704933424) (lf 200005) (lf 200005)))) (node (node (node (lf 37556871) (lf 42762256) (lf 37556871) (lf 37556871)) (node (lf 123057) (lf 7893139524179992) (lf 123057) (lf 123057)) (node (lf 109267) (lf 15420031537216) (lf 109267) (lf 109267)) (node (lf 16593398636720) (lf 16799286225004) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 18698144586760) (lf 13767023562796) (lf 18698144586760) (lf 18698144586760)) (node (lf 8471737899) (lf 8457052359783454) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 8742247048732768) (lf 108235) (lf 108235)) (node (lf 32831085) (lf 8387367857063944) (lf 32831085) (lf 32831085))) (node (node (lf 84517) (lf 15420862808142) (lf 84517) (lf 84517)) (node (lf 30791801541) (lf 30089969704) (lf 30791801541) (lf 30791801541)) (node (lf 29150759) (lf 28374507540) (lf 29150759) (lf 29150759)) (node (lf 220441) (lf 16789594470436) (lf 220441) (lf 220441))) (node (node (lf 14642600485) (lf 14592978742288) (lf 14642600485) (lf 14642600485)) (node (lf 62235341) (lf 8883527314632748) (lf 62235341) (lf 62235341)) (node (lf 34020383461) (lf 15349185540144) (lf 34020383461) (lf 34020383461)) (node (lf 213327) (lf 7331842055243824) (lf 213327) (lf 213327)))) (node (node (node (lf 4757210232804084740) (lf 33337176080) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 64317093) (lf 14588952215576) (lf 64317093) (lf 64317093)) (node (lf 42567) (lf 16521157978176) (lf 42567) (lf 42567)) (node (lf 34021435093) (lf 8314800089090056) (lf 34021435093) (lf 34021435093))) (node (node (lf 77335) (lf 30115938350) (lf 77335) (lf 77335)) (node (lf 11126791401141292) (lf 8739901728136222) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 52837) (lf 15349175054344) (lf 52837) (lf 52837)) (node (lf 56895) (lf 12251141530638) (lf 56895) (lf 56895))) (node (node (lf 24471487622) (lf 11840162639888) (lf 24471487622) (lf 24471487622)) (node (lf 102985) (lf 17344989535272) (lf 102985) (lf 102985)) (node (lf 6489413298765219912) (lf 15972892200996) (lf 6489413298765219912) (lf 6489413298765219912)) (node (lf 207143) (lf 13078997006374) (lf 207143) (lf 207143))) (node (node (lf 6589011471) (lf 33855406096) (lf 6589011471) (lf 6589011471)) (node (lf 32132402831) (lf 16519547359278) (lf 32132402831) (lf 32132402831)) (node (lf 29679183) (lf 14527773581362) (lf 29679183) (lf 29679183)) (node (lf 217435) (lf 16243326221372) (lf 217435) (lf 217435))))) (node (node (node (node (lf 99973) (lf 197999) (lf 8319480261300286) (lf 99973)) (node (lf 90673) (lf 17345794844688) (lf 90673) (lf 90673)) (node (lf 15192072781) (lf 15417615614006) (lf 15192072781) (lf 15192072781)) (node (lf 15195755089) (lf 29981968444) (lf 15195755089) (lf 15195755089))) (node (node (lf 53288587) (lf 13425303909406) (lf 53288587) (lf 53288587)) (node (lf 24608853655) (lf 11840967954462) (lf 24608853655) (lf 24608853655)) (node (lf 25473621) (lf 8459669337063496) (lf 25473621) (lf 25473621)) (node (lf 127609) (lf 6908249828777992) (lf 127609) (lf 127609))) (node (node (lf 48575113) (lf 17343529416762) (lf 48575113) (lf 48575113)) (node (lf 25684438174) (lf 17340426115112) (lf 25684438174) (lf 25684438174)) (node (lf 100003) (lf 14523737596942) (lf 100003) (lf 100003)) (node (lf 29672001) (lf 26324531220) (lf 29672001) (lf 29672001))) (node (node (lf 14103628297) (lf 24979722256) (lf 14103628297) (lf 14103628297)) (node (lf 31329723081) (lf 14041878659116) (lf 31329723081) (lf 31329723081)) (node (lf 29153899) (lf 16247770634278) (lf 29153899) (lf 29153899)) (node (lf 217399) (lf 8316179042037802) (lf 217399) (lf 217399)))) (node (node (node (lf 18106885) (lf 217471) (lf 18106885) (lf 18106885)) (node (lf 15183667753) (lf 12802238992408) (lf 15183667753) (lf 15183667753)) (node (lf 30253882057) (lf 17342305173562) (lf 30253882057) (lf 30253882057)) (node (lf 32409246385) (lf 15352412020804) (lf 32409246385) (lf 32409246385))) (node (node (lf 27824823947) (lf 23128201256) (lf 27824823947) (lf 27824823947)) (node (lf 16257413657) (lf 8878302755313694) (lf 16257413657) (lf 16257413657)) (node (lf 65385161) (lf 8881882342146124) (lf 65385161) (lf 65385161)) (node (lf 17144228196536) (lf 14311925774344) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 115359) (lf 14595423774792) (lf 115359) (lf 115359)) (node (lf 11263474171670576) (lf 17066889341992) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 61196965) (lf 16795909548046) (lf 61196965) (lf 61196965)) (node (lf 213265) (lf 6697147352768548) (lf 213265) (lf 213265))) (node (node (lf 16105367230114) (lf 17065547159568) (lf 16105367230114) (lf 16105367230114)) (node (lf 8247326714725514) (lf 8880503657633836) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 15195216429) (lf 15352405205034) (lf 15195216429) (lf 15195216429)) (node (lf 209221) (lf 13080339183664) (lf 209221) (lf 209221)))) (node (node (node (lf 39657095) (lf 27423184912) (lf 39657095) (lf 39657095)) (node (lf 10774259678340642) (lf 20417895448) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 109141) (lf 14183613110336) (lf 109141) (lf 109141)) (node (lf 65923827) (lf 6694807132445704) (lf 65923827) (lf 65923827))) (node (node (lf 18702447682056) (lf 14179340426284) (lf 18702447682056) (lf 18702447682056)) (node (lf 25684698795) (lf 14589757521950) (lf 25684698795) (lf 25684698795)) (node (lf 25475669) (lf 15343537888264) (lf 25475669) (lf 25475669)) (node (lf 32823901) (lf 8599298724896776) (lf 32823901) (lf 32823901))) (node (node (lf 10280713976038404) (lf 16521171361876) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 8036632260609156) (lf 14045636759592) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 61197991) (lf 31730751508) (lf 61197991) (lf 61197991)) (node (lf 217375) (lf 6204154091426854) (lf 217375) (lf 217375))) (node (node (lf 46488235) (lf 14043757704208) (lf 46488235) (lf 46488235)) (node (lf 14919441935) (lf 17341768297518) (lf 14919441935) (lf 14919441935)) (node (lf 34020383405) (lf 14526162438192) (lf 34020383405) (lf 34020383405)) (node (lf 203089) (lf 8390122004863024) (lf 203089) (lf 203089)))) (node (node (node (lf 4758337233298133508) (lf 13424765463576) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 64057522) (lf 17337741770776) (lf 64057522) (lf 64057522)) (node (lf 12041175985327126) (lf 17072526508096) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 66450165) (lf 11425702497288) (lf 66450165) (lf 66450165))) (node (node (lf 14433815) (lf 33874049070) (lf 14433815) (lf 14433815)) (node (lf 8740697631) (lf 8881051534403614) (lf 8740697631) (lf 8740697631)) (node (lf 58987) (lf 14526151952392) (lf 58987) (lf 58987)) (node (lf 64097) (lf 14312731080718) (lf 64097) (lf 64097))) (node (node (lf 15829951136902) (lf 14588952195088) (lf 15829951136902) (lf 15829951136902)) (node (lf 10890807817) (lf 16522768597032) (lf 10890807817) (lf 10890807817)) (node (lf 6489413298765205544) (lf 14522670142502) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 199979) (lf 16240104994854) (lf 199979) (lf 199979))) (node (node (lf 14911036967) (lf 15420031537168) (lf 14911036967) (lf 14911036967)) (node (lf 8389164252630158) (lf 17069842143278) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 29138479) (lf 16795918985266) (lf 29138479) (lf 29138479)) (node (lf 215393) (lf 15969252575292) (lf 215393) (lf 215393))))) (node (node (node (node (lf 99975) (lf 199029) (lf 8390129521055848) (lf 99975)) (node (lf 8737021481) (lf 17074673999888) (lf 8737021481) (lf 8737021481)) (node (lf 13040390673) (lf 8458842287417398) (lf 13040390673) (lf 13040390673)) (node (lf 15195742769) (lf 31197024316) (lf 15195742769) (lf 15195742769))) (node (node (lf 88709) (lf 13770109259806) (lf 88709) (lf 88709)) (node (lf 8668024526163094) (lf 21223198750) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 25473609) (lf 8882981316911176) (lf 25473609) (lf 25473609)) (node (lf 31773241) (lf 8385993467518984) (lf 31773241) (lf 31773241))) (node (node (lf 14868143221896) (lf 27700010048) (lf 14868143221896) (lf 14868143221896)) (node (lf 50162846) (lf 26862443560) (lf 50162846) (lf 50162846)) (node (lf 30724709) (lf 28357195790) (lf 30724709) (lf 30724709)) (node (lf 203659) (lf 6485353923890212) (lf 203659) (lf 203659))) (node (node (lf 14107824649) (lf 28476198928) (lf 14107824649) (lf 14107824649)) (node (lf 8177645701663940) (lf 16515789258796) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 62773995) (lf 14523476500522) (lf 62773995) (lf 62773995)) (node (lf 198973) (lf 15965762910250) (lf 198973) (lf 198973)))) (node (node (node (lf 84613) (lf 21918923792) (lf 84613) (lf 84613)) (node (lf 5480322201191733288) (lf 14588952203288) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 8459670569720008) (lf 8458842824288314) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32408720081) (lf 16385220598864) (lf 32408720081) (lf 32408720081))) (node (node (lf 27686409350) (lf 26894700584) (lf 27686409350) (lf 27686409350)) (node (lf 10985778093510680) (lf 15414394379294) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 47643) (lf 8741145121177678) (lf 47643) (lf 47643)) (node (lf 63035) (lf 16785836374024) (lf 63035) (lf 63035))) (node (node (lf 18979) (lf 17344202864712) (lf 18979) (lf 18979)) (node (lf 104131) (lf 14181197181992) (lf 104131) (lf 104131)) (node (lf 64342725) (lf 29975139348) (lf 64342725) (lf 64342725)) (node (lf 198933) (lf 12666411184164) (lf 198933) (lf 198933))) (node (node (lf 88621) (lf 16800784) (lf 88621) (lf 88621)) (node (lf 11687544482993220) (lf 7895890987624492) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 6561611630829410348) (lf 16247771682858) (lf 6561611630829410348) (lf 6561611630829410348)) (node (lf 216393) (lf 16241447172144) (lf 216393) (lf 216393)))) (node (node (node (lf 52252295) (lf 28496930832) (lf 52252295) (lf 52252295)) (node (lf 48064147) (lf 8738251655375896) (lf 48064147) (lf 48064147)) (node (lf 6128138514200037396) (lf 17069842143296) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125557) (lf 14311925753864) (lf 125557) (lf 125557))) (node (node (lf 13380115) (lf 16515802652716) (lf 13380115) (lf 13380115)) (node (lf 25550480554) (lf 17338547077150) (lf 25550480554) (lf 25550480554)) (node (lf 32815693) (lf 14522125405192) (lf 32815693) (lf 32815693)) (node (lf 34023009005) (lf 11289068849166) (lf 34023009005) (lf 34023009005))) (node (node (lf 15691169481860) (lf 16522790363232) (lf 15691169481860) (lf 15691169481860)) (node (lf 27038279) (lf 17069305270312) (lf 27038279) (lf 27038279)) (node (lf 64868007) (lf 14522669618212) (lf 64868007) (lf 64868007)) (node (lf 199973) (lf 6697147621204006) (lf 199973) (lf 199973))) (node (node (lf 62216875) (lf 17067426214928) (lf 62216875) (lf 62216875)) (node (lf 11759150178276366) (lf 26862452782) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 34019318445) (lf 16383601597488) (lf 34019318445) (lf 34019318445)) (node (lf 214357) (lf 13493731358776) (lf 214357) (lf 214357)))) (node (node (node (lf 26879528068) (lf 14044985595928) (lf 26879528068) (lf 26879528068)) (node (lf 7664854567) (lf 8880226095370264) (lf 7664854567) (lf 7664854567)) (node (lf 126681) (lf 17350626701376) (lf 126681) (lf 126681)) (node (lf 66448085) (lf 8385306272746504) (lf 66448085) (lf 66448085))) (node (node (lf 41758355) (lf 16517144830006) (lf 41758355) (lf 41758355)) (node (lf 17071647) (lf 8882975679766558) (lf 17071647) (lf 17071647)) (node (lf 120549) (lf 15972884860936) (lf 120549) (lf 120549)) (node (lf 62017) (lf 16786641680398) (lf 62017) (lf 62017))) (node (node (lf 14103629349) (lf 17337741750288) (lf 14103629349) (lf 14103629349)) (node (lf 5911824443228325896) (lf 17349552955432) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 33481412297) (lf 15348377609254) (lf 33481412297) (lf 33481412297)) (node (lf 216367) (lf 8316590822030374) (lf 216367) (lf 216367))) (node (node (lf 8468059687) (lf 14183613110288) (lf 8468059687) (lf 8468059687)) (node (lf 13040393805) (lf 17070915889198) (lf 13040393805) (lf 13040393805)) (node (lf 16524813913294) (lf 15349992946744) (lf 16524813913294) (lf 16524813913294)) (node (lf 200035) (lf 16245742149692) (lf 200035) (lf 200035)))))) (node (node (node (node (node (lf 9735) (lf 207209) (lf 16798721298492) (lf 9735)) (node (lf 14910510607) (lf 15420836846608) (lf 14910510607) (lf 14910510607)) (node (lf 10892382737) (lf 17074673999918) (lf 10892382737) (lf 10892382737)) (node (lf 32139496654) (lf 15972897443896) (lf 32139496654) (lf 32139496654))) (node (node (lf 11279883) (lf 16514591809560) (lf 11279883) (lf 11279883)) (node (lf 24878343847) (lf 8740313239693336) (lf 24878343847) (lf 24878343847)) (node (lf 114375) (lf 8739769926326344) (lf 114375) (lf 114375)) (node (lf 31780407) (lf 7330049980126216) (lf 31780407) (lf 31780407))) (node (node (lf 78361) (lf 14181219474490) (lf 78361) (lf 78361)) (node (lf 16545327) (lf 23102249000) (lf 16545327) (lf 16545327)) (node (lf 124647) (lf 28357175310) (lf 124647) (lf 124647)) (node (lf 32830017) (lf 8389842563551246) (lf 32830017) (lf 32830017))) (node (node (lf 14107824679) (lf 14589757504528) (lf 14107824679) (lf 14107824679)) (node (lf 31327621831) (lf 16515789249580) (lf 31327621831) (lf 31327621831)) (node (lf 8742248285587656) (lf 15349988228134) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 208177) (lf 6697148158074922) (lf 208177) (lf 208177)))) (node (node (node (lf 6836920372497540) (lf 215971) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8737020457) (lf 7047752515075096) (lf 8737020457) (lf 8737020457)) (node (lf 6056785156821258256) (lf 13768878751802) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 15195218481) (lf 32804497468) (lf 15195218481) (lf 15195218481))) (node (node (lf 4165213707) (lf 14594742986782) (lf 4165213707) (lf 4165213707)) (node (lf 8739122713) (lf 11840973199390) (lf 8739122713) (lf 8739122713)) (node (lf 59093717) (lf 8739907902151756) (lf 59093717) (lf 59093717)) (node (lf 33484559033) (lf 8175024672367624) (lf 33484559033) (lf 33484559033))) (node (node (lf 19662099985422) (lf 32263430208) (lf 19662099985422) (lf 19662099985422)) (node (lf 8740696625) (lf 32241638440) (lf 8740696625) (lf 8740696625)) (node (lf 28625445) (lf 15352397864974) (lf 28625445) (lf 28625445)) (node (lf 222127) (lf 6204153822991396) (lf 222127) (lf 222127))) (node (node (lf 5370334616419582986) (lf 23097530384) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8177645701662856) (lf 7895066353897516) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62772939) (lf 28364535850) (lf 62772939) (lf 62772939)) (node (lf 219457) (lf 7331841249937450) (lf 219457) (lf 219457)))) (node (node (node (lf 10228231) (lf 26220194832) (lf 10228231) (lf 10228231)) (node (lf 63005356) (lf 11840167893016) (lf 63005356) (lf 63005356)) (node (lf 16522794080456) (lf 14045636759616) (lf 16522794080456) (lf 16522794080456)) (node (lf 16593399697584) (lf 16798746208360) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 10876100105) (lf 26217569324) (lf 10876100105) (lf 10876100105)) (node (lf 65368729) (lf 8456777481874462) (lf 65368729) (lf 65368729)) (node (lf 12182188888462362) (lf 8742245438120020) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 65918651) (lf 7331836686534664) (lf 65918651) (lf 65918651))) (node (node (lf 85667) (lf 17344739735628) (lf 85667) (lf 85667)) (node (lf 5840189336935760900) (lf 27400372264) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 31248999) (lf 55343124) (lf 31248999) (lf 31248999)) (node (lf 213273) (lf 15964957603876) (lf 213273) (lf 213273))) (node (node (lf 14641550885) (lf 33317477392) (lf 14641550885) (lf 14641550885)) (node (lf 62233291) (lf 8881878047178796) (lf 62233291) (lf 62233291)) (node (lf 32408721069) (lf 14523746509872) (lf 32408721069) (lf 32408721069)) (node (lf 216397) (lf 8316592164207664) (lf 216397) (lf 216397)))) (node (node (node (lf 9804456457) (lf 32241649168) (lf 9804456457) (lf 9804456457)) (node (lf 8527424342803602) (lf 13764315349016) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 32805070020) (lf 17070110579776) (lf 32805070020) (lf 32805070020)) (node (lf 34022484723) (lf 11288263542792) (lf 34022484723) (lf 34022484723))) (node (node (lf 9716662359303172) (lf 42762286) (lf 9716662359303172) (lf 9716662359303172)) (node (lf 16794286651) (lf 8458289310373918) (lf 16794286651) (lf 16794286651)) (node (lf 24202299093072) (lf 15348101308424) (lf 24202299093072) (lf 24202299093072)) (node (lf 66447596) (lf 12113702576142) (lf 66447596) (lf 66447596))) (node (node (lf 5299825683971458054) (lf 17074693664880) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 60661447) (lf 17069842143272) (lf 60661447) (lf 60661447)) (node (lf 16270021193) (lf 28362962980) (lf 16270021193) (lf 16270021193)) (node (lf 197927) (lf 6697697377021990) (lf 197927) (lf 197927))) (node (node (lf 16241464267940) (lf 30089969680) (lf 16241464267940) (lf 16241464267940)) (node (lf 32132931215) (lf 32241647662) (lf 32132931215) (lf 32132931215)) (node (lf 8882779749193900) (lf 28366633010) (lf 8882779749193900) (lf 8882779749193900)) (node (lf 221527) (lf 13494536666172) (lf 221527) (lf 221527))))) (node (node (node (node (lf 71301) (lf 203117) (lf 8176268870715454) (lf 71301)) (node (lf 14914706959) (lf 15421642156048) (lf 14914706959) (lf 14914706959)) (node (lf 13040392777) (lf 8457055581008950) (lf 13040392777) (lf 13040392777)) (node (lf 15195757137) (lf 16795920558136) (lf 15195757137) (lf 15195757137))) (node (node (lf 87691) (lf 17343520503832) (lf 87691) (lf 87691)) (node (lf 24878337687) (lf 8742237385056280) (lf 24878337687) (lf 24878337687)) (node (lf 126615) (lf 8739907365280840) (lf 126615) (lf 126615)) (node (lf 65400503) (lf 6486037360566280) (lf 65400503) (lf 65400503))) (node (node (lf 9857679021583368) (lf 16517681700922) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 16543263) (lf 15416273426472) (lf 16543263) (lf 16543263)) (node (lf 120515) (lf 15347297571854) (lf 120515) (lf 120515)) (node (lf 31777377) (lf 23638073364) (lf 31777377) (lf 31777377))) (node (node (lf 14105727525) (lf 23097004048) (lf 14105727525) (lf 14105727525)) (node (lf 28104297097) (lf 8457054238831660) (lf 28104297097) (lf 28104297097)) (node (lf 17074703682760) (lf 15971282112550) (lf 17074703682760) (lf 17074703682760)) (node (lf 210231) (lf 8385998030921770) (lf 210231) (lf 210231)))) (node (node (node (lf 18092549) (lf 210303) (lf 18092549) (lf 18092549)) (node (lf 15183667757) (lf 11840162648088) (lf 15183667757) (lf 15183667757)) (node (lf 30253883081) (lf 15418152484922) (lf 30253883081) (lf 30253883081)) (node (lf 29663793) (lf 16247776925758) (lf 29663793) (lf 29663793))) (node (node (lf 10615537167) (lf 17068644167710) (lf 10615537167) (lf 10615537167)) (node (lf 16255315481) (lf 7470927861274654) (lf 16255315481) (lf 16255315481)) (node (lf 59093705) (lf 8740320219015244) (lf 59093705) (lf 59093705)) (node (lf 17144231350456) (lf 8175436989231112) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 50151055) (lf 33874049088) (lf 50151055) (lf 50151055)) (node (lf 17070649) (lf 24444431400) (lf 17070649) (lf 17070649)) (node (lf 62247653) (lf 16247764342798) (lf 62247653) (lf 62247653)) (node (lf 197903) (lf 8174478674646052) (lf 197903) (lf 197903))) (node (node (lf 25144153739) (lf 14179318126608) (lf 25144153739) (lf 25144153739)) (node (lf 61709003) (lf 7895341231806508) (lf 61709003) (lf 61709003)) (node (lf 8812479994762410) (lf 14526160865322) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 202053) (lf 12668021796912) (lf 202053) (lf 202053)))) (node (node (node (lf 39654023) (lf 17596432) (lf 39654023) (lf 39654023)) (node (lf 63005356) (lf 8456089481795608) (lf 63005356) (lf 63005356)) (node (lf 108227) (lf 16519547359296) (lf 108227) (lf 108227)) (node (lf 16593130201264) (lf 5991119685426184) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 18702439554056) (lf 13770112929836) (lf 18702439554056) (lf 18702439554056)) (node (lf 8202774059) (lf 13765120655390) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 8882984538136672) (lf 128723) (lf 128723)) (node (lf 32831037) (lf 8177086256685064) (lf 32831037) (lf 32831037))) (node (node (lf 10276865685341188) (lf 17070130262094) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8036632798268098) (lf 32241647656) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62771943) (lf 29985120276) (lf 62771943) (lf 62771943)) (node (lf 210207) (lf 8316590553594916) (lf 210207) (lf 210207))) (node (node (lf 14645748269) (lf 16517131430928) (lf 14645748269) (lf 14645748269)) (node (lf 62233285) (lf 12806265531438) (lf 62233285) (lf 62233285)) (node (lf 32408718029) (lf 28366108720) (lf 32408718029) (lf 32408718029)) (node (lf 215375) (lf 8177091625394224) (lf 215375) (lf 215375)))) (node (node (node (lf 4758337232222555140) (lf 33874049040) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 64320165) (lf 15413589082136) (lf 64320165) (lf 64320165)) (node (lf 60999) (lf 17070915889216) (lf 60999) (lf 60999)) (node (lf 66448115) (lf 8385168833792008) (lf 66448115) (lf 66448115))) (node (node (lf 8139287) (lf 32263430190) (lf 8139287) (lf 8139287)) (node (lf 21732013667372) (lf 8880639217540126) (lf 21732013667372) (lf 21732013667372)) (node (lf 54885) (lf 28355622920) (lf 54885) (lf 54885)) (node (lf 26267245665342) (lf 12663458394126) (lf 26267245665342) (lf 26267245665342))) (node (node (lf 30917873314) (lf 20413165584) (lf 30917873314) (lf 30917873314)) (node (lf 10890808901) (lf 16521157978152) (lf 10890808901) (lf 10890808901)) (node (lf 6489413298765219880) (lf 16246159497252) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 208167) (lf 13491315439654) (lf 208167) (lf 208167))) (node (node (lf 14911036971) (lf 14045636759568) (lf 14911036971) (lf 14911036971)) (node (lf 8389164252632262) (lf 17069305270318) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 29679151) (lf 15971285258290) (lf 29679151) (lf 29679151)) (node (lf 207763) (lf 16380765699132) (lf 207763) (lf 207763))))) (node (node (node (node (lf 71303) (lf 205711) (lf 8389849006002238) (lf 71303)) (node (lf 8737021485) (lf 16522768597008) (lf 8737021485) (lf 8737021485)) (node (lf 13040392721) (lf 16517131436086) (lf 13040392721) (lf 13040392721)) (node (lf 15195755057) (lf 28374507580) (lf 15195755057) (lf 15195755057))) (node (node (lf 53302923) (lf 21918941214) (lf 53302923) (lf 53302923)) (node (lf 25683644055) (lf 21218480158) (lf 25683644055) (lf 25683644055)) (node (lf 23374409) (lf 8741144315871304) (lf 23374409) (lf 23374409)) (node (lf 31779433) (lf 7330462296989704) (lf 31779433) (lf 31779433))) (node (node (lf 56963721) (lf 26886312000) (lf 56963721) (lf 56963721)) (node (lf 50164918) (lf 24441805864) (lf 50164918) (lf 50164918)) (node (lf 8530729332999330) (lf 15348371317774) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 197891) (lf 27938289684) (lf 197891) (lf 197891))) (node (node (lf 7663276553) (lf 16797712) (lf 7663276553) (lf 7663276553)) (node (lf 29180138121) (lf 14179318136876) (lf 29180138121) (lf 29180138121)) (node (lf 28628523) (lf 16385209588774) (lf 28628523) (lf 28628523)) (node (lf 219447) (lf 13079533877290) (lf 219447) (lf 219447)))) (node (node (node (lf 70277) (lf 219519) (lf 70277) (lf 70277)) (node (lf 15179469329) (lf 20417892376) (lf 15179469329) (lf 15179469329)) (node (lf 32401365705) (lf 7895068232945722) (lf 32401365705) (lf 32401365705)) (node (lf 32409244369) (lf 16246167885892) (lf 32409244369) (lf 32409244369))) (node (node (lf 27824823943) (lf 26217568296) (lf 27824823943) (lf 27824823943)) (node (lf 16255308313) (lf 12528165346334) (lf 16255308313) (lf 16255308313)) (node (lf 56988313) (lf 8742244364378188) (lf 56988313) (lf 56988313)) (node (lf 17143959761080) (lf 15961199507464) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 59063961) (lf 15420057501768) (lf 59063961) (lf 59063961)) (node (lf 35395) (lf 17341768297512) (lf 35395) (lf 35395)) (node (lf 64346853) (lf 28363475988) (lf 64346853) (lf 64346853)) (node (lf 215313) (lf 7330466055086116) (lf 215313) (lf 215313))) (node (node (lf 16103487915146) (lf 17340426115088) (lf 16103487915146) (lf 16103487915146)) (node (lf 105037) (lf 8458428628376620) (lf 105037) (lf 105037)) (node (lf 16805829165) (lf 15971283161130) (lf 16805829165) (lf 16805829165)) (node (lf 211273) (lf 13492657616944) (lf 211273) (lf 211273)))) (node (node (node (lf 43851399) (lf 27431573520) (lf 43851399) (lf 43851399)) (node (lf 10774259140674578) (lf 13764315339800) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 15727897109) (lf 14595931543616) (lf 15727897109) (lf 15727897109)) (node (lf 64349875) (lf 7328125834763272) (lf 64349875) (lf 64349875))) (node (node (lf 75283) (lf 14182429793324) (lf 75283) (lf 75283)) (node (lf 33738815155) (lf 15414394388510) (lf 33738815155) (lf 33738815155)) (node (lf 25475661) (lf 28355602440) (lf 25475661) (lf 25475661)) (node (lf 32823869) (lf 8389841758244872) (lf 32823869) (lf 32823869))) (node (node (lf 10280714512909316) (lf 16521179750484) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 8036632797480068) (lf 14595394670632) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64872167) (lf 31733897236) (lf 64872167) (lf 64872167)) (node (lf 218399) (lf 11704606938150) (lf 218399) (lf 218399))) (node (node (lf 31856089771) (lf 14593515615248) (lf 31856089771) (lf 31856089771)) (node (lf 14918915599) (lf 24981304366) (lf 14918915599) (lf 14918915599)) (node (lf 32408705709) (lf 15972895346736) (lf 32408705709) (lf 32408705709)) (node (lf 206161) (lf 8601228238968880) (lf 206161) (lf 206161)))) (node (node (node (lf 27017941639) (lf 13425302336536) (lf 27017941639) (lf 27017941639)) (node (lf 64054436) (lf 7472851201331224) (lf 64054436) (lf 64054436)) (node (lf 111315) (lf 17347405463616) (lf 111315) (lf 111315)) (node (lf 65399525) (lf 6907562634005512) (lf 65399525) (lf 65399525))) (node (node (lf 40185491) (lf 26220199990) (lf 40185491) (lf 40185491)) (node (lf 17071675) (lf 8459663699918878) (lf 17071675) (lf 17071675)) (node (lf 58947) (lf 14311926571016) (lf 58947) (lf 58947)) (node (lf 64065) (lf 15962004813838) (lf 64065) (lf 64065))) (node (node (lf 6587436581) (lf 15413589061648) (lf 6587436581) (lf 6587436581)) (node (lf 14112033289) (lf 17072526508072) (lf 14112033289) (lf 14112033289)) (node (lf 6489413298764681256) (lf 15347303863334) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 203051) (lf 16377544472614) (lf 203051) (lf 203051))) (node (node (lf 8468585999) (lf 16519547359248) (lf 8468585999) (lf 8468585999)) (node (lf 8389164117101710) (lf 16520352668718) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6597218146260130862) (lf 24717850680) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 217441) (lf 16244131530812) (lf 217441) (lf 217441))))) (node (node (node (node (lf 75403) (lf 202101) (lf 75403) (lf 75403)) (node (lf 6589010449) (lf 17349552955408) (lf 6589010449) (lf 6589010449)) (node (lf 15187874321) (lf 8459666921144374) (lf 15187874321) (lf 15187874321)) (node (lf 29678185) (lf 31730751548) (lf 29678185) (lf 29678185))) (node (node (lf 105093) (lf 14040692201502) (lf 105093) (lf 105093)) (node (lf 8668436978551958) (lf 13765120643102) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 25473561) (lf 8883531072729160) (lf 25473561) (lf 25473561)) (node (lf 33485089513) (lf 8597099701624840) (lf 33485089513) (lf 33485089513))) (node (node (lf 15482395) (lf 28505319488) (lf 15482395) (lf 15482395)) (node (lf 25684438174) (lf 27400363048) (lf 25684438174) (lf 25684438174)) (node (lf 27576901) (lf 29967808526) (lf 27576901) (lf 27576901)) (node (lf 206083) (lf 11429460593700) (lf 206083) (lf 206083))) (node (node (lf 5334235587691431944) (lf 30089957392) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 7614145052117128) (lf 17065547169836) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 65919723) (lf 15348110221354) (lf 65919723) (lf 65919723)) (node (lf 203069) (lf 16240641865770) (lf 203069) (lf 203069)))) (node (node (node (lf 100997) (lf 26213891088) (lf 100997) (lf 100997)) (node (lf 5480321169996402704) (lf 15413589069848) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 15421268400328) (lf 8459667458015290) (lf 15421268400328) (lf 15421268400328)) (node (lf 32408720049) (lf 16795926849616) (lf 32408720049) (lf 32408720049))) (node (node (lf 27690344074) (lf 27700010024) (lf 27690344074) (lf 27690344074)) (node (lf 10985779033821208) (lf 17063668112414) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 42571) (lf 8742244632813646) (lf 42571) (lf 42571)) (node (lf 66451187) (lf 6909211901459464) (lf 66451187) (lf 66451187))) (node (node (lf 20003) (lf 14183635393612) (lf 20003) (lf 20003)) (node (lf 100933) (lf 15418152481832) (lf 100933) (lf 100933)) (node (lf 64342693) (lf 28366102548) (lf 64342693) (lf 64342693)) (node (lf 202005) (lf 8175440747327524) (lf 202005) (lf 202005))) (node (node (lf 6588487205) (lf 26862443536) (lf 6588487205) (lf 6588487205)) (node (lf 11688643994620996) (lf 8740315924047916) (lf 11688643994620996) (lf 11688643994620996)) (node (lf 6561611424266754092) (lf 16383600024618) (lf 6561611424266754092) (lf 6561611424266754092)) (node (lf 221513) (lf 16378886649904) (lf 221513) (lf 221513)))) (node (node (node (lf 6977933276680327) (lf 28505319440) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 63794867) (lf 12802240574488) (lf 63794867) (lf 63794867)) (node (lf 6128983214411523092) (lf 17344721098816) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 16808995413) (lf 5851894024521736) (lf 16808995413) (lf 16808995413))) (node (node (lf 28232461459) (lf 16518892019756) (lf 28232461459) (lf 28232461459)) (node (lf 33604335282) (lf 8458014432464926) (lf 33604335282) (lf 33604335282)) (node (lf 115423) (lf 15346759126024) (lf 115423) (lf 115423)) (node (lf 34022746348) (lf 6485350971100174) (lf 34022746348) (lf 34022746348))) (node (node (lf 7394316839) (lf 17072537792608) (lf 7394316839) (lf 7394316839)) (node (lf 19172871) (lf 17344184225832) (lf 19172871) (lf 19172871)) (node (lf 60657319) (lf 15347303339044) (lf 60657319) (lf 60657319)) (node (lf 202021) (lf 7330466323521574) (lf 202021) (lf 202021))) (node (node (lf 46488229) (lf 26862452752) (lf 46488229) (lf 46488229)) (node (lf 11759150178274318) (lf 27400372270) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 8882986311862476) (lf 16385212210224) (lf 8882986311862476) (lf 8882986311862476)) (node (lf 217429) (lf 14318368225336) (lf 217429) (lf 217429)))) (node (node (node (lf 13764332424324) (lf 14178129583128) (lf 13764332424324) (lf 13764332424324)) (node (lf 8470687271) (lf 8739763483875352) (lf 8470687271) (lf 8470687271)) (node (lf 111255) (lf 7262026287585352) (lf 111255) (lf 111255)) (node (lf 64342741) (lf 6204150064894984) (lf 64342741) (lf 64342741))) (node (node (lf 48049811) (lf 16518894641206) (lf 48049811) (lf 48049811)) (node (lf 8471211567) (lf 8883525435584542) (lf 8471211567) (lf 8471211567)) (node (lf 124645) (lf 16246152157192) (lf 124645) (lf 124645)) (node (lf 57953) (lf 8386956345506830) (lf 57953) (lf 57953))) (node (node (lf 7663276583) (lf 21216902160) (lf 7663276583) (lf 7663276583)) (node (lf 5912387943877872648) (lf 17350626701352) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33483510501) (lf 14524549197862) (lf 33483510501) (lf 33483510501)) (node (lf 220463) (lf 8177090283216934) (lf 220463) (lf 220463))) (node (node (lf 6319525391) (lf 15420568410128) (lf 6319525391) (lf 6319525391)) (node (lf 15187877453) (lf 17345794844718) (lf 15187877453) (lf 15187877453)) (node (lf 32275027174) (lf 14526164535352) (lf 32275027174) (lf 32275027174)) (node (lf 199017) (lf 16383181627452) (lf 199017) (lf 199017)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa78ebe412901e295a1ae2d48b46859a1a986bc11e0dd61ab7689da6812a1a72ca8b71868c2ba734827a74b839672e80620a78ebe4128f3e73c8596867a19a743619f3b98ece0d4834e278800a0b2619b16585aa760864617561973af904a3cf85d5864c27a0df834d1c1c952248452b3188b150b9caaa0a382ba734827a67c99f60ab8a322938a562969da276a9d8e32b867228b8b8e2c48b1634f870614a80b60b9618f09e8a420ab4d6f02e82e5357cd5e23e8d6d862cf0a401d04a401618772b8ab6860c0ae0ba617f2a78b3a3188bfd85ec2823b38ee60b2800a0d56177196847985ccc4a768616f3bb8ed663f4e333b98e323ce85d585aca1a2ff616736d9da138bce2e00561638429da1846c3f211e610332b9da9837ca762f0504730b8add409cb562694f1322a88b27638e4f19c879e1ab4e3b19b8a5222c868d0aec28a0ae837a83782ba3a19d2e29d9da20e79d690aedd6a8409daa38e82ba01480827639cba3698e4d3a6d0523c44e4f22c8a527568e9a40e81ba3934e9b3298e4f1349d492e0c21e12cce4e3a642bb38e9d5a75aa10276a8e8674b828a72e90267688db63738c4a1349d4a0a18ca606e8b8238c8f1212c859e74390460ec82b9411ca6a0ad8c9e5e5503b33181d2390ce424114b838409daa75a90267688db62919cba405903a33188aa22c9d8e19c8a821ab876e2e0502772e8e3a7569d6a8409daa0a28a760ae83b61349d0e4099d4a0a0859e32981ba12ca11a3c6904a3bb615f19c86ad856c0ba2484b838409daa75a9da236d8a463a19d2e2df8b822c98c12311a04a767a1572a78bfd843ca9e2c553032a78b11394cf62392d02e4104e3b72e9d6a01ea10e0f2a10276a9da236d82b629183b27438b2e0a0902667b8e3a22a88b222b9d8e19c86ae1db8b7e4058e323b9a11a0d5859a16885a6045810e760898e72b8fd23f5825e3948e4a3998ea2067824e4c04e3b3a19d2e75a865a01ea10e0f2a10276a9da236d82b629183b27438b2e0a0902685583320bf9d9e73ca15a2dc90164078e3238e8ee639f903e0d58cca001801215b81cd856caaa8409daa75a9da236d8a462cb82820a28c122c48d2a332903a38c8ee60d5810e8309cad855e10276a9d6a7688db62918b2e3a19d2e8558c12311a04a7678a9e2c48d2a332903e178ce3a3cf85e1855cb7211ea152406610f3a19d2e0a282ba29a8a767679da231183323279621840dd6a84083b284361534158f05853dda672b8126302614b0b682de00b8a0a0dd61470b7a1432aa9d9d843e10229f8e8674b828a0ae84de136801e72e9d5a752865a0a1a1421758f3a38ca10e3c49cf213ea105850c28a1658365840ca7e0a2a0de4099d0e0a08e8674b9d6a840a11a3b984de38c9d5a3ce865a1756103743859e84050277438e8674b8b220f6902602b9cad409dd0e3a19d2e0a28b220f782e22ad9da5391ce46409613f4148ecd3b5ce3a3b5613b2cb835184dcbbe84ccb3e84bcb42269611b0dea11984add0e74b8b220f5852676061273b390523c061233c0847d847c66211e611b0d48b2e0f29da1845ced2844d0563ba60d70a2a10e0ae89f627ea0d5843c01a00782e2282836d842cb460db610706e84a5840c4da75260ff0a282b983eca7e0efa0f70a2a0dd818c28a2d1a06183cc6720208a821a960ef19c80822a086a983ac5aa3024e870ef8489390ce423a160e70efa0e30a28a6a837c07a0ae60db4148ee53c5d0563c560d70b8802e0db60d325488c93d7d04a3d760cf0a280822a082b9832d01e831d04a3af60c302b82e182fca4e01882ad82dcb5a04b83712f4cb520db4bcb2f289fa2f458ff0a080920ff82c9519ce664f8d0623a7418323a8ea64138fc905fc17e00b8181202d3e282d880a20887f650453e3519880a4fb87fe4f85467519990a2009919519c83220698fd154c566154856a519455b156856e52c60bb75a865e75660b720f88262039949202d3fa500880a4f75d1b34b9d19762c08e2a582c9746cc3e36899a5741dd067469d261029d39746c3de0f59d89741dcfe74683f27415cab04b89a5728ccae2988d01727dca27279d060f69ca9727c3ee0f59c9d728dd26728840673f60b32ad8b3a30360af40d8f792c8dcf274b83d27434b1f2c889f62c760ab0c182ee735608326f88561d687e11c8c9c282047071c8870624860a72d5836d828c63a6b5609f2d38bf91d3cd8e3628a2d1d0c74e23d87412d3cb4e2d289a5826c96e08e60973f98aef4168fb52bacaee2768ae91dec7561de60931d987ed823cd8228b608b25789be21789d5821c9c21b0875a21487e1820c6c21fa607f26f886a275607b1d687a181ddce2747830e74c4c0b2d48375301cc0a2828c0581cc21e81bce9e4188e8941bceae3fc906d81ac36e2d58b5a26960672cb8b71818c2ba007836d817ca8a2cc8bed816ca622c360572e58bb628b605330a8c1e801604f07a8249812dda67688c2274b604704889a5810c282102859a0d4603f09e82a5) (ReplayFast.packedGroup 6 0x8584f433d09d820ab80967569d6a19084b65c6861a5c157032d183693d0dd820ab809675682960ae9cd284082f20c98f4273c9d9e7438b3672b840675a90421669701840dd820ab82968409d0e75a90421669609840c2ae0a5a0b53d0c2ae0259d5a0a582ba73482f20da9cf22828f41410c2ba4109cd183ac91e08e4f430d9802e0b84f3b0a585262aa82dd32bcb3285e45772cc840e04383550b9c0960ae82961338cae13c42af15d9cf20ab80ae0ea9d0e0de82e675a4eeb02b82e70b985de3ad90523b982960b882da2ad852683a4b372aaa0c10b9c09675682960ae9cd20c9a1420b842af15d9cf20ea9d0e72b82ae101840e2cd9d810abc3aa743810e15d9cf20de82ba734827a75a82ae0b985de3ad90523b983562cc8b377698ab687245df0ae9cd209e8b350b9c37a0ae9cd209e9d82166834e3bb904a3af82a229383c676842af0259d5a0ae9cd275a857673c82ae0ea9d0e0de829609e83267678aaa8729d82190859a0d38eee3b9904a4148ebe3ce82e6176806a0f19d8e76886722998db68408a2d15dc3aa743837a0259d5a0ae9cd20bc85de15d9cae276c0920ff827a3ba82ca27689e20a8848e8734eeb09e8ece3b490524158eb63ba82a2277a1cd177c2ba73482f20de827a76084fe75a85de4148eb62cdcb360a745770259d5a0ae9cd20bc8f420ea9d0e8719da60ab837a0259d5a0ae9cd282e85767678c7285545e31788ebd871c09675682ba73482f20de827a2cc84022a6a17a0b190523b48eb64158eea0d580060b94f4313da1c53ccd02e3d0457709e8a4234e82a215d8eba4158f310abc3aa743837a0259d5a0ae9cd209e8b260f19da229382ae73c82f20a88eb6414a17a76999f267d8b4d873c10e0ff8355871c25e18e617b1008a9a85e4f1313f8f110abc09675682ba7349d6a0f19da22938b2628283aa743837a09ea1c60ab80068729d82190859a38c8359872c29614982dd871dd6a2c9837a0ae9cd209e8eb64148ee6871835a165a1bd871cebe4128f3e0259d5a75a83c67688a0a0de82960439cae02b82ea1499d82190859a870cdae17661bf2c982ba734827a0d6859a760852685942e70de809675682ba734827a0ab829e29082f276782e673c4b7f36b8b7d86dc27a0bc84160b15dab049836d1abca6e37045df3b38ee63c4409702584b61ab40970ae9cd20259da217783a275a45df0259da20ae9cd21359daa29586ae165827a75a8db62cd85dd810c01a72ec25e05c448f8368eb5025c48e1ab80960ae9cd209e85b616b9d6a7439d82135838a72e9daa0188a560ab8eb64148ee68109da631aa1b5123d9f267da1b21234f673f78f65123c0960f1848d2efcd962ef8a6e3699da986dc49a025448f0a5848e2d1811e0db61af84f8eb5123c2ba7349d0e123838a75a448f86d80520069d0e1ab8596025829612382ba734827a31f8c6a7679da686f8b323ad90523b98352100a1ad86fc2ba8639cd186ec27a0ab61b705199f267da045177c2ae3af904a3cf85dd86cc78e26961af0b69cf186ae0da0d546af02582960ae9cd275a86ae410c38a0e89d0e768811e2d1a1991abc2ba73484d676a8a5672e806275a80960a5827a0ab8eb64148ece3b990421ab84ce13d850a1439d8273c8f1274383aa82dc11e0d94f130fe859a0d4834e278800a0b446af0ae9cd209e8a5601882ae3b0902e3a0829606b81d200f99f267d8f121ab9d0d3c4c3aa866a0b640946af22c9d8e0ae9cd209e8a5601882ae3af904a40786ae2998a727679da236d8c3e81946af22c9d8e22a804a00882ba7348a561ab8f121db9da236da1a72cb8b7d868caa228b619b0ea8371851cc1686950430259cba75a84d676aa19a0ae9cd209e8a5601882ae3b0902e4108ebe412901e8518d2e767619f1b2804d866cca20ae9cd209e8a5601882ae3b0902e410a199851cca228389fe0ae9cd2295a1462c48d2a866cda633061470ae9cd22958c1231c8c7e7699da236da1a522bc66e22c8689025dd2e0ae9cd202582ee73c850e0a5831e851409774b8096867850e0a582da16582ba73480ae72b9d6a22b8eb63af90524128ee63cfa19a743a1930f6810e864619b0ae9cd20e5a199867c09614382968678a0e0b7619f0a5850e13380320b661670a58a0a28682ea00c84cd83adda6760a0432cca04167bceba8548479343c29600b803e0ba8a0e133409774b829673c80960f98b220fa83e272b9da6760812683a409774b80964148eb675a88af0ae9cd20e588ae1359da92cdc2ba734806272e48af09e8a560a8409773c9d2e15184a20a582ba734827a3b38ee61359cba75a9daa01883960a78ebe412901e868a166743a19e169859a168a1aa36982ba734827a018829e3b0902e4108a5667ba1ae0d589e227a8b360b182ca3308cc60258d0e22b85022638f224168fd586bc2ba7348a5609e800a0b289e62a58cc676788b22979d8e01f8f1186ac2ba7348a5674b83967688db6312a065859c2ba734827a74b9d6a0e58062)) (q (ReplayFast.packedGroup 6 0x11a84664d961d73d28102747a1d303280d2524610b0a4a109872c61a141534f119843a4d361b3226a1b1854c89a85461c72b5894203486b620386fd86fc8fe2478d6186dcd1a2bc8d59865cdce8658d6186ccce623260777b0833a81d61972e68b865174eff3d48efd141c2be141614f21887213bed06a40d8ef9834c9c60818261823c7ce05f5cbb226a0d158ac8961a088b5589c06e0514f1f4188f1d588c6b63f1d0623f188e9587c9be21d895e275561b41a8fa340d8fa1585c0ce087560f33e8dc13d2cf4a5898dfa583561322889a5582e0460134dbf2bc8dbe35f8dc14c7c8722754dbf2bf8dbe28b516f238821936fcb863608dbd45ac09a03e4eb33d48eb13d2d60e3d2931e357916a45b8dee3818e0258a961e58889be2588afe2bc89d63588c7a345a08e36f4f274138f25581cfea54ad04e3a4545f3468d1628b531f583961254a9616581858a51781de3d28dee4c7962a3e8a17a40d960a3aa8fb9585cf4a37b931e58a8fa285e90365828eaa853561372e960d4c7ce06380961e58889be25889d61fc887221988764c796165869612861c756055a1831ad87b585ecd86370503f412903d3fccff23a761732978b15858c40e7df615722688c9854c692230614f07a8fb9850c89a23041070778fb9040c102006810514aca9e297852984acac61518d69840c0ce1be60b73358cee28b604b12d85b9580c4b616f4ff34188fe13d2d6023d24f4f3fc8f4d810c96a2c28d69417d0624175d5b3619d0f2e98dc572ece0609a961d67bcd1e08184b61618535580cdee58350431b087493eec5ea08f82493edcfb63dcd05a3dc4f4b33a96293d0d04e3ee4f3b3ed905a3a84ccf3338ce228b4f133fc8ead3b9ce9e4188f493b3ccf22558d613afc93e27342a701a82a515ac56a252821d2f4c11e2f44abb2af8aba2484d6f2d48bfd32bca3a34b8add2dfc28e2af8d6d2c8ca2228280a20b845df2978b1116bcd4e2988b110abca5e2f140970ae80963af9cf23ce85de3ad90523b98ece7569cd209e85ae74382ae7608f1275a42af3af9cf23ce85de3ad90520259d5a0ae9cd20ab9d2e0c585ae7438cae7698b225808eba4158f063b3827a199847a30483ce2ce8b7e0b28a862ff4b7f3d09cae046808672e45af3d09cae3af9cf216b8f3a1778eb64148ece0259d5a0ae9cd20ab9d2e0c5829609e8b7e0499d823029da60fa8a9a0b184f618b4f433af9cf216b8f3a1778eb64148ece0259d5a0ae9cd20ab9d2e0c5829609e83e6276809274382ca2a69da60478c093afc5ae3ce85de3ad90523b982960ae9cd209e8ebe76085268598d0e3d0837672b9d0e15d9da62ad82dd3d0c0ae0b64f3b0ab9d2e0ae9cd20e59d693bacb4604783ba0dc4ebf0259d5a0ab9d2e19382ba73483162df9d0e0df83d61778eba4158f0611e8ebe30d9da53afc09675682ba73482ae74b83162df9d0e0f5864e0df85de3ae90563c1847a85c8ab60ab9d2e2df9d0e0f58096756864e0ae9cd20df83161778eba4158f0611e8c122ce8bfd2dfc09675682ae74b864e2df811e16b809675682ba73482ae74b83160a5836630283760de8b4681299ee1774bbf8548eb92dfc5ae0ab9d2e0a583f20fba14d16bc09675682ba73482ae74b859616b9d821939d6a0e5a19617749ff13f8a9a86d46af2aaa181177c09675682ba73482ae74b831617745af165809675682ba73482ae74b831609e85aa16b9d0e0df85de3ad90523b986ae76983de2cc83511abc09675682ba7349d6a0ab9d2e743837e19683161778ebe4128f3e1768eba41590023ad90523b999f267d86ae2c989de2788b2e76889fe86c8bbd27fc09675682ba73482ae74b83163048c627678d3a2b746af0ab9d2e0ae9cd2743837e0a5827a0d683520438b2284aa1850b9cab62ff42af0a586ae0ab904275a42af0a582ae1aba0b67439d6a0b99da23ce85de3ad905227f8b7e7698b3285e8eea73c4b7f0ab8c6a12549ff0b99da23ce86ae1778eb64148ee63d082ae0a582ba734827a67d9cae04389da73c852686f85767698ab631a82ea300803202e84ce1f889fe1e38bc50b9cf3a1778eb64148ee63d082960ae9cd209e8b2e0b9802e042811a84083550b9c2ae2df8f428508b2e3ce86ae1778eb64148ee63d082960ae9cd209e810e276835673c840e1499da62ad82ea00c82e52dfcb2e0ae9cd22938f3a1778ebe412901e2df46af3ce8f420ab82ba734827a16585aa7439d6a0e285de3ad8ebe414904a3b9901e1ab9da22938b2e0d6810a0439cae8108b7f1db8b7d1abcf4216a9d0e0ae9cd275a838a1658f3a1778eb64148ee616b82ae09e99f267da1b21ab834e042810e850e04272b4f3b3d0809675682ba73482f20c99cf23ce9d9d1abd9f667c8f4216ba1b216a9d0e0ab82961ab802e046a10372b840e0ff9da673c8ab614982e91abe04272b840e1ab8b3a769604381081451abc40e7698c6a2f286ae2f14f433d082ba7349d6a0e29d0e3d082ae0a582ba734811e75a83a2) (ReplayFast.packedGroup 6 0x8a0c986091627f3618dc589ec61288e61c701f86a541ae1c641a627754aa15189cc11a051613b218a13989bc6b6055a1523dd86fd45bc7021bf88b245b626b238821d899c07603d6247361a245897c09a03d625b3e88ea9891cdc637089a629b8b422f162231e68145885d61e882cba67438b9a26887a201f86a9880ca7a37361f734884be32d61db8118145875ca2e873c7622fc87dd872cfda40061c73e887b986aca0e34060931c08fb73ed88b507fc1fe824619b38da1533a98f9e897614b01b814600b80f5851c95287c47d72d387d61da613b1b087e1841e1b6835e22e37060c389997355c6c20a5c660bf25889d582ac8f627560a78578a7229e8dc9828cf8e3ef41fb07e804d824c4ba06f607f29e86a581ac75a1f75dab80f8bbe1215d8b07e81bd752c95e2755d3b29986a5734c94e27547b31d587b15d0c91a35a573f299869d5cec6c21ce560715596055ccc076231572f082972b02989215c9ca6e29c8d5a24687395c6c1fe01357031dd87b28798f814d3c89a88250630a4a069416cd128725057271a0a1414c44e876504f113934d0a9ca5a0a9504b0a4a14940dca3685150330a4970140bc292866456709fa1cd156c566156502b0c0a0a9406c28684150130c49d893fec28284e4fdf09ea0bd0b0c27e0b044af0a184ad12ac28612a44a70a184a50b2c27e0b242d309f82d10b1c27e0b143570a083550d3c2820d3435b0a083590d4c2820d4468719b86851a2c66e1a2468f19b868d0a8c27a0a848bf22588bd22dc89622d42ab09e82a90a7c27a0a74017412801539fd04a39f4e574128e5527cd05627c4f5b4158f593aed0563ae4fdb41590193e3d0363e34e7340d8e713b8d0363b84e374138e353f2d05a3f24f874168f853f3d0623f34f473d190313f5cf464044f6b3d18f693ebcfde3eb4e633f78e61396cfde3964f3740b8f353a0d02e3a04e2f4148e2d3f4d05240a4e5f4148e5d27ccffa27c498f3f6898d3f3cfd22634fcb3f5898d23acfce23a4e373f288e9005ce3600557070e48b2e0a08dae819a1aa405554f2a582cf09f82cd523c952854535325ca22138ec06638e46af0a386ad15dc28215d51970a49da9464c28e8304bd30a48bd13e5c2928294f7b270a091302c292302469f19c869d1aac6721aa4cb72288cb506fc8a606f42eb0a382e90d9c2920d949d726f89d50b8c28e0b842df0a382dd0b6c28e0b648cf22688cd231c89a231476b19e87691a8c6721a846a719c86a51f8c9c21f846d719d86d50ddc2920dd436b0a483690dcc2920dc436f0a4836d1f9c9c21f947df27087dd1fac9c21fa47ef27087ed3bac2ba73440970259d49133c2961334e9f189a0d13a4c2923ba4b370a38b352f0c3a683548c3257a07d15bcf4a5239192230973e2f093525879726035894a15b89be09a91965538e8a3a581de880906240d89d63a78f7a23d894e87197325cb8e925ca88268854e93820814a5c182512f0c8c25cf8df25ce48c326f948e3d28962275935209a87f2032954e230961e4c788665c9972a5cb89461ad875605587b63e590623db8e663a286fe069833246548c352389be258826a55381de3d2935203289d65ce849e11b97425c981022b49d322308546155971a8898d1e3588a622c58a0a2a78bc274e8c1a74d48c33d289be25893525ce846e52380ca12789d609a954e077974204099ca5c98ad274c89461fc91968758e923a58d4e413903639b8f7a0698702055867e5cb88c2215a1f55d0c7f281f885e5ca972e1d581560698e664188e9e3e5825237687b9465c26a89a821d464e25a464a245098c9c609851935cd8dfe5ce91924658dea5d08dbf33a8dbe357626b077954d232c9562324b0725a8cea3588d5e3708d1a2c1a22d232c89a232625b8919736896a26737a9741898c6c6248625f0918cf326187b5232ccf22325607079893e08796063af625b895948e3d2a25a5c980d62558d525cc89aa151893e161971a37381e60878e9237f904e5ce8fea2e98ebe2079729896c96a895d192465a24e37f9739894c96a2c28d59893ccea86d8dc22e6a22d892c06e03c62475cda24337d973d2e6cb9a33d8dcd1c5c716248623f22c9bc14c7c9be4c74f731ad877a1be8f723e1623b077824988dccea358623354a821d88bcd8235f8a2d3ddd04e3dd4f4f2e6a22d3abceae3d3866987eccea87e622f2e18a2d5e2cdfa38197893c6d04a3c6622b2e98dcd889cd1e33a85863586223347858a35a621f33a858e357621b2d88dc5885cad603486821c06213256a1f1883e1e63db48bb22588b9882c8c285486962f162078798e65880c7f2587886621ca2025c9972e5ca8f6e05586b687ac756418a1e9880d61e2199726871972d86cc95686c61ff347858a35861fb163a195139c28a1395707188970587dd72a1a0973138fc0163f78e3d87cccfa85561ef2978a2d3d4c61e8134e773d48e7573ed52a39b5cdf76b9cde0be9cf987acf961ed61e74188f95878cd86877ccea37061db))) (q (q (ReplayFast.packedGroup 6 0x3089b8a6ad83ea2a6966202482ca84f8f028475b8b59e9ae60ea9ac68fc9b8a68456db5b6a3f26849b7a0ea9ac66b99b8b0fd96424c85b7b27096d55b6c3ba6b883aa6b19ada311837a27089c65989ab66b69ac60f996428f256d72d49b8959ec9c22d48a9e303566305f9a1103bc3b203b554b0498c09551c9c226f96d620096c53fcc9c226f93364cfa4022048bae4d040ef0f283be3fc9bb66e880ee2708996271954659884da3729bc636d954a4d281565b656636e889961719b92167967a4ca55470ef8ff227089c64c9c17e68952ff3f896853fcc0ee0f29b7a3fc95464bf96624c9a40a342a2de4ca966f265966d902d6624c98142270891226f93469008586902887e8108885902c9c2271a2f705f9a4d598d2fe27081ea18782523aa93e23e88fe205093364cca40226b875627388d21ed52ff27192fd551cff226f933d3fcdb7a03b83be0f289be5518ff208f86120938eb241ca40a90896629098d0a5bb85868bd642b24488f28ffe3fe35a62f726f8d0a5bb88de23989c25b58912375a2f6206880e5baa0425ac642708f86120938eb241c8d7a26f8dde0f79649908c9c226f96d635e89963448dde2f58bda37196ea5bc8c8e3258de25bb81422c2887d902c99637a8e0637196a58ffcd622bca0b58b7c23e184824e3ac907235e89963778dea0f78dc6595568724aa2dd3fcc3ca265891226f88f23fc967e17184da1348dca5bc8de235896ed3fcc3ca2658ff217983d6170963159bc4b61714ff33fc966e37a968559bc9963714ff3270899623c85c612d84da372a15637a96da59b96e620581ea24aa2de3fc8251551c3ca5515b7b03b83ca6dea3fe551c9c626f95462658dea37195498ffc9c226589be05596d637a8dc65b6564327089c654b8156590567b27089c654d815659e5b8b2ad8c0d6dec3da4c85b4b4cf8dea4d240ef03ba3fd54ec4da14d40ef9079b520f289c226f891627188f204c81429029b6a21f9b7a6d2823a19680ee54e96924cb81760559a1d6dedb526de899627184d213785821719b8a372863236d9b5a19196a5907c9be2718275906c9c2271817d905c2ca904cae2903cfd63b7640b27089c690081920659a1e671a4070268175900c9c226f933e4cd87fa4cc63ff0ec83be6cf63cf04383da8f384758fecab646463f327089c68fc63f727089c60f583ee6e09a668fcc1268fbc0ae06163e78f99c0e6e6831e6b263eb25c8d698f9e3e66eb83266b163e70c583326b640ff25a897203f63e3016a03d8f7c0ba02b87e18f6cb460eb91958f5e0ca2dd63d32cc83de11fa3cf8c983558f2c0922a5a1270f9847e84982c98f1c956339a1418f0cbf61b387dd8efc72629980761aa62c7200a2c58aec92e8ae63bb04783758edc07629987261a962032d18a760ed8bc57b3c2be1869ecd735e20279f9e460c29cd5880e2020bc832273d620375782f67b45e3729ca201738dce20c783060cd9cbd738de360ca82fa7385e3778d9cc5797de5e7ce9e8e0df9f75797e3b60e0839679763b779c838a7c563b30be82a18ebc2fa0c19e658eacc6217763a71e6888579adf0e79a838a7da63a329da0fd8e7deda1019dc18e6c28e0ba803a815639739d8ff58c4c92a8c4639321589d58e3cb520da5e370c49e358e2c7ba25d89cd05bc16e05a804d8e1c87e8e0cc9e1f38c8d8d1e3463f9497f3aa8fa23a981561ad8e3625f87b58dfe056371637b1d9804d8ddc1be013637301f88c58dbc11a05e636b2b8a3673f58ec98d8cd121404f6b3da86858d7cbba371635b2b880de403ce5a40363571f388858d4c7561ee42032ea8dc507ec20207e4f2f3dd8d2e1bd4f133c48f2d8bde2f609562bb26c86828ae634f0df839a0e59f3d8d2c38a0e39f795e7e34a5e7862218395855e7d56e184979d8d2c61a181861e55c470f1ca870e2484aa72a98aa224863473e187818c0ca628c045e317882a18d0cba62ea81458cfc9c618f48bb1a088b98cecdf650d63373618dc68ca85c58ccc6828ad632f04383da0d3632b0eea1098c9e1123c16323033a31f1a09d7d8c6c6c221887498bae2ea1ce63172f58c8d8c4cff28b7630f2e987a18c2c96a2c287398c1c12601363032978dcd8bfc7ce22260df2d1a0dd8becc8227562f789687bd8bcc11e0db4f1f3c78e898bbc0a289262eb01da15d8b9c67a26962e303481a58b5c6228b562df26a89cd8b6c6168b5c15209462d3182824d8b3ca6e8b2cb3a28b6283055a2821ee62c7055819d8b0c15609162bf3d7868589ec23e89e573703296053dacf6a3b2456f15b82725cd46d71b589218aec8b682887898adc9b21dea0a222d62b33f38f818a2e28a09162af29e869d890c91a1d260c31b087dd5cdd736890a0c1895c07e1a86243890856e25ca2558aaca7a1aa62a7055824d1ecc6b61ec62a302b82e98a7cd86372607b216a0798a6ce2e3ff8add8a5cff227362931328cb52a0ca82857628f20b89cd728c4e272884f18a2c8e21ed621b88687818a1c60208fa04d) (ReplayFast.packedGroup 6 0x3c18fce3138479551c9c226f879a31988853f3ca420a88eba3c18fce11f8c4f3169b6a69389da6c64117270a0b1003c3ba0149326598837a27089be0479a4a3ad8eca3aea13e3a68e463c18116551800e6819c9267d9a660f983ee6cb9c6268b9a7a3048c4d69ec9c22718486550c152056954168bc9c6196863a1449c19003c11e27089c66de800e66f83e605f99a9003cc0a1658b522708c0e2a18c063049b7a67d800e6859b2a0fb8a4e6c385aa6be9a7a12a89ea910400f16583e60f89a4216a9a2e69e82ce00384a569ec9c613d863967dc9c2271a405551c9c22719c4a6789b7a6c283e69019a3d045c37a27089be045847a30489de6819c92313cc463139c8a71e873222249df304890f2708c0521edb226f19a55193cc122709c427128c462d48bfa2a79c39045c37a27089c6045864e7109c4a7088a4e2d49b7a303863a0a89b0a2a184f63ada13e0b1464f27189c205f837a692865a3ad810a84f863618e836213d81d26de8c063038c122a1847e0b18879074c9be2718112706411726f89c6191848e24399e1014c9c2271817e01441131608275042c9be27199e62439bf9014c37a598932627780520ee810a07489be271864e044811611e99f61969a4a3ada13e90d9545692c29e0a880622939aad67ddc4268f8a4e90d99b386b82a13f3cfce68f819270c4fcf26f89c61968fce06495472439a353f3c9be2719c06243c22a09d41170de932659889de01483ba04281d2045864d21ed642685464f66a9a02308964211f41170de96624c989de01483ba074811211e811611f411327089be3048c2230b8112222873272141170de96624c980520ee81d25908115123c6461939bf5045da3e1918115074c3f69069a5e68f8a4e2ca82a23b28e46911410b0ee837a27089c604283f605f805a0a78eca3919a5e90f9a3d045c9c69069a3e6859a42196863a1449a35042c3ba277837a27089c6042811211f818a065a2f5044cc3a3089c75042c37a277814227089be2718886304847a11f818a198817e68f40535989326277842a03b837a0f39b160148eb63b1a13e8368f6639681d2123806a044811621e86ea3f389c22719b6a2cc85760d59a4e042800a900a3ee6c6487b6c589c22718fce21e818a0659a4e046817602180ae9009b1921ec47e0378c3a0029b6a169cb320d5411703089c224389be23c873e9028745044c37a123806a2968b6227781161b6a44e04441176c5837a21e86865518c3a169879a04555470de887a6c589c226f847e3f38116203883a65d8bae6514fcf27089be1e6887d045c9c2271811521edb1627089be271876e169847e21f811627089be20b88022099915169db1627089be2718c1230e887a045db6a67d8b3215d8356693810a901411312386da1a2868622589b21db9b1627099b22cc85760d483560428116044954630e87823e08fce1699a3e678809a05e554711f95461e08f8235e8fcd66cd9c66dc87326da8c3a11f954720b9545123da4a2cc9b61074c05201f879e29c8e4e1a986da074a44e12340530a780520a8448f6c58a7201f879e1a99a7a2cc8eb63b0a0da3a083560019a9666c41d36c586da9139a7a2cc805a074848e0a75a7b6dc9a9e69e644f2908c2e2a2a36a0a841d31b69b16016829e3b08ec63b28e823968fd60748a42912cc2e908ca8a2b85b1727089c60f783ea0fd9aee6879aa702b9b89074c1d26dc9a9f1c69b6a30e819611f41d31b688aa0d581d200280de0659aa61c69a9d692c9c22719b620f785760d59a4a042800a900a3ee6c55a9701f879e39386a622a9a7a0f781d169ed9c61c99b71074c35600481d1014ca422968a32014805a0189a961e786a666cd9b21c99aa5277c37a3c28f02831a0da0a782a200180622778a4e6ab83ba69e83de0d553274c983aa9086437024841a900642359893269088eca3918eb6836a4360de89c2271a2de6d69c220f19c5e293a44a718857605f9a41912c9c23018c1236ba06590fca4e90ccb2a91162df271a2de18e532759880ee0de89c2271a43e0f39b3e90c8eb684fa0da4c99bbe15d9a26046818602b80866bc8402900532727089c682c9af2276932590fe436598837a0ee9bb629382a23ad8e9a6e989c618e863613da43d911cc1a910cdae2dc643f16585aa6e4901a6a0643b165a1c190dc996179a42e16f84b690d862218689c654c6437271952f58b861e54b642f90d862290b643790d89c654d6437183a42d90cc29e0189a8190bc9c6909d632184952d908c37a0a782a20188a4e0f19aad6f1c0920b25a1326f98f637a98e559bdad26af89c2271817e6849bc6103966e18d93761669ad5902c79a31e8885900ca9a0b263d32708c6230163cb043a3d18b7d66e18d566303b96626af89c22719ad205f9bc6684966e18d9ad616684064dd5bc726589c6415863a17097b3271979d4ddc9c227195725ec81564dd5b8b0468175598c0ee59856db37d999d598c3aa6b183ba6b89ad20de89c227196da59e9ae6)) (q (ReplayFast.packedGroup 6 0x560861e5ea464f04999f50b4c64e38c82d20039a3e6e89aae6809c226bc9a262775aaf6e89b626ab9bf56dec0ae0b65af3003899670897b216f85c20d784d28fc99f65e95a270f883d66c2a3f26d459db68999da67e5aa767983367165a5f19183e23fc5a270cd832e7035a1f6e989966cf85c21669a13684848f17d848d684c9c63fc86225645a0338c800e27186368b7835e8fc99f668099bf5e99af267382f66b157a75e982ee0c099b55e9d9be0c69ab5193ce320b489c226f89c605f9a26193863a5e9865a0449a355e9c00e0b48e3227189c205f9a266a989be10e843e4ddcdea4f3464f6899a4219193763fc83e21939b7a6854ff32718ff258095794ddda422659a1e17083d63fc4e330b489c2271817e68f83c636b9a5d173cd963798dee684434f37a8de660042d35e982d238c9c220d389966e485c227089c64dd85ce55d9c075f081564de57a70b48e32708834e2709b926d6840e0ff9c626c3a0b25e95b936e49c216f4cb2a2dd5b930eb97a736b9c5d38cc2d238c953b27185f618386221869592580958938cc2d254e960238c557b4dc957617c956d4dcc5fa18797a138cc9c238c861e5e981564dc4e3326f89c638c553b26f89c64dd861238ccdea55e448f27185ee17e95710d3c2d20de89966e485c2701953a6e99ba26cf97b2166810e277834e1238e3154ec2d26e49c0626585c254e97b2277848e3fc553b0b4800e708953a6c382fe0bb9bfa6b584de706553b0b49b926d69c22003837a54e9c6215d8eee3c69bd2706cda67195c171eaa05d6f4dc166b29ad6135831e0c69a926f49b1606e859e13d84a5705c91224584de13685366f9553b708800e27089122459a9e82c8ab671782de36d9c661379539701dc060fb83da6d65c076e984066cf59db0cc83366765be76e99bfa0bf832e0cc9bc76c59b0d6e4c2d2052800e6809a9e1938dee6a95b6b37a8de26015aa726f8f15277c58658089de6e99ba21928ff1580c99658049df2779a8337897d1277c65627742d300389be271863a18da2de13d859612d9bc61449a026a9967a6da9b720b49af26cb86620fd8f150b4c9be0b483e61988f1737a97c90b4c0926e49bbe1068a9a0b49a823b48f164065b736b49ba20bb9b096dac3aa8b75aa769283ae6a99b720be9b6a70e5bc78b789c618e863612d9a021385b9b2aa96616b2e3e66b29be66e682f20c89bc56b2e3e66b19aca0bf832e6ad9b2a66d5be70bb83160c69b026ca99d96f1e3e66bc9b2a6735b8302882e16dcdad236b9ae16c5c2de0b68aaa02899f96bec0a20b65aaf0bf9b09680c00e0ed83a66c59aa66b984de6d89aae6be832e0cc9a0202882e22aa9b6b36b9c85680cdae6805b636e89bf60cb83326789c3a6cac0a26c6caaa0b85ae76b99c523689c416c5db166e89c420bf8da26fd84de7145b176ab82fe6b984de6becdae7055ae736b8da67265aaf36b9bb56a9db0a36b9b296a7da9e0f3967a6de9a496a7c9c28f4a0b2692da4a6a79ab60c79b216a7c3060bb9ad9692dac66eb82fa6bc564369296416a5dab60fa9ae569ed64a37a965554cc6221869531695cdf65945a4b27089c6550464386ba435123c48e6e886426e65a2f27185aa18d464f68b811704583f219341170459ba568bda6671883ee6ef5a0737a95ad671ca563298cc1561c5fa17c85ee56159ab19786626e6567f2718639598c2e200e8a2d0b5c2d614e55476fd86666e85327381967d3fcc9c65eb861255d4fcf26f8dee5bc4c4f5a98dea5a6487b023a401193c41e1059a268fc9af1045c3f60fa9a428fc9b0d03bc0a22ad82e1014c65611d400f03b96624c98052003837a016829e3ada13e8368eba3c181163b08f3227089c60ee811e193887a110818a05f9a5e6999a3e90e8c0921ec37a4c980520039662016829e3ada13e3ae8f0603ba0da04583ba19389c2271887a2d49b7a3018c0e3048a8612185f6277863a13d82ce1989b090b3c08e0b349df1989c2121ec37a4c980520039662016829e3ada13e3ae8f0603ba0da04583ba7129c9221e8c4a121487b27186461969c62074c1d218e464f21e847611f8662193487b27089c6062817e6999a3e277a11d045c42a09e837a0f38c4e0458fce3fca3d2906887a0629a564049a1521ecb3a8f489c226f847e3048bfa2a1887a4048c5a8e99b193fcc9c67129b2e02382c20b284f62788352165859a18c9c613f3c9c22719aa62718ff27128fce6994ff32708b3a2ad8bfa3048c6611f818a0659a4d045c9c26e0a3d26dc901282c9aed003c0524c9842a59880ee00383ce0458c4f90689c2313a0b23fc9a1e0f49a153fcc3da0f99aed313db820f69a65045c37a0459b827129a060dea41a69989da6cb806e2718c4e7228a420a88eb68368fcf8648596167859a6f99c621498631313c0a203e873271e81923fc411727089c68f481166dc8c4e05f9a55313e3d227089da82c9b21045c9c204599c690699aa276a0b266f411727089c6045954605f8a420a88eba) (ReplayFast.packedGroup 6 0x74c9e720bd9ec16b1c67219da3096a7cdfe6a75abf25ca2256adc972227867634781f62485aaf8c482496a7da9e28b5aa736189a56a7ce024915a9748d868248f502f047902d6a4c8625ce5a73339a179697ca9e2d28a2d580d6026e84e4f006802e05146531948e4e0e583a26ed4e4f6b1839e6b8448f01f8a7239343d70f5800e044856e1239a5e6e89ac60e283a26cf86626ed5a5f003811215b848e6979ad20e0839e6af86626b85a5f0f5800e044856e12383960df86521989b51692d3ce62c9a27209989959bd24654ecdf6495448f003848e01ea0fe27e800e8bc4b236358df6637448f003848e01ea0fe29d81122658dc659b8996371828a27e8a0229fa42a54e448f003811215b899613485c62c8848e689553b6b995392c8c99613784d217189c618c8586044899626f8dc22c85a4337a98d1689dc2226585c26895a1727089be8e959e76178df661951e747991ea28b59bf2aa8a6a83f801a0b857b32d491955eacbea6335013054815a5774ff36668dea6694663047a329044c1120f586613f3c2960a485c5244cb5e28b45cf024a12514dc27e404411304483d700384890b4c4b618e41130448fce0f585ce04485866be99fa14d41130f5811224484d60b445373fc8535244c9962719a1616f45cf044800e265807a134a0fe17189fa8bc43d7044800e26f83d63f3a1e2244a0e266f85ce1638b0a040491324488f235684de69257838d98add3f3c1128788fcd0f5c11226583d637084d6551c5c6047a335044c9c618d8111194dc426e8839a6b4411304486514c9ca7e83f4113044932600397b2689a41e163822a6799a925519ad60c6832a6e99c5a26597aa37183d5551c00e26588f201ea0ce137a0fe8509c567198a7622c8dca5519781689da267178e926d6838a6b59a2f01ea3a1689c3920e89b5a6b5811e0dc807a687c9fa83f57b3192811326f89c670897b204486514c9e42e708800e26f8f4a17293250d9c11e0d95a171448639684c51267ecaaa0b759e3381978d676ce065bb4fcf3818fcd673c23e88e59b729a99ab01ca0fd194c652708865e6fe465319286526fd57ff2828bc55eacc7e12745cf1738e025e9ce0666757071ea941159bc5ce26f98ee37f98f5580d9e20c69ad13fccff267e831a6b64ff30c78ff155ec73203e4f3f3cf8f1a12a55477198db6717505737d92c92c8d53a37889df37a98e9198d9aa55146474978dea49145376b199ce0ca9bad0b4c2d20f5cdee54e42d32658dc1074d5aa1a0959d045c0a20ba410b2cb8355003c00e271810a074864604582de0b685362aa80a218e9aa5045c1160b484d219181d2042800e271863a26585be5ec9b0e0c183ea0f49c5a718967a6d642d319181d2042842a00382d26f983f20f883d614d9b026cb9aee0cc967a6c845370fc99f68fd42d3074a33e003810a19181160b4899614d84da0ec85c5191c1d2045828a04282d2003899626f8662277a33e19184da17183b60d88dc65ea980a47aa42a37f9811191c1d200382d204281161988645277c00e0b4810a04581d2198842a2659be65ec89de16f85c213683b63724663198899623c84d2137a15659f85be5ec9b0e7199a920c083066799c5a8ef9c5622c8dc25ff466327182de0b68aaa02899da134863a26585be5ec9aa5193c0a203c4647265891223c8d6237097a914dc43e265891223c8d6237089be8ce9441074c1160ad828a042800e074a41e16085360eca2dd14dc912245960214d848e12f9bfa0cc832e71699e62c89b99074c64616181d1191c912245853e14e9a2e8b741d304582d2265891224584d213785428b783b63729539045c10a10a800e6b29a9e0459b72074858619182ee6a5866226f85d9191c00e042842a6b281d216181165e99b726a789be6cb864e19885db5f28df65f441d3003810a10a81166dc9aca0b4837a27181d20bb863a6c38646176464f0fd83de685864e6bb45db2659b0e5ec859616f85da1358f3e6cd9a728318a56018a1b9074c00e042811610a9b726ad89c618e9a5e415411704582de0b68aaa02881d26b68ff30cd99b5074c31e0c69b15045c42a6b28512580848e6b5831e0c68ff1042c1168b783b2045a2de0429a2e1384117074810a00389122459602045853e1239bfa6b583260c88ff37169b2a67941d3042800e271863a04581d23fc9bf66b482f20c983226c59b09074dbfa6b582f20c983226f141170ef810a0039ba26b283b2687410b0038996271810a6e881d218e9ba6687848e16f84d26a79bbe0459579074c582907410b0b4800e270899627181d23018c6a31c8dc6042863a161953b26f953a37e8e06668553b26f98ee37d98f9042c9be271811215199f654e9c5a6c38312042553b54e89dd074c9c659b85460749c4a7188ff3192953a3fc566f27189c2126817e30489960ef83aa0f1966e8b785c21239c227179b5a6908a4e043840e5c15a032f697f5123c48e684860e3fc59f72ad82dd5eac9be38cd80a37d9815277c9c6)))) (q (q (q (ReplayFast.packedGroup 6 0x93b52ff2058e2b94192fd1a4ce2a50f461f9408dea187869293f8e06497a442634469337a8df65ab461f37aa4da37d96ae38193da05588161879836347858a4d4a0422b196a693e80d224e86b61bf8f6e879a50637687bd187c8160558e0607a8d1218782528a08fe25a198e21a4a4fa24e897d910c75a216a4429218afe2e78c9e942c14212265072058cf1940ce0693a64ff381925993ece0662956af38198f94ced33a03396ad93de1e254764f363e8e1263c64ef37f98f193acdfe37a98f5939cdea53a64e33a2821d7cadf2a5a164df2d38bfd936c24227282758a0c8164f8a1e633c8dda8a0505b1559059935cdea37f99a5934c0ca934421b0359605031c0c60718219934c55608764433638bf291064cf00e804619d81721f864cb2bf8d5d33ce1e64f88156094824e2388cf192fc1de0946443270875a216a44281a60a701fa0a52c0cb0292f64c701ea42d150c8fe150460b1829819930c43e06964bf2bd8a2d1e0cb6e1e062e7227a2e592ec45a06864b7205989192ce4b24ef88426275f478059f460e19f8192cc83a20d93d192bcba621b87a179cc29679c64ab1d687e53d8ce823d864a711684663d264a3270875a216a3c281e8b9e2e29611927c15e506649b3d690018a0c8168a06497055a28223887bd8b4c23e8b464931d68852830648f03381a5922cba61d6885a81ea3c27439e3688b6487270a3c25845f2b7ca8fe18a3c9ae8a3561328b874e584648325e89cd8a2c1568a24247091a28225ea1e63f88ebd8e2ceaa4f88fa23f8a3898b4c1528b44a2333e8a22373647f2bd8741582c90a07c960941bd06e095647b2a98b1191dcdf65a664733d18edd91bceba0aa646b0e59bf5919c30221e64631ad87f61be450707a8616141645f026804d916c05a0aa645750a93f61a09409914c7968955a1f01e811e0ec9a1e0db546751981a5913d7f605593918e8e3a20935cdf11081a5722d0527379c8a4d060470d785c56c0c23e6c0476b8118769911c0ae05c63131a0a3121ecc7f61ec46931a49ae5910c902269469b1a69b518c4e31290f63f71d5a3f590fc93226c88b568cdc026e5819268c643b349a261907c1561d5a41d90bc3b27d4469f29c869d867e19e1d1642b33d8cde28b63a72199cd13e4c8323e4a3a5907c252896a3f5902cb5a1da640720087798fdc8021ed6187209a1858fbdf5e0ea9f258f9c95e1b0885e1cf619f19da19d8f4c82606a4f930688e763e460a339981a51e1e0a21e163b319f9bb58dcc94e8dc89758bac85e1b0895e8ba9dad8eade4a5be63a720c8b6a1e063a351981a1236c75605588027268246236a37b3f28ea110dc4364de5cab72a90618d2ca5e2c363471d586f58cfce5a037633b896a3510b4c5c60b485c18cdc70e2c6632b3d986892f8c7fe05782568968be18c4cfa23ef498f3e8898d8c3c0d6087630b81f899a1fb62f72ae82e98b7ca022848b11364ca26287867a3645b2f2848676287867a6cb401b0068145775c68277562db046a2a514fc1f614f62a702681712a0d47a03492e9020c0822a061f378d869d73edcfa06961571cc8b1d817c11a05c4a232339cba817a1c5281ca062888bc581fc2da0b780b62ae4977253a15681f9bb51e2c12e0dd46cb1b287051dfc77e25d878974ec71a74e619305587b5851c09a03c614327e8a1a34061270ea9f51847ca7a01fa15d82cc1de8b05ea71379ea523cc8f2269605f29b8a722335fcf2fa815a8d45f5304781457a9dcba7a95f2b4f89bbd719cb8e28b51ff7199f5147ed1fa47f804d7c6e14612387417c0c0a203e5ec34d080ce5ad5ea783c88cd79cc28a138534f20793ed254c9524d35e4b11a84724d24be32f8a351791c01a007817176bc95e2179041737d0521168f49726c756055824689687b5724dcfa06a5c8b11a845e3d2456b17a81de673a06e15a5c7b253a1f171dde766f19f19719df2a34d9f55718c6762278921177c5de29797fd256dae6256a07e8555c5f1309c55716c9fa2828b19715c1ee06f5c530a5828e14e5c237899fce22c9fe1706dfda7f387727f45c0f1d2873e299a15d68dc09a01b80f9503da3668c89213edc83220a87fe50346f722589b23f240eb3ed86f5039c0e600080e9458d162459804d6fec94e85548bb26c88b9598c28e5985b9b0a39b996fdc31e913572729797254dcc6224dc5be7290a3b16f1c37e8d25bbf07aa2d90a9ca9e8ea427b09e82a56edc94e231560f361960d6ebc7ea1f986d28de470722687056e9c9a61f5c12a1f557031d597013e3c82e1e28f8e5a15aa72719aa56e4c6722315b6333a8dcd6d6c9568505b53253a1416cfd1ae2f691bd6b2daca73783120ca9e49364cd922695b372709b0d6cbcbfe1fb5acb76b9f020bd9ea540adce26b2902a791831a73d5b23209a2b96c5e3ba0f35b0f19e889e6a95b03184a2a56bcc85a6bbc67219ea30d6b9c95a2315ae326b87fa1d5a3465a14f8f3e38fed54ece0654e5adb2ea8dcd6b5c02a00e80f16b2dce2) (ReplayFast.packedGroup 6 0x5e6856d974c872734579b37b8dfa5e65cfb0339cfa58559e337b99e15e3ce025e58e065e388764db975a42f9615973e52605f65cb5f38e0660065c71e59d39970c7e230365bf299a1c596ecfd62ba65b72a5830e02483fe72265330858056038640f24885228bd58ff2a58ae290398fd38bc282043808a38b468f22c8a4a06e8cc62db868d904c3122a586ee0178a4a94c85362daa41122bc06622b4f630dea0cd38ece3a01988b23d84227027822603c64170be8a96024a415582c71e330c95a03d4a571b6879687149e729586ee0ca960a3b08eca3928fd633089e62b95cbb01f86a672ea15d0abcc7e0ab65b309c888d91be46e40065af2a59c8996ac91a35663334008eba9594f633d881d58b4c6da03d62974018eed87dc8b20198ca5256c95a1a8612f033880e067584b07e8921611c6b620387bd0cfc2be0cf4eff3bf8fa5288cd7e87d48cf33e88ce288879e373583f2eea27d60ecbea377582f8159b61607c972163823932fc94232fa331599cd1a345a0553b9e2d220ba29519ac66a3b98105563e12e89f54b7033961619981a54e7d39e60f8e0660b539f96a984a4e78cea6118dfa60b539f96b981e09a958e96a984a60b85ee71e983a09c94b64e7a5a659965af96aa17a61265ab37b982d969c1de158a071968c60e2fa8d7a377474b25a874954dc60e188953591eca6a91e64f337f8de65bc400b2a68b321008009916e13e83698fe2788565907df3a7b983fe77b5c8b0b2a40e2b759ef17e81de90757a32eaa27d5c5c81e5a1548f37a9431109c43e1094e1f93c8e0a38798f5222c8865238889010c03601081795c4ce0e4b3570f4f0846e62d4457722856e115969e118932d115c45211593d107cc1f25ca476b1da89a55c2c2ea0898ab9582ca5691646035eb957618097a1463c1ee582518b5c2918a9439715462c56e9679712258918e462a24e380970d189c62667b659f37e856d15ac0ce15a6053967a0527fd8c167fe659f7ffa00a310a0116f1e59e8d39bc67c2659f7999e920e19e5181cc0ca24da072673600f34ea00d87edee20bc9e89824cde6602600f34ca00d50ac826509c68282454232fca0c1507c25e05f53cb0fa8bed4ebdb6233aa4ea2a8530f40e93c94bac97287e503b40e8e0650750bb2ea9b6140ed42a09a930e42e85ea09c92ea6738ea654a8dfa5098e0240e942142ed3ae42e942b37b9429966c86682f65871618dbd2a8cdc23578d622a8a22d885cbba6d853e721ca2154e6ce3e3bc50bf1ad89460778e8a12c93e2879a23a1ec898237588e942ee1e2961503b58793e625190be42e896233aa226865939a15181e640e821d961cdfa509653f216a07a873a3c22e7cb9e28b57335cc897593accee2978d5d8cac47a3c28ed690d616f85b8565244c89e228899a267891127bca5227b533b93a98e637998ed2a0ca8240ed33a03580ca4f94a832a094ed3f7ca661aa4e531dc86ea1a14ccb29380628ca8fdd2f1c37a2f149ef22c88ae3948cc9211c0ba0b844af27e8bfd0d2cc1e211428706e82869618eb63a684a612b834a27b8e2d211c7aa2114ca732981ba40e451f23f851e96464ef93b8df294f65972cb8359964cb7e0ba80b6248632b3b188b28ca658f832a1b96dac7269564e336da8e31190c6420aa658b06487aa4e065870e38fdd689da264f3401f00b801e03e658337d8de250d657f00b801e03c657b3089bd195dcc1e6f45e2b95d806201a9e2995dde160199e8595cc2361cd810195bca5601882a995ac10e15d81663988ef1959ca420aa65630bc82a90d5cede3bd800b0b2800a0d5655f07a8251956ca662c656172519615390c09a8db4cc706e88b232981ce3908cc51a3c1ce3d8868d072c1ba07265571b18745954c0420098145953ca7a871654b1d887ed951e546119846e5f365474e2846a4de654300c803e05e64ef93b8e02381999994fcdfa37d98e593be4ee63a4e13384969a5bb8e225ba4e133848e1e38296f9384d6f638496fd94ec1260dd63978e581a194dca362a586f23108ae194cca3e14d86863d68ed194bc22a03c646f296a46d94acb560dc62e7271a2e5109c2be10964cb3468d1628b8cce93265271f787e61b48171948c972358651f02483e60b246d72ae86d5946cb560da651787993e28a2573b2149739923c83a923498b20ba2966ef48e72978b19093c25209388e2239898626287c25868ddd944e4b2626883e639650f37b856d2d6cb5a0db650708f85ea093650337f982d922daf29225c5307d8d1e1629c5193fc61217e985593ecbda61864db3818dea638648337aa4f9235c25209388d6920649787993e2925638b119a2e18a4ceaa8e28fa223487bd859c03601081715c9c96a5c94d0f348a29122ec92e22e478b2d6878916ac52616a8d0e859837545bc94645b497f203897d824c92e8244f731fd8f71910cafa35662832378ddd743cba66d8567703296755d0c8f65d057f33818dfe4f456af05581525fc461f1878df63818d86743a1e2)) (q (ReplayFast.packedGroup 6 0x48c86b603387be30d81a540eceb241c8eaa3e88bda184a2821ef41db42d867240e923a439917e37b929646d911e43aa3c644091060768fba3a8929e4a690f94a7c23e1d58d7a1bd529b4d58e02444529742d903a48e90e645f8dee09c823e19c911e8f191068a18d7a3a88e0244491be8d190f946dc27245fd23a4398e0642d91b64a58dee45f529735e875608f86f63a89b0243151b7381923a439823e17a90b64a091ba4ae90c60558dee4b29aee05087f28e8845a46d523b381903a099923949ad0ba031526337b92c948ec26a44250e7381915240e8272439503b3818a2628a8a022878a1240e826a6a792ba48e926e083802a00e90c603d80ce43190b62878046284803a4768c0e05e8bea0569cb148ec20e19c867625a8b0a6b58745484c6724aba3c64b451c321d9ac540ed0b63818e0237b85ee35e8596470810608f8ea23a98eaa54a8e7240e92ca45f92ba33a8dce2e9a3464a0503b37b8e0219ca0be1fc903a4b490d28f1923a4ab9272230a3464a1503b37b867258791be484923a42b90de1d5a3c61bd903948ec1de05594b5484c67249e92628f187561bd9269470c20e19c802a00e9166454915a8f189624d5961e453907e03d914244e80ce1a09d7e889863146fc9624c7517f19c92ca8f192a5451c67219e87a1440cd1e46f50b748e90b6381929942dd1c2440923a19c89be37e8dee4a792a26c3a3c642d826a484929645185ee969917d4d5c8726bb51c34708e0648e51c726f9b0d470c2724a651bf26f8962718420734789c60819c6146eca2628a8a022878a126a751b3267899624851ab2ca8a4e2dca0ca8f851a72d19195468cc26782519f8e589cd466c1de526518b2e89c65449c25e8a951231e58959421cdf660050831378d59006c11a006a36d1edc6b61a08756918a20e1ed4f4b3d2946203396393d2c0ca03494ad288ca2219ca3c5288c956841497f733830278f48b7258a2251afccde28841c31a0a101031e59e031414f0338942077a26e34e9745031d1b209a80c607086be05395611afc1c21afa50e55a46bf0708f4a46c89624c7961e5549556449912282fa1964d587f22198cba557955a1a086bb24ba2b5070d1b22588f4a07086be4c791a6468856e37b86ba5da46bf070814e52991b22588f4a527976207788c28e489d65d4976e1fc89461ad9366033815689ba1522b18d6a341897e38d89828b041c307086be15b8e024d946bf07091b22588f4a15b8dee42190824db86bb33aa195070c1c246ca0be15b8dee38086ba1af977621997951afd1b2258856e3808f4a1af91ba46f93ad1afd1b2258a0be21991a91aed1b2258856e17e8e0237ba0be1fc81de1db87a6055974e0948eaa3e8a3521ae86be467919a89388811afd1b215b8e023d2961e46e9b3e2c146bb46c97965879759070d1b2070961e15b91b2380827252741c346c81c209c9491070c1c246ca0be09c949615b8866380949d070e1863e98eb215b815646c89ca17e824e2fa9189031d1b255980c65df9cd20539792587886621c97564da97725d995465d3856d031c0c65e4814f380856d031d1b215b979a58788aa09c94a2031976621ca209031d1b215b961e5d5936a03381de24b8c1247091c627289b21a088265d78ea23a98eaa2bb8f7654a8e7222e88b61c0821e03194b60708a3a158814e1be86be1aea2995d7e2d6462574f1ad99ed5d1c15620386b6077a276585571f81b9615551c27252854a709c91b1526c946033a26d4d8c91a345a1d51b5e15a1b540eb24b86821fd86b603a535f07c80f94d6cd1a2bc8d69416c1e641651b346c99e215b51b3977856e380978646d91b25e28f4a36f53572558ce686552db8328279262c9ae2624f2f3cb8f9d46bdeb677383fe7c250bf1a08f71414c51267d4f4b15b936209c8e0237b95464d889621518f4a5e594a64c7a0be09a976a219956a5dd85fa077978d3d2d362551a0be1fc8e025268962151826a4148f4a44891268934f4b551936252685462588e0282f87f209a90524c7a1b22198f4a17e91ae4c392da4d7935a4d5892e07780d642f821d46bcf4a929a1d246b94925d1974a0778cf224da4e146bd1ae525815633c8e668e251af0779cfa05591ab46b91aa893505304089be3d29752558849e414949e4d981de035961673e99ca3a281564f8976e041a392891971d526d36215b95463d28e0209aa0be58787f2217956209c976e414936617e949e0558cf2032a0a14d8c56e3819362551858e526536315b99e25518f4a083a5de46c91b6380978633a88ca893977a25a8dce5d38ba6035975e87c86824d88102929882674a8c8276365df381856d934c1e693461078f18ce678da1053c4c1e64168f128b545071418f126ef60c3218a0c1975ca623408a0e2c65547551856e16482725e2572320b973550ac9b250a5547967954616094a1551e5d615b8f4a15188ce5dfa5de55981de551972217aa0724da554712d8d8655165df15b826a5e265db055a49682865d7) (ReplayFast.packedGroup 6 0x7e851c7913815292751b746d92b247651b746d91c6472e59a04451c74788dfa47451c30339d9146dd1d238091dd422d08a49391d211290a1422d08a4778442434508b1118472422468b1bb868945fc11a1f380ae05e516728d8a8a40da1ca2b849ef01989ed147c91e1475163103a569180d586180515f0fda5893dac06a3da51270499125454ca5287d40eb26c80e9450c9ae5c8513b2539731394ca4a394410b0e1810944ac3b6837511f1d8942122bca5222b50e719e90e5441db2e04447d726687d5440c3ca68b412f04ba4092d6c12e2d650ef6bc811115bc44210c856d43ad19228291953e4c4623e44f8f26b8f8d1e0c9ba1e050e79338111437d61a6114fef3468aaa8fa48d73998e724f88fee2354d0f3628d0d42dc65684650a72908062425e36a0a7508f08580e13daca5a3da827941fc82620f8b7538aca4e80f410b0f6810e0424d7779f831278e47fb93c96e909bc26e1fe9e6e0c19ea11fec2fa0bb9f9d09bdefe7af831e790424f093826e81d83320cb9cf509bc24e7399eb20cd9ed1093c24e09b83020c19d5d09bc24e74783127d8424f0bf830e0c29d31076c7fa5044187293a3e1044c186044826e37e8111061c18609381da236d7a203141db076824e06181122369d5a37d9281236c02a011837a1db8145093c1da044824e4a641db4718187061811207690b6480917e4868e22488961e09c9206425880e05390ed093cdf2044418706181da09388da09a9219236c24e06189c604488da6c38de24b248db09a818509bcde2497424f37d8111061c11245489be076912a0449b0e48e411335d81da061912a044913226f9b0e37b9165091c8da03590a5061c186044824625889d61fc8e2a09389be45790b606190a2055923e044824609b91be470923648c892e1ed80ce46d4e2b4a5811109bcde6493424f06181da4804187091811226f818607690b63808dee093826e6c392d109bc9be6ad91c246f91c6437911e4a3974e49e424f258a22648a4187091811242d802a012804600e81860938e0247e424f46f91f647091f242386b667b827243a418704489be07681864729b0e37b91e9061d0b6057803a284804635d818642d8a1e303863a09b4113093924609381da48692620449b0d35dcd76093826a076921a2719b0e4984d7709a9246093cd7609190b641f910638a88162878a262848a0237a916609391e538ace2a00e804605d907e27281da42d867219d90e621f896a2c2874603091028789129440c6728f1a1e2205920a48596863fd8e768b150e719ca3c62059ac643981567809a4e6c3920a485868248150e73658672450912a439913a1a09c6a6c34e2b272888600e804605d90b641f8a1e2848bfa38a81564404e2b20589ca2878a2628a8a122809e066a78e2a456515f6c3925d441c24648990fa076922a458915d43ecd9643650af25a874541fc1da425907e2719b0e441507f42b90b61fe907e422824f0578bea188a2920934d7745f861e35d4e2b2f6881637a8dda38a921135dc9ca45f92a22878a2628a8a1228090fa7568d754acce0647452a345f922719e889e6a990d945fc1da3819201457c1da2728a1e2898a2a2848a026a79221446ce0649350db381917d091c24626f81da4899b0e4b58dee4954247091915e27192c207692a2489426f2fa861a77f424709b90b60769226011803a0908176436911a4b082462f592b1091c1de05588168a482454acd0da055936669992a36c392a109bd0da42d867209b915e09c92c22059ae64ac96863f8a4964d9cbea478426f4d9826e4b0536738192554d5cdea4b052a337a92d54a7c1de81c529b37d92b9454cdf6454523b3789165415cde24154d937cd9f120e59e59076d2a20764be338892d1076c1da4a681da2f882724464be348e81da364961e42d92ce230826a4a2915e17a823e0778be247852771539615364cd9248e81da49d8dfa4b352773809239364d23a4a7927626f859622793664d58d914d9c1da4d9827237e91194d9c1da42d826a37e86b64a290da45787f645e52a72ea80c549dc1da49d92a337e92394a7d23a0768dfa4a6d53a4b0523b07690b619c802a2848a0200e925645d90a24a6923203e8b1a2038ad60349d9e764923a59b867221c9bb66a5529b076923a54e961e49152972539b9148ed24e0768df249551b709c90f145ec23e0779c991eec15a1ee514f056a4c1236c0ce0329179076d14e07688da45fcdea49748db076917e48d88da33a8a1e2898a2a2848a026a7a22a493517f42d914e076867237a925e8f1923e33a8dce2d89ae1458c02a011a3426d8514f07688da491510737a90dd440ca1e2898a2a2848a0243eda9e45650e719c802a012804600e914e8f1916135dc02a012804600e8dea45848db09c81da236826a44c48db07690b64398d7643c90a219ca3c648f89b208f8d7a2364d77497823e43c8d7626e90a2236c1de23650e708f81da42d90a2055923646f90f249381de206a2c23aa8fa239c88c2))) (q (q (ReplayFast.packedGroup 6 0x6df87c22cd9ae92a3c1e22a78c6e2a39a752a4c76e1e58f6a6d74a8f016831a48a8ec63d982c26d18a8e1c69b5e22b85ae6e14a8f0c6805a48a8ec63968f326868a8e5ad884f3129b7515cc6da6ce81e2016831a48a8eca3918ec6396857e0de884e06280ce68685726d78a5a2a39b76312894a6df8a9e1f38c6e202876e2dd8b26300494b016831a48a8eba3c18eb684f857e0de82c26d187c22524a8f016831a48a8eba3c18eb684f857e0de82c26d18c7a1e688821f39b7e1f08c36252d0b66ba9a126d5484f6ce81e22139b7e2a7884a15f829a0f3405315f837a0b09b4645f90526869b560fb8051213c05a0c6922a3ae8f063ada13e15f837a1f09aea2aa884a6dd8c2211f83f64649a19212ca5e31e8b151f0c3ea91941e323b89d5039c1960c6805a2908c5a1bc8f322b88aea21280de039884e2a28a922a3894a1d581e238d8f9e1f052276709226126479322686da1bb9b5e1e4869d498c99e228889a2b88ade32b86da1bb8d2a6e19b5e29ea2ae3408792371522701692626db832a48a8eca39192266dd8a4e15f837a23b89d631d9b7e90c9b4d498c8ee32189d548ac57e0de829d481c89a48a4253481825115fc48a15f522723ba2f915fdb3a6d3839603142c30a682c26ba828e6d392626ce865a0e5831615f8aaa4898eba3c192b211d8b3668683f66df927a4b4c8a22278a5e8b252b36ce928e2cd9a194a8cc366df528f06281926709b664a0c06e0289579489d2626ce83166d383960a782a24898a4e6dd457f4989b3a6d383960a6857e49ec3ce0315227226806a49e457f226848e48999c26db9b5e0b09aea02892626ce83166d3839629082a23b08f3601b9a764a086da03d820e15f52834989b3a0c59b4e0e58a420a88ec63d982c26ba828e228889e91a88ae6df9b862ada2cd489db6e4989b3a6d3839622692261bb927b1239b5d498db4e19782c26ba92626df80ee6708ab60a38546228889e240890623b927a2ce8a2e2978a6e29c9b6e6e18d666d7874634d86ee628527b0b09aea4989b7e03b99c20c89b4e2679b763718dae5a952634989b4e0b09aea197927a4a08aaa6e099c20c896362fa96914a0c54624188ee6db8d6a34e97aa5f4527b2f5899a240812a1fb52633769b5548ac6da1bb86f26d7a4526d9522701683160a78ec639682c26ba9bf63cc9b7e8fe9a193ccc08a06280dd2b9c6ee5ae457f34e866615f4573226807e3f7a5c61b69b6606580e50b0c89a49e92620b084fa6d088a213d88a61339b4e1658ec23cc85726ce865a0e585d515cd2620b084fa6d088a213d88a61339b4e1658ec23cc848a0de83c648a9b750b0db4e4988ae66d7806a3b08f363ada13e0bc865e15c9a764898216670923a6868092190954e0b09b7e6db83e66ce908f31c84992b9ceca3f58ec639682f2226807e2b99b664a09b6e8ef8fde67086da016808e4239a752b9c07e226a5c61e59b6e84786a22a59b861b68d362b95283226848e6dd807e2a58c422b88ade1b68d368aa9b85498d262226927b2968a4e6d7848e6dd5263958806269d523b01b889e229811a917522b197a1c1202c8822029b65489c54679c521b6a38216677521769f821667248f323b88f10d2c18e1dc8349425ca9a90d88d791c8bed179ca8a016832a1bc909512bc9f612b419b20e8842642412b097863a507812a066825e18d88d648185e5484c03a0118171481cd2a4818df648451f724b9629277cdee38099a5094d20609445e7097863a18d941e04a91f6179849a2198c8209da27e485461f049a445179c25e18e863604a91f6507849a2198c8209da27e4d4825327798f9066c866126412b10a825e179814a04a861e09da0be275895e48695b64f594e662880ce077819a094521b097812a18d863a235921a097861e09d89d6257812a10a814a37893da5f594ea62981de033a2d6066ceaa39c8199486cde256e521337898ed187c27204a814a179825e10a91f618d863a4d4861e37d8de263b88d712d9211187d5b64f5827263a861e23598b908cc23220c882a4fa42334f78842641412b097941e18d863a08c921a09d89d623d88fa23f84b614ea44604aa3fa1f7521b097863a18d84b6097863618e921209c91f6485d352481ce0637e8dee6684233097863a18d850a145851a481827608c848a0509e46046a12605c85c602c91b1481c25e18e850a18d89d6484895e4815213361a27e8f685c5481c25e09ca0be151842a052848a0508dfa37b9205482c826763520765c944264f95fe54988260779cf947ecdee51051f7097941e1268c8631c91fa79191f6268863684982d1235c82e23581a147dc25e1268c8631c91f650751fb1d691f7046a52547cd8a61a098e147ad89e20993d10d4cb321008351479c27a38a9fed478cfaa5524ffb0b0a1163fe51df34786393eac5b2269434b39486ea3d78faa0d24d23348a1a1111c446476c44211c9801111d386111942d276ddea7cd9ee22769e89474d1d27e98c3e7ea51d33068c26) (ReplayFast.packedGroup 5 0x6d1847615cc09a01ba52d11dc7f26d7837a26689021f883c66dd87a21dc868695d86da6df8c7220240e71b68101014c042226a3be6d78a5e2989b766e182c26d1857e0de822a0409a761b68cc9010c99a24088ee67080e62129b660109a1a06380522978a666dd87a26d7873e1dc86ea4f7405303999c215c82f66ba8aaa0a380526ce847631f8c7224445732129b666708042686818e022890226687e215c805a48a93364cf8ec6201a33d010d9c203980526ce8b366ba82f6016922a3b28e463b18f662129b6615f837a267899a228889e22689021268c7e31c9b766df87de2d78a4e394a5760108b026d7876e5cf484b03980526ce8c861264477014849a6ce40e76709b6e4819b6e670805a0ca922a3b28fd629080e66d9884a11d9b7d039c0e6670805a0ca922a3b28fd629080526ce857e0639a1a0f19b76310a5362b89aea2a19191212c0526ce879331d8499039d9c2016832a48a8ec639680e66df8792037808a0239a1a8fe9ae91e4d20667040e7670805a290832a48a8ec63968eca3f580e66d98a8a11d87926dd8c1649844772a28c262b840e71bc80de022808e6869aea464a3fa2a19b7e30a8ae1014d9c2016857e0de82c26d1831a48a8eb63b28eba84f8fd63c180526d981960399b7e30e87c211f9aea0fc9b566849b6e29086f291240e767080526d98196016831a48a8eba3c18eca3f58ec63eb8e5a15f837a22484766db8c5a1bc80e62ba8e26121447767080526d98196016831a48a8ec6396889a2a784764b4828e0099aea02380de1b686ea3f79b5d11dd9c20149b66016831a48a8ec63d9857e226890223b9b763949b5e299807e1aa81427034053670805a0c6922a3ae8f063b08e4a2a386da4819b6e2128c6e2529a1a06284760149ae911dc57e0de83e611d847e2139b6e2a782c26d1a34a4b48d2a35382963859b866719b41252d9c22a392066db884a31b86da15ca2fd212d9c22a392066db86da016831a48a8eb684f9b7e1f09aea2aa884a2528c226dd4a8f670831a016922a3b18e5a3cc9a1a15c8a8e6db8a922c5894a31ba355252db6e670894a6df4b17304a3564a84a9315f837a2a44a8f0c6805a48a8ec63968f326868eca3f58eb684f8a429129b7e45f9aea0238a9614d80de1128ae115cd9c248985726db9206670922615c9b6e2909b3a078805a0c6922a3b28fd63b18e5a3cc9a1a3158ae22a58a8a6ba917e6df45736ce805a0c6922a3b18e5a3ada13e15c8f326868a8e)) (q (ReplayFast.packedGroup 4 0x23b80522b18746670889a2a042c30149a7624288ee151823a01499c208580426ae889a8339b5e22c947a0c2833a6ba99be6db40530109aba0ef9a760149b460109aba226890623b99aa66da0ce27d8a7e6db9b5e6e18d6622c8d365b8830e6e09ae9014c0426ae84de6e19a7601499aa8338a761349b5e6dd9b4e6d08db6454405301083be6ae404369d880601880526db8a4201082c26d1822a21281021b6884e6ba82fa2a5922a3b28fd62b88c12126484f01082c26d1822a0408052240890a23b864e01d873a12688766be82761448261212c2c26d1804208a880668680620149b6e6ce831e01b922a3ada13e202864e6ba480b2a5a51d201c0620149b6e01082c26d1880608a880a6ce831e48a8eca3f5806e48ea25e0a386da6ba8c5611d480b0b09b46010822a026805223ba57e040817a6a48499201c04201d880515fc0a294b447729082fa2a58ae1014da7601082c26d180526d982a71cc829b08a8101014c052010889a8ef9b5e0b09b4615f829a26688a224087f211d9b3a0f3880a68687e2064930e22c9b8635382a63409b7e2ea8c3a5c1480b010806e201c2c26d1822a851447715f837a010889a8ef9b5e01a8a5a86e8eca3918ec63d982c2) (ReplayFast.packedGroup 3 0x212cdb6723480b2d1a1ed201c30620245a71449b790b0c2b603142b30ac80c5014c3de16940432019b4e0149b3a267884a0b09b461968dc60149b3a0109aba0a296a60cc82fe0cb9b6e6ba99c248e9a1a4a393d90b0da762129b760149b3a6d3839e0109aba1349b421379b8603180420b09ab9212c0424409ab9201db4e0109aba4408dae6dd42c322691526d78142020423b24288ee08e40530109aba0ef80426aea0fa6e180426ae80528389b6d014da760109aba0b09b468339b5e22c80526708056226890223b8ac61bb87465d2880608391026dd84d21a39b41201c902))))) (ReplayFast.packedGroup 0 0x80b0a488a22278809213dace0c79c35))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5378642594998538279),(3,114349),(5,7154040715702963204),(6,27702417551),(7,52500105),(16,55399466),(20,10492577332614666),(32,28507736741),(37,14311925769224),(49,88108),(57,39916105),(58,4088545417140809),(59,62738057),(63,17140310936708),(64,52506761),(65,19662509981209),(66,20493046666767),(68,105667),(69,30917873289),(74,50160271),(75,27702433451),(83,2182562408059122193),(91,3735817413582200452),(95,54082703),(96,10106035520441366),(97,10281332988987913),(102,4330647011117537297),(111,46738579),(112,1549749397164411139404305),(114,18973426985476),(116,3826100226458157086),(118,4330711332547762704),(120,59090640),(124,4439367835569164935),(126,6836922120737924),(127,93843),(128,34022744749),(129,17140191948447),(134,1750639125022396953),(137,24869933700),(140,7895344994361928),(142,28368253576),(145,13770078564873),(147,8175442374234153),(148,66187488),(152,25543126158),(155,4186670920545378345),(158,20075359784997),(161,515236929113730867006468),(166,52523657),(167,20072003291652),(168,20079520534565),(169,31327613577),(170,20079519484420),(171,8354807868908204),(172,43321900),(174,14315832778760),(176,60115500),(177,10351222040580135),(178,10351220965264902),(179,10351222039006729),(180,33603540126),(181,4439682292277390471),(182,47795846),(183,60386471),(184,60378758),(185,32275027111),(186,30917873286),(207,2731128867670863398920),(210,2003438906652758532),(211,32271039022),(212,10492578540574247),(213,3746602165178009931815),(214,10492234943190538),(217,48847019),(218,31455795371),(219,31452124810),(220,16105367230090),(221,31455794826),(245,223),(265,2787442124183145030158),(269,7773903673872),(273,16522764386865),(277,63002673),(285,12674084645129765),(291,62236869),(297,21035958691346),(298,21043475934259),(299,63037157),(300,221977),(307,16655125669522),(313,32797451427),(321,2127673134846066193),(327,8107689538571927),(330,32140284616),(333,20217631100425),(335,8668436978551961),(336,8670293209736358),(340,12527377613369),(342,12527377609257),(345,10492233063878159),(346,2182315153502777873),(347,23098318353),(348,48569993),(349,20493313791503),(351,24874128004),(361,25684168335),(362,25682597543),(363,16868545252537),(371,1034856863838970322959),(374,33344749614),(375,8742248823232684),(376,2237308258629996581),(377,1035020967604187580937),(384,12806291750446),(386,3357086085000224287),(391,22995090575),(393,33469329055),(400,2003119425784651268),(401,33881687616),(403,22454276740),(404,16247773284397),(408,121515),(410,600638190227451559449),(417,11406618723912196),(418,5840366359381545476),(419,1081100528981955848708),(420,8882971109261840),(422,16798347274957),(423,16315023724741),(424,14595962014340),(425,15695473642116),(426,15696547383940),(427,31320526479),(430,2092666406909022788),(431,66447031),(434,8670639898832007),(437,2272956331818542517910),(445,14680278365934618),(449,8670639898856598),(451,4439755275993715350),(453,2273154701721233337481),(456,16383207117454),(464,15970888681608),(466,8776879538801800),(467,8847113526539938),(474,8812203231255756),(478,11687544483519044),(479,22829382801988),(480,11689812225725485),(481,12005304954033220),(482,53310635),(484,62759601),(492,22967089928777),(493,813190783305485917192),(494,6020684891277516305),(496,20218437193225),(501,16453804856975),(503,16383207118022),(504,14321487285390),(505,16383207117966),(506,16383207115918),(507,16383071587470),(510,17349579161640),(513,20217631886863),(514,16317849118379),(529,60395175),(530,4403690527253647421),(531,8177296161661481),(542,10351839440555529),(546,8601509584806606),(555,22280832846357),(557,34022474423),(558,23376050819604),(559,11970670340647444),(560,59087561),(561,56732356),(562,127701),(563,129749),(565,5318195852086909998),(566,34020357676),(569,17074301029576),(570,15207769473322006),(572,65647306),(579,63037151),(580,4295746193206367394),(596,4403973803593798316),(598,14045668520580),(605,15490524221572),(607,2996169743511343652),(610,1750498178957590033),(611,11795160795485210),(629,59093200),(630,983823197853310031779880),(631,17350657110081),(633,2238015594116172297),(635,4371124198607381),(636,7083676930625537058),(639,10351841726713381),(641,16524537583779),(648,17419511114402),(661,30656531017),(672,14595412502537),(680,2338007311236991643810),(681,8213862748890262),(686,8142874722520726),(697,4474615965217476617),(698,12674635349135400),(699,213845),(704,4367979984651125922),(705,8918784316895394),(711,33349030600),(712,17072550619200),(717,61165199),(723,32139754706),(726,53303467),(735,52260007),(736,15240887951174664),(742,66446053),(743,2236405857767107429538),(751,156453),(752,23801450149),(753,8460567284127789),(754,17349582624940),(756,62740651),(760,8882980645827137),(769,63037134),(770,32126883466),(787,33881620520),(809,2237908869945502212),(811,12674429190720552),(813,17212950832818),(815,2256062974621686345),(816,7191382278343812),(817,1145809340381305776644),(819,4566420599288202402),(828,14536653850295825),(835,32812922551),(840,4457805617201508002),(855,33484296376),(859,32275025067),(861,2143142813759340562441),(868,3753199043803634218),(879,8918789685604514),(900,17350657163304),(903,17350657098304),(906,10281332988987908),(907,7009926146103710212),(908,33887993902),(909,14820741380344854),(910,8050397425685),(911,7298155903778819076),(912,54075017),(913,208749),(915,53565575),(916,11407237869474308),(917,203529),(918,207625),(919,199439),(920,207631),(924,217873),(925,221969),(927,203541),(928,204565),(929,90789),(932,62223531),(934,199475),(935,25146769038),(939,10102389892739120),(940,221983),(942,201509),(943,24202299088921),(947,33484810936),(949,203559),(952,217897),(953,896327513761860304401),(954,14311925762056),(958,196399),(959,171823),(964,1938375791358481),(965,30097571886),(966,203571),(967,159513),(969,215863),(971,3092013497195602152516),(972,4758337853920645636),(973,204601),(974,174879),(975,21799390178355),(976,215893),(977,208751),(978,13764308509193),(979,4566174034208326818),(980,38400704026),(982,201541),(983,203589),(984,51726893),(985,207685),(986,2678969353654309),(988,1660426326808758280),(989,215881),(990,16383070510219),(993,213837),(995,3806589403564049),(996,2038869295147262478),(997,33733826186),(1000,217935),(1002,7825388855981739),(1005,15420841304653),(1006,19662509981206),(1009,14539266403634198),(1010,14680279306769434),(1011,65631907),(1012,199535),(1013,208745),(1014,201581),(1015,16040144767620),(1019,17142202322585),(1020,8883536467652720),(1022,515273876609958972247558),(1025,203625),(1027,185097),(1028,4546887279372411407),(1030,21035958691349),(1033,16178928522411),(1034,8174891275718697),(1035,31455797931),(1036,31858448555),(1037,12815647582245420),(1038,2649309512537700318734),(1039,203637),(1040,8177645703238280),(1041,3322579573783420494376),(1042,25012295335),(1043,23102513705),(1044,32128201383),(1045,33881687673),(1046,21310432104985),(1047,211839),(1048,15283954734730),(1050,13483184410629134),(1051,13479879285156878),(1055,3359274727278951815185),(1056,8777844836627109),(1057,16522770964526),(1058,63014449),(1059,62771889),(1061,1035021001272032513551),(1065,1034912773730901969429),(1067,8776878598490248),(1069,5480325432886974504),(1070,34022482605),(1071,1660426739395105288),(1078,66160225),(1079,13483184274809358),(1081,54625950),(1082,23130361487),(1083,34020367043),(1086,51182177),(1088,121509),(1089,63014542),(1094,32263430241),(1095,16592989691593),(1096,14389265904260),(1097,25680486025),(1098,17349582608037),(1102,15490524221577),(1104,3418182885061137),(1105,31730014915),(1107,4902736579503858184),(1108,8536936703509),(1111,14171131634191),(1112,2002345645007969798),(1113,1145719658172890765352),(1114,26881102468),(1115,1551520861901215186039304),(1118,739295614445572338193),(1122,4367980190405057186),(1123,4511423911336160900),(1124,60378767),(1125,31452124815),(1126,1876317633397928465),(1127,1750639675715887630),(1128,4259570595923810318),(1129,31854777999),(1130,1145719658164695091721),(1131,3176526907431739439),(1132,17281662946454),(1133,99886),(1134,58820209),(1135,33483506381),(1136,2143357926889411850769),(1137,17344989511183),(1138,33483506371),(1140,8390129538359856),(1142,8459655366074897),(1143,33485061790),(1144,4313266632622167695),(1145,2697482933075846384132),(1146,8458008250325568),(1148,4547101271830858304),(1149,11970670339856969),(1150,17350625624592),(1151,2254762350482360162346),(1154,1921996996149471355400),(1156,51199119),(1157,7436015407226905),(1158,14518078960153),(1166,28362481289),(1178,34022482476),(1181,5046604515971968017),(1184,31327604361),(1189,59091651),(1190,16522790367856),(1191,785105595571998831121),(1193,34020383276),(1206,25091881586725),(1210,8918789685593241),(1215,3418735867608593),(1216,17074705257188),(1219,55617552),(1223,32405565645),(1225,32928516740),(1230,33885896768),(1235,4330500226315229712),(1236,33481125529),(1237,17072546183800),(1238,17143556845752),(1239,2272956331817724875396),(1240,1178151776705787165770914),(1244,47742495),(1245,30097571856),(1254,5388629661773728772),(1255,32260022326),(1266,3377775690885187002919),(1272,211743),(1273,17418433177805),(1283,2272847610314550177806),(1287,54099599),(1289,1071787896534285455880),(1290,2093335253306581512),(1303,8777913827689634),(1305,10103418794548232),(1315,17072527831056),(1354,215833),(1355,12528167705640),(1356,12528167706152),(1357,12803045613096),(1358,65111649),(1360,7258844646351375),(1362,32126883471),(1374,16039725567108),(1379,8918857607128251),(1408,7858231651104809),(1409,1750639122602799624),(1410,7367579016694916),(1411,66431675),(1412,2162420405600921417378),(1413,9856648229432337),(1415,63292105),(1416,7444104398663094806),(1417,27425576073),(1424,29941047823),(1432,16661580728487),(1433,4566420737120361122),(1437,3609428950698435081),(1438,32139230891),(1439,58556086),(1441,47270111824),(1451,8739896604500495),(1461,32132126375),(1462,8882984538141296),(1472,1016519721563463126084),(1474,1050361397102347095970438),(1475,8458278291923497),(1476,8742243157729345),(1477,24202297252425),(1478,6838365632402564),(1479,10102938834054161),(1481,17143019446473),(1482,4439367835568378503),(1483,4439367835577029255),(1485,1750639122602799633),(1486,8177645568496324),(1487,16040145817797),(1488,33481133752),(1489,2784589441151505),(1491,1425851704154010129),(1504,5282448598629926952),(1511,25012288575),(1513,8882984538136641),(1516,32123213455),(1532,62964240),(1535,8460566881474732),(1543,33460399240),(1547,4566420392583453346),(1550,13448829772528687),(1551,34010920621),(1553,11759150042456590),(1554,595841864647958121852769412),(1599,1034912703362023575055),(1642,30646815369),(1644,20285678964773),(1645,31317904009),(1649,13097123768985125),(1651,19662107328025),(1654,17072526492200),(1657,17072543793210),(1659,1425851497995579921),(1661,62745767),(1662,61172903),(1664,8880634651270702),(1665,15414401990686),(1668,31322895015),(1669,32274497233),(1671,87717),(1673,7895056149420608),(1676,3808369102938468369),(1677,52502153),(1680,17344982457408),(1682,7895344989905472),(1685,33311448104),(1687,4530145099213014178),(1692,34022468283),(1694,33881611304),(1696,33318797358),(1700,8495405637407428),(1703,4367733418503521393),(1707,1750392832935080982),(1709,17140997254809),(1711,34022452889),(1714,4295601049061874729),(1718,34021171885),(1726,47795849),(1728,19664389029393),(1733,8319617181244068),(1734,61165190),(1736,4088820294521361),(1738,61165193),(1741,34011449019),(1746,33881608208),(1748,32808217284),(1750,33484286660),(1752,66450156),(1754,17073763355273),(1756,7858231926880297),(1758,47795855),(1760,60378761),(1762,27690344070),(1766,16661581514919),(1769,8812546828638351),(1771,2198916836179791387780),(1773,59091652),(1775,19661164658193),(1777,8315629300906029),(1780,6561189349643294764),(1785,20080191622693),(1790,64078549),(1793,14164814216719),(1795,1996074744839839223940),(1797,3377775690813640562191),(1798,4258729892171250748),(1800,8598481330797628),(1812,33468270233),(1813,46740115),(1814,33347719880),(1815,49099411),(1821,4257602202076471341),(1822,66437845),(1826,567718890720012741398022),(1828,19320922972680),(1831,3428939867694849544),(1832,8883535525015716),(1834,17209720658091),(1838,32808999109),(1844,59091664),(1845,4185825808144715817),(1847,4902735617424890888),(1848,6203878968185385),(1857,4294123993434185224),(1859,34022482637),(1862,8883536439597673),(1870,16039743163012),(1874,59089097),(1878,34020367035),(1890,46743187),(1898,529828537933653616107524),(1899,15973171958408),(1909,1810956455393550950414),(1930,26349697029),(1933,66439877),(1937,41492101),(1938,17333980791345),(1943,8174891812573229),(1946,3428939870628241453),(1948,94371),(1961,28641948325),(1968,8458008239550985),(1971,3429221056229695017),(1984,26887393924),(1990,8917963847602824),(1994,1750392831999753745),(2001,4403828865601927213),(2004,27425592964),(2035,11757088459218449),(2051,16798722586681),(2063,10280714513697284),(2064,17144230548152),(2065,17205014649483),(2066,25550483114),(2067,19662106279450),(2068,8390129546748476),(2069,4566173758381447842),(2070,8742592823282888),(2071,41492102),(2072,16317162804901),(2073,6561611630827821099),(2074,16383207119558),(2078,16593123646148),(2079,15284770008231),(2080,15489719176334),(2081,27836912270),(2082,59088585),(2083,32132906127),(2084,17347402580014),(2085,181077),(2086,13837351070856),(2087,8460704184640718),(2088,14501465305652232),(2089,17419637725381),(2090,59089095),(2091,217929),(2092,10068163423646225),(2093,8777776389260450),(2094,7331012052812296),(2095,65389264),(2096,16593392080073),(2097,203557),(2099,51730597),(2100,25549422222),(2101,8918444620743842),(2102,199467),(2104,61167781),(2105,61170341),(2106,17002750096008),(2107,28506688165),(2108,27432946341),(2109,59857061),(2110,64316069),(2111,30646815364),(2114,31854777994),(2115,16524813650120),(2116,201515),(2119,32939022533),(2120,6993530644792889360),(2122,17144223945273),(2123,9575587851280910),(2124,31871319250),(2125,4548088990866711756),(2126,16589230019214),(2127,199463),(2128,17350658479828),(2129,20438651524),(2130,14045661966473),(2131,16593392079502),(2133,17074703671945),(2135,15696548432516),(2136,4293623424367744527),(2137,42810511),(2138,32677945062),(2139,1913118077396995599),(2140,16524545215688),(2141,2805924862007210170408),(2142,66447547),(2143,62773993),(2144,11757088458445326),(2145,11757019470249489),(2146,185137),(2147,20080191621636),(2148,6019629290723229201),(2150,558052381718727142157326),(2151,1097584900187107843707012),(2153,6561611423455139883),(2154,8883537140631764),(2155,151333),(2156,66450133),(2157,17143962128088),(2159,33484271767),(2161,30655221957),(2163,16592989691590),(2166,8811376985331844),(2167,66450681),(2168,66450107),(2169,211791),(2170,14536653854247950),(2172,17414535352517),(2174,3752846776486359593),(2175,17143955549849),(2176,16524537583269),(2177,171793),(2180,66431641),(2181,34022464173),(2182,5989699143524719178),(2183,34022477977),(2184,16314612651140),(2185,34022469815),(2187,8918925657080994),(2188,14818675486108680),(2189,17419512426680),(2190,19662099985433),(2191,4402949244878872597),(2192,8706511870202504),(2193,4566102356163393196),(2194,39916166),(2195,8918789691376802),(2196,17144231355081),(2197,28507738309),(2198,171807),(2199,13764333998724),(2200,4439684908055106198),(2201,13770376155782),(2202,9857681042977288),(2204,27425578628),(2206,38401752601),(2207,66443451),(2209,38401764895),(2210,3085761198471752987665),(2211,24202298038801),(2213,185131),(2215,34021169339),(2216,30917873295),(2217,21243958409),(2218,16864778488452),(2219,16864779538629),(2220,11724792051307546),(2221,2092772303757417028),(2222,4088820295309897),(2223,13975077886396932),(2225,9575588389724680),(2228,10463783487561),(2229,19660086717457),(2230,41492105),(2231,33349030595),(2232,4902736167321215502),(2233,65635999),(2234,4187377981426866377),(2235,43856009),(2236,61429931),(2237,4006810749037784198),(2240,66441957),(2241,3500820990655270020),(2242,2199169355316467420814),(2243,5047132831447527958),(2244,2183831177381321289),(2245,16593130184815),(2246,8495405637407368),(2247,1811208445866451172360),(2248,927338724283623000257041),(2249,156459),(2250,529929995026196995264015),(2251,10488935200347663),(2252,24821834467844),(2253,1173420042735694469767830),(2254,10105484690102798),(2256,17418436285572),(2257,14680278366460442),(2258,8742248823246024),(2259,16240626391589),(2260,11759150178277902),(2262,271296174662301883736263684),(2263,34022726317),(2264,10911423485731862),(2265,185125),(2267,54075014),(2268,30254930120),(2269,3501067281795452036),(2270,10106310935221274),(2271,4566455576955542178),(2272,8495682662785167),(2273,1140271225408425574883471),(2274,4902736169602916878),(2275,32126884011),(2276,30255718093),(2278,4566173758378302119),(2279,3428586088799426086),(2281,32405564111),(2282,8882971100865064),(2283,6203733590430247),(2284,59091525),(2285,31326309001),(2286,61437099),(2288,16592452820682),(2289,34022468292),(2290,1035018993425958576143),(2291,978832084474884268047),(2292,9575450418356744),(2293,5282166917628467244),(2295,14321487269511),(2296,10280714513697289),(2297,15489718126728),(2298,17144228180121),(2299,6485821001588778),(2300,29975465615),(2301,11757019469455886),(2302,62738063),(2303,2301059674753244688546),(2304,10351839440555526),(2305,11687544348772369),(2307,2051487104609277521030),(2308,1967268544432590345),(2309,1034912703362425965071),(2310,114319),(2311,4185333223974271023),(2312,6489131755068493864),(2313,12803045612584),(2314,8918513877615778),(2315,27425327748),(2317,20218434833935),(2318,4169151857939541654),(2319,11971017158466116),(2320,8777846451187913),(2321,22455852682),(2322,6489096157701104168),(2325,4547101556921633296),(2326,13689750181400079),(2328,5911824375046506504),(2331,24817002629636),(2332,188199),(2333,30096523304),(2334,2291727934025726773910),(2335,8495335842613384),(2336,33875345992),(2337,1140252706043670165026466),(2338,17418428455586),(2339,4903334301642531342),(2340,31998188233),(2341,14538715573272081),(2342,185157),(2344,4348767319657903778),(2345,23102513681),(2346,16383207119502),(2347,8918235100058308),(2348,16519543431744),(2349,3718009644050841617),(2350,9575655502258702),(2351,19662099984910),(2353,53565093),(2354,2338007417685877026978),(2356,9857678891561489),(2357,17350657110113),(2358,33878491732),(2359,16524812860626),(2361,17337734692888),(2362,33482459832),(2363,65134816),(2365,4566099943175020568),(2366,8457046042902586),(2367,14181197184543),(2368,16517127503926),(2369,19662509981198),(2370,105137),(2372,8459669328920593),(2373,7442766772962079761),(2374,33737496747),(2376,17144231325849),(2377,8388202044406922),(2378,17273598334602),(2379,24866262148),(2380,4758338403678032390),(2382,31455794831),(2383,1145039257722531844555938),(2384,54077071),(2385,32225123369),(2386,16386830994574),(2387,32936923333),(2388,53565603),(2389,8178677567555720),(2390,17073763356869),(2391,19662106279438),(2393,20080190573060),(2395,20081801185813),(2396,31329710729),(2397,6561154026619312172),(2398,6561154026617987628),(2399,39917193),(2400,33881649680),(2401,8918789685604002),(2403,25096042334724),(2404,4439649723683007655),(2405,10492441101620746),(2406,33483506383),(2408,26266698544687),(2409,785159744526801973777),(2410,17143959761095),(2411,1108825958292836601350),(2412,16520779501721),(2413,1108825958294313782799),(2414,14328300837310504),(2415,31326310597),(2416,4313690220284972174),(2417,31327619716),(2418,32271032366),(2419,8388201361776266),(2420,32405564109),(2421,8883537141147848),(2422,1984404021099373064)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s30165,get4 s30165 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s30165 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f15a774c295a605695755c3c0ce5ac54f34bb80d253c55975c3968d3f2c7563f2530769d9a9617b959665093056a5da025125a7717e9a0218494bd566da7656c85ee5665a7717e86126185a6717e8612614502708fa3790f3c3ce6c5878a4095a4f50d93fe2d9942d074c1d25684fcb3f28ea23e6a28968bd89e1a098b5686c44a10f96e93dfc3fa7c24bdb2f68f7d680da024cb80d64ef5a0303380ca5a259e30339d9d676cbde2f697c1670e4fa61547d31f4892166fc6f27dc54232719421664dd227dc86ea7db468f019868d661cd367dd57a710b845a4e14f2f8c48f2e1ec533f5e99386110843a4cf597f2c79f7565ac44259356af5ab8ea9650c0ce0349469459cc16459512301f91213b9c9ae3b953cb2a693c9331c066331533b5599bad0d2c05e0d2468b28f868930acc2a650451f242851d4acd7764ce4d8b01692b1185cd8a1854e530178e51447c07e9714993218911d1f5c9921f5595f1d6a53d40ecd7a40e5363018a46d463cd1a4d84917245918d0a1c0620a1595b0f9a329331ca52331517b2009179655ca4290559431039c15563cd8e5634cbf1fd8cbd642c5ea969519b2039199641c7aa10690955abcfa264155db380951d55fd6ae55f815a57644c31309d895d7ce0265f552737b95251d8cbea5d743632fc83621d859071d599055b0c67619e96c1641c7f686057ab38197a957ecdee57e5903032856208744272fa84251a4ce1a1a458af2ac8921611cdee664584337ba4da662583f4e798020af96e93b3c7e20444d2734785863b347b724b87f61ed435f218911e8f0a4290b5c3620d78a2e0138d260b558071999fb55ffd45e8ff57b73468d164624d63347896235857ab37b95f14dcc5f64dc57a7119844259257a337b8e0665a579b2c29a91247c8fe2478d595e5cb0a25a9a91546cdee546579317d85ee5ed556f37b8e06610551b38195194dcc5f24dc956d5e3c84614e578b95288815e1c8561d6a3de0b886ce2ada0692aec85681a48472488aba211577f07d84b6717853a0139b820d78abe46c85c55dee0465c657773808dee5e94ad31ad87f687a47032b48701594ce1a50c53474d1844211996514d1d38e10e93455dcdada031576f773a1627c244270568425558c3ce558576b5228e1a51f57678ee917d5d8c47211a933d069c0ce20381a52c8cb2237e8e06661575f05698453dfc7fe8d44b830bb9e892d7cb823df47631d88b5d5d6e1868969b015d5c6c6303419f3aa8e72067575326885bd5d2c9a23704f1f9348f1e416573360f80c51bfc83e25180ce05586fe46650df9688bea05690dd1bfcc2620f86b66118f9e3e98f7639d86fe31581a53f7cc9e3f787a12e7cb8a2e7572329a8a7e35956c31fb8111572d45e24844930f18491053c80e053547362b9472381995551cd30e09a95ca51c84665b0547351c8dfa657547317ea0be1fc8e02656961e21999025b09942034815633ca0a132dccb651c571f0be9ce51b5c12e3ea452f14b85321b5570783c88c55b8cbde680566f0cd8699333ccce3734c4f3138dee38196f159ae4e6537565f93698d5596d65a77283fe7ac565b0f483da76f563337e99d9561ce0637e98054afce0637e92bd55ae4765a8553354c82ee0bd9629364cd92561838a55a55875619e8958bc08e2a5a35958add220e29cfd28eca3a34b9225586c8f623e8ac1562df420fd9dc5561cd920e09e6d55adf360df9f71559c67619e87de0445563031955f6f1955e55883820e79e61558de760e49e4d557dbc68d383a271d555b55487dd555c8f696a55535ec8b5a1f8554f3538b1947dc9b247d554740ca51a371553f01a8643296864154dcc962a78c9d336cd7e3368dc154cd5327ab837e7ad55330e5838a7aa552f268a3c288b54bb0f99ead52dc9724d68cce932a52138dc8221a0877d1b7c6de38d54af2a98b19529c1de5c74fdf01f8fdd528c9f686a549f033953d3decaba6e0416b05a8f79526ca0e85a54974d093322d99349524d4924d0882a4cc5493210882e5b2548754da42551ed47658b860658c5477183861a59654637b094811fec7fa37a96f941bd53254b4cb751d868251e46171318cb5182c7de1f88bd6052906e3774603258a39117fc60218285fe1859591182c60a56245531578552158854a52e54236e982614ebe42a835536f2418b4e517536b25c858e88d53672518f7654aa26a1be47cf02687ce4cdc12605e455f157946e1549485157d336597855e5a85337153855259a52d31f388814acca420caa03d4a8c9f65ff528f255892149eca6a2c4469b0e1818a0f6810a8c9847d1a5db521a68696220526375e8da275c4e4b3929ce948ac02203e52270248a960f99c89392ce4a7b952070ff840e7bb517f0f39bc60314faf74883127dd4e4b0ca9e3d332db360444c5b25ca1fd310ca4e9638b75300d8f637898f12c5d69e37b96f92a4c3f611f49df37e89dd252c94a7204a8f6aa9c9622c9c6d252dc9634d9c11227c3b603148933688b71) (ReplayFast.packedGroup 6 0x46a8ec63b28da23d98e5a3919f82394a5762989f6e01fa5be85786da7349e1e037a53220ba3ee3538de266646430239b520d2a0127ff9e96065805a0618ec63d98e5a39480de7fc86da96f434b1f083ea3b4a13e3ae8f0211f81967a281867fe40e3036917e0389f727999ba27de9f7e7ad8aaa235837a43a9dce190834a7db4a331dc9f6d235c05a7dc81863b18f663968e527dba5be1b68b36773808a06380dd038c0da45f80e203181d643a85ae6d48c964d04643559811e299807e96fa15e1908722226812e26940e36d480da32580e24d085af065818a77a40e30388b367bb40e30368c9645f837a6d480e278f9eea7b8805a29391aa0658dee76a40e3559811e0a48aaa02b817209a9b4e4ac40db03880da28c84836e79ba20dbdb3e45f40db038911e16b80c66d4836e03684823538dce3cc9b5a2354f33804839a7a548d71f08ed23b68eba39688d67a4a01695b9e31235c39a7a19dba7a6805e3688f325b486825b9436f44785ae115917e0478c120db87a6006487b2a688d621e46430a4874e94a448345f848277ca0127a49fee0168641120c0c60e69e9676e87c20fa818a84f8f021208dfa6bb91f90dbc0c645f8e5680493ca2c9836d395c39a7a58b2a4f24c2321f826a05d4a33023911e45f837a16b9e666e89b9e7df805a4798eb684fa4369009dce10583ce7da45af0de8c22312837a30885ae3959df67a583e628c805a2ef91e5395c7c23b4a13e3ae8f020618a9276e4c238049e921f0805a86b91e516bc37a16b9e867a58a4a2ca87c20fa8ed284f8fda3c088932dc85bf37b847916bc37a45f805a4798eb63aea13e3c187c27129c460d983ce7f7436719583e211e40e345f85be03880c60d99f7a7df8c1a5b28b6e6bb96f90d9db5203880c607585be45f96ca0d99aee7a48b6e5be40db6d485ae7a19e9676e9e7a01780d916bc0c6590954d075d33278f40e316f837a30881d60de911e45f8aaa2249e667de9f7e0388c1a46a8da216b9f81224db522aa837a45f93420629dba5e385ae2244c232cd8e567ad8c4a7ba41d77ad9eea7bb8c224a340e3447805a4798ec23b28e8239188927db9dce7de9f7e2968c1a2ca8b760229f5e4479f6e01680e21a081d678748936d4805a4798ec23a09b426d59dde22485aa7769db66d7c2160725b533128c368045b4f8c09b4788b8dc51cacd9609a92b116fd17e1ca80c616f9e667a49e9678f90ea76e83f658f8b6e6bb9655036c08a06283f619980da12045bf1ca80c61948c1245f93326d18367031917e43a954e44796420478f9667e9a120d9850e16f5b476e79b3f0479061590c05a031818a0e69fc68049fee19983f629684823c2a0c60aa554f773839a77c53337ad839a7ba472b304911e0de8e564a3872a4cc954e799818a76e554f01691e63b28e46553818a7db9f7a7df8a5a6f4554f7799dce77d9df2296a5794a3deb678f9eea7bb9dc20618bbe2a44a33062847d224dde67739df6778827a2ef90b51cac72a7999e9676e818a0fd93211cac37a304805a4a39a121ca8a32298a3e25e38eca3ae8e463c19b3e224472b67e85222aa82e202d80ba0de8c1255396421ca8b1a3538dce46cd32e37b93491cac8761ca9b4a46c8dc5590c18a5909b9e1c389223558b19553da3e68e978e1c3954d4a3d11e6d08a5a09e8eca391928e298978e6d588937de9f7e7e08b2a224578f77c9b523689df94a3caaa0b880864479b4209e8eba3c180b602e99fa45f978e09e8ec23cd84f603886da1a08b1a3479b4e6d1930e6e89b9e4a35b4f34a818a033857a7d740e309e8ec6396805a3cc9b4e038578f2aa82e202d99fa68f9a3a7739df677c9b5242d8da27789dfa16a85325e3870e3528b19395c37a45f8b367ad9e3e7ba9b066c29eee0618eba3c190b67b683cf50787ca3ea83cd036cf0a39580da0859e156d5c18a6d15b5377d91aa77c5b430169fee7ee9f6e7798a4e1999b416d3df5e0859e1d6d1c27a3ae8f06296805a2a49daa1999fc96d0c18a76a5b3f2a4818a7f7865676a5b3b01b82256c5e5726c55b372d49b2f0eaa2f16c5c73255ea1560408d4607c4f5b3ff900284f8f5a0b280021a15b0f1c6a0f16c0ca422a584763ff900284f8eba0b2800280f500f0178a3e3cc900e9125af33b28fd6305471308980fa1c4872e903557b01b95793dac7723da483720d819b20b81996bbe27e55141db07694016bac3d22a58ae23f583556b9e38622346af0a280ae1ab93df07f804d4f2c7c291c93c92a4c18a2a44c17305a4214d3ca760f099a920dc83620a934d20dd40220d93dd6b8ca728715adb351a591075c2160755ad76b1949611084725935ac710ea5456aecaee47d576362c98d61a09899476d76247698e611b96995d8d42e5d893cd6a9e13e8485a970de81455c3c0ca5c35a7701ba145127c37a1274b572d5a539208c8224ff53a74e980d64ca549f4b994ce513c0d251b5447527944e03494454dfd37e0359321527c0ca527415f69d9c06054815e)) (q (ReplayFast.packedGroup 6 0x25dc7723da94021b6883a897827265848d77ff8976911416701b917e3259b520478166235a3b62a48a668019eea6c086da1ca4a930fa83f24499ed9299ca4e047848238a806278b85ab8a985aa5f948d72359fee09e8eba3c190b628ed1267f648d7037847a7b79fe60faa2a616ac26a28e447b293827a1dc88d67b8416732595666d4964e0fc917e047a4460a4806e2cd809a01381662a285aa01b826603d9e261b690a5059d1267f5400705e9b520369d6a75c9d7611e9ca60fd81921ea847e3c28f028318e5e38a8002001816511ec0da6d4817a75c9d7611e9cea325917e047a44675a897709a897516ac5aa7624a3b4e2882e60049775249342686964d190c6e63da447b29383ea12082a105ed17e047817a0de86520d19ace4184347194837a0d143e7296806a1a1a49a11d417b0388179037c0de405901e84fa0c609e8e2a7b78002061c3ea900417b6d480da05ea0127a58f3275d8a4e01b818677d83e6323a00a11e9eee2018ed23ae8e5111ec0a25829ff209e8eca3f5964e0fb9fde1a486da2b88aea2a18d3a0ba85127f243e744792821cc9ff27bb827a0f98eba3c1847a199829a7f24187036817a75d917e01b8f327119e966d481867bb864222486da1cc871e8029ff225d8475190c0da05e8a6275d457f89f8251061c186190417b036917e05e834b0319f5201b9cce0e69d7105edb52036837a04e834a7a49cce2ca817a76e83f628e9e8e28d8a9279e857e78fa43665692263b48e0e3f6903528ec3f64a0873278f90961e9887e16fc272040417b0d280da7339ace6b4917e05e80da0d28a62733434b0de9b52036834a16f8c8e2998e563969df27baa00690d8a3a6558ed280586da3aea54e78a91e5396ce5629384823944e570fa83f67704e5338a806272d9e2a1c7a25644e888d307ca8a2a69ee5299c37a16f813a2999d7277ca00602883f62908a9294b9fc52a4ca8a34e8666411a18a11e4a67293837a2998e2a018964e0fd9db5299cb2a3b28e463f58b7259383f677b8a8a378904516fd11e16f8a662a49df27fb8bbf90da1ae09e4a930fa911e293848278a8e29299dcea7b79dc21cc827a0fd8eba3c1847a199829a7b245bf44792827599ca609e83f63ae8f0642d847a75886666849d510d2c0da45f829216f834a7109d72299817b026811e05ea2a5299c0da75c8a63026836755e8c8d0d2c0da0d2836525de36609e48d70fa84810d9d17e6d4829216f864204e83662989ede73a871e1cac95a89743672938b2a45f837a047827a3b28eba3918f062dc836673a872a8a94893026869396c80f5190c11e8fc869105ec64205e45bf48e99dd0d2db520368c8e0618349120cb2a3b28eba3918f06224434b447813a45f811e0d29d668a98732099a25d0d2ca4e2ca837a09e8eca3ae8e463c18b720d283670fa85bd0d2dcea1cc9a35061cb3632340e305080c5036c0da038876e7999f7a7df8b2a30681860de8481061ca4e8f58185038c0e20d29ace03186520db434b03186520d1d17e047839a70f9061038c14203640df293a579036c0da037917e0389e667df9f7a293805a7dd9f5201f9f6e1bba33230540e3031917e3cc80e27a3836676e83460d29e850f3c6da1a943677a49e8e28d9f5201f9e861bba44a3ffa13e1f090ea07540e3031917e0e680e2801434b01f9f510d1c6ee40340e3290839a7d4807e78c9fee1bb936291240df0368c8e45f837a25d9b5203883468049ffe8029e96293818606586f20168ec63b29daa58b8e5a3f586561999eee0378ae27f79fca0218a8614482e90d1db520de834a23583667a49e8e78f9e8a28d86f291291663f58f0e42d83450d9db520de83667fea0061bc8a42362a36691243670de8a4e46a81863b28eba3f58f0642d83660d1c37a047834691143677b99ee21bc8c150d1c346065825e7f440e3036837a25d9b52323917e03893420628a668049c4a77d9e9671181860f38eba7f78f060d94a676d48a630fa964d25dde667de9f7e7dd91d229391aa0618da23b29f823f58c161b686ee9539f6d038c37a0368c8e03888d68029df67a58d8a022818a0168ec639680de1b686ee04e888e7fc897689548d76d488d67a49df28018a922ef8d89235db522359e8e76e8a362a28a923c28f064018fda2b78de240d48d76d48a4e0618eca3ae8fd63c18a9277b978e30586da1bba54e77940e30368c8e45f811e0389c4a7bb9c461a4c0ae4cd8172190c7ca269826a2d5a27e4ac40e36d4837a0368c8e19080e28018a422a28d8a3b28fd69128cae1b686ee805a54e7fb46430368c8e45f811e78f80ae05c9ace6b49b5245f83ce09a9e820fca5c9038c37a46a8d96038434736584861a4826a69340e36b5969d036d17e04780da038834603186521909b9e418464303680e20d180c60239b523cc87c23b68e5a190839a2ca8e567a299061e9801a76e46437fe9e92065805a03786da1baa5be7fb43470238c9645f83460de86427dc9e667de9f7e307805a0618a4e) (ReplayFast.packedGroup 6 0xd5c35637a970d0d5cdea51f43177139c2622c9a8d06de0da00240eb01ea42e051837a06d8ac66d4828a45d969e5a38c96447824a5a98dce6d88dc635f8cfa32e8d8255a8b025a588665a280ea5a4424b09296a22c288ca5a2969637a86825a69d6609c9a0251b424b382969a21988766ed96925a28cbe5a541b76d486667549fca7f19eca7c98b2a0fa8a9a1f0835637b93ca84f8e462dc8f022de8a4a11f88027ee9d3a7ef41630c5800201ea42e6d4847a06f81621378dce06d8c8e092938a06f9b520629262604424b729833677b420b37b943d06dc00201e831605884de11ea42e0a28aaa29aa0e22449cba0039ea613481b237381b611986564c39c2214483e2164827208294423899435082ce0e59441b737384ba14483e2164820e09c81b60629cb6759926275e8cc675041b74f693d638293cd06cddf27799db677e9dda3689151058c48201ea42e11e81be6d4a0e20de820a11986561999d527f29fc67c99bee7778b2a15d8282022810e4589e223bc8ef61ea87ae0158e623919fbe058911e7ee866e2928e3e2dc81b206d8daa366a37a092420b01e847a90b81be951807a90b847a12e8c960a2807a838a42e06f8a6a2aa89120038aaa67e82e246d820a14c88461c38b1a36f8962147cf165f544bb2aa81be67e82e24de820a81282625eb95761849de20629d6111edb5212e84de1698dce2cd8c8e1478466195847a50f451f6d48b36323850f4f4843e95144bb2cd84831209d6e0cb9fc1120c3360cc9d510c5c0026d48316323834911edfe23689fd90d2d34265a969d0c5c07a6d4a0e204c83165598c961ab934216b9ca606482b90c5e0e201e800e29aa42e0a28aaa24483160d299f90f8caaa3559ad90dbce0e38996f10d2caaa1478522161a3350c5c07a90b9b520c58b36075431701ea42e2cd81be19996350a9c68275941d77549dde7f1869a7c941bf56283de0f69df5059df3a75ba0061a69ded000d17e06f80026e79ba20478142418400306f82a67dc81d6059837a7de9f7e3068b2a79980020c59eb68eb9f768ed9f6e01a87723104317075806e45f811e0a9956606f9b9e6e89e6600082920289b2a03c80fa0139f7625b9c5607b83268bd850e7d742a707581be79980020c59eb68eb82f27dd82a67d7431706f81d66e79ba279980026ca84867dd83267d741d706f9f7e799800274882f67ad832a7dd83227d79a123769f6906fc0020c5837a19481be07582ee6b3836d06fc3160f8834a194917e028806e047829203c80fa25ba492044804e22981ee06f84ba8bd434b030837a0d2917d0c5c0c60509b5200083e20c59e9211e9e3e8eb82fe7a39e7a8ed9e8615c9dba0a98c961909e8911ec3e20c59e966b39ad201b9b52000917e0289b2a3239e8e0cc9e7a1219e8a11e85aa76e447b028806e047847a03c43176d4800245f831e0c582ee12085ce7709ee67b29eea8ed9ede0a98c967b88643064877250045cf45f80026d484820c5831e01b80a26ca8c8e8029dee2139c3a7f084867fd85ab1ea819203e87225044487028806e1c444830bb831601b811e02680f211e822a7b2447b099a4450f8c0020f89e960c69d750fdc3f673383367a343f70c7831a75b43e300080da0f89cce0cd832e0fd9e8d0f8c002036831e0c683160f89d6d0fdde7a6848dda7a043e37549a123769d61036c97e0c682ee73a400345f811e0009ba26e780da0d1c37a418416701b9f5245f40db00080da74880c60598c967dc81427de9f7e3069e660d19f768ed9f6e1dc96c90d1df7a7df8c1a2938a8a1909f6e0d1900232b8c167e086da95343477de8eba38a817b0189e1d059c0da0009d2201b9f7a7df8c1a2ca9e6605e816677383463239f760f880a27ad841a4259b021e986da22043e3293960a1a49f6e1b69af209e434744792827db8bbe7ad417b293876e1e58b764b69f6d059c0da0009d22026806e7de9f7e7998a4e5829f6e09e8eca3f5816622486da1cc8c167dd416700080da2989d21000d17e00081666b380dd059c34600040df19480070de9b3d000c0e2036917e000837a0d2400305e8c966d480da45f80027a49cce01b9e962ca9e8a047800676e81921ea9906500941278f87721c880a23309e85001de8a16a83f24499e81000c17a3259b5200181660009ffe77d81924d0400305e80060599b520f880027fe9eea77c8a9a06485cd000ce562ca8a4e0fd80de8ed8c1e1208e2a0008062299847e3c28f023b58fd29008bee1ea9dc1037cb2a037847a7b7990677943f72938e561ca43e30598c966d483e27fe9df20fd89750f8ca4e0f8a3b62358a920fd9dee0a88a8a2ca8eca3ae8e463f58f0640d8c164118e0e41f84852a4c9762354a670649db525dd7e64e2880220997ee1c897d9235ca4e77a83f61cac48238a806278b43e36ca83e259383f677b864277943e32939fe677a827a0fd8481059c06e3259b5245f811e059a0127ff88d67bb89767fca3b6802872a1b69b020f891267f7472b01b8729))) (q (q (ReplayFast.packedGroup 6 0x34a8c12270a3821f1886609f864f4148faa2139ace70f9c3668e9b0616cca4e489427f16c9352099822a0fd9a7a46c906e09f9de116cc10209d83f609881fa16bd0da460451b45f8b52146a0422188aae303451b45f8b5214587c62708c6e8ee851a16c8faa23c890635a451b45f8b5214588662fd8c6e357829202c864682d4517303887e2589359003c00e000825221c88c254d9cd23f7875a1d78c0d075cf5e22b41b306c9dc60f49dc106cc3da52e400f0948002003961e16a8c9e2198c1200085aa0948272040a0f293181d6145816613784d206c826a18d815e19593467f58d2e7f8451709aa08d075c25209c89be16b817e05985920b4a04a2678b4a146851627498ae303416712081d6059866634e96a116bc26a09445ab2a78a6a2c643ef4f68de24f542cb5528b521e2a5c1003c00e000427f06283ee758416316b9d6a0649ca5003c25209c800e164961e8dc917e2d4816297594a23278866303416304784ee12d8c09003c252587a37245f8b520038c9e21984f2023d4a2303400f31b9cd27284003058827e023800e00082ca6d8827e003808e05882722309f7a7df8c1a082c102748946214b9a0203282090b2c2ca2309f7a7df8c1a0b3997d09fc08e1488162023800e000827e0b2cdce29f807a050a0fd09fc2ca7de41630589b62000800e0238162148896209aa0be09c9f7a7df8c1a16a827e1379f7e3769f6a4778d5916acb167d783e27dd9b0e7db9e1e231852e15882166369d221cc9a2d14bd4e237b9521148db624ac43e30ce830e7489eb60c2c0721934163023800e7de9f7e30680020589f7693b82720b380ea7d78d3a0c296f50b3c2727469f8216a82ce0c2cd3a63c856254742cf1379f5d0b2df7e30684b9058c08e0039f7a6e79ba20008a6a05882722c7a2de2c4895e2aa89d691e9eb68559d220a2807a838827e04c9f5e5c6830a157424b0ec9545058c00e023800229a9f7e2c48aaa7ada0e20ec9f0a1009f7a7df8c1a05840a75c68539023c002323872a323808e0008c960039f7a09f8c8e2c286923259b0e7db9f5e0299f5e3238af22c28c967df886609c89620409d222a09e1e6e79ba208588b232d9f820c28dda34f9eb67da852e96442475e88699029cc8e3259f7a01ea0e26d8837a04c83b27c28b0a21f87a60a28a6a0299d221a49b0e7db8a4a2bc9f7e092830a0919eb5092c24a0b28e065b142476e882ce773a2a21ab9ab609190da44242cf2ca8c1a15d808a4588ef60348e469208b7237b98990b2c24a610868292096b109fd11e7db827e787408f32380021ca8002325800e0239e1e03a825221d827283c81027db9bb61379d222a088b27e0427f292806613784d27e085227d6408f3238a6a3259f7a7df8b2a3069f5e0f8887609ca0f27db8a4a2c681022a18aaa7489eb60c2855e13d82ce3b48fda838808e0de8d962dc408f7df9eb62a6827e023a0f27db8a4a19b8b2a01ea42e7c284020b28ed227c8ca22989bb63409f8234c9815298cdee37898a24f580ce53943e33238a6a3259f7a7df8b2a306828a0948d96371a0e24478d7e360837a0ec9f6e0f8887e7c28a4a2c687a68198a862aa90167ad8fd21008bed277c2526d1897f54e924637e92c1235caba23da3911cdc7361fe843e0d3473750f8dea50b400f1cd88d60034977232a0ed235c142115489308293d11ebccea93b47370038002323872b050a0e10d3c34e60447132778c011c3e48262640a745a96c203e8102029827225c858e21fa54a5ff469b62f8dea62c46932559705190c32e5a7422f4dd93d9088e582523944102cc656601400f00380b2000807a90b8c8e6d4822e6d8822209ca4ed08bc07a90b822209c92b1088e14606fa5465934163421980d003c0b200099b600383b229a807a6d4828a08b8c960589b623718b1e267873691e822202780f1058c16282f92b111fc0fa040897207c41632c787362758e1211f8466058422f55e873200e80a6026809e04081be09c887e1fba54a26689a2371822e5728e3116ad6fa5a78e0e5bd416338798e502cc16200080b216a85ce75b830673a45cf0cd83027b945ab000816202c807a6d485320209d3a23388ca3259cd212e453314c9cea75982fe75484de134926275e9cb64549d4114cc3020cb9eea7b79eca0178a4a13784d27bc9e1a7b1852322c8da232940b301ea42e6d480b206f964e4c8963e3258c8e447a0e2148964a69e90ba695452321d82726ed963a3d282a659140eb1378dcd02cdb5203a80b232384de3738b1512ecff237896d911fd43e50b8e0a50e436f1bb916502cc0ea01e811a0518a6a137800e7a99cba3739b522c58dce0db8c9602c82490dbdcb64989d7a75988b25b940b30db886621d82723088a8202c80aa0c589d22488d4652b436f0db8b0a163976a6d2835603396bd11ec25e09d436f0db96ee38696fd092d68e09296a503adb5203a8c8e4d0969e6d486661109d527f19eca7f08a360238dfa96b40eb04680e90f8c8620448b01) (ReplayFast.packedGroup 6 0x6800e0008dc60d2820a32788720d28dc60828c9e21981125878d8637380b229fa22e2ad8cea83c9f6e7dd827203a81027d79d220938d3a2b9420b35f8c6e8c09a5e05ec26a439408f006808e003800205e9f7a14882ce2589b9e6e88b4e082845e2fe420b7dd8c3e82f82722178209148c17a82f82ce29a8a9e6e79ba2827885e843451b14b85173798e0253a42cf05e9f7a45f87367dd8c3e45fa0be09c8c0635b885e2ad810240a8b1505edf7a05e85167dd8c3e0b345172a78a6a2c383ef8228c0505edf7a45f817a1cd9f7505ecc3e1c4408f006808e258826a05e8c9e21c886621d800e000a08e773815e14583ee34789150fbc63a0fb45176e79ba245f80b22d486d614585860fbd3727da408f006817a327800e7dd800209c887221988767de83ee83c9f6e0409d221bb851a0238d2e368993d146c94e5c1408f7e0a14202343ef7de917e7998b528dca2563039f6e528827e7e08d2e368857e279997264f99961ed998105ec01a000800e05e427f0fb8dfa47e417b5878c6e09aa0be09c9cd27dc8a9e7de834a43985aa9759c5a956810202c9f823039f6e748a4a236887721ba9911006c17a148801905ec6a6000800e0069b6205e807a3279f7a09f81421f1427f1469f0a2cb807a7dd8a363048d2a09f86da25a86162188c0e27ea0fe0de81321d788ca67d80827ad874e2a59dce2b6a296159427f091864625d887e1a49f6e2fd8bf212f827e6109f821a08da21fee48264c46a7003800231b9f727de801a05e8b0a25d9f6e1dc9b621ca824505ec17a45f80b289f9f7a35b8a9e2ad9f767ad8c3e8eb87f905ecc1245f8bd2050813a0de80b289f9f7a7998a4e34a82461a99f7632789de28c9eb68eb8a962b790023ae817a80f4a3316199f5277df763048bd20de8d2a7d78d5e0c991b269e89de7ad8a962b790023ae827a3629f6e748871e95349df2ada3fa67d9b825b59dce4d48e9e748886205494451a9cafe31b8b0a7dc86a628c401b006a4ed213c2f674847cf06e801515fcd2e36898160569981006c00e00087ce3279f7615f9b9e6e8834a25f825237380ea2d38a7e01e9f5e90aa0fe2a18ab62fd81427ad830e00647cf15f834a2a78a6a277457f15f80b1092c18e773401b7de8a3689f80b2304887e1b68ae24008fda092837a8e39f0a63f801a773424b89f8d967dea0660929f090d2c28a0a4917d02cd17e2d49765003c0020038dce33a89f202c884e1f3834927ccdc62d2a27e5d9450f37e96f502ccdce02c814204f9aee4c9917d02ccdce33a80b1059c1660bb83067a3416778f831e7b940b33718b4a89f97669318c1237380b25878272137826a04085aa059a08e32740b33738dc62d2a27e5d98a7e931828a35f850e6d19a5e54d8ab62fd80ea02c81b2243d58617640b38238e42097848202c9569143d53a46d924611090c5117caae2454437118845e10d434b0d29ac614348c77b887727b7436b0de83691f4cde64f647372a78d6d003c00e00087d22438c0612b88c60a28736258a08a422936e84389174208d691cdc90e1cd8c4a1f39c3e2a7a4dd231cc0645f8d6e2a787ce1cd827282281020fd8b151f4c00e1f48001213ca6a4c047d312b93021c487cf3128c56801400f00087ce0034453929856e11496351f3c14204f87c70318bd2557a0fe83389f627ea07a303478b4e48dea4e146cb1b2822e15b851d1b2c0c638197a5193d2fa37a92ed185c96a19344bf1c3868259742b7381933d09fc28a82d400f003800209f82b632795362c2a0be0918a6a87185320f580022d384bd14cdc3e70b877270944bf29aa1c682f8646091828a000945e28ba0b6228861612f83d6355858e161a592040862e14c947a70644bf18588a2948a1be13a827632c84be18b94210adc002003827e0ad8876191896a2188c6e1938c0e27e83d61b2475f3478586810474f01e828a9508e4286746cb25a828a4db9082810464f19393591abc9c661242b7000800e09f851a0ad89be09c8866258826a05f8c6e30481021ab8b4e70f804270d9a3a59b99dd1abc516303864f137a1b50adc002003827e1468c6e01e9ae621f89c21f18bf62fc82b6051802e19382e206c9a79193c0c6413845208b42b704c864609f851a01e828a0ad864e18ba0b6195c586357464f1a682764d499f65e781b27f59eda0c19a790adc6460a282b6584464743685af4b28dee191451b0ec8bd109fd17e2d482928ee8bd204e827e82f8c9e54d967a2bf8b0a303851a16b897209990e64db874e28ba48624588a21f445af04082760588e9e46c99f6036451b1f5919268d961203685ad09fd17e2f4813a2d4a3ba0478c1231b851a09f88762188b52303812e044896a0a48d2a19586ae19389c659f935209d46af1a6858e09d469b07e8261195caae27da08e4cd87ce271825a95585b31b2a15d09fc51a31b917e34a8c1209f96d621f827209a8586040817e18e83f641b9e827789fd67f685b27b6427f31b917e2f4813a2d4a3ba0478292)) (q (ReplayFast.packedGroup 6 0x1cc80727c0450b1428c59159ddf20e19dc5092c24a7dc45330fe812a7f6409f0279729148e5720898aa506cc1b246b450b34f8d4a14245133518d56089850b1c5847d12fcfae0c1830275b44bb4f680d2629441f0bc82ee7d74413036884e799440b37f97c9101d8b638199610ffc24e10643ef62c8df662e438f4f58df64f3436f5a78dfe5a643230c884b90d5c96a1d290425d5432337ca4d637999a1006c01a0c8434b4869bf10c8e006306a009006cc2630fa011000c002126801908cc83e08c408f02b9335003c00e023420b082870d000c00294280190b3c9f60b842a33d2937e4b740bb0039fea023c6f2759400f1b986ea75b40030038e86000400f000800e0238c720948c4e02e80ee67d81f3161832102ec08e313825234a9b3631c8c76304841a0d5806e122837a02e8d5e0dba41e0d2838e29082fa1029eae7ba9dc27bc810e368a066405901e836903e96599c61659ec6142862d02ecc4e0d5806e304836e122837a106825234a8246907834a07c80ba6d28a420a889da3b2882696e40bb02e82fa3548d426ce9b0a7ba9b0623189221c2a54d07cc34a90783566d282ce2a581f272983fe740408f373a0fa023438f0e39dc20fe9dc50e3c4121019ead0a1dcce75c838e740408f3718b4a2688c76023848a04e8dce31c828633a851e0d5836f8b682668514287122813a0de9b3689f8dce31c8c120a18ce6847836e0fb852e10294768349485102dde27b683fe7cb43ef6cd8c720d583ee907834a0bea39e7ab43ef3738ce23718b4a265899e46d841e4db8cce2ac83ee3549b3a24843ef81094b6040436f34a8dc689f8d9618b935278a836e0d5852e907834a4798a423b28e463f58ade2788a962dc9ee90dbcd1e265899e03c810225a972d0a1c51e243835690780ba0d282fa7ab9dc21019eda18b863613d850a09980f202182850d2de5278f83fe76e42870be9eae7ba9ec60a19e1902ec5220d2408f2ad8c0e8f782e1003c0020038dce83e800e00084be322848a0de8dc635f8d82268899e89f8dce3658c1240b813a04c83ee34a8ce2339a11e023828e14c96622848a863468abe02ea4461ab8d520c8852e0db812a78a91e63b28e4614481f28029f3a1029fd5144dd7275d903675b436f7a49e967a39cce0db9e850c8c3227a39cce0ce9e790c8c5120c8832675b408f89f8dc61228c8a360902e04e81320fb808e0f88356093852f58d8e06592408f3738ce25b080ea023841f4758e0647343ef25f851e243852e0a385320fb841d144dfc20ca9d51107c90e144841e8029f3a1039ded14cc996267a2ee6be9b8202880fa07d872e90e451318b851214984e114bc3560f880e912fc0020038dc635f8d8289f8dce8c09b9a40b8cea12f890d023c08e33345230c382fa79e451f58c956912fc0ea093c12a0934123610965d003c00e000a0e6322825201e83be0518122046a0e683ea0ce357858e95f80ba23d891a245445f1d78101107c45e0ca9d76729841e758445f7a59dba1079e810d5ce4a11782fa0c49ccd0b6d1c6560400f000800e122420b37b87f907cca420ca9782362400f00081f20038c8a094820a0b680ea10642db04c813a0b69afa4d4a2ed0b6c41a12f8356147896a0b693520b7858e4d642db5b082da09d451f21f89c2147935225c895a2dfa07e26680b9147c51e19380d692093e9147c0d2032a48253c435710696c26d2851e0d5886225a82da09d95424d49a3e68ea07d0b6c96a0a389c61a681fa1488b7e0b782da1d189f634685b1148cd1e1448d690d5c87e27083564d489722dfa309147d6f238196a512fdd0275d840e729441b1478dee3819809082c00e32283e204c813a191841a04a8209117de8e75b82f67b9420b0939a7a0828dda6b2424f117824e7bb83fa7d0445f7cb9fde1009ed9106c28e0fbdb7a02b93dd0f8da362188e410d2dee678f83267b2424f105840a7ab420b7f59eda0c49d6107cc24e00040bb1fb90ae21f40b312f8682610408f5178ac21b186ce21f400f003a0127a4824e7cf848a3219ffa7109c3e0de813a0239eea1008e3269e8b0a0bd82f275c80b27f1408f2cd8aaa6e09df275c808a1ea818e458400f122824e04e813232182520918af22c2a5be14c800e231808e1dc9e867fc9c2a7cc840269e82f60bc9d667ee80b304080fa3518d5607c408f70c80b23518d56353808e4d78101003c252559828e46499fa6e082e2347971a00c80ba4ce800e1dc9ff27cc9d66779840e1ea818e4e0400f0949c3208289221478d56352800d0b3dee273a818e770424f0ea848903ac0ea7bb9eae1039dc1082dffe7cd840e1009dea2cd9ee103ac0ea481840277d40b37ff9f367ef9ee287e80b103adf421069dc502cc40269e408f7ff9f3675a9e8a80084020bd8da2595400f7ffa0ba7cd9dea7a2a0027ef840e36883225954003000800e006808e02c83ee0829f7627c9f7a30f827203a81027d79d220f89461082dba26e78b4e3738a9e2fea08a33aa05902cc08e) (ReplayFast.packedGroup 6 0x33a936a34584f2346a1be13984ea60784ce66d804a60b49c35c5a09647d47030348701265c0d24534977884895b2328251224c15a46744271098efa224400f210800d248c81663244e70a584e5246cd1a89848c72188741224cd121869839101c9ca37f8405222c59213a484f37d94e51ffc9b2509478b1fd87891f1c7fe1f146af20086ad113c5ca113455b1fd85590d5c5620d544530de84510d8cd8e0d848471e79ae10b5c2920b5442718684251a5c696222480b20793bd1efcdf663344231088efe1ef460b1d486091fee5223578afe463466b2ad8c990b9c5ee0b9444f17a844e15886691f4c83a20b988d1f1c46205587560688f92399897a945478b1a0892e1ad8f2d156c68226c85591d3cf3a47d474b2b48f811cdc1560f986b6341a1991cbe2ae5cf8d5d1c5d73e1a78c9d1c2c5568c346d71d586b61fd8fc63e087751a2c56203586891b2c0566d741f324b81f11abc15633c8e6692e4693879a191125c89212587d11a2c9462d7a461193cac632e9429185d5da539455b1ad970114bc8e2585450b033a3d112fcd1e07d858a14e44973808891124cdfa549448337c98a10ffcde662943b73048de60ed43e75d1a12a46641a705583e639981a50fdcdfa64d43e79258dda33c43e334290dd0edd8fa37c98f50d5c20e156855660c42e7184860e55d425708f903a09541bf06f93090b8c612512424f20f80ce1259d2d07cc9b242f41bf18493a1036c55a15740b34f598a220998b9003c82a4f04003000800e02c80ae0368b3606f9b826be8abe122849a3208baa09341bf06f825200380b26de81be0ff8b3607c8c4d06fc002036864e12680db00380b203680ae6c6a3fa06f83e232641bf00380b2036a4ee69d828e48e806e90681be07d850a4d441bf69d828e48ea41a8a8868a3fb40db00380b203680ae6c69b7a0948c4e1618481036c00e02c80ae6c6a3fa0a3800244086620fd851e0db8baa2888c9a031848e185a36e21886d502ec71609140b702e80d902cc00e00080b202881be02d9b826be9b1a2af849a320824f094935204083e603c422304ca37506fc00202d864e12f40b700380b200080b66e08ab61c2890d02dc00e02c80a26be9b1a4d4a24902cc2e2094800202c83c612240b302c82e2003800208880b6058866231e81be1cb9a7902dd6c20a39b4a1e281be2d183b658083f62aa8a5e6c699fa6e6880a348802e02d88460dd8d4a343422302c82e2000870a09340b30b8800e0008ab602c822231a849102cc00e2ad80022ce835602c82e50d5cc6a2ff42232ce8bfe0888c6605840b30008c661738c620038ab62ce82e20d5820a02c86ca74899be7dd40b3082800e0a380022eb97b646282461a480b21a786ad0b8c00e00084be2e98baa19891023939b1a0b88ab612281be0fd852d12fc00e000849a441840a12f870b19881bd185c70a79786ee185472f44083f51c5c0b2082470f076942d1c2c646748468b02889725c242e700380022ce82e5191dd020df9ccd185de861859f6d15bcdf6628405f017868912fc28e2ce8ab612b949a28b43c32e9a1d90eec80220b98c5059c3ba12f40db7fd9d6a1bb9fe5003c00e0db80da0f083fe0594403040a1460f9c96a01d87390f0c00e12640db000a17e03640ff8039f25003c0020368c6215b800e2ea825219183c202680fe00080da0038baa3188c6a0598c4d0f0cbaa3188c6a100400f15b80020368c663188c6a5ec800e0f08a7666a43c30318c127978d92046806e8d081461b2876e1e79eb67999f6e1b983e5003c0da00080c615b97b24408c6a31883c23198b3a7978d92313851e2e983566b8800e1b5d68a38196b11abdd667fa86f27f9456f000910215b46a737a92591a4c9563348d59185c37e7cc45cf19d867a3b3456f000866200080da3188c6a05981b214b443b10e903110bc6165fc8e024f343ef0fb8dfa38199650edc3b629da06104bc7ca04b438f0e38dfa10b44bf047962510ecd8672a40db0008662036442f3819431107c3ca046a22103fc07229d828a83f80fe5ed8915100cc4e0f0c4be0f09eb50ffd10200043c312f85ce73a424b0929d21036c00244080d90d3c3c2122424f0d38dfe82440eb9248175036c24e0db80ea09380da10092b200083fe93b440302681b210243ff05980da01b957a0ff8402476845631797f220b8bba101440305980da6dc9b9e7ad9e66144841d093c0ea0938c4e0008baa031852e100856e10b932d093c0ea093841a100841310e843e08b44037ad9f0a1009f7d093c00203a81660368ba62ea824e06c806e39380fa2c2890d0ffdf722e09ee1059c1667ada3ae7dd40db10480da7ad424f2e98baa031811a589841254c9e3d03ac0ea0ff824e10243ff00080ea1228baa0ff40eb03a8692102e5ca38084091a4c002106864f2ea84890dbc36e3808e065ba46175fc942d06fc1be5db45b302b825e81744831209f767d7833a74843f70fd9e66748832a7dd424b7db86ee7dd4163058824a748457f)))) (q (q (q (ReplayFast.packedGroup 6 0xe980c50ebc3ae03143ab0ea80c504cc13203148bb0dea0fd122c37a12248872e380c5208c37a2f247f70de8bcd0dcc37a0dc469b2ed80c518ccba2031444735f8dba111402b00a80c517dc752268a219113c142113826a4c4444f4f4849637e943a17d82726d88bba031a1e24bc93b6113934117de0be4f485fa09c92f2090940217d941221793ee1a5930e87c868287888b618c934204080d675f46973399bf917dd40282f896243287a61d5888217d930e33986963368dc23738a62360895117dc5fa09c92f222589b2158a1e24ed456335e8a65084c7f61a089b222581f21de8f823e296223d0821222e452724f8dc1050d2b227195166398b7661f814257b810637e999a3a98f2607785fa2d480c633a85264e78d121538502128816d149d8e637e999a16198e637e999a33a8b52130c82203144472ed8a6105bcab213b41432d480c604e98e64ad980217d8142149825e130816e1118dee66744c3600997630188860768bea8094447639980217d84462d480c607f84c293b8cea2ae983e27c45272d480c604c98e604e92b61a68b7a4ac8b5e639844660089c65458b520318cea16184ea13c96ea12685260ec85625969f052ded8e618b8b2a5dd49c72d480c663992b65dda4ee33a858e2714b776398dee2ca999d2d7cdfa66645f317ca3612d4d8e62d4999e17480012d4cb2a639987e172800117ac5ea3ab8fb92cac7ae85e437f0108b2a0e0837e6b34b2b6e7838a6b04b1f4b8946a03494c10a8c40e0a845df2c788c21774b1b7f18d3680142df0e49f0d070c1c20b783927d199867d742df7c89f0634d9f15051e57e05141b784f81b500ac02a0b74a6300a8a6105bc02a05b49c700a89c51fec02a1fe422300a8221029c02a029469b00a86992c5c02a5ff42d700a82d52c3c02a5df435f00a835d2c1c02a5de4b0300a952d2bfc02a2e74aeb00a93ad2b3c02a5174aa300a918928bc02a3d34a2b00aa42907ec02a07e4a2700a92e9287c02a9614a1300a995d280c02a2c049db00aa4a125fc02a921493f00aa22d24cc02a893470f00a8b0519ec02a82d467700aa05519cc02a28b404f00a804d173c38247f41c37e881c27d945af0e09cc115ac9f627e837200b82e914be4b294493cd0dddbaa88f9a7d076c376076852e2008816658452f1c383773ed8376204881a4ff43773ed93fa2109945076d976076882e65242073618fcd067c156067a0b105ec1de92f8a923a9866688c411300a82928c14047361a51900ec02a373a4ea2588aa100ac04600e811200a92d5044c112415802b233802900ecd9600e9056044d29600a403b00a80462878a2628a8a12280803a4b392966a7403b01181124d5402b011817a00e802a385971100ac03a05e802a0118be24b5417b00a8206497403b00e811305e8111081c0463789255070cd367eb403b011802a00e8dea41592d500ec5ae00ac02a044803a05ec86605e403b011897d00ac04600a803a4b392864a68cca48890d201192ce230827209a9272444924e15a915900eca1228a8a262808a1e6a7811219d803a820826a484403b011928a388923500ac0460448a1e2898a2a2848a020709a9e8228b0e09c8e0200a803a03d804619c925648f923243c90a22b3868247041c308181124ae92ae82292721a08a0228480462c392ce24c867200a803a09c90d203d911220980ce7648d2e34ea43e3ef8fc282b84b214b81c1081c0462878a2628a8a1228089ca6a78df64b34047044802a00e8aea2768afe0dd80f6081867a24f926e49180ce011885a173914655991b631a8b15011cb1a276820624f802a01192ca42e81452c6c93e0818dee4914b1711085f611e9d2524fd1ca276467b08189da044a59a431420743e8e06081437704486725e542072c58afe24f89da2ba867228780464289132497a3c643b91b648f9236332882e8a3a2e648083763f88fea35c860e4178f7619e8bd637788de34491ee081896a070923119ed0a224fa28e3fd8e76044867200a867a00e96c2830814a03d923203386829239d0a0f79d992c5cafe24f89da38190a249790ee48da28e3f893e289e8cca4804aff2768aea04490f29668e0644249db2bf826a2764b131b99d852bfd1ba44692b92bac972044867200a867a19d804600e858e09989da05c90e65e687ee31ba3ea03ea0e9173c112441885a1734ae72b9957217e97ad2b9c62217d95912b7ccee5c884f12b4d3e292f40ff0e7838603f4ac3206880e6274abf3068c2680a483730d8c4a80e470b2518709208cab213c419b06688364fa882250b4abb0f18dcd2acc3ca3734aa797493e50b7e22e8df42333fb82dd066c19a08c4a93519a4bd08cc23264a88266584a870558bd92a0c0ca724a4d1299d026673491b25a8919298cb96815945e91047ff03487fd293cbf61fb4a3336b9db127cdeba41299f66de89e77c39f921039dd1278c9363c749df2579c0d22fc93622f45073448505276d212441403300c9229271e5225998dcd012dabe) (ReplayFast.packedGroup 6 0x8785fa37b961e164802600d869651c81a649f8931069c936055817a03380ca5aa4037644995206986665d1402782f87f2966821e08085fa37b849212c8946033817a05497f6033a59a5878272164869687c887200d8026081920e4a480f649a85ca0a9450b2588dc2373a1b635f8a2d12cc962966961e648926624c449382f87f2087820217e81565d386ae92f8eaa3e8a3522fa926a37b961e5f8420308785fa37b961e09c859208084924be950253ea59a209950a0558cf2399a38a522420308785fa37e961e09c859212c92f653d94fe209820211686ae5418866078a3a6275a1f254388f61a09f9a7f99f4e806839204aa03631a87e9080cdfa09c84b24bd961e53d859253f9116087820223692a62688d825328dce5d69506219a3c228a44b349aa59a08785fa09c859221c90f641d86ae43f421f37e8dee09a8272087945a4388872515421f12c88ce12c821e37e826a579914a21c44b30878dfa37b826a57f88ca57a421f27a8dfa37b826a164821e4c695d657f80ce96695de0b687b5087c8aa27a8dfa587826a09c859287c821e12c80ce11688e220986821428e6e4d9865e2ae9d65238c592574913e21c421f37e826a08784b32399315087d2a63738cba587859222aa1f227a894637e826a09c80ce28388261a091f63ef8fc282b84b21be88e2087865e0409d65283d26a57449eb37e8dee587826a571913621c95c1276ca2e24f8dc5253c9d623b859226f8d86563876923fc14a0548715239d07a21cc96224c44a312884ed1c5c866966859273489d623d87e21c589a25d28dc632e8b6221c8dfa5fa487337e97de4e39b225fe455f0339d8d154cde2628435758a9cc5036c0da15483561574833010872b1ca83820e49bb11cadb9e0e19c3d105dd8273c841676943570d594e50b6d0120b6459321c89d6259859102fc0be0134593038848a09a931e253895e23f88f646f88722a9813604f8832164872a55889da2e288e65e18c0e326472b440872a32749db2a9887246f931e23d88fe257894e09a813604f848a20c859204095622e288461e388e6326902a970817e85989da09f8636521845279a4593122810227d8a0e28594a222e86aa284817e19a80be013859213c466b2aa8669248da02527488b0e69ac2212dade0e79acd0e6c39a0e583a26ec439b70f839a6e748436c99b3236d9b051bfc99e26686fe2129c3520cc9be047834623b931d187d2623698a31150d472209989512ed8be20998a50b2d8a662f91f24f696a612e920900cc72200c9339078c2ca049886626f883203881e21f585421988c95150c86626f82ca04988320ea41e326f88660b2812620c83aa07889be21982ca0498832966827209a8662187a52655288da3ea89a616d9cd282289d68e085429758889078c86607848332d683462408ba90b2c8660b28b5a110e0aa1f842cb12a8866275886682f82ca110871737e8dee6054443219826a0b2a08282f895e253827e11083aa1c58dfa37b95fe64f9972665815277542cb21989d60d688f62fd82ca2ed88d9164c1fe164482b20c884220a9cc5210c39a0e79ccd20cdd36736839675c482b0e89d21133c58e2c544ab23d886627544a713384ed0d6e0aa1fa40138368e9a12984aa00489ea0d647c704680ae013477f3069bb91bfdc8672089a5150c8fa15044e312d8582138424f08398f211887c662886fe633877e62e875a8e4885623d824e1f8813e897477f20f80ce1188b6a06a8e6a3e18e361dfa3b263747c782288c263387c662e481b4c393be1a093c1204d83637a98290b9c2e62b9480b689882e202400f1ee800e14b47bb1ee93ce20c81411eec82e20a93d1003c8121eea49200398b51eec7ba24893d1204c14262ca4921eec7ba631881a4f347bb21088124f146771ec855a3e68da26ae45f32058bea1ee42df17c82de7e383827d242df0e782dd17cdfda7cb83867da45eb7e29ebe0fe9f11146ca4a869416f146816e5388dfa93d416f146867651494e244394c63818dfa050844e5478be24e781ea8a18ea633a8f2600e9482151846617c85ea12885ca05b4be35388dfa547851a38188b605046775388e0609a8141177cd16346893e19d8dc9111c27293b804b878a21e1638049031c446031416f05b80c50dec37a17741470de8145011c37a011456b0de85692f6c37a89c424f0de824d088c2220314bd30de8e4d0f0c37a0f0443b0de84392f3c37a83d43630d880c50b5c2d60314b0f2c380c52c1cb060314bcb88580c52efc37a8424bbb8d780c52edc37a5544baf0de95452eac37a5564ba30de92a1115c37a1154aa32a880c52e7c37a46942af0de82ad2e5c37a66a4b5b0de8b592e3c37a954420308080c52e0c37a72a4a070de8a052dfc37a7d44b7b0de99b52ddc37a8384b5f8e680c52d4c37a5ec4abb0dea1492acc37a8914a630de919527cc37a2f449c70de8f9519dc67603149532e580c50f2c3ca03143b30ec80c50efc3be03143c70f180c504ec13a03143a7)) (q (ReplayFast.packedGroup 6 0x5808604c40130048e79036c3be6e740a705184de13686da0a2899e029884201085c648e910203687320729a8e7099a3a70f9c2e0198a4a04287728af8eed072c04213784da0c881ca1679bd66f89a2a6f69bca1dc819219693c1072c42a26784da17184de0c881ca1969bfe7009a3270487724ea41cb59c93a210f97ad036c42a440872a0a2923a036822a6a89a8a6a1859e072422b0a2923a08a82b26f59bde6f89af628f8b2e311821d0acc902241890a23b859e0ac9a52072940d0acc59e8cb8eee3c68ed640682b207288066bf42b370284fa6c7422b0a2807222980a204cc13201341cb196833259c40db10a872a6a39c2670d9bce68e9c3e0198c4628d810a2cb821e3bb9b0639f830a08381c9029c84205180a667784de6fc832e0d2890a826866651b40a701083820ac899e05184da17184de242a09a23b89021cf874629f83220a288a624183ca1e8822a046828e01380a602183760f4832e19680da51b82166aa43d36bf9bca0c0859e1469329036c32e19680da5a7959633a8b661f143770e099d267f99d666e859e0f482fe13e8ff908ac14623b89021d1873e13780420e0828a29f83ca1e882b20c888a204c80be2aa867249e8b2633a837608a99fd0ddc3820dd9a5a704818a0cb865a8f343770dd818a36b84690ddc902241890a23b940e1978c4a190422b675865e3128dae63d4147051837621080426f09c4e0e083ca725899e37282c271c866e6ac806601e83220a2890224288ee08a87461cf9a0a1e883da134a09a707832e085865a51b43db0109c4e26788a61719bea16781ba0f69a6a0a39b320c09496146d67211c96810f6c282043810a022939908ac1460dd9c7221080426f09c4e0e083ca7258a4a6ac80661b6828a48e9a6a0f6810a3bba0da3d78f021a1877271f87327238c461bf830a146822a707451b0cca175051c842010807a0c886da24088ee83983be1d1934e051827208a80020e487b10ddc84201086da14683766ea87b644088311edda7e22b8f664088a526e7899e22683ca3729bb236d8b2e63889ee3888b71146c842010807a0c8828a267890223b851a70983820f282c23729c6e2918db61f1a066405a0da0429a4648e87b61cf47c73049e4a11a846e5a947b7229890223b923a0a3874667a9b121e8886d146c6da1469a8e0c588ae3d5a0da0a2889a24088ee4c387b61cf9c2e48e819268e47b7226930e21087b611684325f147b7010828a226890223b83ca0b09c3e1ed810a1e89a3a48e8745146ca52210804201e83220a2899e0e083ca0b087c63728a8e22c8db62cb887248e9a0e0428ef6391851a2dc87723119a9a1cc9aa121cc8a624088ee1d1873e66b87a211a818a683828e69b886f0c0a3aa5a9446b52593da11a943d210c32293147c7267889a0f28dca4c387b61f188762678dca22681211f1c90223b873a2c289d609447b71ed846611b98d91edd69611c96dd1e8cc6e2bd89111bfdc727258a4a7258c4669a8b2e0428ef63918b7221086fe0c198fd0c8c0e22dd87a21e680e221a886e0c89a1e20c4323267890623ba0fa37289160c847b371b9c962529aaa36989ed1e8c99a24088ee1e8873e1ce8b7a0f2463f165863d16bcd923149e5d0e5c3560e585ae73141db1fc81da1c881991dedfc60c39ee902fc90a24088a602f474b730839273647170c583922a3470b2d18a761fd403f23c89d5008c03e0089a951c0c9724d646d73df9f691abc39679546971a583920e29e9d1a5de560e89f49011c04637145fb28285f91a2c96a8c645fb28689d9160c65e00042132518211158c83e1c0455b203899512ce3ba558449307987090a3c28e1f143632218361107c07a10743c31608b0d095c8023f242230f092a5087c3066ba41a7184825505ec13a0884037200868207c818a1d28779009c5925878dfa08785fa08081de009803605e93f250189460699416124810688e93ba25e898289f88ce2d8930e156868237586d5124cdfa08785fa080802600d817a069961e4fc859250194161ad89460778eaa3ac8fa21ec8dd623a8896233930d0a9d6ae92f41a74358592501961e4fc88668e989d64c388f68738b9a2c08aea3708bf632e835a47d814a2b48fb105ec026087820207785fa37e961e05e849221982a6275a4be2498ea654a81a5124cdfa009961e05e8592643821e08081de17e991e2008cf267b8e8a23481a764096b905ec026087820217e8dfa164894603381a6124994e055880e05e4493164802637e81a6080894608781de17e82a692f8ea654a99025b342a7087961e23f41a708080ce251802608785fa37e961e09a882605e814a054871655f4037009821e08085fa37e8dee5878592510993e65c894603388265d3817a23f9981009c21e08081de37b961e164a59a0098036502941a4fd88ca915868a4d240370098962164803642a893100dc21e080a59a25880261a5930e00d889617e89b21d58562878909224c403742c8931009e0be1fc89629668202) (ReplayFast.packedGroup 6 0x769f7a7ba82ee77c9562125953e7fb406b01b81da7de9e924a09f0280186da1c78a420c7a44a7fb900201a8eba037a03d076ddf27a49c3e71082a275c806e12283aa7cf85763bba0c63b581da7fe840e1289eea4a09f02121a0061c79fc62909fee0c9806a80f44a370f9c4290d82f20be9fc66c5a005103c00221d85bd076c48a77c83aa7cf85763bd8f461038b320a89d721ea8c2a80181da3048bee6ca8a9a7ba41db0a89d721228c3277c87aa0ea9f3e15d8ef63d1840e2cc8bd62fb8a9a7ba80e28bb827207642a377c800209c848a12683aa58782a27cf43370cd831a8018b767a4408383c80821288705159deea0fa9aa61f043030c08336152deea2cda005045c07204589f622e451b1c2859244a450b09387110e0de6a0e086ad140c6620b4441f1408b922548b462e19a1684c841e127837d107c9022ce841e0049789140cb422cf803e2e18b3e1eb8dc113ec56677344eb2a58f5a2b844e36a097d5136d56204783c104cc13273584da5c79cc9136c32a35d404f01b811a01344cf546966912fd56e20444a323ea241125c79601f8b7d11ae3f61d5898d0f6cba62728436113843211697cd0f4c3d20f69d810aec3d20ae83db80686ee80843d30f49d7e1bca01d0f4c6ea2c443c3194888a0d143bb0f083b903fd5622f38b7629f80fd0f2c38274541c37dea00630ba01103fc1c20f080fe1738b190eedf460ee9fad0f0df460e783827d543bb0e49f210edc0ae81742cf0b38bcd04cdcd60c981310e6d7925f2860e617438f21394dd037c42a0e380de558438f0e688490e2d4aa18394bd080c38a08080ce011420308094d10e2d91237b988d031cdce0318dc1093cc1293b8df20938272185424f304a4ee37c838a38098ba011826a56d824e038438b3808c1293b8df2011838a09a95b50e2cc1293b8df20ed838a633a08a12083ba2d883c2637838e32ea17a619a27a3a88f8638d43bb304a4ee37c83b60e298ce8228482373a27e32e986689e8ea22bb91f60ee43c3304a4ee71e83b50eedc7a637438f1dba3726c898dd0e2c1de2a18fa63aca2d65f442930a2829255843772b098ca20f98910d3c026248434b01e8bd908bc3ee08b838d0a1c2861d283a20e29d150cecaea1fd432362a815656843176238802624430f19280010accd1e2588d6909fdeea7cf9df296da00508ec67a357422f200882e0ee8dfa65e422b0e3882e209880a085cdfa64b42131648001072cc8635741bf25c84cd06ec7d2692414720ea4b504cc30e0ce9cbd042d1d2315883502fc0be2c740db74d8dae74840bf4e9994259d40a7164816d013c09a013405f25c858a3478ade07d981e71484b613884be01c8b9602883c1011c0460e3842e0178e0637b9436000a1e24ec80671729269017d09a011822e10b838e2898cea2e68a22373974a4cb8ba62e193c22b3a2522028102248881a87c9d8e21f8c7a3208c663568d5e7649d2a76688f60c18dda1fb9cee1699d7d011c9ca011805e125844e380909a33a88b6878803a37393964e885461638d1218192e6079826a4c2a2863a98f261409102128405f01188ca011a0be4c3802601793da16493c221988764f193be19d8bea4de405f00985924f0909a011a0be587850a28887f221993be32e930e20686ba4f14047272805e113802601182724b9405f3808df24f5404709f8026164961e42693d64f093be34288ce2e6930e20685fa2ba804621982124f1404709a930a16493c226c889658793be42680464f1894e1d5878a4e881be3748a65011c9b22c0a3c23708dc61d48cba2d8878647d40434278e06427804238090cd010d0c2009909d007c05e004899e24188ee0d3807a83983be010a0fa007849e3728d660429a95010c05e08e80a622683be839834e02f80da0e48042931849e0118065036e0e60d380a6017889a004a0ee71b9c1272099fe6aa86ee08594ed02fc0a6017889a004a0ee70999de0d29c361bb94ed029c34e226801283b80a613683162678dca03683be0e4804202f8bcd042c59209440bf0478bc224188ee017a0e635983be01e80120a289fa29880be040827209440db029889a004a0ee1368a8d029c05e83e84e9017c89a004a0ee01e91020efa0fa22e84d227e80a60da80421c583be127807a440899e83e8dca226805e2f680671648121017c0120ef829a01e88ba27e84d2029836a010a0e6440889a83b806671b9aaa6f89c8269699fe06e805d019c3be01e88ba27e84d2029836a010a0fa839889a004a0ee0e483167139bce6a39c3668e81ba709868e017820e04099dd017c66e019805e38b8f55029c99e6cb85c5005cf6222680e20204013226801202080e23d880130518a7e2f380a60368146137890a005a09a02984da267884283e80421719b9669f9b8e672921616794be51a854a00486c9005c0160f2814629f8b95005c14629f8b960058842010401705180a60368072136828a229828283e923a69f9baa6e39bb268881ba019866e167810e9658eee))) (q (q (ReplayFast.packedGroup 6 0x4ac808a0129b6233a8a062e88dc224fa1720db8a76195849e24f8102023902a15a9e5d023dce22f482e900bc02e6a5408b2ca92b1021e3023538afa14940733578d6a346867901ac126973404301083ca74d40430e4839e73f403f00f80722ec8b9201a80e21e6813604fa0be33a83d6012a1e2370899e1228456364800209d80422ba8ace07e891a11f852e0d585ca02f403f00f806a93b403f01c806a038837a09a80721e6878e00f8d8601a80e2127863616b83da5669e6901dcd7e36e84a501cc0e2558806a127405705b88c263c98ca627814e015406b0388ba61229561015c26a56c40531e69561010c29613b40333cf85d5003c6d67ad400b0118002002a01270f9c420039f7a0109df22d38032274818a75c806e09c8052219a08a03d809e2ab8bfd014c04277c826a002a0120578026301404309a8032002a08e80440330039f7a7fe81920659df275c800209aa2d9003c00a804908e00c9d723a19e92002a0126cd9f3e0039eea80180520158042304849d014c3123628eb684fa45a14d853277c40430039eea00c9d720c4800a8049b367cf80427fe8c760148d8a3ad8eca9168fd677c84761b692d1014c00a804803275c80427fe8c76127404f09c816d010c00a8049b367cf800e7ba818e1bc9df204a9fda0fe85363b78fd611d9e920d283bd00cc00e002a0121268c1231c80021648032587829900cce868019fc634ea0061de9fc67ba8a9601b800a8049b367cf9e92290827e04a8bda7f69fc67a483fa13f99b20b1400f003800a1e4a011003c00a80480ee75c8ab67fe818e4649df1002c032011848a7de80320109ffa0028bd60648196116807a77c9d72046834a0268b7a324800e09c826a03aa25d00cc0427fe803200283be0ec9f7a7cf8c3a0139df2064a3c9013c04e01a9d71013c00a0ef9f7a0ec9f3e0f780427fe80320659321010c0427de804e75c80527ba87c23b4a1120fa80460629df200c800a58d845268784727cf8b320d4887a17b87a65079fd9014c00a0139d720109f7a011807a0629df20a381fe6de404f0139eea014809a0109f7a0219f3e0f78b32002807200c8bd645a957a1b6871e80181c27fb8a3e13a821e1db8349013c00a0a28052013807270f9c420c29f0225b8089014c0420219f3e00280727de803270f9c4277c810e01d9eea0c29f0215f848608386da1c7a0067f19fee28fa44a3ff900a8368f36014811603f84f615e407777c9f7a7cf83de2cc80322a6807685b408700280860ec408b07b8f79021c0427de84560028b7a8c540771149321015c21212740433a1800900cc00a3a1807677c800a7de808e7f1803275c808a062833601083b27cf84d278c828204385767ec80560214033002807a7de807677c828a2f580920c281027ba830680187327fe80324574093002808e7f184de805820e78c80920eca4c63d8876e38e9fed024c08e7f18236002807a0899f7a70f9c427cf809280183063de9ee9024c08e7f19e3208d800a01e8226137a01601d9df270f9c4229a8b76148851215d9b6a52b8eee7fb86da075408f7de83320cb82fe8019d726ca9ee901dc06a75c80760c09f79021c7ce3bb406b00280728518272000400b7a4806a00280860239d720269c3e710957a80182fa0c980de7ba408f0ca82f615240870239eea024956201a9c3e71080a28b69d720018085028c08e7ba806a024811a55882920029c3e710825a0d180e2021812e75c809a028408f01a809204695620a4800a70f9c4202b83b6023825a1f280a326989c62d585b605e40870249f7a0029e921f0a1ae021409301a807704a8dda7f640631e5805b01f8bd9002c06a0169d7215c806a7a49fc600283260bc8549002c06a0169d727f1809a7a49e32018800a02480a20aa8a5a7fb872601d80f9028c05a75c806a2cd9eea7a48eb684f89fe28e40930029e9278c806201a805a75c809a7fe8bd6801a0522908a8a9598ec23b284f23a08fd62b886da1b99fee01d8a7a1aaa26604488aa08381ae073400b7a49e320189e7201a805a75c9ffa2f5806e01381ae002a0068148a422a2a5663b08eca13c8e823f58ae21b686e68979fee0838a7a1aa88aa073400b558800a3ad848a024400b836a13e01a9f3e5588b367ba848a00240930a79e91016de92028805a7fe8bd6801a05229085e5016c0a20249f7a01a9e922cd9eea01683aa7cf405b0bd805a06d8eb60a740a3024848a7de4093024806a10a811a5589c3e7108345024de920c69ffa30e819601a85667fe81964c883f216c9fd901addf20769f7a01a9d720628045021cd8a09ea0064479fed01ac1da7de9e9201a80920a880860289eea0bb81863b48eba0c7827a7fb911e6f9a0050c7c06e558811e0849a950a8c09201a81da2f58365037c4867f140930768bd6325806b01b81da7de9df22f5806a7fe81921ea8c3a50487221faa4aa06686d209c80f501ac1da7de9df27a4806a7ba80920bb81863b48eba037827a7fb871e4488101037de92) (ReplayFast.packedGroup 6 0x1648de212e99e253a401f09c809601a8bf28e98082078801e00c88661648c725cf84b201189f22368de201298be12e94ea47c855d025e3a621985921b0895e8f9807e703406b96682728e980820788032219859209a806a2688dc68228c8a96f834e975861e0b240832199cd22198592020a25601f86c227740838f98032219859202980961878dce02040970078032558a3e6219826a029a0be0128096365a5d605e82d202b83b604a85ba81284d604c8125029c2720d3409721989d623d826a82fa3e6012801e00c9562025817a31ca5d604387dd025c01e00c8286219a3e616488da020c0260b2401f0a28032219859226f809600780a60ef8c9209a8bf21f587da817a2da02a9dae020804a05e82c225f40a700785920d2401f025886600c8c9e029886602b801e0e9826a0b4401f21980a602b801e26f826a2e082d102bc9a211040a75878096164a0f2012886609c826a0408179025d61e219a0be16a886600ca0e6325408f0d5839619140332198032318835a023825e18d80964a98d862e782d1025e59a023886600c8c620d6825e18e86368229cd229784b612aa1ce1f7899a26885c6061a5d613b408f219a08a27589660408032318886627588f61f788ee0d689be09a9e46025866202340972688221023c032318886627588f61f789a21708046259a0be822804a31f8096033808e0098389023c86600c8c620d6826a27588f61f7876605c80ae011896682fa08a012859231f815e08088260234097741815d00cc0a6268886627588ee09a85920519dae734869e01289be05e8fce00c85c25d48b820eb8c9a2fd84c62a8403316488660519dae0129cd21a7826a05e859602989a227588ee09c80b626f863a13d818e32880c213281e22e080322489d4675386e6025418f02989a216488660519dae0129cd21a7826a05e8fce27588ee26f82d22e08aa20eb8bf619a961905ec6360b983d1030c5c617084ca18e40a721989d623da1ce23b826a164814676b9cd21a7804a8f087de1f88c6a859817a0298a7625f86360b982b9029c9be02989a60308aa105ecb52552863225f406b01a87e5051c17a18ca08a0514187164889e1fd89be10e92a505ec2722199cd2164a2ea040415f00984e1051c59209c8ab9050ccfa373413f3d8879e12284d9049c63a41b83d1029c0a61d08049043c9a237140fb01180fa3738cba24e89c25f195aa3b9a27e61640fb0528dce32e804620789ae24e89c227397c63fd826639d94da923843e5a540f77619d6e1669d11019cb060b5404b03d810e01280fa01980268788e020128dee64e40fb381804903dc04a049804a04f80fa03d95bd04fc04a050813e043804a37b80863818e0204b993a113a1b2649990a5ad403b33a84e600e414301280f700980f504fce0261c412f009804d043c04a04380fa00983f5049c26a03d41170d88679043c0f601240fb380804903bc9be2ac404b03e808648b804a625810e62980fa0198a2215b404b04398a601280fa019922e26a892a021856e4ef811627382663fa8a1e533952a03b9821045c14692287d1043c0fa37a8065012c0fa082804a03e8066878856d012c04a61340ef9349689012c0fa021959e08f93be019922e15ba4821848a2262592fe03ba48a1f49aae077804a53340fb4ef80fa623810e03b8272533826a56781de0c597ba044c1568b58bea8ce410f04498a61548112966810d044c272533826a5678112613823e35ea27a1848ea2045989e120812634488b6608412709a959e044984e08f8272533a27a3a88d7a18481166278eb241c8dde2f797b9045c0fa6238272533826a56781de96688668e998a2275989634288f618286f5044c26a3618502371410f0ff989d03ec0fa164989e21580ff82f824d03ec26a567859262793be09c94ce03b83760778156069984e37998a6878824d03dce06019c06661b80f6626406762682166268002021806608240f737e992e878820903bd89203b99160098e0264640ef381989103ac96282f8cea49a80c622040df0799275030ccb232a84ed029cd9279786f20e580b5028c36a558409309c80a6540408b0779615021e4ee4ac80862f280866d8a1e22ec813e22e8bae00f4087021808a3808141022ce06021c0924ac808a93b840625a89ae03780a20129b6233aa2261c38ba2370836e940808624f955678d972642b87f20308dfe581816d028c092037808a93b896a02892b1037cdfe49240934ac808a93b80de024826653798b21ee842e022a4ee25a81424ac8436233a226635836e60a89362a040930248275037c96a49080a333a80c5024e4ee01292b1022d2b293ba1e2022a4ee4ac9b62126819a223809285c8aaa93b8cea6d8804a028858613040a310b836e040852a102862e10f84167e2830e2484093223819a10b849a4aca4ee33a8dc235f9b62012808a195891e0db8092102862e10f85ea18b81022d78ab66de9c9e09893062794093880904a09b408f17a9ef60faa025022e4ee)) (q (ReplayFast.packedGroup 6 0x2c08bf61b388621fb804a04aa53a0348ad603d942a040a2122c8405f37d9241016c0162e68085015c04602180164a981422c8925263a8dce03883ee32e810e5a189c23f8804a879835e633875617c85d9005c086094806212f8d1e161801601581f61c082666079b8218d853d015c0020168056005805e0388086094806212f8056117875e012804613380ce161895a16080ba1cb9d55017c5ca1749885005c06212f808609480561d7804a16080021928046106805e18984ce0058152529a4bd015c06212f804601680561068252000808663b8da602b806a2b18b0a2bc804a31384120348d26048942a09180721229d3e0368cd62bf40730118086094806a2c2804a31380d2000805a63b8da62b1806212f8d26048942a038824501ac0ae01a800201698ee36b825201884be347804610680864d484ce1a2804a01c80ce3578d6a25580d606e97628ab9d967638c8202a9d29035c25201c974201a805a0158086216875a873a3c208e40af01884be0948586094806212f8d1e021a04204081f61c09b8214f853a12d826618d4073094806216184bd01ac06212f8252161841a011805a631825201884be3478086810804a1d88fa639d8c4e106855a011406301c8c4e011805a106825201a8dee256858e018998901ac05a63b807201a848a09480e209180ae16384cd02bc0023698d9e36c841a1868d1201c854631382be01a848a10a80460948d2a0218c12032905a3c88f2a3c9895a2bb8ee2419812222f833e0d08dde47d81c68638a422f9a3662b640733138046106895a04880623138046016841a01c80ae1608dee141826657c40af011805a106800263b98c6367842501cc072106861a09484f608c80861c08c4e0af806a122805a015800202b858263b8dae0358cd619e8aa20d8862e7be40d707287f902bc2be13d9ece7b5811618b406b011841a01a80ab10f8c4d01ac072106861a344895a048889613d80460168056094808602a801618e815207a9bbe7e59dd23a98eaa33b8276791817e39c81be264804a8aa8c4e24b9f861b7806902ac41a2568122011826613389363c78c4d01cc95a0488046016841a0008da663b8c4e160850657c8266018c9e2133405b38180460218252018804a232875e04884be26a80aa0058266133805a69088165cd8c4d016c0620128086094875e12f8046016886201ca086313914209140ab09488ca048892a018804a021875e12f8b0a25a841a7ca898a205824669080aa5ce40732c2896a26490421b080721638401018c06220e8045018c062133897601884ce02b826600540af0488c4e5a18ff639d806b106804610481528b840175ea8015018cc4e01884be035806a3af8ff639d841a011841206a406b09489aa3498121018c25208689aa2328121016ce061a940574b18dee490404f369a2b9005da0656e400f28a9771002c8ce7c6848e0f48049001c48a001800a1e78a7200380ee211400b00280ae0018a5e011801600089be09ca0be27588ee257a132012a34a2f181320168a9e235845a01540170118162000811a164801e09a8bd205d400b0118006005804e0929f6e012800a001879a208841e2f18a6e7e08d960059f7634b89ee78740171e68a5e31e800f2f1841e208400b21d8001001c00e00584da2dd824a012814605784da0f5800a0018bd20b340173d884d9003c4da2dd8146011804e018879612584fa0628069002c4da0119b9e0058171001c006136817a0608f627dd9eb6002812613681467db824a904804a06c800e0d2885250741832dd84d905ec00a04984da051804606284fa01881732dd804d057c86a00041470118162046814622286520d19561051cb763d880ad016c046058999204f805904cc46220f9f71049dd220e19d0103bd61e000404f1188432116804e5f3406b002882a0e1a4c6740404f11680ae01380027598592007887609a8bd20129b8a729a3720c881d21a08156630404f118806a00080ee04988c201280ce01341272f4827205b826a0339b8a822804903bc06a000818a118845a02b87f268e9de677b89d21bb804a2309dae1d198b663286b28fd875609c826a3e6816e56c8f8645e878261880ee63d406b062845a02b82122f48002007887609c826a012a3726e280ce01a9de61a094d9030c51a22740b702182524a9a27e02ccdfa381988102bc74202d804902ac13e03840a701e910222e89fa33da29e0da83b9025c95e0124083752804901ad3c203394d1007c01e00cd61e012401f1b685be00c886616489be02081e28e9806a025804a09ca59a011826a00780a62b5946e0128aca2b5894203380aa15088261b8889656897be34281de060a2d502aceea7689d6a0e88dae17840a701280b253997d256d80ce054862267c9cae76087d6478401f02080469668272025804a8e981e2219859200798ba02c94e663780ce1a09d9e5cf9d8d007c26a0118096012a3a600c8866164801e029a27e87c8179029c01e09c809601280820788866) (ReplayFast.packedGroup 6 0x26959101ec002011801638080ae82f80a609084f618a979e0838de661a800a01ea1b2614985a02c985600480ce1a09b62039806a04ea15e75f40b30558a86896a55d02bc00202b986602c824e00540b3029826a00780325649856053804502bc002093802600540a701680a502ace0200540a700080a604b94bd029ce0252f40a303883cd027c09e03c4017005809b09a8001023c80204440872ef83c1010c042001403726c803501dcdce01cc00a4a9406b0028699019c6da1a8404b1c68049017cafa012402b00285dd005c01600a80665be4017005802a57e801600089ca113846609c816e032805e24d802a07799023a58e720198dfa669a0be1fc81a9019cdee005c00200a95b200598b6019827205b81de272844e142a0be82287f201c98c9019c01662d802a63d800209c89ca113805e05b95b25a780ca26d804a68b91ea14280664e7855612493663a38ea63e28aee3d491f62618da21dd4067161806a0ac4017000827205b95b200a805e24d88960058066012407304497cd01ac64e358406709c816e07789ca113850a82f860225887f21cd98c9017c02a019805e636406700a984600a805f232850900ac046016802a05b81de01c8066000805e35c8d86618959a08f99ce3a8806a86c98da01e98b68d198ca822804a585854601d407b00280e101ac00a038805e361959a00a816e01998626738d7263c8ea208f806a0008fb23db81de01c98b623398da8d198ca822804a47a80ce58591f634e916d017c02a019816e01a80023ec81de87797ce8b58eaa3e8807a01788ce636407b0028bb9017c06663c98b601798ca370a08a32e9a2e90f407700e800101ac16e07793e201a4073019802a3a293e2111816e077806b8b597cd019c002019806a01c8dfa22d988901cc06a00088b600a800209c816e272844e2338076642850d01ac02a019807200089ca113959a09c816e002939e18a854e01e81063a9952a037804a82288c203a806901ec00237e988a86c987a0028bca03a9876822804a87c80be040a31d01dcdfa663407300089ca113827205b921e23392aa6429185019c00209c816e3618fce002a27e1a68072151854e4e7813a12d81fe1af80660b440730008272002804605b973200aa1e201acdfa0778002603996e8b58ea63aa952a3e8808a017804a822975d00ac02a878959a455802a000a1b257895b2381844e25884460028cea2f288b60318102573862a04e804a51186a28c7406321d8049017c8027f3405721a8049002c48a002805500fc2e618d82dd002c662002910200f405b09c8001002c00a2f4800209ca249002c48a00280573718dce3608d8632e80a6028400b0009102001826a0028d86140400b1228e92002402b57d8dfa56c40231648001005c8c200040132178049003c026000400b0b986360e0400300080160218b9a49a9b627438cea0028b8e0088bce2878076370400b005a1e2000c01602180027568d860fba17a081a27e2368cba29b8b622e1960e0ce8b220119b220128af60f58b86829800a218876a23b80129558166320837d002caf61b1a47e1ce806e23b8221000c02a0158002631804600399e663a8d0a00280160218ba604f810e92b804a0f8890d002c90e0fb822e01a4003005800e00a99e602188ce2c888960158d7a2e6924217e8aea2fd86ce92283ee26c800256b823e0028bda021801600a99e62e6805649085fa2338b222258d7a2ba8bf61b3a48a0fb89b200095ae08f9e46002c016021a14e1fb822a1d4a2b217d40030058086003800200a8b9a015924217e8aea1b38bf69228046099816a0e383726a5806e01e805a11e839a1a583820ab8c82002405b85387ee1fa804a04380ce320808d015c01600a80862338b222e6805a01785fa2ba806201587bd018c046205801600388ce2c8892a26a890e10c8891016c016003802a02188ce2c8805a633804620596863f8a1e601883ee2e9813e043a4ae012876224340631d585f2243405b005808600a8b9a49485fa2ba88ce2c8805792283ee1b38bf624a89aa011882e8a38fe63e185f683087ee01280fa1a08b623e3402b003800217280b1003c01602192a6373810e00387f200a92be2e68cde03885fa19ca3c208b402b00387f200580864a9810e00a89f627ea30278d8c8a01180e230381ba84e88c66a4809a25ba24900ac7f200580864a98dc603883ee011822e20b92422c0400f00580864a98dce32e810e3718d7236080e20fb802a02d81422c88046561851e4af800e015804a0d78e0626c88960ad80021928dfa65e8bea056806a237846a1688421015c9c2034892e47d86821ff8fb23ef8ad6879a0ae39c87621be9cde65e86b20528a4d00ac0460218016015805e4a98dce37180e20fb8d7e3608cba00a8ac6280804a050851e034942a2c8402b00580864a98dc635f8056017805a00a99e637d8d0a03883ee243806a6318bf60188c8d01ac7562faa5a20569069018c51e01799e60058d823738cba0438086))))) (q (q (ReplayFast.packedGroup 5 0x338cba018945900bc00e00b403300880b100bc002005826a01995a9001c022000801609a801e01180320338946003800656995a207c89ba56aa3b23dc4007008800e00080160118032033826a00780060c898aa84b880e06786b639989861a440070038002005804600c80ce09c801e209806e013802e0018b6e369a2ba63080676ed9cd26fe8cfe295404f01180020058032033806e000801601188260038032033827200780666ed98c21a080e67598dae0134073033880e06786b601c898686440730338f9e3e9952a39d808a19981a900cc002005827209a801e011800e00c406f861a2068b1403300894d251294d626ea1863e68f86901867e1a09bb6536402f00b8023029802203f8001005c032005400f0038015018c076005405701c8015014c59617f40431659a6500fc59693f40278788025008c0e200f8022127403f00f8052047806100fc03e01180220058462010811e27c89c60f58b821df9bb1010c00a02b403f1e6803e001800a015804200885d2005806e0e480022158c065b89f1d01bc056008801600280022158c065b89fa9015c04611880a5010c03e0108046000827201580ce513403f026879a04d806201e806e00f82d22d28bce27d84ae2168c0d01ec79a04d80622de807901bc1360188b7a1e689f201e40630218051012e27e009401b01f8002030801a01f8002004804609a817e018801601589be01280d60289a6202e404b01f80020048062005804a02a99d9012c00201f826a004804605f8062005804a02d8c56112847201b9e0e055957502dc01a01f800209a8062005824e02d9a7212340b70b986360f19f91006c00201f826a0188016011801201280c6006a27e02f82e62af80b5006c01a05f80d203591a278440d737982d9034c17e3068c3e36b82da78340c701f8002030c0620048c0502fe27e18d40bb29ca13502de02e30fa03101fc002019c06629e807d028d6e238599d901fc07e02840676fe807e038806502cc07e0f3806629e9bf9007c01e005406f11c844a5f0402f01b802e8b4407b042807902bc0c200040a7008801501ecc8e0054027011800200980163808079009c02601ec00202ba0be01e981a02b80a6007801637988b661a40a71fc80a659c80ca61580b20188016670846e976826a56440b361580ae258807a6068d1e029826a0f9959102ac02602a407b02680b256484f65e7800202c807a0298592007804600c985261581560a940b3003807b02a807a) (ReplayFast.packedGroup 4 0x5c00a00b800222d8005003c00a003802600b400f0008272001400b0008046003801a033801600280425f5401b008800e077800a011809601089d600498d202397d5003c00a09a804256e400b00b800a82f801a8f18962011826a26fa226009803a33a9b62014863e1518dc201a800e00a95aa60996963c497c500ac02a44b929e45c402b008899e083893e00a8d5a027a3220174023011809a007805a00f804a00880ca007805a00f8032005c01600d81521888a91001c516001404f1588005008c0225a3404b00895a1010cde6001403f00894d100dc44a001403300897bd00bc24e001401f3808005005c002001883e1fc8081003c00a04e4007000826a007802e005800600395a5005c02200b8002007800e62a400700b8002001801e005800e6344017000801600b80326ed82720078056018804a32e803e00394d6630874e673402f000801600c9bb60018272011880e00b8156010806e86180ce3e98eb239d81a200d951253680569418049010c02200b800600080160118042024807262f4043008804600b815600080162038272015804a0108cf2399a12e02a94d100bc0220018002005827209a802e013800e568404f24b8046203868207ca2b6)) (q (ReplayFast.packedGroup 1 0x1e01680220038d7a002800209a80460b8944a08f800600ba0be86c94da22589b209594d6004892e1a0801652ca04e3a98f76013946d) (ReplayFast.packedGroup 0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z374:=zl 7 0 [6,5,3,15,23] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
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
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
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
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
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
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3082:=zu 59 1 [58,57,27] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3160:=zu 61 0 [60,63,53] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3172:=zu 61 0 [63,53,45] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3331:=m.conC 7 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3341:=m.conC 6 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3512:=zb 19 3 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3551:=zb 23 5 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3577:=zb 26 3 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3598:=zb 29 0 (by decide)
  have Z3601:=zb 29 2 (by decide)
  have Z3602:=zb 29 3 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  have Z3654:=zb 35 2 (by decide)
  have Z3656:=zb 35 3 (by decide)
  have Z3660:=zb 35 5 (by decide)
  have Z3671:=zb 37 0 (by decide)
  have Z3672:=zb 37 1 (by decide)
  have Z3674:=zb 37 2 (by decide)
  have Z3675:=zb 37 3 (by decide)
  have Z3679:=zb 37 5 (by decide)
  have Z3680:=zb 38 0 (by decide)
  have Z3682:=zb 38 1 (by decide)
  have Z3683:=zb 38 2 (by decide)
  have Z3684:=zb 38 3 (by decide)
  have Z3688:=zb 38 5 (by decide)
  have Z3691:=zb 39 2 (by decide)
  have Z3694:=zb 39 4 (by decide)
  have Z3707:=zb 41 0 (by decide)
  have Z3708:=zb 41 1 (by decide)
  have Z3710:=zb 41 2 (by decide)
  have Z3712:=zb 41 3 (by decide)
  have Z3715:=zb 41 5 (by decide)
  have Z3716:=zb 42 0 (by decide)
  have Z3719:=zb 42 2 (by decide)
  have Z3724:=zb 42 5 (by decide)
  have Z3733:=zb 44 0 (by decide)
  have Z3735:=zb 44 1 (by decide)
  have Z3738:=zb 44 3 (by decide)
  have Z3756:=m.conC 4 (by decide)
  have Z3758:=zb 47 0 (by decide)
  have Z3759:=zb 47 1 (by decide)
  have Z3760:=zb 47 2 (by decide)
  have Z3761:=zb 47 3 (by decide)
  have Z3763:=m.conC 10 (by decide)
  have Z3764:=zb 47 5 (by decide)
  have Z3767:=zb 48 1 (by decide)
  have Z3793:=zb 51 0 (by decide)
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u6 := (R u70 (m.sepC 5 (by decide)) 70)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u77 := (R u80 (R u78 (R u70 (zu 13 1 [12,15,5] (by decide)) 70) 78) 80)
  have u74 := (R u80 (R u78 (R u70 (zu 13 1 [15,9,5] (by decide)) 70) 78) 80)
  have u110 := (R u80 (R u78 (R u70 (zu 13 1 [15,5,45] (by decide)) 70) 78) 80)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s30165 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 51 1 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨Z1161,(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),Z1161,Z1161⟩,⟨Z2053,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2053,Z2053⟩,⟨(R Z2836 u87 87),(zp false [27,39] [40] 1 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(zp true [11,38] [32] 0 1 (by decide)),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨Z1383,(zp true [11,37,61] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨bk107.1.2.2.1.2.1,(zp true [35,37,41] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2993,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1584,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),Z1584,Z1584⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,53] [46] 0 1 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u64 (R u63 Z3273 63) 64),(zp false [6,33,39] [] 0 0 (by decide)),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩,⟨⟨Z995,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u87 87),Z995,Z995⟩,⟨Z1863,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1863,Z1863⟩,⟨Z2666,(zp false [18,27] [46] 0 1 (by decide)),Z2666,Z2666⟩,⟨Z3545,(zp false [18,51,54] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 57 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1209,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),Z1209,Z1209⟩,⟨Z2069,(zp true [26,47,61] [] 0 0 (by decide)),Z2069,Z2069⟩,⟨Z2852,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),(zp true [14,37] [32] 0 1 (by decide)),(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1412,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk43.2.1.1.2.2.2,(zp true [37,38,41] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3082,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z3082,Z3082⟩⟩,⟨⟨Z724,(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),Z724,Z724⟩,⟨Z1626,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1626,Z1626⟩,⟨bk49.1.2.1.2.1,(zp false [6,30] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3326,(zp false [17,18,39] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z1014,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z1014,Z1014⟩,⟨Z1886,(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),Z1886,Z1886⟩,⟨bk113.2.2.1.1.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3602,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1226,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1226,Z1226⟩,⟨(R Z2098 u72 72),(zp true [28,47,59] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2882,(zp false [51,53] [40] 1 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1442 90),(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk45.1.2.1.2.2.2,(zp true [38,59,61] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(zp false [3,30,39] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [37,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1742,(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),Z1742,Z1742⟩,⟨bk113.1.2.1.2.1,(R (zp false [9,23] [46] 0 1 (by decide)) u74 74),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3417,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩,⟨⟨Z1097,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u87 87),Z1097,Z1097⟩,⟨(R Z1967 u6 6),(zp true [21,41,61] [] 0 0 (by decide)),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2760,(zp false [20,54] [46] 0 1 (by decide)),Z2760,Z2760⟩,⟨Z3671,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z141,(R (zp true [7,47] [32] 0 0 (by decide)) u72 72),Z141,Z141⟩,⟨(R u90 Z1286 90),(zp true [11,28,35] [] 0 0 (by decide)),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2202 u110 110),(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R Z2968 u26 26),(zp false [3,17,20] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z463,(zp true [21,59] [16] 0 0 (by decide)),Z463,Z463⟩,⟨(R (R Z1516 u77 77) u94 94),(zp true [14,35,59] [] 0 0 (by decide)),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,20] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨(R (R (R Z3207 u94 94) u110 110) u128 128),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3207 u94 94) u110 110) u128 128),(R (R (R Z3207 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z957,(zp true [47,59] [32] 0 1 (by decide)),Z957,Z957⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2626,(zp false [17,23] [40] 1 0 (by decide)),Z2626,Z2626⟩,⟨Z3493,(zp false [18,23,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1134,(R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96),Z1134,Z1134⟩,⟨(R Z2022 u47 47),(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2782,(zp false [23,57] [40] 1 0 (by decide)),Z2782,Z2782⟩,⟨Z3715,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 51 5 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.2.2.1⟩,⟨Z1165,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z1165,Z1165⟩,⟨Z2057,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z2057,Z2057⟩,⟨Z2840,(zp false [27,53] [40] 1 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zp true [11,55] [32] 0 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1391,(zp true [11,41,61] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨bk107.2.1.1.2.1.1,(zp true [35,37,61] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(zp false [3,20,51] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨Z567,(zp true [28,38] [32] 0 1 (by decide)),Z567,Z567⟩,⟨(R u63 Z1588 63),(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨bk113.1.1.2.1.2.1,(zp false [6,17] [46] 0 1 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u64 Z3278 64),(zp false [6,53,54] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨Z999,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z999,Z999⟩,⟨Z1870,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1870,Z1870⟩,⟨(R Z2676 u84 84),(zp false [18,33] [40] 1 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3553,(zp false [20,23,39] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z35,(m.conC 0 (by decide)),Z35,Z35⟩,⟨Z1213,(zp true [11,14,55] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2076,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z2076,Z2076⟩,⟨(R u64 Z2857 64),(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z308,(zp true [14,47] [32] 0 1 (by decide)),Z308,Z308⟩,⟨Z1420,(zp true [14,21,35] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk107.2.1.2.1.2.1,(zp true [37,38,61] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3094,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z3094,Z3094⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u64 Z1632 64),(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,51] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3341,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z3341,Z3341⟩⟩,⟨⟨Z1064,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u96 96),Z1064,Z1064⟩,⟨Z1890,(zp true [21,35,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3620,(zp false [20,51,53] [] 0 0 (by decide)),Z3620,Z3620⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(zp true [11,21,35] [] 0 0 (by decide)),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2102,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),Z2102,Z2102⟩,⟨Z2889,(zp false [53,54] [46] 0 1 (by decide)),Z2889,Z2889⟩⟩,⟨⟨Z363,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),Z363,Z363⟩,⟨(R (R Z1464 u84 84) u96 96),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨bk109.2.1.1.2.1,(zp true [41,55,61] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R Z3153 u127 127),(zp false [3,33,51] [] 0 0 (by decide)),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [38,41] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1768,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1768,Z1768⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,30] [46] 0 1 (by decide)) u74 74),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3434,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z1104,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87),Z1104,Z1104⟩,⟨Z1981,(zp true [21,55,59] [] 0 0 (by decide)),Z1981,Z1981⟩,⟨Z2768,(zp false [23,24] [46] 0 1 (by decide)),Z2768,Z2768⟩,⟨Z3679,(zp false [23,30,54] [] 0 0 (by decide)),Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z160,(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),Z160,Z160⟩,⟨(R u90 Z1335 90),(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2975,(zp false [3,17,39] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1534,(zp true [14,37,59] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨(R u80 Z2479 80),(zp false [3,24] [40] 1 0 (by decide)),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R u64 (R u63 Z3213 63) 64),(zp false [6,23,30] [] 0 0 (by decide)),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩,⟨⟨Z962,(zp true [55,61] [32] 0 1 (by decide)),Z962,Z962⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2647,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2647,Z2647⟩,⟨Z3500,(zp false [18,27,51] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1149,(R (R (zp true [7,31,55] [] 0 0 (by decide)) u72 72) u96 96),Z1149,Z1149⟩,⟨Z2034,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z2034,Z2034⟩,⟨Z2786,(zp false [24,30] [46] 0 1 (by decide)),Z2786,Z2786⟩,⟨Z3733,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 53 4 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1172,(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),Z1172,Z1172⟩,⟨Z2061,(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),Z2061,Z2061⟩,⟨Z2844,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2844,Z2844⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.1 70),(zp true [14,21] [16] 1 0 (by decide)),(R u70 bk65.2.2.1.2.1.1 70),(R u70 bk65.2.2.1.2.1.1 70)⟩,⟨Z1395,(zp true [11,55,61] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨(R u107 Z2241 107),(zp true [35,38,61] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u80 Z596 80),(zp true [28,55] [32] 0 1 (by decide)),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u63 Z1592 63),(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk113.1.1.2.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u64 Z3282 64),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z1003,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84) u87 87),Z1003,Z1003⟩,⟨Z1877,(zp true [21,28,59] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨(R Z2680 u84 84),(zp false [18,51] [46] 0 1 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3574,(zp false [20,23,57] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(m.conC 6 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1217,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1217,Z1217⟩,⟨Z2081,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),Z2081,Z2081⟩,⟨Z2867,(zp false [30,54] [46] 0 1 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z321,(zp true [14,61] [16] 1 0 (by decide)),Z321,Z321⟩,⟨Z1430,(zp true [14,21,55] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk107.2.1.2.2.2.2,(zp true [37,47,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R Z3101 u128 128),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z776 u77 77),(zp true [35,37] [32] 0 1 (by decide)),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u64 Z1640 64),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3388,(zp false [17,20,53] [] 0 0 (by decide)),Z3388,Z3388⟩⟩,⟨⟨Z1077,(R (zp true [7,21,47] [] 0 0 (by decide)) u72 72),Z1077,Z1077⟩,⟨bk109.1.1.2.2.2.2,(zp true [21,37,55] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2734,(zp false [20,33] [46] 0 1 (by decide)),Z2734,Z2734⟩,⟨Z3637,(zp false [23,27,51] [] 0 0 (by decide)),Z3637,Z3637⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1254,(zp true [11,21,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2893,(zp false [3,6,23] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(zp true [21,37] [16] 1 0 (by decide)),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1474,(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),Z1474,Z1474⟩,⟨bk109.1.2.1.2.1,(zp true [47,59,61] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3169 64),(zp false [3,39,53] [] 0 0 (by decide)),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z905 u26 26),(zp true [38,61] [32] 0 1 (by decide)),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1779,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1779,Z1779⟩,⟨bk113.2.1.2.2.1,(R (zp false [9,51] [40] 1 0 (by decide)) u74 74),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3462,(zp false [17,39,51] [] 0 0 (by decide)),Z3462,Z3462⟩⟩,⟨⟨Z1113,(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),Z1113,Z1113⟩,⟨(R Z1990 u110 110),(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2773,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2773,Z2773⟩,⟨Z3684,(zp false [23,51,53] [] 0 0 (by decide)),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z165,(zp true [11,14] [16] 1 0 (by decide)),Z165,Z165⟩,⟨(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),(R (R u90 (R Z1354 u74 74) 90) u94 94),(R (R u90 (R Z1354 u74 74) 90) u94 94)⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2983,(zp false [3,18,23] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [14,41,55] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3265 63) 64),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1843,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1843,Z1843⟩,⟨Z2651,(zp false [17,53] [46] 0 1 (by decide)),Z2651,Z2651⟩,⟨Z3512,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3512,Z3512⟩⟩,⟨⟨Z1153,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),Z1153,Z1153⟩,⟨Z2044,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Z2044,Z2044⟩,⟨Z2797,(zp false [24,53] [40] 1 0 (by decide)),Z2797,Z2797⟩,⟨Z3758,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 54 5 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1204,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z1204,Z1204⟩,⟨Z2065,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z2065,Z2065⟩,⟨(R u64 Z2848 64),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1404,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1404,Z1404⟩,⟨bk43.2.1.2.2.1.1,(zp true [35,47,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3065 64),(zp false [3,23,51] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 Z610 80),(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨Z2522,(zp false [6,27] [40] 1 0 (by decide)),Z2522,Z2522⟩,⟨Z3318,(R (R (zp false [9,29,53] [] 0 0 (by decide)) u74 74) u94 94),Z3318,Z3318⟩⟩,⟨⟨Z1007,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z1007,Z1007⟩,⟨Z1882,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3582,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 62 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1221,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1221,Z1221⟩,⟨Z2089,(zp true [28,35,55] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z2873,(zp false [33,57] [40] 1 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1434 u26 26),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk107.2.2.1.1.1,(zp true [37,59,61] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3105,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(zp true [35,55] [32] 0 1 (by decide)),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.1,(R (zp false [9,18] [46] 0 1 (by decide)) u74 74),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3395,(zp false [17,23,51] [] 0 0 (by decide)),Z3395,Z3395⟩⟩,⟨⟨Z1093,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),Z1093,Z1093⟩,⟨Z1955,(zp true [21,38,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨Z2756,(zp false [20,51] [46] 0 1 (by decide)),Z2756,Z2756⟩,⟨Z3653,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3653,Z3653⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (zp true [7,38] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R Z1279 u26 26),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2175,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),Z2175,Z2175⟩,⟨bk113.2.2.2.2.2.2,(zp false [3,6,54] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.2.1,(zp true [21,47] [16] 1 0 (by decide)),bk1.2.2.2.2.2.1,bk1.2.2.2.2.2.1⟩,⟨Z1507,(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,9] [46] 0 1 (by decide)) u74 74),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3174 64),(zp false [3,53,57] [] 0 0 (by decide)),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R u90 Z926 90),(zp true [41,59] [32] 0 1 (by decide)),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1784,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1784,Z1784⟩,⟨bk113.2.1.1.2.1,(R (zp false [9,57] [40] 1 0 (by decide)) u74 74),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3467,(zp false [18,23,27] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨(R u70 Z1127 70),(R (zp true [7,28,47] [] 0 0 (by decide)) u72 72),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z2017 u47 47),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2777,(zp false [23,53] [40] 1 0 (by decide)),Z2777,Z2777⟩,⟨Z3707,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R u90 (R Z1359 u74 74) 90) u94 94),(zp true [11,35,47] [] 0 0 (by decide)),(R (R u90 (R Z1359 u74 74) 90) u94 94),(R (R u90 (R Z1359 u74 74) 90) u94 94)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u90 Z2988 90),(zp false [3,18,39] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u63 Z1579 63),(zp true [14,47,61] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u49 Z2505 49),(zp false [3,39] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩,⟨⟨Z991,(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),Z991,Z991⟩,⟨Z1856,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1856,Z1856⟩,⟨Z2659,(zp false [18,23] [46] 0 1 (by decide)),Z2659,Z2659⟩,⟨Z3524,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3524,Z3524⟩⟩,⟨⟨Z1157,(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),Z1157,Z1157⟩,⟨Z2049,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2049,Z2049⟩,⟨Z2816,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2816,Z2816⟩,⟨Z3763,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3763,Z3763⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 51 2 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1162,(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨Z2054,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2054,Z2054⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [27,39] [46] 0 1 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zp true [11,41] [32] 0 1 (by decide)),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨Z1385,(zp true [11,38,59] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.2,(zp true [35,37,47] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2999,(zp false [3,20,30] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u63 Z1585 63),(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u64 (R u63 Z3274 63) 64),(zp false [6,39,54] [] 0 0 (by decide)),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩,⟨⟨Z996,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),Z996,Z996⟩,⟨Z1866,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1866,Z1866⟩,⟨Z2668,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2668,Z2668⟩,⟨Z3546,(zp false [20,23,27] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 57 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1210,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1210,Z1210⟩,⟨Z2072,(zp true [26,55,59] [] 0 0 (by decide)),Z2072,Z2072⟩,⟨Z2853,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),(zp true [14,38] [32] 0 1 (by decide)),(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1413,(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨bk43.2.1.1.2.2.1,(zp true [37,38,47] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3087,(zp false [3,24,33] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨Z1627,(R (R (zp true [19,22,41] [] 0 0 (by decide)) u84 84) u87 87),Z1627,Z1627⟩,⟨bk49.1.2.2.2.1,(zp false [6,33] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3328,(zp false [17,18,51] [] 0 0 (by decide)),Z3328,Z3328⟩⟩,⟨⟨Z1042,(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u84 84),Z1042,Z1042⟩,⟨Z1887,(zp true [21,35,38] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨bk113.2.2.1.1.1,(zp false [20,27] [40] 1 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3613,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z88,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),Z88,Z88⟩,⟨Z1227,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1227,Z1227⟩,⟨(R Z2099 u72 72),(zp true [28,47,61] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2885,(zp false [51,53] [46] 0 1 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1443 90),(zp true [14,26,28] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk45.1.2.1.2.1,(zp true [41,47,59] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [37,55] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1754,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1754,Z1754⟩,⟨Z2575,(R (zp false [9,24] [40] 1 0 (by decide)) u74 74),Z2575,Z2575⟩,⟨Z3418,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z1099,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87),Z1099,Z1099⟩,⟨(R Z1968 u6 6),(zp true [21,47,55] [] 0 0 (by decide)),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2762,(zp false [20,57] [40] 1 0 (by decide)),Z2762,Z2762⟩,⟨Z3672,(zp false [23,30,33] [] 0 0 (by decide)),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z156,(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),Z156,Z156⟩,⟨(R u90 Z1287 90),(zp true [11,28,55] [] 0 0 (by decide)),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R (R Z2203 u74 74) u110 110),(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R Z2971 u26 26),(zp false [3,17,23] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z474,(zp true [21,59] [32] 0 0 (by decide)),Z474,Z474⟩,⟨(R (R Z1517 u77 77) u94 94),(zp true [14,35,61] [] 0 0 (by decide)),(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,20] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨(R (R (R Z3208 u94 94) u110 110) u128 128),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3208 u94 94) u110 110) u128 128),(R (R (R Z3208 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z958,(zp true [47,61] [16] 1 0 (by decide)),Z958,Z958⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2628,(zp false [17,23] [46] 0 1 (by decide)),Z2628,Z2628⟩,⟨Z3495,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u70 Z1137 70),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2025,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z2025,Z2025⟩,⟨Z2783,(zp false [23,57] [46] 0 1 (by decide)),Z2783,Z2783⟩,⟨Z3716,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 53 0 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),(R u1 Z18 1)⟩,⟨Z1166,(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),Z1166,Z1166⟩,⟨Z2058,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z2058,Z2058⟩,⟨Z2841,(zp false [27,53] [46] 0 1 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk1.2.2.1.1.1,(zp true [11,59] [16] 1 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1392,(zp true [11,47,55] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk107.2.1.1.1.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [3,20,53] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z579,(zp true [28,41] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1589,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1589,Z1589⟩,⟨bk113.1.1.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u64 Z3279 64),(R (R (zp false [9,17,29] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z1000,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z1000,Z1000⟩,⟨Z1873,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1873,Z1873⟩,⟨(R Z2677 u84 84),(zp false [18,33] [46] 0 1 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3555,(zp false [20,23,51] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1214,(zp true [11,14,59] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2077,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z2077,Z2077⟩,⟨(R u64 Z2858 64),(zp false [30,33] [46] 0 1 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z309,(zp true [14,55] [16] 1 0 (by decide)),Z309,Z309⟩,⟨Z1421,(zp true [14,21,37] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk107.2.1.2.2.1.1,(zp true [37,41,47] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3098,(zp false [3,27,33] [] 0 0 (by decide)),Z3098,Z3098⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u64 Z1634 64),(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3353,(zp false [17,20,30] [] 0 0 (by decide)),Z3353,Z3353⟩⟩,⟨⟨Z1065,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1065,Z1065⟩,⟨bk45.1.1.2.2.1,(zp true [21,35,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3632,(zp false [20,53,57] [] 0 0 (by decide)),Z3632,Z3632⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(zp true [11,21,38] [] 0 0 (by decide)),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2890 u128 128),(zp false [53,57] [40] 1 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z372,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z372,Z372⟩,⟨Z1466,(zp true [14,28,35] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.2.1.1.2.2.2,(zp true [41,59,61] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3158,(zp false [3,33,53] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [38,41] [32] 0 1 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1771,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z1771,Z1771⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [9,33] [46] 0 1 (by decide)) u74 74),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3436,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z1106,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u72 72) u96 96),Z1106,Z1106⟩,⟨(R u70 Z1982 70),(zp true [21,55,61] [] 0 0 (by decide)),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2769,(zp false [23,27] [40] 1 0 (by decide)),Z2769,Z2769⟩,⟨Z3680,(zp false [23,30,57] [] 0 0 (by decide)),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z161,(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),Z161,Z161⟩,⟨(R u90 Z1337 90),(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R u90 Z2976 90),(zp false [3,17,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [14,37,61] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R (R Z2482 u110 110) u128 128),(zp false [3,27] [40] 1 0 (by decide)),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨(R u64 (R u63 Z3216 63) 64),(zp false [6,23,33] [] 0 0 (by decide)),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨Z982,(zp true [59,61] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1833,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨Z2648,(zp false [17,30] [46] 0 1 (by decide)),Z2648,Z2648⟩,⟨Z3501,(zp false [18,27,57] [] 0 0 (by decide)),Z3501,Z3501⟩⟩,⟨⟨Z1150,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),Z1150,Z1150⟩,⟨Z2038,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96),Z2038,Z2038⟩,⟨Z2787,(zp false [24,33] [40] 1 0 (by decide)),Z2787,Z2787⟩,⟨Z3735,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 53 5 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1173,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1173,Z1173⟩,⟨Z2062,(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),Z2062,Z2062⟩,⟨(R u64 Z2845 64),(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [14,21] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1397,(zp true [11,59,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2242,(zp true [35,41,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨bk107.2.2.1.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z599,(zp true [28,59] [32] 0 1 (by decide)),Z599,Z599⟩,⟨Z1610,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1610,Z1610⟩,⟨bk113.1.2.1.1.2.2,(zp false [6,23] [46] 0 1 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u64 Z3283 64),(R (R (zp false [9,29,30] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z1004,(R (R (zp true [7,19,26] [] 0 0 (by decide)) u72 72) u84 84),Z1004,Z1004⟩,⟨Z1879,(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),Z1879,Z1879⟩,⟨Z2681,(zp false [18,53] [40] 1 0 (by decide)),Z2681,Z2681⟩,⟨Z3575,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 62 2 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1218,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1218,Z1218⟩,⟨Z2083,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),Z2083,Z2083⟩,⟨Z2869,(zp false [30,57] [46] 0 1 (by decide)),Z2869,Z2869⟩⟩,⟨⟨Z323,(zp true [14,61] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1431,(zp true [14,21,59] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk107.2.1.2.2.1.2,(zp true [37,47,59] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z3102,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(zp true [35,38] [16] 1 0 (by decide)),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨(R u64 Z1643 64),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3392,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z1089 u87 87),(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨bk109.1.1.2.2.2.1,(zp true [21,37,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2748,(zp false [20,39] [40] 1 0 (by decide)),Z2748,Z2748⟩,⟨Z3639,(zp false [23,27,53] [] 0 0 (by decide)),Z3639,Z3639⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (zp true [7,35] [32] 0 1 (by decide)) u72 72),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1275 u26 26),(zp true [11,21,61] [] 0 0 (by decide)),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zp true [21,37] [32] 0 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1475,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1475,Z1475⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(zp true [55,59,61] [] 0 0 (by decide)),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩,⟨(R u64 Z3171 64),(zp false [3,39,54] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z906,(zp true [41,47] [32] 0 1 (by decide)),Z906,Z906⟩,⟨Z1780,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96),Z1780,Z1780⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [9,51] [46] 0 1 (by decide)) u74 74),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3463,(zp false [17,51,54] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z1122,(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),Z1122,Z1122⟩,⟨Z1996,(R (zp true [22,26,38] [] 0 0 (by decide)) u87 87),Z1996,Z1996⟩,⟨Z2774,(zp false [23,30] [46] 0 1 (by decide)),Z2774,Z2774⟩,⟨Z3688,(zp false [23,51,54] [] 0 0 (by decide)),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z166,(zp true [11,14] [32] 0 1 (by decide)),Z166,Z166⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨bk43.2.1.1.2.1.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2984,(zp false [3,18,27] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1572,(zp true [14,41,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,30] [46] 0 1 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [7,11,31] [] 0 0 (by decide)) u72 72) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1849,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1849,Z1849⟩,⟨Z2652,(zp false [17,54] [46] 0 1 (by decide)),Z2652,Z2652⟩,⟨Z3517,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩,⟨⟨Z1154,(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),Z1154,Z1154⟩,⟨Z2046,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z2046,Z2046⟩,⟨(R u63 Z2805 63),(zp false [24,54] [46] 0 1 (by decide)),(R u63 Z2805 63),(R u63 Z2805 63)⟩,⟨Z3759,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(m.conC 9 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1205,(R (zp true [7,47,61] [] 0 0 (by decide)) u72 72),Z1205,Z1205⟩,⟨Z2066,(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),Z2066,Z2066⟩,⟨(R u64 Z2849 64),(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(zp true [14,35] [16] 1 0 (by decide)),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1409,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨bk43.2.1.2.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3067,(zp false [3,23,53] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨Z611,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z611,Z611⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87) u96 96),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨bk49.1.2.1.2.2.2,(zp false [6,27] [46] 0 1 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3321,(zp false [17,18,23] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z1008,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),Z1008,Z1008⟩,⟨Z1883,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1883,Z1883⟩,⟨bk49.2.1.2.2.1,(zp false [18,57] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3585,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1222,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1222,Z1222⟩,⟨Z2092,(zp true [28,37,55] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z2876,(zp false [39,53] [46] 0 1 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1435 u26 26),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk45.1.2.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u96 96),(zp true [35,59] [32] 0 1 (by decide)),(R (R u80 (R Z828 u72 72) 80) u96 96),(R (R u80 (R Z828 u72 72) 80) u96 96)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [9,20] [40] 1 0 (by decide)) u74 74),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3399,(zp false [17,23,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z1094 u87 87),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1964,(zp true [21,38,61] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2757,(zp false [20,53] [40] 1 0 (by decide)),Z2757,Z2757⟩,⟨Z3654,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3654,Z3654⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u90 Z1281 90),(zp true [11,26,55] [] 0 0 (by decide)),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2176,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),Z2176,Z2176⟩,⟨Z2942,(R (R (zp false [3,9,29] [] 0 0 (by decide)) u74 74) u94 94),Z2942,Z2942⟩⟩,⟨⟨bk1.2.2.2.2.2.2,(zp true [21,47] [32] 0 1 (by decide)),bk1.2.2.2.2.2.2,bk1.2.2.2.2.2.2⟩,⟨Z1510,(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),Z1510,Z1510⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,17] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3176,(R (R (zp false [6,9,29] [] 0 0 (by decide)) u74 74) u94 94),Z3176,Z3176⟩⟩,⟨⟨(R u90 Z927 90),(zp true [47,55] [16] 1 0 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [17,18] [46] 0 1 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3488,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩,⟨⟨Z1128,(R (zp true [7,28,55] [] 0 0 (by decide)) u72 72),Z1128,Z1128⟩,⟨(R Z2018 u47 47),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2778,(zp false [23,53] [46] 0 1 (by decide)),Z2778,Z2778⟩,⟨Z3708,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zp true [11,37] [16] 1 0 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1360,(zp true [11,35,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk107.1.2.2.2.1.2,(R (zp true [31,55,61] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u90 Z2990 90),(zp false [3,18,51] [] 0 0 (by decide)),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [26,37] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u63 Z1581 63),(zp true [14,55,59] [] 0 0 (by decide)),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk113.1.1.1.2.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u64 (R u63 Z3270 63) 64),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩,⟨⟨Z992,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),Z992,Z992⟩,⟨Z1858,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1858,Z1858⟩,⟨Z2660,(zp false [18,24] [40] 1 0 (by decide)),Z2660,Z2660⟩,⟨Z3525,(zp false [18,30,39] [] 0 0 (by decide)),Z3525,Z3525⟩⟩,⟨⟨Z1158,(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),Z1158,Z1158⟩,⟨Z2050,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z2050,Z2050⟩,⟨Z2819,(R (zp false [27,29] [46] 0 1 (by decide)) u94 94),Z2819,Z2819⟩,⟨Z3764,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3764,Z3764⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 51 3 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1163,(R (zp true [7,37,61] [] 0 0 (by decide)) u72 72),Z1163,Z1163⟩,⟨Z2055,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z2055,Z2055⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [27,51] [40] 1 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z194,(zp true [11,47] [32] 0 1 (by decide)),Z194,Z194⟩,⟨Z1387,(zp true [11,38,61] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨bk107.1.2.2.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(zp false [3,20,33] [] 0 0 (by decide)),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1586,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u64 Z3276 64),(zp false [6,51,53] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨Z997,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),Z997,Z997⟩,⟨Z1867,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1867,Z1867⟩,⟨Z2671,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2671,Z2671⟩,⟨Z3547,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1211,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1211,Z1211⟩,⟨Z2074,(zp true [26,55,61] [] 0 0 (by decide)),Z2074,Z2074⟩,⟨(R u64 Z2855 64),(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z300,(zp true [14,41] [16] 1 0 (by decide)),Z300,Z300⟩,⟨Z1418,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk43.2.2.1.1.1,(zp true [37,38,55] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3092,(zp false [3,24,39] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u64 Z1629 64),(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,33] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3331,(zp false [17,18,54] [] 0 0 (by decide)),Z3331,Z3331⟩⟩,⟨⟨Z1056,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84),Z1056,Z1056⟩,⟨Z1888,(zp true [21,35,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.2.2.1.1,(zp false [20,27] [46] 0 1 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3614,(zp false [20,30,53] [] 0 0 (by decide)),Z3614,Z3614⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R Z2100 u72 72),(zp true [28,55,59] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2887 u128 128),(zp false [51,54] [46] 0 1 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z359,(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),Z359,Z359⟩,⟨Z1449,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1449,Z1449⟩,⟨bk45.2.1.1.2.2.2,(zp true [41,47,61] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [37,59] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1755,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [9,27] [40] 1 0 (by decide)) u74 74),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3432,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3432,Z3432⟩⟩,⟨⟨Z1100,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),Z1100,Z1100⟩,⟨(R Z1969 u6 6),(zp true [21,47,59] [] 0 0 (by decide)),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2763,(zp false [20,57] [46] 0 1 (by decide)),Z2763,Z2763⟩,⟨Z3674,(zp false [23,30,39] [] 0 0 (by decide)),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z158,(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),Z158,Z158⟩,⟨Z1293,(zp true [11,28,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R (R Z2204 u74 74) u110 110),(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨(R Z2972 u26 26),(zp false [3,17,27] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1521,(zp true [14,37,41] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨Z2435,(zp false [3,23] [40] 1 0 (by decide)),Z2435,Z2435⟩,⟨(R (R Z3209 u94 94) u110 110),(zp false [6,23,27] [] 0 0 (by decide)),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩,⟨⟨Z959,(zp true [47,61] [32] 0 1 (by decide)),Z959,Z959⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2642,(zp false [17,27] [46] 0 1 (by decide)),Z2642,Z2642⟩,⟨Z3496,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u70 Z1140 70),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u72 72) u96 96),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2026,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z2026,Z2026⟩,⟨Z2784,(zp false [24,27] [40] 1 0 (by decide)),Z2784,Z2784⟩,⟨Z3719,(R (zp false [27,29,54] [] 0 0 (by decide)) u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 53 1 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1167,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),Z1167,Z1167⟩,⟨Z2059,(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),Z2059,Z2059⟩,⟨(R u64 Z2842 64),(zp false [27,54] [46] 0 1 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u70 bk65.2.2.1.2.1.2 70),(zp true [11,59] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.2.1.2 70),(R u70 bk65.2.2.1.2.1.2 70)⟩,⟨Z1393,(zp true [11,47,61] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.1.2.1.2.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [3,20,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z587 u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u63 Z1590 63),(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk113.1.2.1.1.1,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u64 Z3280 64),(R (R (zp false [9,18,29] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z1001,(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),Z1001,Z1001⟩,⟨Z1875,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1875,Z1875⟩,⟨(R Z2678 u84 84),(zp false [18,39] [46] 0 1 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3557,(zp false [20,23,53] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 7 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1215,(zp true [11,14,61] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z2078,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z2078,Z2078⟩,⟨Z2859,(zp false [30,51] [46] 0 1 (by decide)),Z2859,Z2859⟩⟩,⟨⟨Z310,(zp true [14,55] [32] 0 1 (by decide)),Z310,Z310⟩,⟨Z1422,(zp true [14,21,38] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk107.2.1.2.1.1,(zp true [37,41,55] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3099 u128 128),(zp false [3,27,39] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1636,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1636,Z1636⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,53] [40] 1 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3357,(zp false [17,20,39] [] 0 0 (by decide)),Z3357,Z3357⟩⟩,⟨⟨Z1067,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),Z1067,Z1067⟩,⟨bk109.1.1.2.1.1,(zp true [21,35,61] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.2.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3633,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,31] [16] 1 0 (by decide)) u72 72) u96 96),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(zp true [11,21,47] [] 0 0 (by decide)),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2891 u128 128),(zp false [53,57] [46] 0 1 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(zp true [21,35] [16] 1 0 (by decide)),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨Z1468,(zp true [14,28,55] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp true [47,55,59] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 Z3160 64),(zp false [3,33,54] [] 0 0 (by decide)),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩,⟨⟨Z883,(zp true [38,47] [32] 0 1 (by decide)),Z883,Z883⟩,⟨Z1774,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z1774,Z1774⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [9,39] [40] 1 0 (by decide)) u74 74),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3439,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z1108,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1108,Z1108⟩,⟨(R u70 Z1985 70),(zp true [21,59,61] [] 0 0 (by decide)),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨Z2771,(zp false [23,27] [46] 0 1 (by decide)),Z2771,Z2771⟩,⟨Z3682,(zp false [23,33,39] [] 0 0 (by decide)),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z162,(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),Z162,Z162⟩,⟨(R u90 Z1342 90),(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2978,(zp false [3,17,53] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z512,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z512,Z512⟩,⟨(R Z1541 u26 26),(zp true [14,38,59] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,27] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R u64 (R u63 Z3220 63) 64),(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1837,(R (zp true [19,38,61] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨Z2649,(zp false [17,51] [46] 0 1 (by decide)),Z2649,Z2649⟩,⟨Z3505,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩,⟨⟨Z1151,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u72 72) u96 96),Z1151,Z1151⟩,⟨Z2041,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z2041,Z2041⟩,⟨(R u63 Z2795 63),(zp false [24,39] [40] 1 0 (by decide)),(R u63 Z2795 63),(R u63 Z2795 63)⟩,⟨Z3738,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 54 0 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1201,(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),Z1201,Z1201⟩,⟨Z2063,(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),Z2063,Z2063⟩,⟨Z2846,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1400,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1400,Z1400⟩,⟨bk43.2.1.2.1.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3052,(zp false [3,23,33] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u80 Z608 80),(zp true [28,61] [32] 0 1 (by decide)),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R (R Z1619 u87 87) u96 96),(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨bk113.1.1.1.1.1,(zp false [6,24] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u64 Z3284 64),(R (R (zp false [9,29,33] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z1005,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84),Z1005,Z1005⟩,⟨Z1880,(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),Z1880,Z1880⟩,⟨bk49.2.2.1.1.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3577,(zp false [20,27,53] [] 0 0 (by decide)),Z3577,Z3577⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 62 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1219,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1219,Z1219⟩,⟨Z2086,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),Z2086,Z2086⟩,⟨Z2870,(zp false [33,39] [46] 0 1 (by decide)),Z2870,Z2870⟩⟩,⟨⟨Z341,(R (zp true [19,21] [16] 1 0 (by decide)) u84 84),Z341,Z341⟩,⟨Z1432,(zp true [14,21,61] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk107.2.1.1.2.2.2,(zp true [37,47,61] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3103 u128 128),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(zp true [35,41] [32] 0 1 (by decide)),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R Z1646 u16 16),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3393,(zp false [17,23,30] [] 0 0 (by decide)),Z3393,Z3393⟩⟩,⟨⟨(R Z1090 u87 87),(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1939,(zp true [21,37,61] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2750,(zp false [20,39] [46] 0 1 (by decide)),Z2750,Z2750⟩,⟨Z3641,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3641,Z3641⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [7,37] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1276 u26 26),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2155,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.1,(zp false [3,6,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(zp true [21,38] [16] 1 0 (by decide)),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1503,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,6] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3172 64),(zp false [3,39,57] [] 0 0 (by decide)),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R Z907 u26 26),(zp true [41,55] [16] 1 0 (by decide)),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1781,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1781,Z1781⟩,⟨bk113.2.1.2.1.1,(R (zp false [9,53] [40] 1 0 (by decide)) u74 74),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3464,(zp false [18,20,23] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨(R u70 Z1124 70),(R (zp true [7,28,37] [] 0 0 (by decide)) u72 72),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z2006,(R (zp true [22,26,61] [] 0 0 (by decide)) u87 87),Z2006,Z2006⟩,⟨Z2775,(zp false [23,33] [40] 1 0 (by decide)),Z2775,Z2775⟩,⟨Z3691,(zp false [23,53,54] [] 0 0 (by decide)),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z167,(zp true [11,26] [32] 0 1 (by decide)),Z167,Z167⟩,⟨(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),(R (R u90 (R Z1356 u74 74) 90) u94 94),(R (R u90 (R Z1356 u74 74) 90) u94 94)⟩,⟨(R (R u43 Z2225 43) u47 47),(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u90 Z2985 90),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1575,(zp true [14,41,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,33] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u64 (R u63 Z3267 63) 64),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩,⟨⟨(R Z988 u87 87),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1850,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1850,Z1850⟩,⟨Z2653,(zp false [18,20] [40] 1 0 (by decide)),Z2653,Z2653⟩,⟨Z3519,(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z1155,(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),Z1155,Z1155⟩,⟨Z2047,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z2047,Z2047⟩,⟨(R u63 Z2807 63),(zp false [24,57] [40] 1 0 (by decide)),(R u63 Z2807 63),(R u63 Z2807 63)⟩,⟨Z3760,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 57 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1206,(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),Z1206,Z1206⟩,⟨Z2067,(zp true [26,41,55] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨Z2850,(R (zp false [29,51] [46] 0 1 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(zp true [14,35] [32] 0 1 (by decide)),(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1410,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1410,Z1410⟩,⟨bk43.2.1.2.2.2.1,(zp true [35,55,61] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3070 64),(zp false [3,23,54] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z615 u74 74),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R Z615 u74 74),(R Z615 u74 74)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3322,(zp false [17,18,27] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z1009,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z1009,Z1009⟩,⟨Z1884,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z1884,Z1884⟩,⟨bk113.2.2.1.2.1,(zp false [20,23] [40] 1 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3598,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.2.2 70),(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),(R u70 bk65.1.2.1.2.2.2 70),(R u70 bk65.1.2.1.2.2.2 70)⟩,⟨Z1223,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1223,Z1223⟩,⟨Z2096,(zp true [28,41,55] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z2878,(zp false [39,54] [46] 0 1 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1437 u26 26),(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk45.1.2.2.1.2.2,(zp true [38,47,59] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [35,61] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.1,(R (zp false [9,20] [46] 0 1 (by decide)) u74 74),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3412,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩,⟨⟨Z1095,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u87 87) u96 96),Z1095,Z1095⟩,⟨(R Z1965 u6 6),(zp true [21,41,47] [] 0 0 (by decide)),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2758,(zp false [20,53] [46] 0 1 (by decide)),Z2758,Z2758⟩,⟨Z3656,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u90 Z1283 90),(zp true [11,26,59] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2177,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),Z2177,Z2177⟩,⟨Z2946,(R (zp false [3,9,39] [] 0 0 (by decide)) u74 74),Z2946,Z2946⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [21,55] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1513 u77 77) u94 94),(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,18] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3189,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨(R Z932 u84 84),(zp true [47,55] [32] 0 1 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨bk43.1.1.2.2.1.2,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3489,(zp false [18,23,30] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨(R u70 Z1131 70),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z2020 u47 47),(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2780,(zp false [23,54] [40] 1 0 (by decide)),Z2780,Z2780⟩,⟨Z3710,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(zp true [11,37] [32] 0 1 (by decide)),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1362,(zp true [11,35,61] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.2.1.1.1.1,(R (zp true [31,59,61] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨(R u90 Z2991 90),(zp false [3,18,54] [] 0 0 (by decide)),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [26,55] [16] 1 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u63 Z1582 63),(zp true [14,55,61] [] 0 0 (by decide)),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩,⟨⟨Z993,(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72),Z993,Z993⟩,⟨Z1859,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1859,Z1859⟩,⟨Z2662,(zp false [18,24] [46] 0 1 (by decide)),Z2662,Z2662⟩,⟨Z3540,(zp false [18,30,53] [] 0 0 (by decide)),Z3540,Z3540⟩⟩,⟨⟨Z1159,(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),Z1159,Z1159⟩,⟨Z2051,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2051,Z2051⟩,⟨(R Z2834 u127 127),(zp false [27,30] [46] 0 1 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩,⟨Z3767,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3767,Z3767⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 51 4 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.2⟩,⟨Z1164,(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),Z1164,Z1164⟩,⟨Z2056,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2056,Z2056⟩,⟨(R (R Z2839 u87 87) u127 127),(zp false [27,51] [46] 0 1 (by decide)),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zp true [11,55] [16] 1 0 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1388,(zp true [11,41,59] [] 0 0 (by decide)),Z1388,Z1388⟩,⟨bk107.2.1.1.1.2.2,(zp true [35,37,59] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z565,(zp true [28,38] [16] 1 0 (by decide)),Z565,Z565⟩,⟨(R u63 Z1587 63),(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk113.1.1.2.2.1,(R (zp false [6,9] [40] 1 0 (by decide)) u74 74),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u64 Z3277 64),(zp false [6,51,54] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z998,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z998,Z998⟩,⟨Z1869,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1869,Z1869⟩,⟨Z2675,(zp false [18,30] [46] 0 1 (by decide)),Z2675,Z2675⟩,⟨Z3551,(zp false [20,23,30] [] 0 0 (by decide)),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(m.conC 8 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1212,(zp true [11,14,35] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨Z2075,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z2075,Z2075⟩,⟨Z2856,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2856,Z2856⟩⟩,⟨⟨Z302,(zp true [14,41] [32] 0 1 (by decide)),Z302,Z302⟩,⟨Z1419,(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),Z1419,Z1419⟩,⟨bk107.2.1.2.1.2.2,(zp true [37,38,59] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3093,(zp false [3,24,51] [] 0 0 (by decide)),Z3093,Z3093⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1630,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),Z1630,Z1630⟩,⟨bk49.1.2.2.1.2.1,(zp false [6,39] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3339,(zp false [17,20,23] [] 0 0 (by decide)),Z3339,Z3339⟩⟩,⟨⟨Z1063,(R (R (zp true [7,21,22] [] 0 0 (by decide)) u72 72) u87 87),Z1063,Z1063⟩,⟨Z1889,(zp true [21,35,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3618,(zp false [20,33,39] [] 0 0 (by decide)),Z3618,Z3618⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R (R Z1249 u84 84) u87 87) u96 96),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96),(R (R (R Z1249 u84 84) u87 87) u96 96)⟩,⟨(R Z2101 u72 72),(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R Z2888 u128 128),(zp false [51,57] [40] 1 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z360,(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),Z360,Z360⟩,⟨(R u90 Z1455 90),(zp true [14,26,55] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R (R u45 Z2312 45) u47 47),(zp true [41,55,59] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨bk109.2.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [37,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1756,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1756,Z1756⟩,⟨bk49.2.1.2.1.2.2,(R (R (zp false [9,29] [40] 1 0 (by decide)) u74 74) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3433,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1102,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z1102,Z1102⟩,⟨(R u70 Z1979 70),(zp true [21,47,61] [] 0 0 (by decide)),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2764,(zp false [23,24] [40] 1 0 (by decide)),Z2764,Z2764⟩,⟨Z3675,(zp false [23,30,53] [] 0 0 (by decide)),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z159,(R (zp true [7,55] [32] 0 0 (by decide)) u72 72),Z159,Z159⟩,⟨Z1306,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1306,Z1306⟩,⟨(R (R Z2206 u74 74) u110 110),(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2973,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),Z2973,Z2973⟩⟩,⟨⟨(R Z483 u26 26),(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1523,(zp true [14,37,55] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R (R Z2457 u16 16) u47 47),(zp false [3,23] [46] 0 1 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R (R Z3210 u94 94) u110 110) u128 128),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R (R (R Z3210 u94 94) u110 110) u128 128),(R (R (R Z3210 u94 94) u110 110) u128 128)⟩⟩,⟨⟨Z960,(zp true [55,59] [32] 0 1 (by decide)),Z960,Z960⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2645,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2645,Z2645⟩,⟨Z3498,(zp false [18,27,30] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨(R Z1143 u94 94),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u72 72) u96 96),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2032,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),Z2032,Z2032⟩,⟨Z2785,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2785,Z2785⟩,⟨Z3724,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 53 2 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1168,(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),Z1168,Z1168⟩,⟨Z2060,(zp true [26,28,55] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨Z2843,(zp false [27,57] [40] 1 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u70 bk65.2.2.1.1.2.2 70),(zp true [11,61] [32] 0 1 (by decide)),(R u70 bk65.2.2.1.1.2.2 70),(R u70 bk65.2.2.1.1.2.2 70)⟩,⟨Z1394,(zp true [11,55,59] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.2.1.1.2.1.2,(zp true [35,38,59] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [3,23,27] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R Z590 u16 16),(zp true [28,55] [16] 1 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u63 Z1591 63),(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨bk113.1.1.2.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u64 Z3281 64),(R (R (zp false [9,23,29] [] 0 0 (by decide)) u74 74) u94 94),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z1002,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u84 84),Z1002,Z1002⟩,⟨Z1876,(zp true [21,28,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨(R Z2679 u84 84),(zp false [18,51] [40] 1 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3572,(zp false [20,23,54] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 62 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1216,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1216,Z1216⟩,⟨Z2080,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z2080,Z2080⟩,⟨(R u64 Z2860 64),(zp false [30,53] [46] 0 1 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨Z320,(zp true [14,59] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1423,(zp true [14,21,41] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk107.2.1.2.2.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3100 u128 128),(zp false [3,27,51] [] 0 0 (by decide)),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u64 Z1638 64),(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk113.1.2.2.1.1,(zp false [6,53] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3382,(zp false [17,20,51] [] 0 0 (by decide)),Z3382,Z3382⟩⟩,⟨⟨Z1076,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1076,Z1076⟩,⟨bk109.1.1.2.2.1,(zp true [21,37,47] [] 0 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2731,(zp false [20,33] [40] 1 0 (by decide)),Z2731,Z2731⟩,⟨Z3635,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3635,Z3635⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zp true [7,31] [32] 0 0 (by decide)) u72 72) u96 96),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(zp true [11,21,55] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2892 u128 128),(zp false [3,6,20] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),(zp true [21,35] [32] 0 1 (by decide)),(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1471,(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(zp true [47,55,61] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u64 Z3162 64),(zp false [3,39,51] [] 0 0 (by decide)),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z904 u26 26),(zp true [38,59] [32] 0 1 (by decide)),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1778,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z1778,Z1778⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [9,39] [46] 0 1 (by decide)) u74 74),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3460,(zp false [17,30,53] [] 0 0 (by decide)),Z3460,Z3460⟩⟩,⟨⟨Z1110,(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),Z1110,Z1110⟩,⟨(R u70 Z1988 70),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2772,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2772,Z2772⟩,⟨Z3683,(zp false [23,39,51] [] 0 0 (by decide)),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z164,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72),Z164,Z164⟩,⟨(R u90 Z1348 90),(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u90 Z2979 90),(zp false [3,17,54] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [14,38,61] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u63 (R Z3237 u47 47) 63),(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1838,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1838,Z1838⟩,⟨Z2650,(zp false [17,53] [40] 1 0 (by decide)),Z2650,Z2650⟩,⟨Z3506,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩,⟨⟨Z1152,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z1152,Z1152⟩,⟨Z2043,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z2043,Z2043⟩,⟨(R u63 Z2796 63),(zp false [24,51] [40] 1 0 (by decide)),(R u63 Z2796 63),(R u63 Z2796 63)⟩,⟨Z3756,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 3 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1203,(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),Z1203,Z1203⟩,⟨Z2064,(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),Z2064,Z2064⟩,⟨Z2847,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1403,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1403,Z1403⟩,⟨bk43.2.1.2.1.2.1,(zp true [35,47,59] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3063 64),(zp false [3,23,39] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z609 80),(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u113 Z2521 113),(zp false [6,24] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3317,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u74 74) u94 94),Z3317,Z3317⟩⟩,⟨⟨Z1006,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84) u96 96),Z1006,Z1006⟩,⟨Z1881,(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),Z1881,Z1881⟩,⟨bk49.2.1.2.2.2.2,(zp false [18,54] [46] 0 1 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3578,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.1.2.1.2 70),(zb 62 4 (by decide)),(R u70 bk65.1.2.1.2.1.2 70),(R u70 bk65.1.2.1.2.1.2 70)⟩,⟨Z1220,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1220,Z1220⟩,⟨Z2087,(zp true [28,35,47] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨Z2872,(zp false [33,53] [40] 1 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z344,(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),Z344,Z344⟩,⟨Z1433,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R Z3104 u128 128),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u80 Z810 80),(zp true [35,47] [32] 0 1 (by decide)),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [19,26,61] [] 0 0 (by decide)) u84 84),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [9,18] [40] 1 0 (by decide)) u74 74),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3394,(zp false [17,23,39] [] 0 0 (by decide)),Z3394,Z3394⟩⟩,⟨⟨(R Z1091 u87 87),(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1943,(zp true [21,38,55] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2754,(zp false [20,51] [40] 1 0 (by decide)),Z2754,Z2754⟩,⟨Z3652,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3652,Z3652⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1278 u26 26),(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2174,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),Z2174,Z2174⟩,⟨bk113.2.2.2.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z406,(zp true [21,38] [32] 0 1 (by decide)),Z406,Z406⟩,⟨Z1505,(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk45.2.2.1.1.1,(R (zp false [3,9] [40] 1 0 (by decide)) u74 74),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 Z3173 64),(zp false [3,51,54] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z908 u26 26),(zp true [41,55] [32] 0 1 (by decide)),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1782,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [9,53] [46] 0 1 (by decide)) u74 74),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3465,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1125,(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),Z1125,Z1125⟩,⟨Z2012,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z2012,Z2012⟩,⟨Z2776,(zp false [23,51] [46] 0 1 (by decide)),Z2776,Z2776⟩,⟨Z3694,(zp false [23,53,57] [] 0 0 (by decide)),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z176,(zp true [11,28] [32] 0 1 (by decide)),Z176,Z176⟩,⟨(R (R u90 (R Z1358 u74 74) 90) u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R (R u90 (R Z1358 u74 74) 90) u94 94),(R (R u90 (R Z1358 u74 74) 90) u94 94)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u90 Z2987 90),(zp false [3,18,33] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u63 Z1576 63),(zp true [14,47,55] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨(R u64 (R u63 Z3268 63) 64),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩,⟨⟨Z990,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z990,Z990⟩,⟨Z1853,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1853,Z1853⟩,⟨Z2654,(zp false [18,20] [46] 0 1 (by decide)),Z2654,Z2654⟩,⟨Z3521,(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),Z3521,Z3521⟩⟩,⟨⟨Z1156,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),Z1156,Z1156⟩,⟨Z2048,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z2048,Z2048⟩,⟨Z2810,(R (zp false [27,29] [40] 0 0 (by decide)) u94 94),Z2810,Z2810⟩,⟨Z3761,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 57 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1207,(R (zp true [7,55,61] [] 0 0 (by decide)) u72 72),Z1207,Z1207⟩,⟨Z2068,(zp true [26,47,55] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨(R u64 Z2851 64),(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(zp true [14,37] [16] 1 0 (by decide)),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1411,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨bk43.2.1.2.2.1.2,(zp true [35,59,61] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3080,(zp false [3,23,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u84 84) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3325,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1010,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),Z1010,Z1010⟩,⟨Z1885,(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),Z1885,Z1885⟩,⟨bk113.2.2.1.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3601,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u70 bk65.1.2.2.1.1 70),(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),(R u70 bk65.1.2.2.1.1 70),(R u70 bk65.1.2.2.1.1 70)⟩,⟨Z1224,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1224,Z1224⟩,⟨(R Z2097 u72 72),(zp true [28,47,55] [] 0 0 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2879,(zp false [39,57] [40] 1 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1439 u26 26),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk45.1.2.2.1.1,(zp true [38,55,59] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.1.2.1,(zp false [3,30,33] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [37,38] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1731,(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),Z1731,Z1731⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [9,23] [40] 1 0 (by decide)) u74 74),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3415,(zp false [17,27,51] [] 0 0 (by decide)),Z3415,Z3415⟩⟩,⟨⟨Z1096,(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87),Z1096,Z1096⟩,⟨(R Z1966 u6 6),(zp true [21,41,59] [] 0 0 (by decide)),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2759,(zp false [20,54] [40] 1 0 (by decide)),Z2759,Z2759⟩,⟨Z3660,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z139,(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),Z139,Z139⟩,⟨(R u90 Z1284 90),(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2178,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Z2178,Z2178⟩,⟨Z2958,(zp false [3,17,18] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),(zp true [21,55] [32] 0 1 (by decide)),(R (R Z455 u74 74) u77 77),(R (R Z455 u74 74) u77 77)⟩,⟨(R (R Z1515 u77 77) u94 94),(zp true [14,35,55] [] 0 0 (by decide)),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,18] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨(R (R Z3205 u110 110) u128 128),(zp false [6,18,27] [] 0 0 (by decide)),(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨Z941,(zp true [47,59] [16] 1 0 (by decide)),Z941,Z941⟩,⟨bk43.1.1.2.2.1.1,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3491,(zp false [18,23,39] [] 0 0 (by decide)),Z3491,Z3491⟩⟩,⟨⟨(R u70 Z1133 70),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z2021 u47 47),(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2781,(zp false [23,54] [46] 0 1 (by decide)),Z2781,Z2781⟩,⟨Z3712,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zp true [11,38] [16] 1 0 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1365,(zp true [11,37,59] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u90 Z2992 90),(zp false [3,20,23] [] 0 0 (by decide)),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [26,55] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1583,(zp true [14,59,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u64 (R u63 Z3272 63) 64),(zp false [6,30,54] [] 0 0 (by decide)),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩,⟨⟨Z994,(R (R (zp true [7,14,19] [] 0 0 (by decide)) u72 72) u84 84),Z994,Z994⟩,⟨Z1862,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1862,Z1862⟩,⟨Z2665,(zp false [18,27] [40] 1 0 (by decide)),Z2665,Z2665⟩,⟨Z3543,(zp false [18,39,51] [] 0 0 (by decide)),Z3543,Z3543⟩⟩,⟨⟨Z1160,(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),Z1160,Z1160⟩,⟨Z2052,(R (zp true [22,41,61] [] 0 0 (by decide)) u87 87),Z2052,Z2052⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [27,33] [40] 1 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩,⟨Z3793,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3793,Z3793⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
