import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s12275 : Store4 := (node (node (node (node (node (lf 1106053) (lf 4362575929) (lf 3375405) (lf 6494019600652427411464)) (node (lf 3691241495) (lf 6510223433) (lf 13087719478) (lf 792724797909237798)) (node (lf 102815948431499) (lf 7047274535) (lf 95669054717996) (lf 1062977062656868412)) (node (lf 16443138213) (lf 70926621122617) (lf 1015904) (lf 16443138213))) (node (node (lf 1122437) (lf 97926681079912863791333380) (lf 3490125) (lf 6494019603950962294798)) (node (lf 14496768150) (lf 2023575) (lf 16644333688) (lf 1062942977796014122)) (node (lf 11068532859376786292772) (lf 1941613) (lf 11677630510) (lf 11068532859376786292772)) (node (lf 66524816023607) (lf 14020102025499227619436) (lf 83571340443672) (lf 66524816023607))) (node (node (lf 1188989884648439812) (lf 128106595131529) (lf 3309923) (lf 129749620293652)) (node (lf 319523) (lf 12765696389844098957338) (lf 107215269642304) (lf 9445831937515448074282)) (node (lf 26941189316623) (lf 7449976937) (lf 12483035194) (lf 26941189316623)) (node (lf 69823350956091) (lf 8658083937) (lf 1116988373153349678) (lf 69823350956091))) (node (node (lf 96217938911371) (lf 100949364644899552838074382) (lf 3359103) (lf 90163980468260)) (node (lf 11879637157) (lf 1925315) (lf 10201333784) (lf 104457765879864)) (node (lf 8781442908838841073806) (lf 13577380159482921353264) (lf 13422805064) (lf 8781442908838841073806)) (node (lf 106115691405471) (lf 3252619) (lf 1116998269026631744) (lf 106115691405471)))) (node (node (node (lf 1138823) (lf 141300197744817) (lf 3424567) (lf 9445498652451324379144)) (node (lf 12282175639) (lf 696403) (lf 12885450816) (lf 1153012772662378534)) (node (lf 8633913991695749628042) (lf 1908841) (lf 109962706092076) (lf 1153051255569743932)) (node (lf 1499191) (lf 113643749955258445950812216) (lf 1032316) (lf 1499191))) (node (node (lf 13221798021) (lf 1630279) (lf 3359063) (lf 8707655914397899292686)) (node (lf 1302559) (lf 8120901717) (lf 1015875) (lf 882798990016872490)) (node (lf 130304007577771) (lf 7315497005) (lf 11677974574) (lf 130304007577771)) (node (lf 94905178124558541550600218) (lf 115457138711704186634616894) (lf 864777996316704798) (lf 94905178124558541550600218))) (node (node (lf 13490135177) (lf 8560262138234951729288) (lf 3482023) (lf 747687702123823140)) (node (lf 1368227) (lf 778271) (lf 13087244384) (lf 855780690384879664)) (node (lf 97318524510375) (lf 8657952873) (lf 12885524544) (lf 97318524510375)) (node (lf 34638576148527) (lf 70926889590881) (lf 100063880249398) (lf 34638576148527))) (node (node (lf 113810124955783) (lf 114363102445710) (lf 3473791) (lf 936838887815741476)) (node (lf 15637815463) (lf 7047258181) (lf 94568603549726) (lf 140746078781496)) (node (lf 4362477615) (lf 68727597867093) (lf 16643981388) (lf 4362477615)) (node (lf 105015911309487) (lf 3473695) (lf 136347764326484) (lf 105015911309487)))) (node (node (node (lf 1597579) (lf 140750441922736) (lf 3350935) (lf 1062924286098341896)) (node (lf 12282224791) (lf 729159) (lf 13825065027) (lf 7674638261661448142890)) (node (lf 59926672416811) (lf 16712016103) (lf 11543511084) (lf 9445795929609149972560)) (node (lf 93696104730988573316399126) (lf 1153058410315284696) (lf 837753100017549336) (lf 93696104730988573316399126))) (node (node (lf 4764852231) (lf 15503794375) (lf 3318163) (lf 8707800029585975410702)) (node (lf 12751986838) (lf 6510288921) (lf 1597566) (lf 1153014971685634090)) (node (lf 130304007577765) (lf 15906717868) (lf 12214501430) (lf 130304007577765)) (node (lf 12550815914) (lf 2105473) (lf 927828391100006430) (lf 12550815914))) (node (node (lf 1400971) (lf 5167996939) (lf 3449251) (lf 7010528450110397169700)) (node (lf 10773348923200854310916) (lf 1892581) (lf 94568200896536) (lf 1062946276330930224)) (node (lf 97318524477583) (lf 8657936489) (lf 136352327729216) (lf 97318524477583)) (node (lf 69823216705583) (lf 70926889394241) (lf 864793389479493690) (lf 69823216705583))) (node (node (lf 927837190347636870) (lf 1712209) (lf 13087473688) (lf 8707718976887310499876)) (node (lf 15637815433) (lf 6778560549) (lf 105563719991326) (lf 1062953972912341052)) (node (lf 12953460909) (lf 2023543) (lf 136353267253326) (lf 12953460909)) (node (lf 864796144299327662) (lf 3309861) (lf 140746078969916) (lf 864796144299327662)))) (node (node (node (lf 4630585349) (lf 614467) (lf 3342661) (lf 6272631653468280750094)) (node (lf 3825410069) (lf 1777863) (lf 786467) (lf 9002803834970951778346)) (node (lf 33538393350181) (lf 7181262891) (lf 100067235512366) (lf 33538393350181)) (node (lf 1107989974220161174) (lf 8523849851) (lf 83569326850072) (lf 1107989974220161174))) (node (node (lf 11208302727) (lf 57729259970569) (lf 3473761) (lf 1153014971685486612)) (node (lf 6509813785) (lf 14564270233) (lf 107215269298240) (lf 8707908131370195288106)) (node (lf 1433647) (lf 8523735087) (lf 12214845494) (lf 1433647)) (node (lf 68723839311917) (lf 70927023841345) (lf 94564443062316) (lf 68723839311917))) (node (node (lf 11543855236) (lf 1495254455284244548) (lf 3375485) (lf 9445498667844487168036)) (node (lf 1368103) (lf 1925351) (lf 105563317338136) (lf 8707800048277673082928)) (node (lf 105015105904783) (lf 7315529777) (lf 13422461000) (lf 105015105904783)) (node (lf 69823216672799) (lf 8657838145) (lf 102263038115898) (lf 69823216672799))) (node (node (lf 11946606739) (lf 6510223439) (lf 11677491246) (lf 9445795905419894161444)) (node (lf 1400875) (lf 16443613413) (lf 10603986974) (lf 1044949469739221052)) (node (lf 12550856883) (lf 16712130791) (lf 16643981396) (lf 12550856883)) (node (lf 1581121) (lf 3227943) (lf 1062924286098046984) (lf 1581121))))) (node (node (node (node (lf 1138821) (lf 4362575921) (lf 3506477) (lf 765686707202113544)) (node (lf 10268893331) (lf 14027440328) (lf 12482797626) (lf 8707655927592038826022)) (node (lf 6862972516324592599178) (lf 7449927719) (lf 100067101294636) (lf 1099005860212703292)) (node (lf 1458340) (lf 66528306077753) (lf 1032288) (lf 1458340))) (node (node (lf 13221568645) (lf 97926681115941660810297348) (lf 3359055) (lf 765690006005432334)) (node (lf 118757524684936) (lf 135254427353238) (lf 16643981379) (lf 1098971775351849002)) (node (lf 11068532865974057410602) (lf 8389501029) (lf 11677728814) (lf 11068532865974057410602)) (node (lf 66524279136281) (lf 14020102025499227619388) (lf 783713203023888414) (lf 66524279136281))) (node (node (lf 110511187370119) (lf 128107132035209) (lf 3178857) (lf 107756703416340)) (node (lf 352291) (lf 794719) (lf 136352529055820) (lf 96761050234928)) (node (lf 61026184060967) (lf 8657952877) (lf 12483264570) (lf 61026184060967)) (node (lf 69823350956087) (lf 8658083905) (lf 95665968119854) (lf 69823350956087))) (node (node (lf 113810124955787) (lf 114912858267791) (lf 3383707) (lf 1062939679261130788)) (node (lf 11208532105) (lf 1990851) (lf 136349643374616) (lf 127550328635448)) (node (lf 8781505959783715618958) (lf 16443662515) (lf 13825065036) (lf 8781505959783715618958)) (node (lf 106115691372719) (lf 3178761) (lf 1116998269160849472) (lf 106115691372719)))) (node (node (node (lf 1204359) (lf 12953567408) (lf 3359035) (lf 792708305234821128)) (node (lf 10671546515) (lf 680003) (lf 13087801408) (lf 6567833617236861780010)) (node (lf 1417261) (lf 8121032807) (lf 11543347244) (lf 1153052355081388092)) (node (lf 31339772796967) (lf 113643749955258445145505848) (lf 711652310450946072) (lf 31339772796967))) (node (node (lf 1006706695) (lf 5302198343) (lf 3424599) (lf 1044913185855340558)) (node (lf 4228112399) (lf 5973385241) (lf 1597564) (lf 936842186350624810)) (node (lf 11611234469) (lf 68726792233005) (lf 102266795671606) (lf 11611234469)) (node (lf 105015911276715) (lf 115457138711704186097745982) (lf 900806793335734302) (lf 105015911276715))) (node (node (lf 2885804043) (lf 8560262142083443753096) (lf 3375481) (lf 6494019616045590200356)) (node (lf 1400995) (lf 12987084341976450662480) (lf 136352529105016) (lf 882802288551755824)) (node (lf 105015240155307) (lf 7449944113) (lf 113262583201856) (lf 105015240155307)) (node (lf 34638576148511) (lf 70926889590849) (lf 100064014532662) (lf 34638576148511))) (node (node (lf 113811198697607) (lf 130855844044942) (lf 3506559) (lf 1044925280483246116)) (node (lf 11879620745) (lf 7047258149) (lf 95668115193886) (lf 1062977062656868408)) (node (lf 11879702701) (lf 68727329300565) (lf 1015884) (lf 11879702701)) (node (lf 105015911309471) (lf 3490079) (lf 136347764326496) (lf 105015911309471)))) (node (node (node (lf 1597587) (lf 17181450416) (lf 3375425) (lf 1062924286098374664)) (node (lf 12282159239) (lf 974937) (lf 13826023502) (lf 8560081977201117233194)) (node (lf 33538124898341) (lf 16712016073) (lf 136350985551916) (lf 9003074085033454960744)) (node (lf 105015642841255) (lf 1121531563521933528) (lf 837753102030815256) (lf 105015642841255))) (node (node (lf 4765048839) (lf 15503843527) (lf 3375457) (lf 90163980304404)) (node (lf 12751986830) (lf 8120901705) (lf 107213927055404) (lf 8707718980185845383210)) (node (lf 15906250925) (lf 15906668716) (lf 12214599734) (lf 15906250925)) (node (lf 35738222026797) (lf 70927023841401) (lf 1116979577060327454) (lf 35738222026797))) (node (node (lf 11476787339) (lf 59928820162629) (lf 3506553) (lf 7674611236765148987428)) (node (lf 1315106069256880132) (lf 1925349) (lf 95667712540696) (lf 1098975073886765104)) (node (lf 131403519221927) (lf 7315726417) (lf 12885917760) (lf 131403519221927)) (node (lf 69823216705567) (lf 8658034785) (lf 1116994970223116346) (lf 69823216705567))) (node (node (lf 927837191354310794) (lf 53331750412365) (lf 10940039198) (lf 8707800041680603316260)) (node (lf 127555161342116) (lf 15906709733) (lf 10603823134) (lf 1153025966801928252)) (node (lf 105564995961004) (lf 8523817079) (lf 13825441870) (lf 105564995961004)) (node (lf 864796144299327646) (lf 3326245) (lf 140746079068220) (lf 864796144299327646)))) (node (node (node (lf 2483200005) (lf 1614019) (lf 3293511) (lf 738668408241160206)) (node (lf 3825410057) (lf 2023641) (lf 1335392) (lf 9445525692740786323498)) (node (lf 59926672416805) (lf 16040960235) (lf 102266258800686) (lf 59926672416805)) (node (lf 1107986125593821334) (lf 8389615675) (lf 1116976278525444120) (lf 1107986125593821334))) (node (node (lf 10134610055) (lf 128107132035271) (lf 3490145) (lf 96761050169364)) (node (lf 6510092319) (lf 16711884953) (lf 107215269396544) (lf 9003056036550084984874)) (node (lf 26941189349415) (lf 7449731119) (lf 105565599039546) (lf 26941189349415)) (node (lf 1564735) (lf 8658083961) (lf 819750796135940142) (lf 1564735))) (node (node (lf 1171471) (lf 1695823) (lf 3391869) (lf 792723698397610020)) (node (lf 10847144907794593103878) (lf 1990887) (lf 10201169944) (lf 8707908134668730171440)) (node (lf 131404458746027) (lf 8657903697) (lf 13422559304) (lf 131404458746027)) (node (lf 69823216607263) (lf 2105592) (lf 1116998268757999680) (lf 69823216607263))) (node (node (lf 1237015) (lf 53331750395977) (lf 13087653934) (lf 6494019617145101828134)) (node (lf 32438747504683) (lf 16443547845) (lf 136350046027806) (lf 1062963868517138492)) (node (lf 12282388627) (lf 16712130743) (lf 1015892) (lf 12282388627)) (node (lf 4362592317) (lf 3326247) (lf 6272631650169745866760) (lf 4362592317))))) (node (node (node (node (lf 1204357) (lf 4362543153) (lf 3522861) (lf 765686707470549000)) (node (lf 10671562903) (lf 1712334) (lf 13087752250) (lf 1044926379994873894)) (node (lf 8633913991695816810658) (lf 6912794663) (lf 102266124582956) (lf 1153049056546455612)) (node (lf 1999026) (lf 70926621024313) (lf 16644014200) (lf 1999026))) (node (node (lf 1351813) (lf 1026930679425286276) (lf 3457359) (lf 8707628892800135020558)) (node (lf 14496768136) (lf 1777753) (lf 16644595832) (lf 1153014971685601322)) (node (lf 11068532865974057410596) (lf 8389501005) (lf 136351119769646) (lf 11068532865974057410596)) (node (lf 66524816023577) (lf 14020102025499227553852) (lf 819742000042917918) (lf 66524816023577))) (node (node (lf 10268778629) (lf 8560262142083443769540) (lf 3211625) (lf 129749620326420)) (node (lf 417827) (lf 778319) (lf 13087260748) (lf 855780690384846896)) (node (lf 25841409253391) (lf 7449976913) (lf 12483280954) (lf 25841409253391)) (node (lf 69823350956079) (lf 70927023611969) (lf 1116988373556199470) (lf 69823350956079))) (node (node (lf 113811198697611) (lf 131405666967695) (lf 3408255) (lf 855774093315112996)) (node (lf 15637733541) (lf 1597603) (lf 10201563160) (lf 129749620326456)) (node (lf 1450033) (lf 2007157) (lf 688204) (lf 1450033)) (node (lf 106115691372703) (lf 3293449) (lf 105561572999232) (lf 106115691372703)))) (node (node (node (lf 1597575) (lf 140750441922736) (lf 3391803) (lf 8707655911099364409352)) (node (lf 12282159251) (lf 64327135043605) (lf 622659) (lf 792726996664057898)) (node (lf 26941055131685) (lf 13282196222757368004680) (lf 113261241024556) (lf 1153055653616320572)) (node (lf 93696104730989123407855638) (lf 141303956283625) (lf 783709904489005080) (lf 93696104730989123407855638))) (node (node (lf 2617319431) (lf 98531217785703672605851654) (lf 3391835) (lf 1062927584633257998)) (node (lf 86441664369572064459407374) (lf 6510288969) (lf 1335422) (lf 1044928579018129450)) (node (lf 15906218155) (lf 15906717924) (lf 105565330604086) (lf 15906218155)) (node (lf 104466155454634) (lf 115457138711701987074490430) (lf 86867861667870) (lf 104466155454634))) (node (node (lf 5033287691) (lf 5302231115) (lf 3408249) (lf 765702100364902436)) (node (lf 1466531) (lf 876647) (lf 13087260796) (lf 936845484885508144)) (node (lf 97318524510351) (lf 8657952849) (lf 12885590080) (lf 97318524510351)) (node (lf 69823216705591) (lf 8658067553) (lf 1116992771199860790) (lf 69823216705591))) (node (node (lf 113811198828687) (lf 1071971074416623758) (lf 10939990040) (lf 1062939679261163556)) (node (lf 15637815461) (lf 7315693637) (lf 100066161770526) (lf 1099008059235991608)) (node (lf 106114751783085) (lf 16712114419) (lf 1032268) (lf 106114751783085)) (node (lf 105015911243935) (lf 3178789) (lf 136347898544224) (lf 105015911243935)))) (node (node (node (lf 7158066364012550996100) (lf 565315) (lf 3547567) (lf 1152996279987961864)) (node (lf 1253401) (lf 974919) (lf 1335380) (lf 8707655929791062081578)) (node (lf 59926403964965) (lf 7315742763) (lf 11543740460) (lf 9445795942803289505896)) (node (lf 855784546461073558) (lf 1153058410315186392) (lf 83569326784536) (lf 855784546461073558))) (node (node (lf 9597689991) (lf 1646665) (lf 3408225) (lf 93462246801428)) (node (lf 104464276177038) (lf 8120901657) (lf 107214866972730) (lf 9445615764733333897258)) (node (lf 15906218149) (lf 1957999) (lf 136351656640566) (lf 15906218149)) (node (lf 68723839311931) (lf 8658083965) (lf 86869740879902) (lf 68723839311931))) (node (node (lf 1417355) (lf 1495239061920104516) (lf 3187075) (lf 8560054952304818077732)) (node (lf 1417381) (lf 1990885) (lf 100065759117336) (lf 1153018270220517424)) (node (lf 105015105904807) (lf 7315726385) (lf 12885934144) (lf 105015105904807)) (node (lf 34638307647519) (lf 8658034753) (lf 102262903668794) (lf 34638307647519))) (node (node (lf 927837191354310790) (lf 5436465229) (lf 10603749406) (lf 9445669804630327558180)) (node (lf 127554490237064) (lf 16443580645) (lf 113260301500446) (lf 1062957271447273532)) (node (lf 1466419) (lf 8121147447) (lf 13825458254) (lf 1466419)) (node (lf 864796144299262110) (lf 3162407) (lf 765686706262409224) (lf 864796144299262110)))) (node (node (node (lf 4630683653) (lf 1630403) (lf 3342663) (lf 8707601871202370748430)) (node (lf 10268885128) (lf 1777815) (lf 786499) (lf 93462515351594)) (node (lf 59927477755949) (lf 15906726059) (lf 105564793733166) (lf 59927477755949)) (node (lf 1107989974220062870) (lf 8523833403) (lf 83571205996568) (lf 1107989974220062870))) (node (node (lf 13355835527) (lf 128107132035269) (lf 3514795) (lf 1062946276330831892)) (node (lf 6510092313) (lf 1007691) (lf 1116999922857476160) (lf 9445777894319919530026)) (node (lf 26941189349391) (lf 69826438094895) (lf 12482871354) (lf 26941189349391)) (node (lf 35738356244527) (lf 70927023808609) (lf 837765194645454894) (lf 35738356244527))) (node (node (lf 43433863667727) (lf 100949364644900102929465414) (lf 3416479) (lf 8707655926492527198244)) (node (lf 12282355879) (lf 1892547) (lf 113259898847256) (lf 9003074054247129382960)) (node (lf 131404458746023) (lf 7047094321) (lf 136352864600136) (lf 131404458746023)) (node (lf 106115691405495) (lf 2105536) (lf 105561438552128) (lf 106115691405495))) (node (node (lf 2080579607) (lf 5436448841) (lf 12215148598) (lf 765703200144965670)) (node (lf 90068884478223274941366282) (lf 15369543845) (lf 10604216350) (lf 1071971067906097212)) (node (lf 12550824083) (lf 2039929) (lf 1032276) (lf 12550824083)) (node (lf 4362592313) (lf 3162411) (lf 738665109706276872) (lf 4362592313))))) (node (node (node (node (lf 1597573) (lf 96718788228421268288241712) (lf 3309875) (lf 8707628889501600137224)) (node (lf 10268893319) (lf 1712328) (lf 12886237248) (lf 1062940778772791334)) (node (lf 8633859947400709554314) (lf 16040911015) (lf 105564659515436) (lf 1071986461069115452)) (node (lf 1999012) (lf 113643749955258445950943320) (lf 16644030584) (lf 1999012))) (node (node (lf 1613957) (lf 125357547602052) (lf 3391829) (lf 792711603769704462)) (node (lf 3959676955) (lf 6510288981) (lf 1335420) (lf 855777391849996330)) (node (lf 11879686315) (lf 8389500973) (lf 11677958190) (lf 11879686315)) (node (lf 33539064487979) (lf 115457138711704186634747998) (lf 837756398552432670) (lf 33539064487979))) (node (node (lf 110511187370117) (lf 8560226109437932765320) (lf 3457393) (lf 1153051255569743892)) (node (lf 1351843) (lf 1040479) (lf 136352529055840) (lf 1062946276330897456)) (node (lf 61026049777679) (lf 7449976881) (lf 109964048269376) (lf 61026049777679)) (node (lf 69823350956063) (lf 8658067577) (lf 837769592691966006) (lf 69823350956063))) (node (node (lf 96217938911367) (lf 130855844044998) (lf 3441023) (lf 882795691481989156)) (node (lf 11879637129) (lf 7315726437) (lf 10201579544) (lf 134148203708472)) (node (lf 3288719405) (lf 68727329415253) (lf 786508) (lf 3288719405)) (node (lf 106115691307167) (lf 3244303) (lf 8322285644) (lf 106115691307167)))) (node (node (node (lf 1204363) (lf 17181450430) (lf 3522875) (lf 74770817679368)) (node (lf 10671546503) (lf 12544308436063486623812) (lf 1597516) (lf 792726996932493354)) (node (lf 33538393350187) (lf 136904835915977) (lf 11543412780) (lf 8707800055974254477374)) (node (lf 93696104730989123407757334) (lf 1153058410315284712) (lf 819738701508034584) (lf 93696104730989123407757334))) (node (node (lf 2617368583) (lf 13893181639) (lf 3490139) (lf 1152999578522845198)) (node (lf 10671538318) (lf 8120967257) (lf 1032259) (lf 1062942977796046890)) (node (lf 11879686309) (lf 130307833233580) (lf 12214435894) (lf 11879686309)) (node (lf 12752216234) (lf 115457101795695841518534718) (lf 86869740716062) (lf 12752216234))) (node (node (lf 1171595) (lf 7181279307) (lf 3424633) (lf 765702100633337892)) (node (lf 1351717) (lf 106994141370981130044981282) (lf 86871619387416) (lf 1044931877553012784)) (node (lf 131403519221931) (lf 7449747505) (lf 12885688384) (lf 131403519221931)) (node (lf 34638576082975) (lf 8658067521) (lf 100064014630966) (lf 34638576082975))) (node (node (lf 783713206178758790) (lf 130855776862350) (lf 10201096216) (lf 1153011673150750756)) (node (lf 15637717129) (lf 7315693605) (lf 102265185058846) (lf 1153051255569743928)) (node (lf 12953460911) (lf 136355885498596) (lf 13825212494) (lf 12953460911)) (node (lf 105015642808479) (lf 3195173) (lf 8456732768) (lf 105015642808479)))) (node (node (node (lf 2483101701) (lf 581699) (lf 3195205) (lf 9445795890026731372552)) (node (lf 1677893641) (lf 103367511432038938879508502) (lf 1597524) (lf 8781442906086034505770)) (node (lf 59927477723179) (lf 7449960491) (lf 11543756844) (lf 9445831973799331790956)) (node (lf 1107989974220161190) (lf 1153058410180968664) (lf 83571205832728) (lf 1107989974220161190))) (node (node (lf 10134560903) (lf 44535120437257) (lf 3440993) (lf 1062942977795899412)) (node (lf 4362330137) (lf 16711885001) (lf 107215269232704) (lf 8707800044979138199594)) (node (lf 1062946280693907620) (lf 8523735119) (lf 12214829110) (lf 1062946280693907620)) (node (lf 68723570860077) (lf 70927023841377) (lf 86869875097630) (lf 68723570860077))) (node (node (lf 1417349) (lf 1495254455284244554) (lf 3219847) (lf 8707628904894762926116)) (node (lf 1351813) (lf 1876163) (lf 102264782405656) (lf 8707746005082144538672)) (node (lf 96218744414351) (lf 8657936465) (lf 13422395464) (lf 96218744414351)) (node (lf 69823216672815) (lf 70926620958785) (lf 102263037886522) (lf 69823216672815))) (node (node (lf 3422773267) (lf 53331750412361) (lf 13087522846) (lf 8707908128071660404772)) (node (lf 127555161325704) (lf 15638241477) (lf 10603888670) (lf 1153029265336860732)) (node (lf 11289920815357025861650) (lf 8523800631) (lf 786516) (lf 11289920815357025861650)) (node (lf 860289795624386718) (lf 3211559) (lf 74770817384456) (lf 860289795624386718)))) (node (node (node (lf 4630814725) (lf 46734412161093) (lf 3391821) (lf 747675607495917582)) (node (lf 118757524684936) (lf 1630359) (lf 1597536) (lf 1044928579018096682)) (node (lf 59927477723173) (lf 16040943787) (lf 11677564974) (lf 59927477723173)) (node (lf 35737953558553) (lf 68727329366077) (lf 83571340214296) (lf 35737953558553))) (node (node (lf 1122313) (lf 114912455598217) (lf 3228003) (lf 4026990612)) (node (lf 303139) (lf 614427) (lf 107215269625920) (lf 9445795908718429044778)) (node (lf 61026184060971) (lf 131407344877742) (lf 12482936890) (lf 61026184060971)) (node (lf 35738356244511) (lf 70927023808577) (lf 864786792409727022) (lf 35738356244511))) (node (node (lf 9961593105863866925062) (lf 100949364644900102929465358) (lf 3539325) (lf 9445525689442251440164)) (node (lf 8486322024707295297670) (lf 1990891) (lf 10201235480) (lf 1062947375842525234)) (node (lf 131404458745999) (lf 13577380159482921549904) (lf 13422788680) (lf 131404458745999)) (node (lf 106115691405487) (lf 17249009856) (lf 105561572769856) (lf 106115691405487))) (node (node (lf 3691192343) (lf 6510223437) (lf 12214362166) (lf 8707628905994274553894)) (node (lf 102816082665643) (lf 7047274567) (lf 10604232734) (lf 1153035862406725692)) (node (lf 8929061901273685835922) (lf 70926621122665) (lf 16643981408) (lf 8929061901273685835922)) (node (lf 4362592305) (lf 3244331) (lf 8707601867903835865096) (lf 4362592305))))))
set_option maxRecDepth 524288 in
private def p12275 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xe643a140d1863e041a05fc0bf01a10ea606583a8851f02143ac4277873a07041b982c884bb0da4213828e845709dc115825c8f97061c0c1836306dd1f260da879e8db31adc36c810f0df512ce192832709651f1e232873f0741058e0f18162896b0e741cc84b48f8b0dcc3d644cb867e09ba260c0eb030d0f5e26083d7078a132a260c4bd077a1302266c3cd078213323e1c2a705951d0e1dc87428f830c9c1b040098002002402c45c5836e1ed2295c1d303b214aa2e0c545039614e2224c5c507820eec2e042f580a21122060c0c105e91efe02881028f7b0f941f847bb83c6082a3dcc05500291ede18a80fc8b8b17141e985c28f0b00ac0204303805a0c0a2f7c3d907860f3c2f74317862e03f238cc02f028e0c0e18180da87ff005c38c4129863a04a41ff4457867a0eaa18dc31b065910961d98456855b0e743c2429184f20cdc12083a705260a54165877504b90906234846b084a10ec12e82910595086e156828108c1008e01182f70482086a083c14f020d1ed62a084d7017213ba3d9c27f09b511061b9844080d309fc165406380d2018c00a446388c610d207fc0ff026d1ec602780708f5f078410847ad873a11823d5c29d053e09223d4c08b016106361bb818c8f4f0fcc11047a581161d62132c2650509097e126825e8f4703fc0d6445d811e11723d0c3bb078e16223cfc39b064a0e923cec06d01651e6e19583a48f33043408d81190d5d1b4608981150da11d261d687490595057e134815f04cd030e061810d01a11e5e08981190d351e5613f84608f2709fc1bb846188c20b2a3c8c37306ea14e22e5c39908960b22229c37306ea172a1c4c38908a60b2a3c7c37306ea173a271c4e309f602e42bf4449825a1122390c1df0e411e3602480890e45118623084328f170da41c4478986720eb23c3c051020d1e160e887668f070a7414d81dd0e8908360b7820c8f030e641b983a1070e0d041d3477f86260e5220cc71907e710641f9477d80421daa3bdc0810ec61de61bb8451852e119a207c40f08bd019e117826680c30184033801485fb0ddc228422785fa089a3bbc085015d092e0c1824b030d1dd621284388ee7009c1134771845e0a123b7c335074d1db6013821a8ed7013c02c476988ce01fc14b43e9884a0fa23b3c33907551d761cc83a682f70af41d3408d811a05ea191c32307410e2e0d1838a8e5308bc1344245856e0a7c150824507260bec1134463883a095a160c2c108d51176045801488af0dcc228c399059105ee0bd8078889f022c03c4441873a0b2221fc2f7043510f6126825c886305e40ca442f8672075c1d6442d8626091a215c3990e9d10561bd839281a30bc406843a9824e10fa0bbc0c10e510316062817681b7030406d40fd818603f2110c2150441088e10a8222851f0a2414742cb85860b2a164c2c7075102b616480ac87570b1c1d543a7858e0e9a1d7c2c7075d0986162826084bb0b1412e425f858a097a202c4150809103e20a840e858310f4160441788ae105a1f7c45707dd0a5e2288296883f1144227441b88ba106a20ec45d083d102e231840a8823104420e441988221062116c43104590f9621883e4859f110416742c1885e0b0220dc42d05810a5e2158296845b106c116441d883a08b238fc2c30eb90eb616383ac88b70aec22d43ff81960ffa112c0cb0e3d037e06480de8207032c081421b84360892084c0cb021104160658104820f032c083417f819a05fa3b2c0890e3902d604881ef016908c611882a2889b07b4059444b88960e221d1c39906e60e8a210c22f054506660f580910331104e21e842087470abc1e4844d0745081e209820688c3118c163846107511d2e1ce82c7039a0ddc1d4445b86f60e521c5c3750715108e23184228893032c3a544478892111a226c389032f065c22d4427884e0e220cbc45d089906560ca82a1032d06160bc8184884f109c226440d88ba10323b1c3990e811d86010805888971d1c225442988c610a414b475f88d2109622484248e9f0b1c0ed874e8ebb0ab414082ca81430a84050475b85421d660f080b0881311442044757864a1c5a209c41308c110ee21e843a8eab05e40d64753873606d41d14751857602823a7c33907551ce60f287388e670aec399474d8106021c00a474b863a041a3a4c4330e8f118c230474582f206623a1c2c706ee070c1d44741858e0ddc0ec83a88e7f117422d473d85761cd239dc1eb0e7302440584731858e0e641dc873107521cde22d845d08c91cd604280a08e67022405043eb887a0faa229c43b087a114a209c46308251cc61dc872f87320e8a22ac0850161034600f80d087eb01041fa845507c51cb618f833e81a702fc069443f80a210fa1cbc0cd072d1cae00080588e53012c0a280fc87ff014c0a681068017033416c82df01be002c0bf43978012003c06f82db02fd0e3e1c7829b072d0f861ff83e100e91c9e16f833e844f086c11343f988aa0fd21f0c3e107f10ff622a83fc8e4b0a740ce443f8296040a199c3e1087e0b3a198c33105a60cca03ac0c3005e051406d407380e6002403a42f5805a0c0406d424b86c60bd41b7424784960a6412347238572028a213c45d084d1c8607f81ae84db08bc136471f863e042238ec2bb014502961f5843d08d50276052829d01391c6e2a8857f017613ea38cc0bf01a1) (ReplayFast.packedGroup 6 0x137a10dc3910a9a01742bb85310436137c20682d108a70784107440d8aee14c410d84df056215f41bb83b10af60e64206852103ae118413f8564881b14c410d84df0722153402e857703be082c05c84f7016605340d7421b881a0e442a6805d0afa0a3c27b81d906ee15dc2bd839904360c4c2ac440d8722153402e828f09ee0aec2bb857d0af60e641db876308ca1cfc3a882a107260d941d083250ac901762bb857d078214fc02e85310e9611ac21d84650e7e103427b80b909be159429f8069055e15e42bd84c70f3d10362b28069055e0ac42bc873d09bd0a963e7855904f615920cec1e7041501761c8854d054a02241c8854d0a7e1ce404e84f70142074c0ce805d03c61482152c2a509bd0cee1c882a50a990b4605c84f6854b02e439c84f6849702e42bb405d8722153429f857b073601742bc824b09ee1ce439a8577054a0ae42b2857d08a60cec2ac424b80ba15e41c8854d013a008429f8139092e125420680550aca174400a808d02e203543e5824b05a200e22e8c44b055e010c2ac827b059610cc3a385d0881b14fc053805d0af215ec287825f081a11942e8c4410af9017604e80210af614fc24b849505761d4439a8083006e13dc00a80a70aca015402e850e84bf0e6c0db825e88af0e643b34241867a0934120845687230e442be44c986f61d12263c497092a06dc28783d98ea2015c02a874c872315ec1c885310386131a1c8c5770af60e6405e84df07b20e442bc837304361e342ac44c78aee0e6429883770436156405e87cf09bd0e460fc83dd0af615dc1e2837b0fae02f40f7873b09be148429f8391055a06d41b284650e7e1cba25dc1eb08a90f660dd81c707b1010e04380430e450f86384866f022a1ac21ecc45509ed0f5e1f0817687ab178c2ef83b50bb90886129823704410f4e1ec83d507a60eec2ef43c987ae12ec26483cb098d0e261e48388803b0f2c2e8401b803a006c00f8642803b18cc00e866685d3006417480408ecb0ee41d2475f83ce1e72320c06d016917b62a484f30176159a123c5db048e0a1a217c42f09b11786008800700b1176e15b8286882f007c1f78417017e0ca411043d98bb60f0c1ec85ec8bb717842ed42e98f7a02fa01cc0f701e600e406f410380a6040a040c0a70102072c05640c185d20304110841707ed0f1e042809d0efa02ba1c8c2bb0721063e1bb818e875b0ddc1e28460872f07143c44261875a1d7c1304225835608921c3c76501e2116a051c0a301ce082a0cdc2af06e60f1c21284610c82119c1a98386832702241bd819a82ab0f343774109879e1f22005c19302aa06ac1cb800b02111dbe1d9878084370f0410d4753858e1dea2f2c229052a1dbc137439586f20e52187c30f07290e961cc83a48bc70f041e685e48bc3178c1db85e08b430f041e685a0859f0d9c1b582ce8e87009409540c7819a031a377c39b064e1d0a035c6e90dde045c352406580ca01aa0c8c4330595029605280ac82eb05d40c8430986120d7a2c7c1a1034a163a22fc17908bd032e06680cb035903fe06a80fe870f107c1c34743836e0e92392c09b0c0918ee154878a85670acc3a145d18176112c2b345998af6157c10f856a808b011404e44c186d21d4a22fc1e90f450e261578388825704ac3694405880a117a225c4c10a9e16042c1844b0aed0fee0dc879a877f036c1df83fa87d3037431d410d821a19ba0d4c24d0fa501761cd81a8800709d402e80ad07d2000a0dfc1bf0ba2071c2eb41bf837e074c2ef423381be08cc183826e89970b7410e82e1099513062c085990e4a084c04e87dd06ca13023eec325041e06ec3208582805300a411347db809e01ba2ccc5990b011f1e19485148bf317e4308443f87b6084a11ec23d087d1eee0b7820a8c8f05c410945c182da1eea295c52b0b8119061cc86408bf3026404d85f88c8b0264322413182620cc22ccc3250e4a1f1c10982df0dde191c38b809906d216623e3c32506fa0af437786470132138217dc1270da50b5617d8772857b0b5415e46418f8e109216fc13306610b5616a82df0659184632080970c211dc60db85908e4b0df41ed46e1849a09cc19e82410759041618e81048dbf09cc16546d380a2016217cc2f903a6076c2de42f98bae073c2e142bd85f20dba08cc6b10d36046432c406b80d6005212ac435057a107412a440f837610920d4c40f036e03ec0d4440f87361b4a14dc29b0e4906a620781a88883074c22046d3836e1e6a365c32b04ad091e1248771048d1b260ec86c5873211820cec20b01ce0672135c26b04de08bc143433b84f61182063c0c70305097e07d81a880070cec12f40018002000c037463b83d210c230ec65d084e1a520d3c6e50d42069c36f42058c5a1874089862480f305f4041807881430a6c050419b819a03240cd41ff8d961b4c146863a83f707ec10081fd040a1b220fdc1fb0d8a080c37041fb83fe07ec36147d98b0202ec27e47d789ee02ec2bb47d584fe09d42b747d38512106a3e8c18703060d8c0bf47cf809202720f6c1ed0161112e1b482a906e6071c3e684250402112a3e6c37306d21cc23a1c21f04b907be04881ef01611b4619b827506c110be26780bb09c10a461e0829088570ddc217408b811602ba213c10d0da110461da842a87170ad41c543bf842e1042116c217045909de1df8276820f)) (q (ReplayFast.packedGroup 6 0x1a2403a83ed017d05a613f82810aad0586197831d0219023e0748688811303c411f870506a61bfa024c1a301121cec04481a3011e0584042804902d105860b081a8811f06a404781a50dd106a62a781f502e21eba0d2c58f0b36067c2e641a3858a02dc3e78169850e06fc37f416189c214cc0cf86e881bb042c02c408982c202240d1864101ba1bfc0df81a30352153c19d878d0572148c2bf81a50b060dcc0b441bf8382159a0d1c1a901ba1bfc0df806d034602bc14e856703ee070613e83c2834706a406e86ff0a9e06fc03687770272096c0d1827d0acd037614380dd00da07042ed81f7815e0a843bf41c183520a1c11a80dd0a9e01b43bb86410272096c0d1c62f0be217cc05980af0afe06ec03d878f09c20ad42a085830a6609dc233841f08120a5c018807f03460e2c0c7830b077d03760d481bf012202bc06e8522837f07c437981bd02d60aa42df41a982c21d7c2b385830a82148c15684650e7e1e7c2c0416b8bae173c0e485c2811f1cf40474161850a1bfc3ea8566811f159c2bf805d011e160206ec2650e160ce42c1408982c2022426585b70b6a169c23181f5089a116438480dd0e8e0b7c2d9840f0421058604484cb03ea03742b3844b0bd60c9426040dd8426083c0b6838703ed023e19283690e120af43864089837e132c2db85a90b6a169c2d6846303ea06a41cc808f089a070422c85b10e121bcc3a381f3084a0eac16480890b660cd41b882bb08b61084151824b0b560c740b580dd04fa058413186fe837f132c0df86f303e6159c22587330e3507d619881f50e1113de0e084ee8983130438444cb816e0b1616284c185be084a231c5b50f3e16b2162c2c50e11113619285ac858b1604192856683eb07d43e385e683eb0c9c19285b8835307d416286f282330e740d4846502310e1e104838687ab1cdc17e439783ae0bf219ec3270652165a154c1d103ae171a130c33d04c1081e10486c2832f06840cb416982d20e5c0e2820684570aa411543cb8bde0f52110c019044108f6013823c87730154198417b878205ea0cbc3cb032d023e1dc808e837b11340de444f87961302149c17d089d090619e829304810d861928360889b07140e085bc83d30dec0f480890e890ece27b849e875f1a141a8868686c309fc1b042498042092217cc377089905d6135828481b303640ba40a5814e0e740e980a48233074c1d9410d82320be408686d485f31e5c087865e843b08741338294841b083417c83af021e047432b43af8cba045c32542f9841a1e6408f861c858b0ebc17c85a303a216da0d4c2c5035110be0a0867c875f0be42d3421b84fa086a04bc3af012e026430143af8bea026c31a4103820602ba16dc171041509a616d8726814b099c134833500b602941d743ad83860eb21ebc6a30d4a0dfc34f40b7885e0f5c05e80b709f10f5e2a780b909e101c60298070862f07242d1430386020f5a0acc15902050576183815d01bd04fe09f83168287050c18144578156133a006c00d002201ba20bc27b0afd0f0e2ab827f0ab50bb61788416803f007c2314223803e088a110c2ed04410e5e1e18396844b044422b415b82b60892249c4cb05290976154825c88c70bc43d380be88af04f402587b685731ecc270409f85de0ffa023c2b9008e027a1e7c3cf038a115a07fc16b01fd10f623186de852b124c24f429384e60a4c14a82cb0eea10f2249c493091e12ac2588291849a0e64148450f83ba0224264417b86ee05ea1d3c33706ee0e9a0bdc33702f5065e26081970c7513de05e847089bf02ec23b44c780fe1de43a543b3873a0cdc1d541bd8b8606f42eb419b83ca079c28c81e703c2146c0f3852903ce066c1bb83b309a61cf429243b38766131c1db839b03ce06ec158846104fe147a0cdc3b303c2079c28d84c703ce0e6c29481e70376066c1b48520898f079c2934497809e1cac3d843b383ce148a115c3b304551256153846088bb117431f809b0bed117604c80970c1d11360eb86e084eb01b40f8404980921c72047c275064a0e643b28337011e11620f6c08503d9109e036844c881b053408143f384860a1a1ddc5110a2e0edc28a43918d02189c0a2868e84730bdc3b640c18472006419480c086770adc1bd877e84470bc411183f3017d0b3622e82a284570da41b985ca82f705ec11542a582ca082a120c3c5038a1b820bbc5db04d10336139824081930334064819480eb0fe41fe8075059a05da12cc6ad0d0a0514315424b85e60cb210fc587076e15fa041c0830ea1086e10f8258841b08343cc84270d1d083632d866d0222193a0ccc751010605fa094c09d01d6060a051c0a3070a0e0438140a38e1a0e0c382408f88461d1c21e8295074d01761c8854d00ba023c0cc85790146148409481dd0a6215f41dd842b08d610ec2bb82af00d21592094c3910a9a023c10740a383be0832047c577033215e415783910a9a0174047828f09ee028c298837507620a942be86c90af5023e0cc8579014614c426f81a300ba0e442a68497092a092c27b81e101661e94058804f0af6159404781af002a015c010850f0656082c09486108203040400a40a38722153402e81dd0f0610c410d808901450b46070820a8437137c19d8576835b07740bc81ad08620524105419980ba0e442a6821b03ba05e41bd84c90332022427b824b8496) (q (ReplayFast.packedGroup 6 0x14f428d817984fe0ce40eb8748822b045424a412d80ba0a9c1bb80a9051e134c15c81d708c102a6096879509e5010e05c816b018e0f340b580a90a560174153819702f20ddc1cc8042832f12c425a8793091d02a639080b902d602a4063c4e5094e12ac1ec40a982d602a41db84cd02f102a602e82a7015200340bc837707320764021c4610f6605a402b80c70106010c3dc417989ce12b41ec416d82da06720b5c171087d05861a986ce82af0c441ca414d871a061a096c14d09d6075c0964119856e04620a9c379056e0c3a09fc13f0b4e04fc2de81d50b8d04f60b5813d039a16f20a8c3b50bad05360ec812c826713940998580829301a427941438266139209fc13f0b4a073c2dd413f83960c5a09ec1d702d504d62cd858b08961652065c0570eb20a7c14e875b03c2032c02a82cc826702e427e412f817213b2096c51903b613b2006c00d092504ae1b2839f06120e4a093c3690edd048e0bc81dd08620b440c1411b86d60c8a08cc379046104560eb81c90b25043605186e880c301b414a806081fb0f341b040f787821762000c3b1000103d613d854681d302ec27440e789ca02f42a940df8a4e01b42b940db832e0172069c63d0dae0a3436e40d181f60cac09184010806102c209825f057e1b2a044c3b50111030e053811881830b1c26340bf86d20172047c1c709ed022619283a480e30b1c1bb8769020d005e000801680cf157420b8568809701443b0402d80960f04016400187960004109404b8b120f34016400185be0002020c313004e0922017c3cd07821622016c583076a1602011c0410721006e2d0859d076a167a000c06700020384033800101d60344097802501da1d0c02c804f0036008c11382468047005c1d7844904b20d4435781450c59006e06180168003005c033801b009600b4143802f0002007c183817101d20eec004806f00a6037c1c2833b004500060178067005a0a14143804b0036005c0b880e900020eec037834906a21c1a017c067005a006c0a9815102e900b600d801700ce03a4061401b8096019c0b8802f06fa005c03383bb011e008417d805901e201c4027806f005a02fc18080c3050e08fc11a830d088611141fc83ef01b6006c0698088811f005c1dd802f00ce03d418982870472030400f8075013e023c11b83c281a3012c0b7806680a71a7437281150cc100060b8822f05f600043df402f8056005a016c02d005e027c3be80528187030c37d83510df1030e1ab835b0e01030606086fd06861bea060c34d06ae1c1a047c08f0de902fe17382eb0cd901be0378700813f17f430981150c0902263278649028a186a03ac0890df501ce3538665022a1bc2038c0750d0d01be33581150d59014e316803d8c360454311403b881a014c037803b007a099c3ac807280df01c40378267053e1d62047c667022a1aa2044c6ab022a19a203ac649022a19f2033c21300970f2c00b404982221a72020c0410c4604ec30f4041827a10ba015c7a10047087c2c2401f829e0c7c00cc1270f0d005e0248019003e005c0108066803f005c00f8135004200aa00fc017003e1bfc01080230da6043413f850a8047005c00f86ff0cde1b54011835d0e09008e0858169046a008c02086f6803f19bc36a833104e20c84085812d0d6201d43858265050e18bc11a823f027a012c37b80c30446007c1f687c307fa10d407e841d0632095a03ac3f306961c12033c1330055005e16f8017004a04d4015c3b900b1005e00b80f70daa0bcc18d802a808309fc00f402b8dfe0d3c38540178c2a1b54337801700561c141758287046a034c00b83f107ca1e141a5862f04ca1c2a015c66f0daa0bcc015810b02c100ae11e86f705e20a1c11a8271002e0c841ff8223003e0fb41f887c307f20ff41f284350f0a1074317825704ca0944385813f02861ac4344815705e900660248019008203ac337870900ce00ac03386ff00420bec3588115046a027c04486f680cf008417d86b1022a0fcc3828287047e1bdc03a80e680831c2436a80190092023c0338040813f094c00f40678486019a047c287005705a437f40198056006430a870901da1c14097802505f60164358804f062a18bc04780e10d12051406080290ded023e07083030d11006601586d50e120064033c3550e09006636a870900821b540128615047a1bdc00c8287046a019c317878507c60ff4112808e80cf18541438235047a1bdc00c82650e16019c01683f50285023e09586b080cf0394344402b8c2a1c24337802b0daa019c02080170236027c1f883e5046a1e143178265068e1c2a033c02b050e1b54384804186b21bfa015c7090cde023c08a86b100a2042c068870b0c2a02fc01586ff00820d04382404185f6009c37b823500a20344385823b050a01043df8173000309bc2298000808305340a4862f0d121c6417683f6805708d408a86b100a2042c068870b002e09c4033862f005601041f183f90e320d0434480e90e09019e02880d1029a019c24b40bf83460144068870b068a1c22047c66f0c2a005c05f86ff013e023c1f8823d07ca1c140d1823506821c2c13287850c5d068e14386fe811f1bdc37f8615050e08d4047870505d200ac317826501cf0d04385408f85d200b404740bf817e1bdc3b982f706a61c1205fc66f05de185400b8419044101d613280e70c5e) (ReplayFast.packedGroup 6 0x2cc0d78591057216542c6859d027e0342070c0eb013a033c07080ed04120ec40ca829b0302105439c8134819f08240018025019e042c05940cf8e8608240d780eb04120594001809d067a050c3da80cf080a055207cc27100aa09b401840cf819e000c090812501f206dc0d787b480e7011417d405f82b201ca01ec205007a047c02f407580ea043408b811f0ca5043635b81130ce503762fd81170bfd017e02f820481930ca4193856a80df032403740a3821a028c371837f0dcd003e007800501b905660ac8117022619c20acc651023e1aca082c003020a00e20a8c3c50481025e1de8096829b0edc36240d1836e034201dc03b000505260e381c509d5014e02981490c9a047c35041498226045c331413d8a7615540e8851c81eb03d42a7413784fe153a097c273032104b61b9873103fa0e8a095c293011a07c207bc37704c1024e233840901ed000e00180928217042c3b5400982160022025c10b009500ee085803a8207042c081412782161efa08dc10b02b104660858496822b117c049410582160412080c10b0da5015e02b809281ff042c0b940fd82160cc207bc1c3031903ce00183c681d317ac0db85d281ab03a406a86da81d3043c08e86b881b3045c30040d5822e1a4a031c0010e11001e0038062802b001c00a40cb883a086a064c0c90cee044c35c40c9823e045c32a4039800600e404940c78d8218e414686b4815b02b41e680f6817f1dc42ce40ad82a2175202cc32700b1018619483270b91016619485ae80ab1f5402a82790acd01563ea8562802703ec0d986b0802304dc1068092801b01540494007801a004425f8007097a12e41b484b707920b8c16b836f05c20cb41ef87568023001c00683df05ae0b8419684ab07920b8c1b780110e2e0c9424740118026001c00683df05ae0b8419684ab002211ec1e48061064a0162030c007017e130a02cc709036a03fc2424013800e00341ef82d705c20cb425583c9012612cc0dc8708802304e417082dd067e12ac003800d0792127c00883df05ae0b8419682e306de0174157821d04e20b2c219874706d21c5c19283cf098900462528007801a001c1d9848a801b000c2f040078022001c02c80030916003400984df093d004e003801305ca01843bb400d8e7a0032049c0930a2d02a601482d5030d024e049805c812f0abc3e24093812e02a4049850708aa06ec056851501871f34100822a815b1cf428940a98126141c0748510812f14440498507017a1342049c0970a12024c3c680a8812702b404984d0815b02a439c84e8815302a421987470a060eec05687630a2902b627485150a060ddc1dd80a908661d1c3ae83970a021d7c19b850c81530eec28882a700d2142a052c437083e10d439f84330e8e049a04bc0970a220eec38f84330e8e108c28a80a50a0202a43b1817b09d21d7c28640a9812e140a052c3bb0856140a04bc1230a220eec38f8433012e013428040978e8e0eec1568504812702e428840818f520184059407d87c201f433c81170cb101f6089811f0d7d019605d847280bf045c30c404d83c61eea021c0970bf2045c22e40398f7e0832018c169037d000e0188739000613f400180310e7200e402183b50b6d010e1e68039800600c439c84f90062170401c816b00060ac4018873909d613fc0a484330e8e0ab402f84ee8073000c0b580310e720672001c02d009a160401885c1009a02042a080430b0601f401880390afe0dec291856703a6029c1cc82ad064a000c232846908d615bc39f844707d61e7c1d080ad00b60194138827d0e520f0a040c04d0072017c2bf4043809a00e4021857e80bf00c40ee80c900bd01360b580b900990196135833502560a640bb405f8062023439c81dd09921d5422f800d00bd013602e82a7006201342e0873309a6139c26b82ad08d610ec03484da809b00c4026808d03ba143c264875508e2017e0498057020101360c9846c80730df40b54031806214cc0188537007200c40b5816d079a14e428c852f07320ce439e84d5056201a421984390e8e111c1d580fd03760a9201cc0310a6600c40b5812f09aa120423e83d8806300e42c0803100720194054816d022a04f416d819b06ee05ac03f802d085605c4323846701aa10240a6818301b203ca018c0650072031c054839906ee0b1c09c807f0932127427c802d0ace01743b1832505120aac232846908d61d4c39f844707d608a408d83a106ce1c842a080a7018602043e9856f00b600c4026824f014a09ac02f8271066a0f9c1af82ff0665031e01c84f90072160c1cc8523005a159c2088325034a1192054c0390b0501960b580390087138424f849b07b100e6021816d00ca0ac401c858906ee149c01681790ad5019601c80c702d5010e01c804309f900e606583b702d6010c032873d01520454158805702da0ddc0cb81cd0f5a05a4138864702e203540a68245023200e208ac1e105b502a60b68399076e0ae41bb805d09a604b408a4065833a0ac41bb83b700ba0a2403284ef039a1eb413f84f280cb11dc239807f05620e641bb83b7058613cc05481490522077c3d1843309ea05f43a3842900ae01942f2419d899e11cc23b83d88197068c158819d096200b42b680cb00d20c942a284350736069639f83a106ca03540c341a382d6067439e84e6833b010c27f419786ee)))) (q (q (ReplayFast.packedGroup 6 0x181a025c01f0006008404d80d90c15008600f80030092045c346400f804200ec00f80110006003c0c081b102660c9c3da80d1034e1914009400f803e00ec00880290006007c01d80210266082c1d8801300ba016c05c85830096148c0b3800e809704cc0dd800303c6077c025853280b700840998003003e00ec02e820b03760ec427f805b02ce13ac0f181df09da012e1ea804a80b704cc0078002804300ec00f801107b6008415d809d014203bc1c940218076007c001838d0f9e0a1c01880210db1012600186e50092081a028c60d01361b1a010c02101aa047408b83530d210086010835902c1008637c83550d99003e06981ff073e045c34c400b803e0084105801f000601440c383630356002c08d815b020a058c007817e804f026c0094005804e001402d402780ba019c02f802680cf153c15384f10aaa14b41bb81d900ce154a02dc05b0e7a009a02dc52d0aa61554034805b0a9e004c158837700cf053409b854880b7121c0dd81d700b5017e0028733016d009e0338550800b1cec002853b0a9e121c0f780910aaa00b409e851d015e0e7401380070a9603342a440278aaa02442a7802700261524399804701ea025c2a84005811a154c29680050a9e152402e82a700da017c2a5406d8f5209d40454069802602dc013c54f0a9200b415880570aa60cac013852d00d2152c139824d0879009e39d81ef0a76049c28e80fb004d01a62aa83990a9e152401682b106ee01a409b846080d306ec0eb80b300da147202fc55506ee00b4243827305f2017c0a640678a9e154c1be83d300ba0abc03380690a91019e052855480cb0094085404f813e037408f81130c0d013608b86c10d7a0e0c08b839f018e17a2022c0bd001900de0518035022e0f5c35d83810d7900d601a806b0dda0dfc3754035806a1c5c1c18714806b0e141c087128027139c01a803709b2000c2728045036e004c26b404589ca00dc26c8003064e00dc26c802d006a011422c8747009e135c3a5804d09a9013e022804f09ba00d401b84d908b21d1c2728399005a06b421384d50e82133a027c04508b21d1c01a84e5073200b41f483a709a90116272802d074900de01b84e4806b1394273803509b200de00684e0806b1384273802d09ca0e642698037099e000c19c81670e9e11a42238034806f000c273802d09a6139439c84d5072e11a4223833902ce00d63d987c08027077c3dd400d801a004c26a810708d610ec016805d0f661f0a009c1f907ba023400680bb099e07bc269873b09ae0244057846d005a00d426e800700ae040c00940358176003426781ef09a6054426d400d801a00dc22a877703760174061873d0942023400ac04f008a027401a8014806f003405d873309f601cc061805c801b02ec0fc802d00ce01942768377020e1194233873f083e01ec38d839903f200b43a88083013a00dc02280150bda0fec006407b834218ec02e4067873211543bb81bb00ba0a9c39e80c3010a07e429a84a10ad20eb4138827300ce15c4023822f02be04ac0034073811e05240e38185022a07a41b281b9025a13ea02fc1bb00b7020428e4059893a12bc02c83b70951016602e8073094612bc02d8059093a0b0c145821900be120c053839d083611943a5873308fd017e02f848900b612741538073094612bc02c828b042e12a43a9850f08fd01ce02f8489095e016424e82c3051608641de807300f6048c241407b814e0e74160844080e7127425783bd055e0164145821708fe1d4c254405f80b202ec24e405b80b2127405c846e80b3127403d848900b201cc24184af00f6122424e84a907a2017c2488475042e086422a8777097607b40dd805b08fe03dc23c407380e611bc257807b091211d4055873d094501ce03d8073091101ee254807b090611d4257849d0e7211fc1458217076e03cc23782b1018101ee23a849d0e7211fc02f849105860a2c10b828f0eb212bc23784a9091a01ec1bb82b1076e10a4097405f895e127402f84a3055e11d41458217077a02a423c806d0eee02d4237847f0182109c24140a980be128c1b9849d077a0abc23a821501521224039846f08aa02ac24181eb08fe12a40d0825d00b902ae13b84650e7e12a4227805c8153127414582170e7211fc07980a908dd017e23a805f09121d7c23c84af01561cf423740ab893a1ce423f828b042e0ac4054c07f09520b0c1bb81d7076e114417e4073817a127202fc475093a1cf402cc0bd08dd015600680148083053c396403d8416007c107403b81fa000a013c167027203fc1e583dd0d35008600180fd0022007e01d801f019e05bc1048003004e008416f805f007a02ac27f84eb03a213ba013c20901660086020801f019e000c08583db05be0084013842d006201d2020c0550412000c02c80b30162098c14e83db050e01040854059800605bc01d801f019e082414380090fb60b7c02f803d015601643e787b501a21abc07d84ea809704cc37787b48077007c10481ae803f033c0b782090006007c00c82d300e602cc01d804b0152061c3e5838d048d01ce001816f00aa007c13580090fb5015616f80cf02de082400180c9050a015403980748193000c08c828500aa02cc03a80c9009618c438785f908ad03462e28132819f04c407587430006010c06b80e101d60274067874302de08240b280030216) (ReplayFast.packedGroup 5 0x4429b40218fb20082008c01f0b12129c010802b0a4e00443bb80850b0215ac0a88573005e011c03c8006805f162401085810ad60174153802d0032166413d871f04aa0eb2015c1ed0021007e2c480210a860e7401580130b021f6422a877700ba0a9c0178537003e0eb409c80df04e615aa017c02b002600843ec84a7002900ae04a80108053160400e84f90e7607bc2a08583037a06d43e6805c804f02ec27f40258afe00942c280450b0d0006000812a804b00042a84023800214b2010c0010aa5007e00081f0803700040f940118002004200cc561003600642af401b8002151a00cc0450ab5005e083819f00fe024a00ac08d002a1dda007c05700a9002e1ba81a108aa06ec1b4822b071209cc2b6400986ea036a002c0010009000e05b8001801600ec007801b007a003c011814b0002006416987ca800300ec011816f003e003c001800105b2055c0a985db0062006403a400182de007c000800f0006002422987db0042010407c8175002e00b433a811f0e210086007801b800600b403e400f804600f400580030002006c00781e101d6005c0768025013a00ec08080290042138a00dc025030204040d840018076008c000802b0006009c00d80eb0139009e0138023000200ac00f803501d600ba01ac023003e000c01f8017013a0342013c023000200ac00f800301e6006c03580eb004e00be00180170c12045c30b401b803603ac02140018056008c00f8001000600bc03e402b8056008a000c023000200ae1d4803c800300ac0018023006a01240c3836d000204a439981988003000c011801f009201f40008053007a02fc04c809b009e03440cd80ad01e203ec03783510c6d00d62f580e9064e00da015c02b02de008a015c04b0072007c001837d006a00ac03e404b8006049c024c02301d6027400f80170006010c05f4035824e000a010c021006a0134035403780c6002c1ee80628047002c1094021806e00d41c2811707ad00460738580801f03b41c7400b801e002c0c1400f8006003c0128100801f007c01d80030022082c00781e703ca066c010804b0eee02bc004804902ba039411980290f560a0c01180f90db1012e001801f007601940084049803e000c01180490026016c087813b0d0d012602880128047008c02580128047000c08e811100921c940094021803e00ec00880e3000600ec00f80110416003c0f0819b03ca079c032808b0046017c08e81170042188433d81470d2e007c001826902fe1a2c0c5806080bf007c105800f0336008c01d800300be043c31281410cfd017e007801f0076082c0cd801100061a54341814500ca18a202dc6a10136)) (q (ReplayFast.packedGroup 3 0x14008801d0002011427f4001800a0054008802d002e02f402280130ada1cf402e8455010a1ddc2568189004a06843c8800900160acc2a285750032011c0f68001000d005e01680150022160c08384670812070c02e82890186009439e8013033e01fc00b82ab00e2063c18280330932041c234844708ca1cfc1cc82c700b2159c04483250212080c36883a1019608b41b38407059e031412780770fa50056008801f0042001401180bd008a004c2568014804700140f780110a82148c2c181b5079e119439f80890acd00860118011004214ca00fc0110e76008c00f8021808a14e200fc73b0a65004600f80210e76) (q (ReplayFast.packedGroup 2 0x2540014005800a0004008800b001a004c03c80070a6600440028583020e119439f83990012009424d802d0ea2021c2b383fb001d00360098007000a000400d800d0012009404e80830fa203ac0fd400d800a0004008800b801a009a004c00109f2001400e8010800f001c00087330005001e00280250052) (ReplayFast.packedGroup 0 0x1000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12275 : (runProg 5 (evenMask 217) (s12275,get4 s12275 0) p12275).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h56 h70 h72 h78 h84 h90 h92 h94 h110 h120 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u80 := (R u110 (R u78 (R u70 Z712 70) 78) 110)
  have u74 := (R u110 (R u78 (R u70 Z715 70) 78) 110)
  have u20 := (R u84 Z989 84)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12275 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u16 Z1637 16),Z3527,Z6806⟩,⟨(R u43 Z531 43),(R u56 Z2066 56),(R (R Z4004 u8 8) u72 72),(R Z7503 u94 94)⟩,⟨Z1076,(R u49 Z2579 49),(R (R Z4799 u8 8) u72 72),(R Z7787 u94 94)⟩,⟨(R u90 Z1342 90),Z3065,(R (R (R (R Z4896 u8 8) u72 72) u112 112) u126 126),(R u90 Z1342 90)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1754,Z3677,Z7095⟩,⟨(R (R (R Z614 u74 74) u80 80) u92 92),(R u107 Z2240 107),(R (R Z4038 u8 8) u72 72),(R Z7593 u92 92)⟩,⟨(R Z1118 u6 6),Z2734,(R (R (R Z4820 u8 8) u72 72) u106 106),(R Z1118 u6 6)⟩,⟨Z1420,(R Z3179 u46 46),(R (R Z5056 u126 126) u127 127),Z1420⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z1879,Z3773,(R (R Z7253 u74 74) u92 92)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R u45 Z2312 45) u46 46),(R Z4588 u127 127),Z7632⟩,⟨Z1154,(R u56 Z2841 56),(R (R (R Z4854 u8 8) u72 72) u112 112),Z1154⟩,⟨Z1576,(R u56 Z3272 56),(R Z5578 u112 112),Z1576⟩⟩,⟨⟨Z340,Z2022,Z3880,(R (R Z7444 u92 92) u94 94)⟩,⟨(R u84 Z1016 84),(R u113 Z2516 113),(R (R (R Z4746 u8 8) u72 72) u112 112),(R (R Z7733 u92 92) u94 94)⟩,⟨Z1197,(R u56 Z2864 56),(R (R (R Z4875 u8 8) u72 72) u127 127),Z1197⟩,⟨Z1601,Z3322,(R Z5786 u126 126),Z1601⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1660,Z3575,Z6817⟩,⟨(R u107 Z548 107),(R u45 (R u43 Z2103 43) 45),(R (R Z4011 u8 8) u72 72),(R Z7538 u94 94)⟩,⟨Z1094,Z2628,(R (R Z4804 u8 8) u72 72),(R Z7793 u94 94)⟩,⟨Z1360,Z3075,(R (R (R (R Z4903 u8 8) u72 72) u126 126) u127 127),Z1360⟩⟩,⟨⟨(R u65 Z71 65),Z1784,Z3716,Z7114⟩,⟨Z724,(R u43 Z2245 43),(R (R (R Z4043 u8 8) u72 72) u126 126),(R Z7598 u94 94)⟩,⟨Z1125,(R u56 Z2750 56),(R (R (R Z4825 u8 8) u72 72) u127 127),Z1125⟩,⟨Z1490,Z3234,(R Z5272 u112 112),Z1490⟩⟩,⟨⟨(R u84 Z187 84),Z1887,Z3830,(R Z7402 u94 94)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 (R u43 Z2395 43) 45),(R (R Z4704 u112 112) u126 126),(R Z7652 u94 94)⟩,⟨Z1175,(R u56 Z2845 56),(R (R (R Z4860 u8 8) u72 72) u102 102),Z1175⟩,⟨Z1583,Z3276,(R (R Z5685 u102 102) u126 126),Z1583⟩⟩,⟨⟨Z344,(R (R Z2044 u101 101) u111 111),Z3884,(R Z7455 u94 94)⟩,⟨(R u84 Z1022 84),(R u49 Z2525 49),(R (R Z4769 u8 8) u72 72),(R (R Z7740 u92 92) u94 94)⟩,⟨(R u56 Z1210 56),Z2958,(R (R (R Z4880 u8 8) u72 72) u102 102),(R u56 Z1210 56)⟩,⟨Z1609,Z3464,(R (R Z5860 u106 106) u126 126),Z1609⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1675 u80 80) u94 94),Z3613,(R Z6844 u92 92)⟩,⟨(R u107 Z557 107),(R u43 Z2212 43),(R (R Z4023 u8 8) u72 72),Z7572⟩,⟨Z1099,(R u84 Z2663 84),(R (R (R Z4808 u8 8) u72 72) u112 112),Z7839⟩,⟨Z1386,(R Z3101 u92 92),(R Z5007 u112 112),Z1386⟩⟩,⟨⟨(R u1 Z101 1),(R u107 Z1818 107),Z3756,Z7159⟩,⟨(R (R (R Z773 u77 77) u80 80) u111 111),(R u43 Z2249 43),(R (R (R Z4048 u8 8) u72 72) u127 127),(R Z7604 u94 94)⟩,⟨Z1134,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z4843 u8 8) u72 72) u106 106),Z1134⟩,⟨(R (R (R Z1517 u77 77) u94 94) u125 125),Z3264,(R Z5293 u112 112),(R (R (R Z1517 u77 77) u94 94) u125 125)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R u45 Z1899 45),Z3861,Z7415⟩,⟨(R Z906 u20 20),(R u113 Z2506 113),(R (R Z4736 u8 8) u72 72),(R Z7656 u94 94)⟩,⟨Z1180,(R u56 Z2851 56),(R (R Z4865 u8 8) u72 72),Z1180⟩,⟨Z1587,Z3280,(R Z5712 u112 112),Z1587⟩⟩,⟨⟨(R Z349 u72 72),Z2049,(R (R Z3976 u8 8) u72 72),Z7464⟩,⟨(R u84 Z1034 84),(R u49 Z2532 49),(R (R Z4774 u8 8) u72 72),(R Z7772 u94 94)⟩,⟨(R u84 Z1238 84),Z2999,(R (R Z4886 u8 8) u72 72),(R u84 Z1238 84)⟩,⟨(R Z1620 u127 127),Z3495,(R Z6597 u94 94),(R Z1620 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u49 (R u1 Z1697 1) 49),Z3641,Z7069⟩,⟨(R u16 Z577 16),(R u107 Z2228 107),(R (R (R Z4029 u8 8) u72 72) u112 112),Z7576⟩,⟨Z1106,(R u49 Z2700 49),(R (R Z4814 u8 8) u72 72),Z1106⟩,⟨(R Z1409 u92 92),(R u45 Z3108 45),(R (R Z5042 u106 106) u112 112),(R Z1409 u92 92)⟩⟩,⟨⟨(R u65 Z117 65),Z1853,Z3761,(R Z7226 u74 74)⟩,⟨(R u16 Z784 16),(R u107 Z2277 107),(R Z4568 u106 106),Z7623⟩,⟨Z1148,(R u56 Z2796 56),(R (R (R Z4848 u8 8) u72 72) u127 127),Z1148⟩,⟨Z1534,Z3268,(R (R Z5483 u102 102) u112 112),Z1534⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u102 102),(R (R Z1969 u6 6) u46 46),Z3873,Z7422⟩,⟨Z936,(R u113 Z2511 113),(R (R Z4741 u8 8) u72 72),Z7674⟩,⟨Z1188,(R u56 Z2856 56),(R (R (R Z4870 u8 8) u72 72) u106 106),Z1188⟩,⟨Z1591,(R u56 Z3284 56),(R (R Z5752 u126 126) u127 127),Z1591⟩⟩,⟨⟨(R (R (R Z455 u74 74) u77 77) u105 105),(R u56 Z2057 56),(R (R Z3995 u8 8) u72 72),Z7485⟩,⟨Z1042,(R u113 Z2553 113),(R (R (R Z4779 u8 8) u72 72) u112 112),(R Z7782 u94 94)⟩,⟨(R u90 Z1281 90),(R u107 Z3033 107),(R (R (R Z4891 u8 8) u72 72) u106 106),(R u90 Z1281 90)⟩,⟨Z1625,Z3501,(R Z6760 u74 74),Z1625⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u16 Z1639 16),Z3533,(R Z6808 u92 92)⟩,⟨(R u107 Z542 107),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R Z4007 u8 8) u72 72),Z7508⟩,⟨Z1089,(R u49 Z2588 49),(R (R Z4801 u8 8) u72 72),(R Z7789 u94 94)⟩,⟨(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94),Z3067,(R (R (R (R Z4897 u8 8) u72 72) u112 112) u127 127),(R (R (R u90 (R Z1354 u74 74) 90) u92 92) u94 94)⟩⟩,⟨⟨(R u65 Z65 65),Z1755,Z3680,(R Z7098 u94 94)⟩,⟨(R (R Z616 u80 80) u92 92),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z4039 u8 8) u72 72),(R Z7595 u92 92)⟩,⟨(R Z1119 u6 6),(R u56 Z2745 56),(R (R (R Z4821 u8 8) u72 72) u112 112),(R Z1119 u6 6)⟩,⟨Z1423,(R Z3181 u46 46),(R Z5230 u112 112),Z1423⟩⟩,⟨⟨Z176,Z1882,Z3793,(R (R Z7258 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 (R u43 Z2383 43) 45),(R Z4640 u102 102),(R (R Z7643 u92 92) u94 94)⟩,⟨Z1155,(R u56 Z2842 56),(R (R (R Z4857 u8 8) u72 72) u126 126),Z1155⟩,⟨Z1579,(R u56 Z3273 56),(R (R Z5580 u112 112) u127 127),Z1579⟩⟩,⟨⟨Z341,Z2029,Z3881,(R Z7449 u92 92)⟩,⟨(R u84 Z1018 84),(R u113 Z2518 113),(R (R Z4748 u8 8) u72 72),(R (R Z7736 u92 92) u94 94)⟩,⟨Z1199,(R u113 Z2928 113),(R (R (R Z4876 u8 8) u72 72) u102 102),Z1199⟩,⟨Z1603,Z3351,(R Z5787 u127 127),Z1603⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1672 u80 80) u92 92) u94 94),Z3589,(R Z6820 u94 94)⟩,⟨(R u107 Z551 107),(R u45 (R u43 Z2113 43) 45),(R (R Z4012 u8 8) u72 72),Z7567⟩,⟨Z1095,(R u56 Z2633 56),(R (R (R Z4805 u8 8) u72 72) u102 102),(R Z7795 u94 94)⟩,⟨Z1362,Z3077,(R Z4932 u112 112),Z1362⟩⟩,⟨⟨(R u1 Z89 1),(R u43 Z1789 43),Z3719,(R Z7140 u94 94)⟩,⟨(R u16 Z732 16),(R u43 Z2246 43),(R (R (R Z4044 u8 8) u72 72) u126 126),(R Z7599 u94 94)⟩,⟨(R u70 Z1127 70),Z2754,(R (R Z4838 u8 8) u72 72),(R u70 Z1127 70)⟩,⟨Z1503,Z3235,(R Z5280 u112 112),Z1503⟩⟩,⟨⟨(R u1 Z206 1),Z1889,Z3858,Z7411⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2456 u46 46),(R Z4728 u127 127),(R Z7653 u94 94)⟩,⟨Z1176,(R u56 Z2847 56),(R (R Z4861 u8 8) u72 72),Z1176⟩,⟨Z1584,Z3277,(R (R Z5697 u106 106) u127 127),Z1584⟩⟩,⟨⟨Z345,(R (R Z2046 u101 101) u111 111),Z3885,(R Z7456 u94 94)⟩,⟨(R u84 Z1027 84),(R u49 Z2526 49),(R (R Z4770 u8 8) u72 72),(R Z7759 u92 92)⟩,⟨(R u84 Z1228 84),Z2963,(R (R (R (R Z4881 u8 8) u72 72) u102 102) u126 126),(R u84 Z1228 84)⟩,⟨Z1610,Z3465,(R (R Z5866 u112 112) u126 126),Z1610⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1677 u80 80) u92 92) u94 94),Z3614,(R Z6852 u94 94)⟩,⟨(R u107 Z558 107),(R u43 Z2213 43),(R (R Z4024 u8 8) u72 72),Z7573⟩,⟨Z1100,(R u84 Z2674 84),(R (R Z4810 u8 8) u72 72),Z7844⟩,⟨Z1397,(R Z3102 u92 92),(R Z5011 u127 127),Z1397⟩⟩,⟨⟨(R u1 Z104 1),(R u107 Z1827 107),Z3758,(R (R Z7193 u74 74) u94 94)⟩,⟨(R (R (R Z774 u77 77) u80 80) u111 111),(R u43 Z2250 43),(R Z4340 u102 102),Z7608⟩,⟨(R u70 Z1137 70),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z4844 u8 8) u72 72) u112 112),(R u70 Z1137 70)⟩,⟨Z1521,Z3265,(R Z5304 u112 112),Z1521⟩⟩,⟨⟨(R u65 Z232 65),Z1955,Z3863,Z7417⟩,⟨(R (R Z907 u20 20) u26 26),(R u113 Z2507 113),(R (R Z4737 u8 8) u72 72),(R Z7658 u94 94)⟩,⟨Z1181,(R u56 Z2852 56),(R (R (R Z4866 u8 8) u72 72) u126 126),Z1181⟩,⟨Z1588,(R u56 Z3281 56),(R Z5744 u112 112),Z1588⟩⟩,⟨⟨(R Z350 u72 72),Z2051,(R (R Z3982 u8 8) u72 72),Z7475⟩,⟨(R (R u84 Z1037 84) u92 92),(R u113 Z2549 113),(R (R (R Z4776 u8 8) u72 72) u102 102),(R Z7775 u94 94)⟩,⟨(R (R Z1251 u72 72) u120 120),(R u43 Z3005 43),(R (R (R Z4887 u8 8) u72 72) u126 126),(R (R Z1251 u72 72) u120 120)⟩,⟨(R Z1621 u127 127),Z3496,(R Z6599 u94 94),(R Z1621 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 (R u65 Z1714 65) 113),Z3649,(R Z7073 u94 94)⟩,⟨(R u16 Z582 16),(R u107 Z2229 107),(R (R (R Z4030 u8 8) u72 72) u112 112),Z7577⟩,⟨Z1108,(R u113 Z2708 113),(R (R Z4815 u8 8) u72 72),Z1108⟩,⟨(R Z1410 u92 92),(R u45 Z3115 45),(R Z5048 u112 112),(R Z1410 u92 92)⟩⟩,⟨⟨(R u65 Z125 65),Z1869,Z3762,(R (R Z7229 u74 74) u94 94)⟩,⟨(R u16 Z787 16),(R u107 Z2278 107),(R Z4572 u112 112),Z7625⟩,⟨Z1149,(R u56 Z2797 56),(R (R Z4849 u8 8) u72 72),Z1149⟩,⟨Z1572,(R u56 Z3269 56),(R Z5527 u112 112),Z1572⟩⟩,⟨⟨Z300,Z1996,Z3874,(R Z7425 u94 94)⟩,⟨(R Z959 u20 20),(R u113 Z2512 113),(R (R (R Z4743 u8 8) u72 72) u102 102),Z7678⟩,⟨Z1189,(R u56 Z2857 56),(R (R (R Z4871 u8 8) u72 72) u112 112),Z1189⟩,⟨Z1592,(R (R (R (R Z3311 u112 112) u120 120) u126 126) u127 127),(R Z5780 u112 112),Z1592⟩⟩,⟨⟨Z512,Z2060,(R (R Z3996 u8 8) u72 72),Z7489⟩,⟨Z1044,(R u113 Z2556 113),(R (R Z4781 u8 8) u72 72),(R Z7783 u94 94)⟩,⟨(R u90 Z1283 90),(R u107 Z3035 107),(R (R (R (R Z4892 u8 8) u72 72) u106 106) u126 126),(R u90 Z1283 90)⟩,⟨(R u16 Z1628 16),Z3506,Z6780,(R u16 Z1628 16)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u16 Z1642 16),Z3534,(R Z6809 u94 94)⟩,⟨(R u107 Z545 107),(R (R (R (R Z2099 u72 72) u102 102) u112 112) u120 120),(R (R Z4008 u8 8) u72 72),(R Z7534 u94 94)⟩,⟨Z1090,(R u49 Z2591 49),(R (R Z4802 u8 8) u72 72),(R Z7790 u94 94)⟩,⟨(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94),Z3070,(R (R (R Z4901 u8 8) u72 72) u126 126),(R (R (R u90 (R Z1356 u74 74) 90) u92 92) u94 94)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R Z1780 u102 102),Z3684,Z7103⟩,⟨(R (R (R Z617 u74 74) u80 80) u92 92),Z2242,(R (R Z4040 u8 8) u72 72),(R Z7596 u92 92)⟩,⟨(R Z1121 u6 6),(R u56 Z2748 56),(R (R Z4823 u8 8) u72 72),(R Z1121 u6 6)⟩,⟨Z1432,(R Z3182 u46 46),(R Z5253 u112 112),Z1432⟩⟩,⟨⟨(R u84 Z181 84),Z1884,Z3794,(R (R Z7261 u74 74) u94 94)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 (R u43 Z2393 43) 45),(R (R Z4648 u102 102) u127 127),(R Z7644 u92 92)⟩,⟨Z1160,(R u56 Z2843 56),(R (R (R Z4858 u8 8) u72 72) u127 127),Z1160⟩,⟨Z1581,Z3274,(R Z5585 u127 127),Z1581⟩⟩,⟨⟨Z342,Z2032,Z3882,(R Z7453 u94 94)⟩,⟨(R u84 Z1019 84),(R u113 Z2520 113),(R (R (R Z4749 u8 8) u72 72) u126 126),(R (R Z7737 u92 92) u94 94)⟩,⟨Z1201,Z2946,(R (R (R (R Z4877 u8 8) u72 72) u102 102) u106 106),Z1201⟩,⟨Z1604,Z3357,(R (R Z5788 u126 126) u127 127),Z1604⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1673 u92 92) u94 94),Z3591,Z6825⟩,⟨(R u107 Z554 107),Z2175,(R (R (R Z4019 u8 8) u72 72) u102 102),(R Z7568 u92 92)⟩,⟨Z1096,(R Z2652 u20 20),(R (R Z4806 u8 8) u72 72),(R Z7796 u94 94)⟩,⟨Z1383,Z3089,(R Z4974 u112 112),Z1383⟩⟩,⟨⟨(R u1 Z91 1),Z1807,Z3735,(R Z7141 u94 94)⟩,⟨Z750,(R u43 Z2247 43),(R (R (R Z4046 u8 8) u72 72) u127 127),(R Z7600 u94 94)⟩,⟨(R u70 Z1131 70),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z4839 u8 8) u72 72),(R u70 Z1131 70)⟩,⟨(R (R Z1514 u94 94) u125 125),Z3236,(R (R Z5287 u102 102) u112 112),(R (R Z1514 u94 94) u125 125)⟩⟩,⟨⟨(R u1 Z207 1),(R u45 Z1892 45),Z3859,(R Z7413 u92 92)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u49 Z2495 49),(R (R Z4732 u126 126) u127 127),(R Z7654 u94 94)⟩,⟨Z1177,(R u56 Z2848 56),(R (R (R Z4862 u8 8) u72 72) u106 106),Z1177⟩,⟨Z1585,(R u56 Z3278 56),(R Z5699 u112 112),Z1585⟩⟩,⟨⟨Z346,(R Z2047 u111 111),(R (R Z3974 u8 8) u72 72),(R Z7457 u94 94)⟩,⟨(R u84 Z1028 84),(R u49 Z2528 49),(R (R Z4772 u8 8) u72 72),(R Z7764 u92 92)⟩,⟨Z1229,(R u90 Z2976 90),(R (R (R (R Z4882 u8 8) u72 72) u102 102) u127 127),Z1229⟩,⟨Z1612,Z3488,(R (R Z5867 u112 112) u127 127),Z1612⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 (R u1 Z1688 1) 49),Z3620,(R Z6855 u94 94)⟩,⟨Z565,(R u43 Z2222 43),(R (R (R Z4026 u8 8) u72 72) u106 106),Z7574⟩,⟨Z1102,(R u49 Z2688 49),(R (R (R Z4811 u8 8) u72 72) u126 126),Z7845⟩,⟨(R Z1407 u92 92),(R Z3103 u92 92),(R (R Z5031 u102 102) u112 112),(R Z1407 u92 92)⟩⟩,⟨⟨(R u65 Z115 65),Z1837,Z3759,(R (R Z7217 u74 74) u92 92)⟩,⟨(R (R Z776 u77 77) u111 111),(R u43 Z2252 43),(R Z4548 u126 126),Z7617⟩,⟨(R u70 Z1140 70),Z2787,(R (R Z4846 u8 8) u72 72),(R u70 Z1140 70)⟩,⟨Z1523,(R u56 Z3266 56),(R (R Z5305 u112 112) u126 126),Z1523⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),(R (R Z1965 u6 6) u46 46),Z3866,Z7418⟩,⟨(R u90 (R u84 Z920 84) 90),(R u113 Z2508 113),(R (R Z4739 u8 8) u72 72),(R Z7659 u94 94)⟩,⟨Z1185,(R u56 Z2853 56),(R (R (R Z4867 u8 8) u72 72) u127 127),Z1185⟩,⟨Z1589,(R u56 Z3282 56),(R (R Z5745 u112 112) u126 126),Z1589⟩⟩,⟨⟨(R Z351 u72 72),(R u56 Z2052 56),(R (R Z3983 u8 8) u72 72),Z7478⟩,⟨(R (R u84 Z1039 84) u92 92),(R u113 Z2550 113),(R (R Z4777 u8 8) u72 72),(R Z7778 u94 94)⟩,⟨Z1254,(R u43 Z3009 43),(R (R (R Z4888 u8 8) u72 72) u127 127),Z1254⟩,⟨(R Z1622 u127 127),Z3498,(R Z6751 u74 74),(R Z1622 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u113 (R u65 Z1720 65) 113),Z3651,Z7078⟩,⟨(R (R (R Z612 u74 74) u80 80) u92 92),(R u107 Z2230 107),(R (R (R Z4031 u8 8) u72 72) u112 112),(R (R Z7588 u92 92) u94 94)⟩,⟨Z1110,(R u113 Z2714 113),(R (R Z4816 u8 8) u72 72),Z1110⟩,⟨(R Z1411 u92 92),(R u45 Z3121 45),(R (R Z5049 u112 112) u126 126),(R Z1411 u92 92)⟩⟩,⟨⟨(R u65 Z127 65),Z1875,Z3763,(R Z7234 u74 74)⟩,⟨(R u16 Z796 16),(R u45 Z2309 45),Z4580,Z7626⟩,⟨Z1151,Z2807,(R (R (R Z4851 u8 8) u72 72) u102 102),Z1151⟩,⟨Z1574,Z3270,(R Z5537 u112 112),Z1574⟩⟩,⟨⟨Z320,Z2017,Z3875,Z7430⟩,⟨(R u84 Z967 84),(R u113 Z2513 113),(R (R Z4744 u8 8) u72 72),Z7683⟩,⟨Z1192,(R u56 Z2859 56),(R (R Z4873 u8 8) u72 72),Z1192⟩,⟨Z1599,(R (R (R (R Z3314 u112 112) u120 120) u126 126) u127 127),(R (R Z5781 u112 112) u126 126),Z1599⟩⟩,⟨⟨(R u43 Z519 43),(R u56 Z2061 56),(R (R Z4002 u8 8) u72 72),(R Z7492 u94 94)⟩,⟨Z1065,(R u113 Z2558 113),(R (R (R Z4782 u8 8) u72 72) u126 126),(R Z7784 u94 94)⟩,⟨(R u90 Z1286 90),Z3052,(R (R (R (R Z4893 u8 8) u72 72) u106 106) u127 127),(R u90 Z1286 90)⟩,⟨(R u16 Z1631 16),Z3517,(R Z6784 u94 94),(R u16 Z1631 16)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1647,Z3560,Z6814⟩,⟨(R u107 Z547 107),(R (R (R (R Z2101 u72 72) u102 102) u112 112) u120 120),(R (R Z4010 u8 8) u72 72),(R Z7535 u94 94)⟩,⟨Z1091,(R u113 Z2614 113),(R (R Z4803 u8 8) u72 72),(R Z7791 u94 94)⟩,⟨(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94),Z3073,(R (R (R Z4902 u8 8) u72 72) u127 127),(R (R (R u90 (R Z1359 u74 74) 90) u92 92) u94 94)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1782 u102 102) u106 106),Z3708,(R Z7109 u94 94)⟩,⟨(R u45 Z634 45),(R u43 Z2243 43),(R (R (R Z4042 u8 8) u72 72) u126 126),(R Z7597 u94 94)⟩,⟨(R u70 Z1124 70),(R u56 Z2749 56),(R (R (R Z4824 u8 8) u72 72) u126 126),(R u70 Z1124 70)⟩,⟨Z1471,Z3232,(R Z5263 u112 112),Z1471⟩⟩,⟨⟨Z182,Z1886,Z3829,(R Z7289 u74 74)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 (R u43 Z2394 43) 45),(R Z4700 u112 112),(R Z7648 u92 92)⟩,⟨Z1167,(R u56 Z2844 56),(R (R Z4859 u8 8) u72 72),Z1167⟩,⟨Z1582,(R u56 Z3275 56),(R Z5658 u112 112),Z1582⟩⟩,⟨⟨Z343,(R (R Z2043 u101 101) u111 111),Z3883,(R Z7454 u94 94)⟩,⟨(R u84 Z1021 84),(R u49 Z2523 49),(R (R (R Z4750 u8 8) u72 72) u127 127),(R (R Z7739 u92 92) u94 94)⟩,⟨(R u56 Z1205 56),Z2952,(R (R (R (R Z4878 u8 8) u72 72) u102 102) u112 112),(R u56 Z1205 56)⟩,⟨Z1606,Z3385,(R (R (R Z5830 u102 102) u112 112) u126 126),Z1606⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1674 u80 80) u92 92) u94 94),Z3596,(R (R Z6839 u92 92) u94 94)⟩,⟨(R u107 Z556 107),(R Z2176 u46 46),(R (R (R Z4020 u8 8) u72 72) u102 102),(R Z7569 u94 94)⟩,⟨Z1097,Z2662,(R (R (R Z4807 u8 8) u72 72) u106 106),Z7804⟩,⟨Z1385,(R Z3100 u92 92),(R Z4997 u112 112),Z1385⟩⟩,⟨⟨(R u1 Z100 1),(R u107 Z1815 107),Z3739,(R Z7144 u94 94)⟩,⟨(R (R (R Z772 u77 77) u80 80) u111 111),(R u43 Z2248 43),(R (R (R Z4047 u8 8) u72 72) u127 127),(R Z7601 u94 94)⟩,⟨(R u70 Z1133 70),(R (R Z2783 u102 102) u120 120),(R (R (R Z4841 u8 8) u72 72) u102 102),(R u70 Z1133 70)⟩,⟨(R (R (R Z1516 u77 77) u94 94) u125 125),Z3237,(R (R Z5290 u102 102) u126 126),(R (R (R Z1516 u77 77) u94 94) u125 125)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R u45 Z1898 45),Z3860,(R Z7414 u94 94)⟩,⟨Z883,(R u49 Z2505 49),(R (R Z4734 u8 8) u72 72),(R Z7655 u94 94)⟩,⟨Z1178,(R u56 Z2850 56),(R (R (R Z4863 u8 8) u72 72) u112 112),Z1178⟩,⟨Z1586,(R u56 Z3279 56),(R (R Z5701 u112 112) u127 127),Z1586⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z2048 u101 101) u111 111),(R (R Z3975 u8 8) u72 72),(R Z7460 u94 94)⟩,⟨(R u84 Z1031 84),(R u49 Z2529 49),(R (R Z4773 u8 8) u72 72),(R Z7765 u92 92)⟩,⟨(R u84 Z1232 84),(R (R Z2993 u106 106) u126 126),(R (R (R Z4884 u8 8) u72 72) u112 112),(R u84 Z1232 84)⟩,⟨Z1615,Z3489,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1615⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u49 (R u1 Z1694 1) 49),Z3633,Z6880⟩,⟨(R u16 Z576 16),(R u43 Z2225 43),(R (R (R Z4028 u8 8) u72 72) u106 106),Z7575⟩,⟨Z1104,(R u49 Z2694 49),(R (R (R Z4812 u8 8) u72 72) u127 127),Z7851⟩,⟨(R Z1408 u92 92),(R Z3104 u92 92),(R (R Z5034 u102 102) u126 126),(R Z1408 u92 92)⟩⟩,⟨⟨(R u65 Z116 65),Z1850,Z3760,(R Z7223 u74 74)⟩,⟨(R u16 Z783 16),(R u107 Z2276 107),(R Z4560 u102 102),Z7619⟩,⟨(R Z1143 u94 94),(R u56 Z2795 56),(R (R (R Z4847 u8 8) u72 72) u126 126),(R Z1143 u94 94)⟩,⟨Z1528,Z3267,(R (R Z5306 u112 112) u127 127),Z1528⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),(R (R Z1967 u6 6) u46 46),Z3868,Z7419⟩,⟨(R u90 (R u84 Z923 84) 90),(R u113 Z2509 113),(R (R Z4740 u8 8) u72 72),Z7669⟩,⟨Z1186,(R u56 Z2854 56),(R (R (R Z4868 u8 8) u72 72) u102 102),Z1186⟩,⟨Z1590,Z3283,(R (R Z5746 u112 112) u127 127),Z1590⟩⟩,⟨⟨(R u1 Z423 1),Z2054,(R (R Z3984 u8 8) u72 72),Z7479⟩,⟨(R (R u84 Z1041 84) u92 92),(R u113 Z2551 113),(R (R (R Z4778 u8 8) u72 72) u106 106),(R Z7781 u94 94)⟩,⟨(R Z1279 u26 26),(R u43 Z3018 43),(R (R (R (R Z4889 u8 8) u72 72) u106 106) u112 112),(R Z1279 u26 26)⟩,⟨(R Z1624 u127 127),Z3500,(R (R Z6755 u74 74) u94 94),(R Z1624 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1742,Z3672,(R Z7086 u94 94)⟩,⟨(R (R Z613 u74 74) u80 80),(R u107 Z2239 107),(R (R (R Z4032 u8 8) u72 72) u112 112),(R Z7592 u92 92)⟩,⟨Z1113,(R u113 Z2720 113),(R (R (R Z4818 u8 8) u72 72) u102 102),Z1113⟩,⟨Z1419,Z3176,(R (R Z5050 u112 112) u127 127),Z1419⟩⟩,⟨⟨Z141,Z1876,Z3769,(R (R (R Z7248 u74 74) u92 92) u94 94)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2310 45),(R Z4584 u126 126),Z7629⟩,⟨Z1152,(R (R Z2835 u120 120) u127 127),(R (R (R Z4853 u8 8) u72 72) u106 106),Z1152⟩,⟨Z1575,Z3271,(R Z5546 u112 112),Z1575⟩⟩,⟨⟨(R Z323 u8 8),Z2020,Z3879,Z7433⟩,⟨Z988,(R u113 Z2515 113),(R (R (R Z4745 u8 8) u72 72) u106 106),(R Z7693 u92 92)⟩,⟨Z1194,(R u56 Z2861 56),(R (R (R Z4874 u8 8) u72 72) u126 126),Z1194⟩,⟨Z1600,(R (R (R Z3316 u112 112) u120 120) u126 126),(R (R Z5782 u112 112) u127 127),Z1600⟩⟩,⟨⟨(R u43 Z522 43),(R u56 Z2063 56),(R (R Z4003 u8 8) u72 72),Z7497⟩,⟨Z1070,(R u49 Z2578 49),(R (R (R Z4783 u8 8) u72 72) u127 127),(R Z7786 u94 94)⟩,⟨Z1306,Z3063,(R (R (R Z4895 u8 8) u72 72) u112 112),Z1306⟩,⟨(R u16 Z1633 16),Z3521,Z6789,(R u16 Z1633 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12275 ok12275)
