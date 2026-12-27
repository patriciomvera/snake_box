import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s14082 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1062939679260966924) (lf 57349) (lf 57349)) (lf 12886466742) (lf 8389615675) (lf 1080977169931173966)) (node (node (lf 1288063580368977934) (lf 12348522552) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1712209) (lf 3350935) (lf 109956800512024)) (node (node (lf 15704875170) (lf 936842186350624810) (lf 15704875170) (lf 15704875170)) (lf 17181712600) (lf 13086474264) (lf 1008898681950650408)) (node (lf 1466419) (lf 68727060930605) (lf 92368640737304) (lf 105561169854522))) (node (node (node (lf 10134610055) (lf 114354578489356) (lf 10134610055) (lf 10134610055)) (lf 106115624272048) (lf 141304224686305) (lf 774711497837576216)) (node (node (lf 88859811084653856798556166) (lf 114362363281476) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 16174948497) (lf 3424597) (lf 1080956277062172702)) (node (node (lf 59927477755949) (lf 8560145035292481929272) (lf 59927477755949) (lf 59927477755949)) (lf 7315726437) (lf 138549404860440) (lf 1135001672419229740)) (node (lf 9076626847213796245654) (lf 7449731119) (lf 100065222246430) (lf 9298167925027583557696))) (node (node (node (lf 2885787659) (lf 1153025967741452302) (lf 2885787659) (lf 2885787659)) (lf 40136939708425) (lf 3293453) (lf 900814488306286616)) (node (node (lf 57727649128487) (lf 6494019616045590200356) (lf 57727649128487) (lf 57727649128487)) (lf 2023641) (lf 3482023) (lf 8053440542)) (node (node (lf 61026184060967) (lf 8781695128555888640080) (lf 61026184060967) (lf 61026184060967)) (lf 7449944167) (lf 878307491996762156) (lf 8855337969871575646252)) (node (lf 12953526441) (lf 141303419363561) (lf 94567664140332) (lf 129751499767816))) (node (node (node (lf 96766755192968) (lf 104465013653546) (lf 96766755192968) (lf 96766755192968)) (lf 8560262142083443753096) (lf 3211559) (lf 1080963973643681816)) (node (node (lf 128104447402121) (lf 1153025969217847332) (lf 128104447402121) (lf 128104447402121)) (lf 15034163400) (lf 3408255) (lf 1008916274136809502)) (node (lf 62126769446957) (lf 108807456308923179341512744) (lf 1008913531800387648) (lf 1135012667535654958)) (node (lf 35738356211743) (lf 16980549875) (lf 1135007171320184886) (lf 11408850956)))) (node (node (node (node (lf 13020446854) (lf 792726996127137804) (lf 13020446854) (lf 13020446854)) (lf 35738356260921) (lf 14020088513050675216444) (lf 1080987065535823968)) (node (node (lf 352291) (lf 17181376568) (lf 352291) (lf 352291)) (lf 62128917192777) (lf 3522881) (lf 113255335444504)) (node (node (lf 26941055131661) (lf 7231979454286396899370) (lf 26941055131661) (lf 26941055131661)) (lf 1892581) (lf 13086605336) (lf 864783495485456424)) (node (lf 1515685) (lf 139104396091621) (lf 9664151576) (lf 123151745450042))) (node (node (node (lf 1122313) (lf 17180360716) (lf 1122313) (lf 1122313)) (lf 1614019) (lf 141304157569248) (lf 864783491727163416)) (node (node (lf 127005875314855) (lf 134154378182736) (lf 127005875314855) (lf 127005875314855)) (lf 132506252353681) (lf 3318163) (lf 94561892663326)) (node (node (lf 59926403915789) (lf 1062953972912341052) (lf 59926403915789) (lf 59926403915789)) (lf 7315693605) (lf 13086703646) (lf 900814488306401324)) (node (lf 35737953558553) (lf 131957436268750) (lf 9664364574) (lf 1008919572671791182))) (node (node (node (lf 147337511018506) (lf 129753378816036) (lf 147337511018506) (lf 147337511018506)) (lf 57729259970569) (lf 3424537) (lf 94566053412888)) (node (node (lf 26940786647049) (lf 8707628904894762926116) (lf 26940786647049) (lf 26940786647049)) (lf 135254427353238) (lf 3408249) (lf 1135007169977434142)) (node (node (lf 61026049810471) (lf 1153055660864077932) (lf 61026049810471) (lf 61026049810471)) (lf 16577798375) (lf 13087211566) (lf 94566053740588)) (node (lf 11585104751533025091634) (lf 132507057856689) (lf 1080958478233501740) (lf 1153014972222357512))) (node (node (node (lf 2080579607) (lf 129753781469226) (lf 2080579607) (lf 2080579607)) (lf 1933520) (lf 3162411) (lf 109955995090968)) (node (node (lf 128104447385737) (lf 8560081975002093977638) (lf 128104447385737) (lf 128104447385737)) (lf 1007691) (lf 3539327) (lf 138546787287070)) (node (lf 132503030833321) (lf 128108474212521) (lf 1080973874818842696) (lf 1080963973643714614)) (node (lf 4362592287) (lf 8121147447) (lf 123154966773818) (lf 12751192076)))) (node (node (node (node (lf 2483134469) (lf 1062942977795899404) (lf 2483134469) (lf 2483134469)) (lf 11806208975238779568176) (lf 17181941996) (lf 1135039057157390448)) (node (node (lf 1466531) (lf 15570108476) (lf 1466531) (lf 1466531)) (lf 14027448465) (lf 3342661) (lf 1080987063388209176)) (node (node (lf 59926403964965) (lf 1153029268155433002) (lf 59926403964965) (lf 59926403964965)) (lf 1925351) (lf 109964249595928) (lf 819749693805674540)) (node (lf 31339772796967) (lf 16980484325) (lf 9664364568) (lf 1135030259721961530))) (node (node (node (lf 92918464454791) (lf 140751447654412) (lf 92918464454791) (lf 92918464454791)) (lf 125357748953282) (lf 141303352131776) (lf 1008898681950502936)) (node (node (lf 1035927981061849222) (lf 17181769832) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 12544308438262711230546) (lf 3473761) (lf 94563637493790)) (node (node (lf 130303739125925) (lf 140750642249788) (lf 130303739125925) (lf 130303739125925)) (lf 16443580645) (lf 13086916638) (lf 1135001672419328044)) (node (lf 66524279136281) (lf 62129856946257) (lf 138548129792030) (lf 138546787582036))) (node (node (node (lf 43433863667727) (lf 104464745218086) (lf 43433863667727) (lf 43433863667727)) (lf 128107668906181) (lf 3440927) (lf 109955994992664)) (node (node (lf 57727112224777) (lf 8560081973902582349860) (lf 57727112224777) (lf 57727112224777)) (lf 8120901717) (lf 3187075) (lf 123151745237022)) (node (lf 91277957943850287122169870) (lf 16577781927) (lf 113262784528442) (lf 864791188308672558)) (node (lf 68723570860077) (lf 141303419117745) (lf 105562780467246) (lf 1044909887320457224))) (node (node (node (lf 31337759301641) (lf 101166881374256) (lf 31337759301641) (lf 31337759301641)) (lf 12322920481182758551622) (lf 3359031) (lf 131948912001048)) (node (node (lf 6789194545579406164104) (lf 1153025969352065062) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1843297) (lf 10939924538) (lf 774711502937882664)) (node (lf 106114751733905) (lf 8855486620552901755048) (lf 123158389325908) (lf 864791192066850870)) (node (lf 34638576082975) (lf 66528440393785) (lf 900825488254632000) (lf 15838576652)))) (node (node (node (node (lf 2617319431) (lf 140749299908620) (lf 2617319431) (lf 2617319431)) (lf 1441187618913452080) (lf 210014909153342) (lf 3892559896)) (node (node (lf 10773348923200854310916) (lf 114361960628286) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 16174948553) (lf 3457359) (lf 774711497837576222)) (node (node (lf 33538393350181) (lf 8560118009296671146032) (lf 33538393350181) (lf 33538393350181)) (lf 1925315) (lf 123158389325848) (lf 94563637510188)) (node (lf 105015642742935) (lf 1957999) (lf 138548129792024) (lf 900825486644019264))) (node (node (node (lf 109960827576454) (lf 114358739402766) (lf 109960827576454) (lf 109960827576454)) (lf 15503843527) (lf 3293449) (lf 94561087356952)) (node (node (lf 22542605918217) (lf 17181818990) (lf 22542605918217) (lf 22542605918217)) (lf 729111) (lf 3309929) (lf 1135001672419213342)) (node (node (lf 129754184655018) (lf 140753461166140) (lf 129754184655018) (lf 129754184655018)) (lf 15906676933) (lf 138551552344094) (lf 8265006130714777223212)) (node (lf 66524279021593) (lf 62129722499121) (lf 1008898685172187176) (lf 93467615510536))) (node (node (node (lf 13825605775) (lf 17181229094) (lf 13825605775) (lf 13825605775)) (lf 8560262142083443769540) (lf 3178789) (lf 100059450884120)) (node (node (lf 128104447402149) (lf 855774093315112996) (lf 128104447402149) (lf 128104447402149)) (lf 6510288921) (lf 3441021) (lf 900825483422728222)) (node (lf 35737416622121) (lf 66528037642313) (lf 131954482479162) (lf 123151745237038)) (node (lf 1564735) (lf 135256306770098) (lf 138548129792046) (lf 1153051256106614792))) (node (node (node (lf 10330573028832560988168) (lf 129754184122416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 114363102445710) (lf 3359035) (lf 1008911876090232856)) (node (node (lf 32438747504683) (lf 1153018273038991402) (lf 32438747504683) (lf 32438747504683)) (lf 193520556769360) (lf 123158389719136) (lf 819747496795750440)) (node (lf 864788446778294416) (lf 7449960491) (lf 123158389522528) (lf 1080963974181027894)) (node (lf 4228309039) (lf 13872496543863466033208) (lf 1008916277358231624) (lf 792723697592205324))))) (node (node (node (node (node (lf 90117) (lf 140748494503948) (lf 90117) (lf 90117)) (lf 1573055) (lf 1007675) (lf 113259362320462)) (node (node (lf 1288063580368977934) (lf 104465953177656) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 53331750412361) (lf 3375425) (lf 1008916274136809496)) (node (node (lf 1417261) (lf 1044928579018129450) (lf 1417261) (lf 1417261)) (lf 17181712592) (lf 92369915805720) (lf 92367030272040)) (node (lf 16308953267) (lf 139104396091627) (lf 94567664025624) (lf 1135012667535654970))) (node (node (node (lf 11208351879) (lf 127550328635404) (lf 11208351879) (lf 11208351879)) (lf 140750441922744) (lf 141304224686273) (lf 92362064068632)) (node (node (lf 88859811120682653817520134) (lf 127557308317776) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 132506252353737) (lf 3490133) (lf 92367030124574)) (node (node (lf 59926672416781) (lf 1153025970560024632) (lf 59926672416781) (lf 59926672416781)) (lf 7047258181) (lf 138551552344088) (lf 7084369473998944649260)) (node (lf 9076653869361651826838) (lf 132507192058063) (lf 9664151582) (lf 1008916274136907848))) (node (node (node (lf 2885804043) (lf 93469494558756) (lf 2885804043) (lf 2885804043)) (lf 57729259986953) (lf 3293455) (lf 94563637493784)) (node (node (lf 57728185999399) (lf 765702100633337892) (lf 57728185999399) (lf 57728185999399)) (lf 1777815) (lf 3506545) (lf 100059450884126)) (node (node (lf 61026184060943) (lf 1153051262549065832) (lf 61026184060943) (lf 61026184060943)) (lf 7047274535) (lf 107213927415852) (lf 900814491527741484)) (node (lf 105565532897448) (lf 141303419363505) (lf 864785696119324716) (lf 17180983304))) (node (node (node (lf 114358941237384) (lf 107763548586026) (lf 114358941237384) (lf 114358941237384)) (lf 15906513093) (lf 3227943) (lf 100063611633688)) (node (node (lf 101716705222821) (lf 1153051257985663012) (lf 101716705222821) (lf 101716705222821)) (lf 761931) (lf 3441023) (lf 1080973869248479262)) (node (lf 62126769446953) (lf 108807751456828358694338600) (lf 107215269593152) (lf 123151745450030)) (node (lf 4362592311) (lf 16980549861) (lf 105562780467258) (lf 11811553292)))) (node (node (node (node (lf 872488965) (lf 93462515236876) (lf 872488965) (lf 872488965)) (lf 35738356260913) (lf 141304224719085) (lf 123154966970464)) (node (node (lf 1351843) (lf 12751192124) (lf 1351843) (lf 1351843)) (lf 14027448521) (lf 3547567) (lf 123151745450008)) (node (node (lf 59926672416811) (lf 8560145027595900534826) (lf 59926672416811) (lf 59926672416811)) (lf 1925349) (lf 10939219992) (lf 1008898681950863400)) (node (lf 2007225) (lf 16980517101) (lf 105562780467224) (lf 131948912214074))) (node (node (node (lf 40134926082057) (lf 1062953972912341004) (lf 40134926082057) (lf 40134926082057)) (lf 1630403) (lf 141304157569216) (lf 900812289282998296)) (node (node (lf 1035927981128999074) (lf 17181573200) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 696403) (lf 3375457) (lf 864785690750451742)) (node (node (lf 59927477723149) (lf 936856480001851452) (lf 59927477723149) (lf 59927477723149)) (lf 7852564517) (lf 107215269134366) (lf 1008900880973905964)) (node (lf 66524816023607) (lf 131957436235982) (lf 123154966773790) (lf 1080987063388209236))) (node (node (node (lf 1206988890263601156) (lf 17181212708) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 57729796874249) (lf 3490073) (lf 1135001672419213336)) (node (node (lf 57727649128485) (lf 1153014974101405732) (lf 57727649128485) (lf 57727649128485)) (lf 1777753) (lf 3424633) (lf 105557411708958)) (node (lf 34637770743823) (lf 15638257863) (lf 1008906383028650038) (lf 1008900882584829996)) (node (lf 11585104751533025091626) (lf 141303419347121) (lf 94567664648236) (lf 8560117987306438590472))) (node (node (node (lf 3691192343) (lf 130853293113386) (lf 3691192343) (lf 3691192343)) (lf 1933508) (lf 3195179) (lf 113254932627480)) (node (node (lf 101716705222793) (lf 8560118003799113007142) (lf 101716705222793) (lf 101716705222793)) (lf 6510321749) (lf 13087408158) (lf 1080987063388209182)) (node (lf 106114751766673) (lf 132506789159081) (lf 109964249989192) (lf 100063611666486)) (node (lf 34638576148527) (lf 974903) (lf 131951059927098) (lf 13153894412)))) (node (node (node (node (lf 4630618117) (lf 140748897206284) (lf 4630618117) (lf 4630618117)) (lf 1441187619047702584) (lf 16980541676) (lf 138548129792120)) (node (node (lf 1351717) (lf 15838576700) (lf 1351717) (lf 1351717)) (lf 114912858284177) (lf 3424585) (lf 123153356161048)) (node (node (lf 33538124898317) (lf 1153035865225297962) (lf 33538124898317) (lf 33538124898317)) (lf 1892547) (lf 113262784528408) (lf 94561892679724)) (node (lf 34638441930791) (lf 15906676909) (lf 123154966773784) (lf 131949449314362))) (node (node (node (lf 110510650499207) (lf 140753058463756) (lf 110510650499207) (lf 110510650499207)) (lf 5302198343) (lf 3252619) (lf 1080956277062172696)) (node (node (lf 1384489) (lf 134156257230956) (lf 1384489) (lf 1384489)) (lf 12544308436063486623812) (lf 3490145) (lf 1008900880973791262)) (node (node (lf 130304007577765) (lf 1044949469739221052) (lf 130304007577765) (lf 130304007577765)) (lf 15638241477) (lf 123158389325854) (lf 7379562415175108132908)) (node (lf 35737953443865) (lf 62129856913489) (lf 819747500822282280) (lf 1080987063925211232))) (node (node (node (lf 9961593105863866925062) (lf 114360350015526) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 119310502109321) (lf 3473695) (lf 5637521432)) (node (node (lf 57728186064937) (lf 8707655926492527198244) (lf 57728186064937) (lf 57728186064937)) (lf 5973385241) (lf 3219847) (lf 131948912001054)) (node (lf 1450033) (lf 15503777959) (lf 13086916666) (lf 100063611633710)) (node (lf 68723839311917) (lf 9445818464107210014928) (lf 123154966773806) (lf 140746615652360))) (node (node (node (lf 1261056275853262856) (lf 11811651632) (lf 1261056275853262856) (lf 1261056275853262856)) (lf 12322920481182758551566) (lf 3424567) (lf 8053538840)) (node (node (lf 8560118009301034123428) (lf 1153051258119880742) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1585320401323098192) (lf 13087408186) (lf 92364614254632)) (node (lf 132504104607913) (lf 1080992019110232232) (lf 131954482479188) (lf 8265042165009354391606)) (node (lf 4228341807) (lf 66528306077753) (lf 1080969473349779520) (lf 15972810764)))) (node (node (node (node (lf 2617368583) (lf 140749836845068) (lf 2617368583) (lf 2617368583)) (lf 106115691389105) (lf 210014909087806) (lf 131948911771672)) (node (node (lf 11611218085) (lf 127556100358206) (lf 11611218085) (lf 11611218085)) (lf 14027399313) (lf 3490127) (lf 819747494782369822)) (node (node (lf 26941055082509) (lf 1062946276330930224) (lf 26941055082509) (lf 26941055082509)) (lf 1925283) (lf 131952334995480) (lf 1008900880973807660)) (node (lf 135802505322663) (lf 7584211023) (lf 92368640737310) (lf 9298086860234290741312))) (node (node (node (lf 109962438189190) (lf 17181032462) (lf 109962438189190) (lf 109962438189190)) (lf 13893165191) (lf 3326217) (lf 819749693805658136)) (node (node (lf 57727112241189) (lf 6494001601647080685604) (lf 57727112241189) (lf 57727112241189)) (lf 974871) (lf 3285391) (lf 100059182383134)) (node (node (lf 129753983303844) (lf 1153049060707205182) (lf 129753983303844) (lf 129753983303844)) (lf 15906676901) (lf 1008913530189774888) (lf 8855301941074556616748)) (node (lf 11511308769138242404392) (lf 13577312605488510992432) (lf 92368641392680) (lf 9127297032))) (node (node (node (lf 97316511015049) (lf 96768432144426) (lf 97316511015049) (lf 97316511015049)) (lf 7969930299079227113608) (lf 3227941) (lf 864791188308672536)) (node (node (lf 97318121824393) (lf 936838887815741476) (lf 97318121824393) (lf 97318121824393)) (lf 8120901705) (lf 3506557) (lf 1080969471201902622)) (node (lf 62125695688745) (lf 66528037642281) (lf 13087211578) (lf 8053538862)) (node (lf 35738356244527) (lf 2007157) (lf 100065222279222) (lf 78069352218636))) (node (node (node (lf 157232243326990) (lf 17181311024) (lf 157232243326990) (lf 157232243326990)) (lf 130855844044942) (lf 3391803) (lf 1080969471201902616)) (node (node (lf 90068884478223274941366282) (lf 828755793951522858) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 141302345441489) (lf 131954482741360) (lf 8264961092519480180776)) (node (lf 1080969475564863656) (lf 16040960235) (lf 131954482544752) (lf 105558753935418)) (node (lf 4228309023) (lf 13872496543862660726840) (lf 1080973871396290632) (lf 90163980304396))))) (node (node (node (node (node (lf 90119) (lf 91263491948556) (lf 90119) (lf 90119)) (lf 1564854) (lf 2072701) (lf 1135020365459718222)) (node (node (lf 303139) (lf 114361557975096) (lf 303139) (lf 303139)) (lf 62127843434569) (lf 3440961) (lf 1080973869248479256)) (node (node (lf 26941055131685) (lf 1062942977796046890) (lf 26941055131685) (lf 26941055131685)) (lf 140752589619408) (lf 107213658325016) (lf 1134999473396072488)) (node (lf 1466533) (lf 16175177963) (lf 9664053272) (lf 1008916274136809530))) (node (node (node (lf 13356032135) (lf 129749620326412) (lf 13356032135) (lf 13356032135)) (lf 140750441873584) (lf 141304224555201) (lf 819747494782369816)) (node (node (lf 88859811120685952352403462) (lf 129756331606096) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 123709085524113) (lf 3359063) (lf 94561087356958)) (node (node (lf 33538124849165) (lf 1153049060304551992) (lf 33538124849165) (lf 33538124849165)) (lf 7047258149) (lf 107213658325022) (lf 819749698234925100)) (node (lf 1515577) (lf 1080995317913796814) (lf 105562780467230) (lf 109959216529480))) (node (node (node (lf 1206988890263601156) (lf 11006345252) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 57729796874309) (lf 3375385) (lf 1008900880973791256)) (node (node (lf 57727112241161) (lf 7010528450110397169700) (lf 57727112241161) (lf 57727112241161)) (lf 2023623) (lf 3252619) (lf 864791188308672542)) (node (node (lf 34637770743847) (lf 9003083092232709718120) (lf 34637770743847) (lf 34637770743847)) (lf 7449927719) (lf 13086703662) (lf 9298059827641410191404)) (node (lf 34638710399019) (lf 132507191877809) (lf 900814493138354220) (lf 8560036922513145774088))) (node (node (node (lf 114361021636750) (lf 114360618450986) (lf 114361021636750) (lf 114361021636750)) (lf 15839396036) (lf 3260711) (lf 1135007169977434136)) (node (node (lf 97318121808009) (lf 1153014974235623462) (lf 97318121808009) (lf 97318121808009)) (lf 1007709) (lf 3473791) (lf 109959216431134)) (node (lf 106114751766697) (lf 132506789404841) (lf 109964249694280) (lf 864791188308705334)) (node (lf 35738356146207) (lf 138554908754148) (lf 113259361976378) (lf 12348489740)))) (node (node (node (node (lf 2483101701) (lf 855777391849848844) (lf 2483101701) (lf 2483101701)) (lf 35738356228145) (lf 140754468897004) (lf 1135030261064368224)) (node (node (lf 1368227) (lf 13153894460) (lf 1368227) (lf 1368227)) (lf 15101206735) (lf 3178821) (lf 131948912214040)) (node (node (lf 33538124898341) (lf 8707718980185845383210) (lf 33538124898341) (lf 33538124898341)) (lf 1876163) (lf 13086703640) (lf 8855446054063609479208)) (node (lf 2007205) (lf 139104396091565) (lf 109960827043864) (lf 1080987063388209210))) (node (node (node (lf 9740205152082650513412) (lf 140750239547404) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 1613893) (lf 141304157438144) (lf 927833887449874456)) (node (node (lf 1035920284480454790) (lf 129757942218856) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 102762974726248130400632900) (lf 3408225) (lf 900814488306286622)) (node (node (lf 97318390292645) (lf 1044942872669356092) (lf 97318390292645) (lf 97318390292645)) (lf 6778560549) (lf 109964249595934) (lf 1080958476085575724)) (node (lf 31339772715033) (lf 1974385) (lf 131951059927070) (lf 123153356161108))) (node (node (node (lf 147337511018500) (lf 93469628776486) (lf 147337511018500) (lf 147337511018500)) (lf 99135754527527676485877828) (lf 3359007) (lf 100059182383128)) (node (node (lf 31338833158153) (lf 6789194542823244169252) (lf 31338833158153) (lf 31338833158153)) (lf 6510288981) (lf 3449251) (lf 109955995090974)) (node (lf 61027123585067) (lf 15638257831) (lf 1008913531129298998) (lf 1135001672419835948)) (node (lf 35738222026797) (lf 132507057660081) (lf 100065222246446) (lf 882780298319200264))) (node (node (node (lf 3691241495) (lf 134151828045866) (lf 3691241495) (lf 3691241495)) (lf 15839396036) (lf 3309867) (lf 5637619736)) (node (node (lf 128105521225897) (lf 882796790993616934) (lf 128105521225897) (lf 128105521225897)) (lf 8389402717) (lf 107213927612460) (lf 131949449314334)) (node (lf 132504104607917) (lf 1080992019110461640) (lf 113262784872526) (lf 1135007169977466934)) (node (lf 34638576148511) (lf 16577880247) (lf 9664659514) (lf 13959299084)))) (node (node (node (node (lf 4630814725) (lf 96761050169356) (lf 4630814725) (lf 4630814725)) (lf 1441187619047702576) (lf 140754468897004) (lf 94560953024536)) (node (node (lf 10773348923201055662114) (lf 15972810812) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 132505178595473) (lf 3359055) (lf 1135039055815114776)) (node (node (lf 59927477723179) (lf 1153049059365027882) (lf 59927477723179) (lf 59927477723179)) (lf 1892515) (lf 10939432984) (lf 864785690750468140)) (node (lf 93696104730989123407757334) (lf 16980484269) (lf 131951059927064) (lf 138546787582010))) (node (node (node (lf 110512261177481) (lf 140753326931980) (lf 110512261177481) (lf 110512261177481)) (lf 13893181639) (lf 3514795) (lf 92367030124568)) (node (node (lf 26940786663461) (lf 17181802604) (lf 26940786663461) (lf 26940786663461)) (lf 729159) (lf 3514795) (lf 1080958476085461022)) (node (node (lf 96768634470564) (lf 140753058463804) (lf 96768634470564) (lf 96768634470564)) (lf 15638241445) (lf 131954482479134) (lf 7600923344060025405484)) (node (lf 66524816023593) (lf 62129722695761) (lf 92368640884776) (lf 9126903816))) (node (node (node (lf 113809185431687) (lf 129753513033766) (lf 113809185431687) (lf 113809185431687)) (lf 128107668971721) (lf 3490079) (lf 123151745138712)) (node (node (lf 57727649128457) (lf 1153018272636338212) (lf 57727649128457) (lf 57727649128457)) (lf 6510288969) (lf 3391869) (lf 8053538846)) (node (lf 35737416622125) (lf 9076870068535266164902) (lf 123156241842234) (lf 105557411708974)) (node (lf 1423205656064114732) (lf 8892402629997261095088) (lf 131951059927086) (lf 1153025967338799112))) (node (node (node (lf 1261056277933662230) (lf 104465416306736) (lf 1261056277933662230) (lf 1261056277933662230)) (lf 12322920481182758518798) (lf 3522871) (lf 138546787074072)) (node (node (lf 8560118005452542083208) (lf 792726996932493354) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 1585320401323098192) (lf 107215269789760) (lf 1008898681950552104)) (node (lf 132503030800529) (lf 1080992018976014504) (lf 13087211604) (lf 1008906378532257846)) (node (lf 4228341791) (lf 13872496543863466164312) (lf 105562780926016) (lf 2097164)))) (node (node (node (node (lf 9597689991) (lf 104457765879820) (lf 9597689991) (lf 9597689991)) (lf 141300197744817) (lf 210014640652350) (lf 8053309464)) (node (node (lf 1026915284316102818) (lf 130854635290686) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16175079633) (lf 3375445) (lf 864783491727163422)) (node (node (lf 59926672416805) (lf 140749300006960) (lf 59926672416805) (lf 59926672416805)) (lf 1990851) (lf 131954482479128) (lf 1080958476085477420)) (node (lf 7010591510958326464662) (lf 7584210991) (lf 94567664025630) (lf 1008911876090396736))) (node (node (node (lf 109962438246537) (lf 747675607495917582) (lf 109962438246537) (lf 109962438246537)) (lf 8486430125394151096454) (lf 3178765) (lf 94561892663320)) (node (node (lf 31339370061863) (lf 6789149506826970382372) (lf 31339370061863) (lf 31339370061863)) (lf 12618104419557378146326) (lf 3375473) (lf 3892690974)) (node (node (lf 129754184655012) (lf 1153052359242137662) (lf 129754184655012) (lf 129754184655012)) (lf 16443547845) (lf 864785690750451747) (lf 864785694508711980)) (node (lf 12953526455) (lf 13577312605488242360368) (lf 94567664042028) (lf 114358336749576))) (node (node (node (lf 114910844559503) (lf 101166478721066) (lf 114910844559503) (lf 114910844559503)) (lf 8560226109437932765320) (lf 3309861) (lf 100061195714584)) (node (node (lf 128104984289447) (lf 1062939679261163556) (lf 128104984289447) (lf 128104984289447)) (lf 8120901657) (lf 3359103) (lf 1135012667535654942)) (node (lf 62126769446959) (lf 62129453998121) (lf 138551552344122) (lf 105558753935406)) (node (lf 35738356244511) (lf 68727597867093) (lf 1008906381753581622) (lf 11006148620))) (node (node (node (lf 157234323775510) (lf 104465550524466) (lf 157234323775510) (lf 157234323775510)) (lf 1071971074416623758) (lf 3195197) (lf 105561169854488)) (node (node (lf 11544125602) (lf 1153022671085568042) (lf 11544125602) (lf 11544125602)) (lf 140752589619408) (lf 13087408248) (lf 819747499211669544)) (node (lf 1080961228892078224) (lf 15906726059) (lf 138551552344184) (lf 1008911876090232890)) (node (lf 4228243487) (lf 13872496542763149099064) (lf 109960827437128) (lf 855774093314916364))))) (node (node (node (node (node (lf 1597575) (lf 140748628738060) (lf 1597575) (lf 1597575)) (lf 1581121) (lf 14020088513050675347548) (lf 9664659540)) (node (node (lf 319523) (lf 129754720993336) (lf 319523) (lf 319523)) (lf 62128917192783) (lf 3506497) (lf 1135017065582231576)) (node (node (lf 33538393350187) (lf 140748897353770) (lf 33538393350187) (lf 33538393350187)) (lf 876647) (lf 107213926793240) (lf 8265006128515753967656)) (node (lf 2007219) (lf 16980484331) (lf 100065222246424) (lf 109959216431162))) (node (node (node (lf 7305658333200028598407) (lf 130849266171916) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 565315) (lf 141303419248833) (lf 92362869375000)) (node (node (lf 100616656707719) (lf 130855843250256) (lf 100616656707719) (lf 100616656707719)) (lf 132505178546321) (lf 3424599) (lf 819749693805658142)) (node (node (lf 59927477723173) (lf 1153051259327840312) (lf 59927477723173) (lf 59927477723173)) (lf 7315693637) (lf 107213926793246) (lf 864785690750566444)) (node (lf 35737953558569) (lf 131957436268774) (lf 109960827043870) (lf 1008916275747618888))) (node (node (node (lf 1206988890263601156) (lf 114360215797796) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 44535120437257) (lf 3408153) (lf 1080958476085461016)) (node (node (lf 31339370061861) (lf 7674611236765148987428) (lf 31339370061861) (lf 31339370061861)) (lf 2023575) (lf 3375481) (lf 1080963973643681822)) (node (node (lf 25841409253391) (lf 1153052362060709992) (lf 25841409253391) (lf 25841409253391)) (lf 16040927463) (lf 123158389325870) (lf 1008900880974118956)) (node (lf 33539064487979) (lf 132507057856721) (lf 927836090902626348) (lf 7010528434717234380808))) (node (node (node (lf 114361021636744) (lf 127554758180906) (lf 114361021636744) (lf 114361021636744)) (lf 1704132) (lf 3309863) (lf 105557411708952)) (node (node (lf 128104984289445) (lf 6789194543922755797030) (lf 128104984289445) (lf 128104984289445)) (lf 1007699) (lf 3506559) (lf 131948912214046)) (node (lf 97318390276241) (lf 128108608430249) (lf 1008916280780783688) (lf 1008906378532044854)) (node (lf 4362592303) (lf 991351) (lf 9664364602) (lf 491532)))) (node (node (node (node (lf 4630585349) (lf 936842186350477324) (lf 4630585349) (lf 4630585349)) (lf 35738222010417) (lf 17181942004) (lf 131951059992688)) (node (node (lf 1400995) (lf 13959299132) (lf 1400995) (lf 1400995)) (lf 16174948559) (lf 3195205) (lf 8053751832)) (node (node (lf 24741897609229) (lf 1153025969620500522) (lf 24741897609229) (lf 24741897609229)) (lf 1876131) (lf 109962102112280) (lf 9298167911833444024360)) (node (lf 134152768077988) (lf 16175177901) (lf 113259361976344) (lf 123153356161082))) (node (node (node (lf 79791760605869319544422404) (lf 140750642249740) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 11953940559313576148996) (lf 1157563658807279808) (lf 92364614205464)) (node (node (lf 8486322021408760414342) (lf 130857453863016) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 12544200349672429731908) (lf 3440993) (lf 927836086473162782)) (node (node (lf 130304007577771) (lf 1071964470836232252) (lf 130304007577771) (lf 130304007577771)) (lf 15906709733) (lf 113262784528414) (lf 94566053527596)) (node (lf 66524279136297) (lf 62129856946281) (lf 9664659486) (lf 131949449314388))) (node (node (node (lf 1171471) (lf 11140562982) (lf 1171471) (lf 1171471)) (lf 128106595147973) (lf 3408159) (lf 3892690968)) (node (node (lf 57728185999397) (lf 792723698397610020) (lf 57728185999397) (lf 57728185999397)) (lf 5973385289) (lf 3506553) (lf 5637619742)) (node (lf 61026049810447) (lf 16040911015) (lf 109964249595962) (lf 100059450884142)) (node (lf 68723839311931) (lf 141303419314353) (lf 9664151598) (lf 936823494652952584))) (node (node (node (lf 12282159239) (lf 17181261866) (lf 12282159239) (lf 12282159239)) (lf 61028331806735) (lf 3457327) (lf 123151745237016)) (node (node (lf 128105521160329) (lf 140748628918310) (lf 128105521160329) (lf 128105521160329)) (lf 8389369941) (lf 13087408174) (lf 774711498777133096)) (node (lf 132503030833297) (lf 1080992019110461608) (lf 123156241842260) (lf 8265006136212335362102)) (node (lf 4228341815) (lf 16577781943) (lf 138548129792058) (lf 15570108428)))) (node (node (node (node (lf 1006706695) (lf 1062946276330831884) (lf 1006706695) (lf 1006706695)) (lf 1441187619047669808) (lf 210014909153390) (lf 100059182252056)) (node (node (lf 88255274378863047984037892) (lf 2097212) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15101206729) (lf 3440975) (lf 138546787581976)) (node (node (lf 59926403964941) (lf 1153051258388316202) (lf 59926403964941) (lf 59926403964941)) (lf 1990891) (lf 13086916632) (lf 900814488306303020)) (node (lf 105015777091751) (lf 9298240007368016167084) (lf 9664659480) (lf 8265042170506912530496))) (node (node (node (lf 92368641532038) (lf 140753863868428) (lf 92368641532038) (lf 92368641532038)) (lf 13490512007) (lf 3227913) (lf 1134999473395925016)) (node (node (lf 31338833174565) (lf 134156391448686) (lf 31338833174565) (lf 31338833174565)) (lf 974937) (lf 3539297) (lf 94566053412894)) (node (node (lf 1062946280693907620) (lf 140753326932028) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 16443613413) (lf 13087211550) (lf 864785692092792876)) (node (lf 66524816023577) (lf 62129722695729) (lf 900812294115098664) (lf 140746615259144))) (node (node (node (lf 9664848006) (lf 130853024677926) (lf 9664848006) (lf 9664848006)) (lf 128107132035209) (lf 3522847) (lf 138546786975768)) (node (node (lf 97318121824421) (lf 8560118002699601379364) (lf 97318121824421) (lf 97318121824421)) (lf 8120967257) (lf 3416479) (lf 138546787074078)) (node (lf 62125695688749) (lf 1908841) (lf 123158389325882) (lf 109955995090990)) (node (lf 1423205656265465900) (lf 9445818463007429755056) (lf 9664659502) (lf 1153049057083326472))) (node (node (node (lf 10330573028832560988168) (lf 114361021104176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 130855844044998) (lf 3277113) (lf 105558753935384)) (node (node (lf 8560118009301034107016) (lf 8707655929791062081578) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 193520556802136) (lf 109964250185800) (lf 7084369471799921393704)) (node (lf 132504104607889) (lf 7315742763) (lf 1080987068958376032) (lf 8855446061760190873654)) (node (lf 34638307647519) (lf 13872496543863466164280) (lf 1135012668878323776) (lf 765702099425329164)))) (node (node (node (node (lf 11208302727) (lf 107756703416332) (lf 11208302727) (lf 11208302727)) (lf 141300197695665) (lf 1720442135784570942) (lf 138546786844696)) (node (node (lf 30239724216359) (lf 17181425726) (lf 30239724216359) (lf 30239724216359)) (lf 15101206673) (lf 3391829) (lf 900812289282998302)) (node (node (lf 33538393350157) (lf 1153025970023153712) (lf 33538393350157) (lf 33538393350157)) (lf 8929278100447367282850) (lf 13087211544) (lf 94566053429292)) (node (lf 9076653869361651925158) (lf 62129856700463) (lf 9664053278) (lf 8855446067257749012544))) (node (node (node (lf 1006739467) (lf 1044913185855340558) (lf 1006739467) (lf 1006739467)) (lf 1646665) (lf 3244301) (lf 864785690750451736)) (node (node (lf 26940786663433) (lf 8560036937906308562980) (lf 26940786663433) (lf 26940786663433)) (lf 1777863) (lf 3457393) (lf 105557411610654)) (node (node (lf 26941189349391) (lf 1153051260133146692) (lf 26941189349391) (lf 26941189349391)) (lf 15369543845) (lf 864785697394393132) (lf 9298023798844391161900)) (node (lf 12416639145) (lf 132507192107185) (lf 819749699845537836) (lf 127552476479496))) (node (node (node (lf 114910844559497) (lf 11408998442) (lf 114910844559497) (lf 114910844559497)) (lf 8560262142083443769480) (lf 3162407) (lf 1008906378532012056)) (node (node (lf 128105521160359) (lf 140748494700580) (lf 128105521160359) (lf 128105521160359)) (lf 15101272265) (lf 3383707) (lf 109956800512030)) (node (lf 35737416605737) (lf 66527500509225) (lf 1008911880586788928) (lf 1008911876090232878)) (node (lf 4362592315) (lf 66528306045013) (lf 100065222787126) (lf 11140382732))) (node (node (node (lf 157234323775502) (lf 114361155321906) (lf 157234323775502) (lf 157234323775502)) (lf 130855776862350) (lf 3244349) (lf 1135012667535654936)) (node (node (lf 128654404575394) (lf 855777391849996330) (lf 128654404575394) (lf 128654404575394)) (lf 15101264080) (lf 138551552508028) (lf 92364614352936)) (node (lf 1080969475564863632) (lf 1941613) (lf 9663922200) (lf 1080969471201902650)) (node (lf 12886466742) (lf 1024123) (lf 1135017066924834888) (lf 936838887815544844))))))
set_option maxRecDepth 524288 in
private def p14082 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xd6439d8421060525ae1cf827483171cf439b873f07ba062c4544959910a00a415484df0c7e1cdc39e82a506061ccc15d873f08421cec1ac88a301da019a15dc2d307ba0bbc158898912c20aec4e347bf880607b44ab44df8e72137c39b46a1809e01ea32dc3251295137e175863f05b20aa444282f5095e112403a806b037e1c8a269c2eb07ba0bd44b182b0888f111c03941a3814e068a25ac4b50e69133616e82f88997061406c81a0898b0dfc13444b5896a01ea04fc3eb013d12ee16c89b2895307d44ac4097865a025a253c08712e908be0da865a81f7031435040a1810e0282052c0870149022604480fa844f089c11742b385560aca04ac08501290ac615582b0855b0aac1564437898a10da247c4d3091d11f6269847c857b133415e4491899a132a23cc4df08f112062408490888712a42214439895210e223bc4bb08ed0af625382bc8d3f0d0c051c0870145136e21089bc8163023405844d7811225da26ac08f0d3d08c61148230813b022c04e40af811a02ba07ec08f01f902b604680ac81570234055423d845608f2080c08f020103fe04780fe89a30b7c26d449f811a134217ec12d12d50bce16f82fc85530bcc31f86210e7a1efc2e182dd03720a94154873306060d7c39b842105561cfc1ee82ef07fe0ff426484d7093e13541568407045a0dfc13247bf8f7e170c4f9c29f06051efe2e1863f0c420a94399802b04c21cf439d835b0f7e26d415f82fb11460a1439a825100aa00ea4f8c39b083527be25283f88e4f01a435542f38e6e1ce44a784ab09be1aac1798726889f11ec22744db852e0bfa251c4a309b51bc603486f080fb01a403e49ed85120ef24f5c97f042d124e266849287130e241c1831e89bb0fec26384df09ba10624f4c98507f5279e20181ef07d610624d0c9a105720adc4ab49e5835e12161f483fa855f0aac157444d842e120c24284df099a1134265807d05760fea4f1c1b5042d063e045818e93470a24143873312ba1cd206ac1e907ce06d403482dd01aa268a4f0c06900e9273e0fd894c896b014438a44a3896a128a24ac4df092927061f389c092d3023c4b4409f83f2027a4e0c39d077a10744cd84bc8983112424244bf898212fa4c6c15903ce085a06ac4df0906131c222821707f6035403c409f813e0652237c4e5098211ba378c40107ce1bc24c0c1dd00d2084c4c0898c8de307d44ab46ef939a0fe234cc2ed07fe27020cfc2ef0d3106760ce82c7033d1a661ff83e705560b441ee89ce8c431a6437786f10c42277e03489dd87ce276e0fa840312af255c03e42f388060bca4ecc2ab07ba0ac24ebc07d1302085a4eac97f0429274e1f38403083127461f383f8939f0ac424f84a309ae12d426484e109b60fd420b83af080d27364b084c89397108c0bb822493170f9c4c549c985ae126e176849a88f7135c23d447189be11c24e3c4c907f112964cd84c68917137c25282bc8913122c2444499898212624e2c38b13870a84134495583f625524e0c419137f267417b49bd85520c0a4d4c4250601267e16d835907f50bce0fa899e852b0b5414482f284fb0a5413e499587fe26524aac3ff12aa2532259c483090e137c25a844d096626a403e49bb83d20e740ae8215090626e626f844d09ba01f415d841c936f264c03484b700fa115e2458456936b0a7c17f4473899a11ca4ccc4af08931334224495592aa26524c1c98300f9263e0f1898f133125fe4bf84dc93670bd425584df00d207c44d149a5934a11324adc95b00f926c61488266935f220c1078874935b12d4259495b92b601d24d5c069131908de11b82c893530ae417b49a7873a106a4d2c4df0955268e226807c93430bdc25584df133f113426e895e93130b4c155898888eb122c23a499d8956266e26f84dc93330fac0f18418932f12ac4a7499587d607ec20c499385b20bda4c8c419131f137426f8483042526360ee807c8813128c25a84db0811128626684a093170ffc4be841909aa135c2704989856201d4223c49f09ae111a4afc95f00f9126e20482f70936135222ac4b508a9261e1fc8985896612d4267498384262606226897f89be120a4bec3ff0811025e00a809686a706dc16e807886a30d4c1a882c8889712d4225497b865e0dba4bcc33106dd02c61a680b092ef0de40a7804301f513461a680dd09a125d6021814701f50266042809892e708dc004404b8082012a1bdc37b072d02c601180b092e30cec1cb496f804a0b224b6c34706e1134601180ac88bf134422f4463868e0dba219c43308c5068e03781a288d71184269846a92d7035c045809d061603fa4b4c37d01fd259e114833f046111a62688468888312a4220496581160cfc04e445b898a116a00dc0890036051c05046e389be1132351c1b5035606dc312465b835e06e432d46a180320d0c050469f86fa04021bac16f00c90dce1b9869f0dca0d6c37142a585be0a9417f437386e61a8c1ac86a086e70d741af86ec84c30dd4184837284a30a3413c424f84a2093c164425d84c20afc12e4963895a258626b849e8937135c2564435886a126a4afc2bb0831257611a828b04f10eae11a827c85fb0a5c17e43a987560c441d4495b889a137c2224959880601fc4abc41912ab115425a84e692a70e1c1c8831e92a307844a6494f859a0bac17b494d80da01f24a5c085012d) (q (ReplayFast.packedGroup 6 0x58c0b08620945f1b8c517498383d2260a4ebc1e913ad28be0f4807c93d7077c4f58a2887fb1b8c03f43f785ba06dc1fd408d812202340d042b787ee0adc1fe4a1f85a2287a516c293046928ae15f82fe940303bc2f049f986b60d64315446385ae280207bc1c101ed0cc619884628d1f262434742ad85ba0ab219ec33d0461025e16e89f8810b021404b4a298806077c19b4271850608cc13849af935e08241058870944f10944f94a2582d604f250ec319061a28741cb8a2384520a8413349f5859a27d2510c1d90441287e1ee8446943b08a41354a1b8536099a13fc3a704fd2866072809c942f0e342084a0b941615da3e2c7c511ad203e14387ff8ffe203a50ac1f512bd284e0b982248127024c4618127119103de04d816501ed28160db8a04888f0bbc22382b089a70b5c2694a1185ca26da39ec2dd0e7a0ab24bfc3c3075103ee06b83350139021e04380fa832f085c4bf841c81570d340cb80aa81c30cd4074809c815f03840574a07881e281c20940af869a007c057453f87d614fa507c2ed06d11b0e0f481e303be1b0a504c45d088201121b0c2eb06d10d3e00c8a0881b7036c00f834f0159052e0a5804301110d061a08360941b05b42144a09868a0282503c38d08611bbe16686ee92530df409780fe920300444a548db8742106a467c2d5140d231e16a82f88c7f100c31f47cb902a233c094891a8f8b1f2c05b80cd0f891f2e3e580b911d5200e401891d11aa049440c48039006237c08d88289007046408f8802904320844658813024a241a410c8210226043440148219412237a3ffc7ff11b6043c41047ff822604343ff480f9202203c09288c6921b049442548c3921a230c40581110ff5230e08b88c2921b209446e810f120923264868113024a2322486c811021a2002415c929141a2434089882a941b0454095880c925324a447f81171039282e2bc83590acd2826414810f120d27a63f0810d0fb9230e09488c292e325c41fd496385ae0d6c4f482f68e470b5c17b427384e60b8c17a41fb80da0fa416b81fb12c61c8c17b4a0785da0bd2502c2dd00e90ba617482709407062c030494d8536019a355c6ab12991dae01a876a94030f9c24249ff87d61a624c3c98705ed27f61ca841093f700b421c84b893f30b4416d868093ef0d6445847338e66020a4fac2ef07ba102415849ef87d21efa4f2c0f9121d273e07e86ba938f116c21f48c1826a135409e476b86d60a9c12e474f871a04f235dc6bb0ed61d3c47a812510111dae082811b0232202a3a7c10d021e205235dc6bb119e1fe408988c08d771aec3fb811f11851aee08481070ff507be0f786bb03fa07cc36146bb8d7607d43a741ef83f207bc0fd86bc8ea70d644e046c18d821dac0f987528d8307e43ad81ed0d81262616b8988826f0e3409b49b38dc601840278082934b01a44ad49a3894a0fea4d0c2e505ed1876036806b0c39262616882dd0d150d2e1a583490591261617582b092fb0b5c3d6c2dd05b61a0a347c68f05b21eb24bbc10d023223e2242c2eb090925d61f387be8947128c4be441987fe27bc20c4971930a0bd24b1c2e512ad25660b2813c88eb11d427447bf85a20f7417784848e7f0a74181473d894a279a39dc3dd07f11ce61ce841c8e6f0df44b8473583fa1c62399c23704e91c9e20181f308311c8e1f884aa8e2b26144a746ef85d60bd2355c9a5129d1a8635484030d4a18fe0f989a68b8707c403f45418c7a0da60fa840313410d9e1b38369063d08f611e82c88a7f01b43df453d935a0bda206c95308190f5e1c582a107ad137e118833904d113361f9888689970d7c4f244c3809e09e206cc3eb01b112d645188530176211a245c1ed129903ce00f80f2890b1bbc158447f83ea01f2223c4a3080d10d615182df05fd105e22382b087db06fc44440a981520fbc1aa42378932114a010c021046d0f661ff841683070fb40c183d887e31b8c4e743df87fe0f561f3841680e301c42e1433787ce1062156c1b1090908d611a827885530f9c34c4251866e0e5a120c6e30d410256037800880e302540388281055218fc4da83030e6e0b2c39e825102ea108439f82ef07ba09041f383ff093a2584250899b0992136420b83f5080e0e641ab837f07a909464da873d05020afc26887330e760a1439a825104ee013c1cc86ab0e2a01a41f381fd083a139c040c455010109061ee82ef0561062e0188008812b01c439c82410e660a0c39a80950e7a18fc14082d9136209a4116838b0e7e062c39b42418552025439e873900e20a0431f803506d60974116873705d60b640c5873f0716253c2568961055a075e1ed841283170bac1ee894f12c60ab204ac73900e214fc2a0873b13460a1c39a8055001101c6038829f0129061e21a84c2812b18fc39380950d5503be1f380d987fe106204ac63f0e721cf403884cd09561b8c14884b480e301c407782a90c7e1cf40d887230e7a1cdc0d280b30a7e150417f82c10586061c45483dd07be0fcc45180d908fe116c2658095108d061e0c381a1014e0022038c7370e7218fc16c873d09a603bc29e82a905560bac17a84ab095a258415782b107e20fcc451807108fe03660eb888e80e30b64059845b086e025c42380e901b21ef44298071001e00642458241005903be15484df12b21cf444287bd01de00d445187330316) (ReplayFast.packedGroup 6 0x1bec3ba854b0a9a05c452d80090442127401881d91365020e0dc8447010602340b8824f0542270c1338067067200d4118408d8802296431086f514b6074407c81f101e61272041c447143a1554380800902e200c432b824e80f7296c51d849c80e706e40d282ed132612bc22484ad12c212ac37182dd00d2020c03d8a5b00e6076402780290442018c0b882810dfe12ec379408385da26da02ac1b9036204fc02a877d0ede157c2b0870702c601c40e8870480ab0bb44c984ad12c212ac371813f14b60232010c083027e0ab4010868b0cde100420487bf14920fa4223865e804304fc02a8083055a2624176840704a619b428b8515001200840e0817100620d5c03080f7013602c407840218a2a18bc5378681053625cc019826904be2534031817700420d244bd435783820d5a203c2ed027e020c15681bd088e0d5c1ee84d314b60a04250826909b20dfc203840108c5111e0b58767049d0d5e329866d0ebe190a156c6670cf2100416b86770f5a27d40e8807109820a04269424f837a297a041c2dd00aa04fc242824f0d121cec200808307ba296c3df844712c20fa41bf84c9138609a415b877705360d643b940838e7601a43ba81ed055a131c26786e30896020c531804f0052018c148846f0f510ab62b8856f00121dd415683570ec61c2c265829b12e627823b1c1c1006203dc3b1468985ba1a22242c13f049e12140de89750ec605ac52f8767871e270a3b1c7630f121d1c3afc0fd11f5121616e877d0f3a1d7c20083dd0f2e296c223896106fe132415b89c306b21e7a127c2dd0e1d0236523877a80ab04fc046824f05c20b2c16182c10f5a015434589ef0cbd0156176805504a70f7424284d314b60fa414084a10cb2136420084c5080d015628b851505360024134826700660152127c08d05c20b2c16182c1027e1a24387873b08020a6c134826706fe093c1298a1f129a05dc0b5817112521eac3b187470e1603e40e8835b12051cee3b389ef0f111a26387876f13de1e72046c7a305c20b2c09f808d0d161cec337408d85860b0416582e10f5a06f4046846308020a6c134826706fe08a41298a1f001201564a6805502ee05ac0b889290d121a343218965101d118e33683dd08c51eb6333873b0ced1e8e17082cb05860b0409f875f037a023438787a308020a6c134826706fe08a41278253143e00244a6806302ee05ac0b880230f561c2c4b287c48f4725d43c4475f8e1e1df43ce873b853610041ee84c5088d1c3e17689988e0b1df43af8a7708021a5607c807d089e072a343c2d10e75195e150806689971eb43ba84cb0f4514861cc8a2a88131024177868a898309a413383930461083e518864682c728b4004413f827e124c260853f13be199209fc4930d0e06dc33a813f0d0e06dc24985210a46058c0f48a2909d2122410a81cd0c962a44004413f8d0e06dc24986750d0e083c0db81e907ce124c25484031452138423d81cb027e195a343c20702c606fc0f486378406220a21ac9a1066d058e249843502c6124c4f589d700d219d20b1c49302c610d60da81b70c6d058e38781e909261a544ee82b900d2058c5348637086a0d7c343469589261a5406a8704951b083c44b470f89262a343878a870c6d2a3606a8a8c89bf137c1334a9382aa1762548ca2d0b311a56546863682c7058c4a8863682c7058c34a895185ba2692260c4930eda19d4260845112a12a3e101889e951b056432b426d854209b2260c0691409124e53c849309c2258452d849309d21224270847b07fe07a41f3866d039e12a40e58215027e194a196c32d013108662608218951707943264a898b0a05742ca4a8783d22a161f380691422255a541c2d714fd296e1778a5a930306dc4c04a2b851a28ac13b4a81871e09a253fc2ed05ed061e1de818704e9032643d87c30192212a4c8c3ff1321258e0da896288df01443b1421182be08420a8c46f02a129f60288584892707a4077424d892609324b9c22b12e529ee0aa82168487090c15e45d183fa1742530c4c7133d291e523807c8bc701a44ee85e2948f07c43ae4105820a237a516c1bf0136059c53044098d16291c1ee8408940b1124502405580aa08ec1648a2d05c129e60db806905ba256e0f4895a94ef29dc0f281dd0eb129de3be81f10ebd0db60188066862b0c3c18a836c94eb0c34189836c94e70d2c1b6427f862608ac18c827e94e307040b88a6c8faf00ac3eb4a6f86be29a2536c425044929ae3378a6987ce100c0fa84dc94cf14fc32f425784ae0982532c3e7066e0d6c4d147c586b61f12531c2dd00d201da530c031014e03c2529c08b011e04d237cca53037206c437c44a5894a267a52fc429044929761ff8a1e94b70b444ec49598136256252cc68b03721c2a52bc42714ab05b41124a538c5e06bc32e4a51803a00da18bc30b062e0f92527c1b9111129361f384e10e4d292e37d865f035e18c237dc1b103721bea524c64503a219ba523c98913b21a2a522c1bd1395290e48388f90232232a47dc1d101f223ea520c205044111e60f8807c81e711e40e5403981ee026c0798038947f07d44e94a3d83fa173a51dc99b01dd261e1f38986947307641114a3781f2072a4f0c03304bd26664f08999132528d6334862b039a059c3204a3380d2276a2dbc35906b616da0cbc15d07ce0e740f381969463))) (q (ReplayFast.packedGroup 6 0x1c7c231871d05ce1c8431c827b0d49118e39f83ab084201c438f813f0d490b9e31c842505cd03ae075805b14a1118619481291201114e16c869886930d24273863e889b10040e88a3688970ffc4d342a985ae0aa210ac20f042902b6210873e804b0094056415d82ba076c10a444785ae26fc514407580d606c403a44438352263a088c93711be0444483433d85320cf221ac6070bce16a40fa8a3f09ce0d242c84377872212aa0a5c3770295105e1e4897a84ab230c464812b022a1fda029c25504c1010e02184d700a6110c236400581420014044403380ce00cc00444098fa60924498440786b61bfa1fec2d712e10fd600b802d801600b215cc323010e089c24784608233046415c43ab884e1cfa173c719075601c40db84d10e2e0b9c35243ab80e206dc1d683e70e3610c41758889129e258c1d58621037e1c4213dc6f10e2509de08e823b933a28a208ec2d705f1046e13b827b0476015a060c8cd11ae030445e4119823a0fd408c811b10490fd608e8817024a1f2a08ec1270252047440a42b987ea0ae43fc812b0f950ae609082b887eb234c400811f11b908f61a8823c832b0fac0ca43e383ce1ce21e0c20700410eae257806b14090e7e1248226856b18e44ef871284eb07a41fe41c988a6072424c82b504e90e66166898486630f04198439193361b8c2018a1486eb0e3c135436d871e0a6413442b982461fea040c1fd07fe236c04084e7057226b453f408191b6139c028808086d706b404f435785da0bac3d8435383fa0e74508841b09ce0d2622a807c863f0b643874279800e08ac02b827886370b6453f431583e21d920f2c1b503c90c461ca813a854f0a9c1f08310855f07341574311863e0f8c15342c5822623e2157c155042909961c5829904c90ab653e858e84e7253c33642598d3207f4326420d86d60962105c2c5004d078623e846083bb0e4c09e833f04d5072e1ee83f48393114c3718499095609ca0d1c9cd056d02c605884e082c7056c4e040f3845a0aba058c47b039500860b180f700420eb40588431112e1fd420780f3031a243403841638162058c33d806907ce276c3bf40f7854a03da079c0f3053608320c3c84b016a21620c0c2ad111103de14f84de81e70e54209833d04d502c60f08187036e07a40d581a501ee02c411f818106b22a3c218820301e6226c0b38a75062a077400481a3058226d20c0c1e90cc2147428d867107ce00245148403095202540188a2d014e1384027864708f6009c0e681c9058a06040d0418783c203dc0588021030e082c21842e787ce28bc530420b847e0a7c1348267072208c20c3c889037e061a0eec1ff0cb2077431d81cd1115078607b8175041606940f0820301e50ab6546887a84830fe42638241099d082e105802109b602c416d82ad05ce01a44ad42e794ce19ba156c20b150e07ec32c836905d61972105c0f702ea06fc43886370416220213ec35913d9083e29e848682bf0f9c26e40f78162008407b827d02be0f9c11f84db0c6627e413089b5053e0afc4518627050a12a4261862c82bf02c401080f704fa06d41af84db05b607a414f820d089a057c107427d8162090e0db806905b60f9c51781e912ae131c222807d05ce0fec1a9824308a103de058823f01ee10c413088b106b20d7c3868a870c6503de15681b5036e18c4281850507ce07a4004862f129e12ac4cd83fd083a013c07b8399047609f2156c0b1055a0c4431883e703d2093c3178217129e12ac4cd83fd083a050c311431185b60d7c53583e714d20fec38a866c855b03540348a8713ba1c02153c18312a6104a129c7c3109602e442c424f85ae120c2438241933626b421a420d872a09a20f2c159042d061e10081e9113d02c60588021054a29e432889f308421a141018669145213a4244815d03ca26ec43a89e3146902c60c380b1041a008414d86550cde29dc134839512d219140e680f9040623fa106c18714ee06dc4a840bf817e0d3a0f0c209041a21ca0eec1e11515061e0588a8703d2080c44f8431054e07a44458187039a077403f804f06ea0d8432141dd88ae13a451441878c9e19b41f3894f0956266c1fe841d009e01441cc83ab0cd503de31180510c5903ce4d7888a816303cc0588683036e03dc3c240b182c62a1c342850f0a2219a40ee868105d6253c25984ab0dc601fc0278187036a02c4328815d042a28d45014187842e05743284163938a008207bc1dd134903ce16b82dd0d0502c60da81b70c55008609f80b10cfe02c409f80f70cf603cc010829f09a21304333807108020e0450f40f781e60ffc50f837f138503ce058813f0ced03c6142823300a20e7c0c340b1816204fc03489dd0f0501ce142823300a201ca058c021027e02c4010829f07ba0bbc16e8069082e2764014849d0482018a058c77b053e134420084c100e21d740e881f10d290236188839681070c6c1cb407383e20e7c3994055846625aa010c055004204fc15680730cde1004204868b1492287c223837f12b2292a039c13f0042015415680730106100404681a50df205c452040838a1619b4286865909a606bc1408627001205c41b64073827e015415680730802111c041808d89a6287c14084c481071004329864303e2074407c81cb08f62932039c66d09a60a04134837f14b9015601080690362069402a80730106) (q (ReplayFast.packedGroup 6 0xde40a4834f08d602220a7c037045226c208ec1e90965037e0f883488087053c02140d38d86118a03ac2dd00e9032e09887368157037c05540c784fe00da01cc1650071030613c8036817b07c420f40b5818e02d406080bd01862342063c0d30196031c06788e881a722f445d80d3117d02d605a80bb091d020645c88ab076222d2039c1e7089500ee1ee82b6806f00dc039822b02b2095401d84250846155c2ac8287023900ee01b825502b208ac039855d0076109c2ab80810a8900ee18c8037007609541898559074a0e6c2ae831d061a154c1f283dd116d01ce0ac803b004201ca115c073144600ec01b822b094a01ca115c5590a9e29d44fb420d892e138c17441c98742079c20e4159806e14a208ec11d0a8904fe46384a10955047602883a103fa072403f4073806e13ca01dc55b006f00ec29b803b027e15ec08e803704aa05642bc842505e6147c2b5806900e615220acc03b027e15ec12a8287072212ac27e88c7094a15aa09fc03b144613f208ec03b023a15e42be8a0f0a6d047612a803b023a15ec268856b050a0c6418983a50736229c14f84fc823b00dc01d8427137a13f201dc13f023a00dc1d58519007604fc12a83e708fe115c27483450a8d04fe08e803b006e04fc4ef842306320dd407f850710de03e4284413f80760e442558a830a4607d4542411d827e00ec12a8159023a277c28c411d850e0ddc08e415993be147209fc03b063a0c3409f83e502b20f9c519851707ba148a09fc037084a00ec12a831906260e9409f88b882b300ec12a831906260e9445b813f87ce0e6c519851c807700ec51184ea807704fc12a8319063a0c4c18685350a6200ec29c83e507ba13442968a7506b20e941cd8944807714d401b813f084a0bcc53a803b14e213aa01dc42505e614b41ac8501000e149401d87d6827f09542998535050e0b5c201839b07aa13942738499135a0bd417184eb094a09c42964037806e04fc26884a509f100de0ac823b0986095401b8277050e13ea0acc4a5027d00de261813f047600dc511815909fe10040e789c907ba10d20acc22904c900de11d813f098600dc28c820d04521dac29d81b713d605642a3420d827e13e401bc2a5045208ac00382df041a0a8c01b423b898608ec2bc82550aea253c255899b0806077c46d8548847704fc15284fc827f130c09f825b055e29d412a8319062608ec2b2857306b20b5211dc4c3027e096c15782550506159c2b4828704761bba141c25b098604fc157897d04aa0be4175828304760bd217cc25b027e29d45058319062615dc12a82d5874a10c41cd8946855f09542bc857b0aea0a1c37784ab13360cda12dc13f0986096c29a857b1452139c22a847f0a39096e261825504b614dc19b84e708aa11fc28f425b863204fc18983a514ea095412d852d050a0d641cd8941053e13aa12dc4c3063204fc18983a514ea096c12a8359073622ba12dca2909ce115423f8510827f130c12d8a230e7e10841ba846f055e147c09f8500855f073427e89810a7214c40ef848684b7096c51184f684b70f8c511825505060b54261837509da0be425b8489055e13ba01bc03704b5130e27a8563004214aa1bac22906e90836114822b05be0a8c10644a58452286a1f8c6ab08690f8e51184f8866f077c20189f084ab144c29780690aa227742b6409381260952167c4c30fdd072e1678359039509ee2018337133a1c8a121c1d9055106ae13d84d304860f8c35384db0d6a1adc23e89f3084a06ac03843e387c61c9429f872e87c7289c01041ab87d206ac4cf84c713360f8c352424389a609ec23e85cb0b3a160c2df83f106061094121807087e3172c0d883e908fa0a741f885c884bf25cc12f42e984660a141cd82e907a9123e05b891883070f840c1427b89a609ec324848f00e21094181829f0b05123e2c182070042185213dc4d3094a09ec1f6c0f70b9509ee23e82f104f6079c10383ed0042136c35a839d091d0fb60db82f104f6065c2ce85c901aa10841f68620894b134c178827b00e210940de8225044611f4181815303b20a0451385cb0ea61cfc2e4448f87ce06dc252848e832f06dc0cb44d38c961d341f3873114661ae21f8c3f114c11336250899688fb134423e8741099a01c43a1873f084204fc356447d89a21904266807105e21d0c0db847c899f079c13d441b93aa106a266c4d10c821d0c2e286ad13e6109439486f10e8908f64b7823c86d701ac1b54307801e0c1a065c8eb0196239a08dc11b00b10ae6124800f0571028e00c8343018a028a1bfc37f097500be240843b005d12ee25d87e70fc204543f844cb8f72044c3dd44c5898a210c092885e898b044c08788448987219c0898890898322cc26688ac897712ec4348113112512ee095811710bd12a6084885e894f1f9c08387e0894307a44dc448583d2121220cc2d107ba0f9c20c449d87ce0f8a227c4250605113603481b713ad107e227844c873f1de4363866100d227743b4434583e60e84201841e860f0c8c1cf4005868a0de40a480048037117c234801b060e129a247c3e7083905760e7815c890f0bbc1ee898a890b0ffc0e989d5066d0abe0ed82ae88fb065c13d447b92c2296a237c543027e149a18bc35d0bf90236184808c84a30c5c12844638eaa1afc0f6875085cf0f440bf427b8e3609ec4f985bc84f7) (ReplayFast.packedGroup 6 0x1dc03e815b0c2101f61b6861080ef01dc03e815b82da0e3c078c13d01b3259c135407d80ea01dc03e81d9005610a411280c702ca182417680d90ce20da430d40d983720c7c19b407780fa076403a802b06da10a40638429149e01ec3464075875a00ac03a8429018e293c2cc4075833e10d2036c0770bbe01b403b80750d92277c3b6407580ea01dc036802b14ae0e7c1ff82dd01b208140dc815a80ef01dc30980f100ee00ac03a8a570c2213442ff81870bdd03c603b859881b300ac52081ef14ca07da03bc0750056295c03684d1148208140f7816503ee09840d680d901e201da036c02b148201b40fb415b805609c2063c02b03ee089203ec02b02b501d603a860b00ea177403a860d00fa06c40fd407d8b2601d61a480c7047600ac03a807d085205b411081d9035e2a1436441af83b229fc255899b140101f60158225055e222203ac1af03b201d422884af1506253c03e86e8818f08ec1f380c70cca096430b40c7818e090c0d7c02b035e283411041af8056089444481af03ed031e063861e80db01b42c341bd8b1216142ca81bd0b2d06662d785ad0b3e0f9c0dc82dd033106f60f9816283330d6c1ce819880db01b40d785968333268c1ef415b85620882078c35b1241027e30785d70bfa180c18b815b01e100ae015839513fa087c209818d027900ae015816d071e062409e4077813e175a015c1bd005500ee1ad835f09a217ea015c341005500ce14d8032805700ec2ef81c1007616ec01d81a50332182c2cb861d09a200ac21a82d300ee0d14222403b868207b401d85e1034a0aec21a403b873e07040d286650cba00ec23d84c883db07b42d883e9034a1efc21a41ed869e06940f68951034a10d44f78598869f0fa40d284350f7e17ba0ccc19906820d261ab82f104760bdc25583458dc617b42ef848b0b5d06660e081a503320d060b58189144a135409a419985e208ec0cc839f0bc229fc2578491086a0aec01d419987d206640fd85b103da0fc20fdc9ef086906662f78a7f095e1244343819907f507e614086ee80db1664036858681b30e7c2ca85d5013e1842063c1fb0d2d01b62c2806d0afd027e1b581f908ea0362036c06d013e2652003c007018d00ee312866506b600ea19bc37304c2249410e8920831f0e741ec40918122063a195c42314a90c5e2db831686430a241ac83fc85f320cc40d83f3106d0b1615182c4845f06cc117423786420be2028c051046d04760f4811c82ab05543ac4327888e1ada177c1df05dd0b961c0815707750476241811d0dc6266c172895e81630f9c0584279820609e205ec0bd08f10c761bf88b482c30584226423780aa08dc2e1422f845e06b43b843198e12008434e42ef83ea0bba18ac6a909261cba189c63f0bad0bbe0f986be84f70b441ee82ef04f50c360aa8584861308bc12d421985ba06dc0348218858f0dfc3e0402b8bfa00ac2cb404980920b1a181c03f00190b1e49987cf049224aa12ac8d911fe043c40e4247898a1f9a122c34d06dd03fe08180fe846b0b1c10540a18002028202bc019005901361d48057046a25b2024c049125a092c3e64049848a091c3e840038092000c026400588d20012025c04b138e2402025c011009500360068a0904a90be61d7834085eb0cec0998a1885d3064c34f42e387fe106a16ac40912690b262d385af06b216b2162c5d10b490b0616086db03be1b4a160c1e903ea1dfa15bc37f112504a64498129108905fe081817e85632834111424d841a0d64126409f89c611cc04f42af837207da152c2330c0109d6142835904e90a8e0f381df0b9d09d61cd83bd097a12544cd82e8834f06d40d34227840e089a12ac00d04a900e60e080388427084c2cf41a180de029c0d04143828609d214ec1df03d21b52094c1290fcd0a0e0d9898c84ff079c327414382861282012c0250341041e0d48106804b0b241a8802484f7128c15842798bae05542e541db8bda076c2eb4055850a015211ec28d04d1084e1f381e71321083e14e8a8083e301a44c1416386b6058a0cdc3b711450666203878a830f0d6439e410983e609ea02ac05100a9041e0f182d90426110c172820e820b06640cd823c815f07c4057817708460f5a070c2bf05820d52064c0c9123a0b1440c40c98212241c08f8812815f05dc13f80af01c2019a057c9cb02ee09e421180af14860324082891c819325dc08388d4815f108c5228177038218840c380af019109fe1e38423082109e6211841103e20e0c07f41f18846285a08bc9690821042608481071051042e08b810b04f204240f842798216241408f881082170484091810b1015061e0c3887a84ef0dfc43440b1880603e40f980b10e4d06460c8887c84e307dc11042658fd2044c44541f782d605942c0816502d6166c034816502d616ec4ee85b483d710ac1814075889201d2069c6c301a609940f581f70d95099618a86c4844f096c35181a78366069c3314219843201e2009c3270026089a12dc25b0c521a8c31a425b84b61bdc0d8870884b706a435186fc84ab0c94068894a81130de40a4808882b3010405c810f02b108ee3478989059a0b4c349422b88ee11920a0c32b013102fe0a080be84530f0c21541f1820e209208bc1f1022e202408a8814822f04ac08b88f483e3205c47b81131235015e184830b074d001e003805682b3)))) (q (q (ReplayFast.packedGroup 6 0x6ee436886110ce0fcc36041939102217408987e4815f02bc3ef87b50fde0ae43f540a5831a0094103837f110e20ac163885504ee22b4260819300320d0c0a281bb045602920f4c4bb0049078601281dd82c6075413541d981fa0092034c2f100d106460c98190804f0afc161802683ab0cec04e410f815a0482025c10f0095072e10e82288187030c17441bd802a0cb209ac6bb026905e6012817882770cec19a83d281530e8c0544119823204ea0bbc1cd042101ee03d827b041225d2056c3ab015a03dc2fa81bd017b178c2d240ad81ee02b40e5861302ee06f42d780bd0bd9072e0de80ad02ee06dc0e581f1042616c20e5c1d30b622a4c22641bd82ee03dc05683ab037a16642cb857f061a12120dec0f70b1506e61be8268835f04f404d813a817b02f42eb41ad84b6089c184822f0cf902a611c8365015106ae0b381308353223c3f68125108d00ae16b802a82070cec08140c9885a03220d1c61b03160454338836905d61a320ccc127047906561b085ea83170bc4090418787ce0b5c120410382060dea041c103010500d63b3803482fb040c4e7417b918200d2012c02500690236081808c82f3281c01a4177841e00d208bc103022d05be0818a1882db040c128416b82060b9a0b4c9fd0069059e081896881f7040c07d41658e9e00d20b1c10312c904ce0998034826304c401a412d825a00d2097c12f0069026e04d8034813b040c04e415b820605e20a8c10302f5053e081817c829b05bc01a413d82d200d209dc13d006904e61c98034826b04d401a413782060e5a07ec10301f904a60b38034824f0e5401a412180d2048430785eb0be628a427384550b2a26ac2d6412181ee0452034c11501ee01a42ca86110c1e16b437885ea80d3045407b860f022a03dc2f58115024203dc22789a90596165421a85ad05560f9c08a8069147e138c14682a50579048621282f301ee17ea08ac78d0d221bac03489dd0f650446188803482171f8c09087f081e7063407941078fa61f2408987b6820b1edc4178807057220ca079c02508260cec04e40f18f5e1e4c1b086ec800b117c0024007800e0e22077c0070819037e00382a681bb001c0c540c7800e0d9a004c00700110306003895281070c3c04140bf847e0dc2057c7f30fc205343f4403b807604a204fc88f02561fb204ac0dd048901f61bf88a480f30e3401a4077826e00d203ac08f0116294c35d803480e3108c509406d83ce03ba003c14f000d00de08581390069001e01b8007051e0302035c13b012600d202cc0590d7a07a43aa405983fa079c365403580da01ac02c803500e201d4175832680d71aa402cc075059a0bac17b84ad12c201641ed839880b301d4175803500e20da4178831509a6103c209838b0861015616682eb05ee12dc24484af089212ac4cd847103c60fac035841c806b00d403a82eb0a82016401a8075150a07f402a405980fa00d62ce80590d5a185403b84e109c6139c4b08491135a025426980790d6a00d435b862107ce06e4343407980ea1bbc16682eb00f1025603a86ef059a0bac05786b500f30a1c04a86ae80ef01dc26980af0d421ad203bc07505d61a9403b86b502ee01e435b403582ee00d44a6409581e626c203bc63f0d51016604a807505d601dc14a84b1097e0f9c19081a5013e08840a9827d073a016204fc07505d601dc14a83e70956266c0ec873900b101de03a82eb00ee025404f80af02ee134c03cc72307ce12ac257899b092201e40d28686813f01d4175859d06d2170204ac6b700fb01d417583690e5d01e651080ee80ef1ad403a82eb06d21cb203ac07700ea01c423e81ab075603dc2e585c907ce0ffc03681cb098e12444cd820d07aa14842e3407580ee0fb403a81b700ee06ac03684cf083101d603b81ab0c7a077c0e7807480ef1acc395864513be1d2a035c2d913fe01ac0d48107032a279c10b807903aa078405f40758356121c036c07500da10d203ac6b10e921cd4542864280db03dc3a340598d4a015615a871e807b044401e88e3022a232a01ec10d024e245a01dc03b024e04943f8403b8fba04ac424403982ae0e7407c863f03e60542019c4c513d2091a015c3ff093500960128767004a00ac0b58a5300660e54078402b804a03dc012816b0056297a019c4a50065009601d803d007600ac012832b0b5a167c2d180390c7d00f60158025065616bc2d585ad0b3e109451c803c807700ec01285ed00560cac30785d701be165a01dc055004a00ac195806d00b200ec304406d804a00ec2e9405980aa0f9c01281fd007a1ce42c984e1072a09ac16e8961082610d411683db05650156012802b06560f9c02a8a85146628f202ac5850b2a07f401c8738807b113c212828102c6031a01dc42513f900e627389ad072a09a40fc8434804b00942d88025005601d452b86130bb218441f381fd0e72134427285ff09320154302828d09bd009603a802b14ae00e42bf8077004900e603a802b14ae00e4012816503ee134426f828d086a027c1ee8a5b037200ec0d1403980ea00ac52b802503ee134426f82810379009603a802b044a08840368a57000e13445298009012a077411884df04d60bec14684d514e6016408281350072061401e820b004901de0cc81f680eb01dc03a85ae80ef01dc03a860a80ef01d430982ed00ea0da42f6407580ea) (q (ReplayFast.packedGroup 6 0x56e01282ee80b3009402c4151804a0c620a7c02505810526012815a828b00942fa4125804a17da091c0250ef5045e012879a822700943d04111804a1e02087c0250ccd041e012877c820b009421740f9804a10c207ac025040503ce01287608193009436540af804a1b72049c0250f0500f6012803d07160e1401380ad01fe032201ec02704d2046414c8966804f00940138269054205ac0574027807a098c19c838507920efc1e5809302c6035c0b78175004e03ca03fc07f0fe903ce12f8230812703fc410403d8116023c03a80f3004a022c0478093015a10b401e40f387962082070c0250859037e26880208187009406140d3804a02b40f5402181be034c07b85fd01e6008407080211452139c22a84e309220f9c07983ad00720fdc4d582c881e7037c08780d281bf0bc401080d301be063c37283610f4903be05681a2804300942f880250db20094010879881bf037c0c780d281c319a40cb875681bf28a427389ad01a6253c34080d31452139c4d6894f08aa26ac36f40d38dc200942fc879707821e9a063c02502fd00ae1ee82a905ae0bb40158209130d030e056842a8183009401040a7804a07aa051c02502a1028601281c30182029c05180a10366185a060c02503fe034c44140a7804a1b14051c0250146009406982010142069c0e18882814700843b840a1804a16cc37e80210d3502464fd823680fb01f41e88036810f00940b4812704d605e4134833d086101a60ff802580d203dc0a48025018100be07e8820804b06240a48193005e03cc0128086805f00bc0344025804a1fd40958113116a0284437402f81c202440b980250292039c07280d701c6051407e82f3063a05b40838897005e06ac08980f905f2029c3c3409181ae05cc0738149011626a422780a3051a0242017c025005e053a050c33b019605cc0cc40878292225a034c08701860cec06f8069004a05c404e40698142021c06180df00d2225c012803901de03d406381730c2217641a985b081eb030c04380df007200940348897014203bc19d81d1013a05cc2f585cf06a6168a077c5e903a21832050c0df00d2028206fc0df01c307040c940df810e030c063c1d50049030e0a480c1804a200c043802502ce00940348820816303f441540af81fa0c72053c2490349029648981131061028601281170141028e05183e1081d028e0608410814301bc0798069015e02941028183011606340c28009024603ba037c06f02220524410409187520382037c111104204d4049811102a2044406180b10816024407b83870012028c06e806f014e060c0df80df01ea0d2c06382e0812302440df80a08187024c088817f0d75024e088838b012502c6049811081470444050c1ff01a6030a038c34308b610cc050865a805f009405980e701ae038c01780b1004a01c409587f480e30634038402f804a059c0838813122223f447281a5060e0064092848d005e117c0d880a281f3044c07c8104835720bc0898910834b2454089883280870524215400189ae11b4220803f04de01140008042833302740964193829208920c7c6cd0f0e2a1c334416582c600ea038c7d9127e250c41a88f300e20492081c1030265055e0b380c2826f0df409b414980d200940a4811f82ae059408f811310b50596254887282af129c3f14149804a01a408581ab02f9048e1f781a08217042c4498879023e1fc2085c1230256042a091c87302461f9a0a2c4d112cd049619182490686025c1b140c381860952086c9090f8e092448540078826103c0038430817b17d405e803882130c2c07f40b1924e04ac40d4097849212e421c805680ff044c437407192920fcc4a1403980e2162c01c859900fe073c2c4407f80721664038858b021a164c05681a3151216141ce81e705c501c62c280390b32009403885930b2e0f9c05681a3073a063c27284bf05ca13441ac858c80e3165c01c859905da16140848588807302c42c5857f00fe00e4211858903ea01c405788030436161408b89e480e3108c03880f3022e208201cc5890346025c2bf807f024a165c0fa89d309ca12fc2c28039073a013c156827d12ba1632092c07f0346055c2c240978162162c2bf8593084a113c17985970b1a025c056828d0346163c2c4835904ea29a40a981a514d902c62c4859700fe0734058858480ff00942c5858503ce165c0a281a3093a15fc273899b08aa04942c9819900fd05162cb80250b1616140f380ad0b26093c0f28581027b04f404d816480ff0ab403f41258956046e4a78434821b165c15481e70b09040e07381508187040c4628125018503b607684168207095408980c384aa203408687fc815f070407940a58442088c034c02500d20764019406980d20f2c043c1d903d101a610f821d03b2078403480d701ca039c05980a4805f0924183800f005d009e004811b004d01a60f080d701ca039c05981d9043a087c01281bb0206064c1678087015e1fcc13187ed076601a42144087899607cc0a280c30226021c44a40c38032218443180c304c6119c0f88864810f00640898149111a021c1318467111e07c621c824b005905160f8814483e72134089884e83e30c1c246845f05720064061814910c1051642b886b113a051415c41bb804a076420581e101ae039c10e821f032606140ce81bb03de09920f6c1130fd1) (ReplayFast.packedGroup 6 0x25a021c0170f2a1b5408e875b06a60a0c02a813d0e0500ae00b802100261e5454386d6804300ac0108043080a03840148049002e1b5418d84ab053a03d402a803d123e050c3ad4049802e00a418d84ab1336124c03686bc808700ac0568054804300ac02a80ad00520bb40888017132612b44b08020805710141d680430056012414e81448093124c03d86ce805704440cf81228043296c0914017804200a40158675002e09ca015c67307ce008401482d7021e09fc34c4017802e015403484af0922075c0878021002e0154339802905ae01a400989d1036a06bc313402181de005e00b86750092186200bc10f002e00840148289119e12ac4cd80730c9d005e00b828d00ad008600b83ad004200ac02bc0a901a500ae014810f0ce603e40468675005619b200bc66b00ae005c058866c80af19ac1cd810f050a015c014813f0c31015e02b80a704cd015e335822d0cda02c402b801781520eb4081801700860c12058c39b021e00a4266861880af19cc119828505b60932024c0a90052012403c82688093043c14080a5004619ac1cd813e805319bc3c786d1020e015c024800f0052055410c40578162028402b878f020e1b44249879081631c04083866f0da203543c740a98026018e05382ff04d2099c081813900c9001e03180068047008c00340a7853e001a052c291000d017602e800680bf017c00340a18252001a018c031000d016e02d8006807b00f4003407f80fe225a04ec0c301c101c605d8070812f004c0bc404980260122048c013026d01de0098076811b004c0b440838026020a03ec013011901e6009812680d3004c03c4065847e08c202cc23f04c10086145802080af026c09240558242001c02a80c101e10156376814f0dce1b4c4e984e7135a253c0904017852e0082009c01302160154009c0fd006603f400b80130292031c072818d001e015c1e583cd0149015e07e801700fa1052029c1cd001d005e00b828104d20e2c06340178502005c03781b901fd00e612e8038809301240e681d30f21012608981d1020d00f601e83cb04da00f40a683cb02ea059201ec14d02ea03d401a80b1077e0f340ab813b013900d60ad8058804f079c0ef86bc8027005c14d80210026022c02e80270252038c07380d70012003c07e8235030a259c0d080f503de07b40864027802e0a6c0ee813301b1009604d801e802f099c1348017013600940b3801300fe003a012c0f7004a00f407c40258136005e0b18133003d004e04580dd00260bd400f401381160374134805f003d003e00981670fce003c26240138076003e0328061001e004c1e683c90091004e03280070026012400b80238536008200bc06500a5004e007802500c1003e3dd80a100ca008c03088930092009c44b8053001e207c476892d018e031400c800b00420a4c048897f125d003e01080c700ba0a4c0078013090210ec00b883f107a031402b40178026120421d83f50166028a007c00f0fb6208c4028017018a02444bf8826804f0194011804900c20f141e8889301421eec01a8027126224d441488ef1272025c11b402380c2008c03480608143018417e82b700c2035c03280a301f60f34024406981ce028a032c03d112e03e401e806101ee031a030c10b00ab059c08f40538f762244124888c806f0a840034035926a1f4c06288ee804f009c16a4023879e225a00fc02300ea007c00ec01d0011007e0038053015200d40828061004601d4004801f00ca095c02a818501ea06740344035806e00d2034c06903de05ac491408780ca001a030c189010d008e011818900c1008e07a807500460022033c067000d008e011818500c3046426a81348047001c0308023033a02840f780a68153014c043818d081e00dc209807901f1029e441819110a1021e01b817a80c301840034055816a06040a8405381ee001a01bc17d03aa02740848036809309740248020807309240104007810e10d408d815d017a045401c81b702be13c416b83e7014e014c02a894f0bb612ac2578183133612442e781c907f2065c2f283db0bd602a4003415f807202f40ae8435129e12dc244811b036e0a8c53d85ce823702f40ef89d309ce26b408d815d814e17a401c83e7146616aa08ac087017a04542d185b501aa00e208ac16d010e0f9c05380bd00a6100c4e984e309d21244244843502de0b440da83f902be05dc1ed835b022a01e4209414581ea227a08ac0a7022a06542d64125824e0462053c0a7007202f453c8086814f00e417880ad024202f404381970b3d014e02980a70b4200e405e81250bb626ac371848309560c6c2ee80ad024205742e640a7807202f409281e307d6114c05381450b55029e4aa812480a702f40438053010e02f40928493014e10d2092c087024a17640b882f1015a04840cb803882e304942d880870c1a2a1c01c40a7805616c2029c171007206dc0568043014e04841798301111200840df835900a622c20b8c60d092616aa0b7c5b90b6a0d842cd4145886a02b4043819f0b59040e16f8020810f16bc2f68145010e00e4056818b1356115c2748312810f00e42f685af0206182c0a289ab0dc612ac18d80870c25040e0a28279028a076c305814500720b64081821505d610d2081c145039a17b2012c0250205001e012800682db009416240bd804a02f20b5c0250359))) (q (ReplayFast.packedGroup 5 0x560bd800580c2001400080370042028a002c001006e008c197807d012202fc0738032800309a4002800100ca099a002c33904cd000613480df00f2001401e810500010046416893d0faa23c44708159121d002e0058022801b03d401a800c8017002c131806b02020c2c032400d91c220b4420893b06061f52005c09b067e007c0998065004609a2003c08b010601aa000c001000b01d400e4001807a00043e182690fea001c005892910de01fc02080a102660114425843f087a003421b88b1065e127c42c8253000a006401688b900070d1c05f4001807a015444b800300b61fd40008081116a0ed409588b101420132000c7f500b620ec01f82f5109600bc008812f008a21bc21f843d000222e406d8859028e01c400d88b1016e0d1c0768888800722ac01d80290ffe21940238027002a000c22c84690072221401584b501b6229c26b80eb107100ae02380b30086016401580f88073000c22c8469002a011c013803b00521ffc4238865019e02dc451885301b6127c45384d71071000e01488470006228401d87ff0379005602380270166010c01488470006228400a803b0ffe21943de80390172015c0668853107222141a6841712f22294454814108b211a40a580ab1131011e01d8865111e011c0e28016808f011c43b803b0052226402488a700de072a024c029108e000c450803b0ffe021422c846910ca001426b88531072127c02d8038808f00a401d81530269010e014803b007a01dc04e88aa800700a401d8049026a010c01d80290ffe0284023846d088200a400140478052211c3f6801100762194020804906661ffc1228853008e022421f88a708b6050445483311155012601d8029026a228c01e8055009200ec01488ab00de037c08240498052211c192835d007600a4423886500961fb2021c3cf115500a601d888f030a00a400b403991461ef401c88a08077010c01d81a9009204bc0bd4049808600ec42387ed114a046402487bd009e20e402b846108ba1104021803b00071fb40d4800280af02e40688853093e228a027c04f000d0126021803b023222943f68847002206a402d8839007e2824021803b108e0ca43f680110352026201dc3ad009204b4098887700ce229400f80e900750126009809f01962292021c055008600f443b404382a6023c00ec067003a021a01dc3b9033500ae08182fe805321940e3887e804f02cc00f402181ce00ea00bc0210052009c0888017019200d454240218042009c0548092804f00840138029015a015400b80a90f2a1b5c0b08062804f008400b802b00862a1c0138021002e00ac0218a870dae06dc178818707b6) (q (ReplayFast.packedGroup 2 0x5c007805303a203cc0578051022d000e001802502f5000e00080050006029c01b805d00be0044082800c800b00040098079001609aa001c001000a002c001807904d5000e0028003004a0046000800b026609aa001c001000a002c01b80a70046005402f80a104d60cbc0978095000600d408280f50021) (ReplayFast.packedGroup 0 0x8023006e029402a8005000603f4003800b00be0024018801e8017)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14082 : (runProg 6 (evenMask 217) (s14082,get4 s14082 0) p14082).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R (R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94) u110 110)
  have u74 := (R (R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94) u110 110)
  have u111 := (R u109 (R u77 Z2321 77) 109)
  have u105 := (R u109 (R u77 Z2324 77) 109)
  have u101 := (R u109 (R u77 Z2326 77) 109)
  have u125 := (R u109 (R u77 Z2327 77) 109)
  have u73 := (R u77 (R u74 (R u65 Z437 65) 74) 77)
  have u10 := (R u74 Z459 74)
  have u76 := (R u90 (R u78 (R u74 Z497 74) 78) 90)
  have u66 := (R u90 (R u78 (R u74 Z502 74) 78) 90)
  have u106 := (R u90 (R u78 (R u74 Z504 74) 78) 90)
  have u13 := (R u77 Z618 77)
  have u79 := (R u109 (R u78 (R u77 Z648 77) 78) 109)
  have u69 := (R u109 (R u78 (R u77 Z653 77) 78) 109)
  have u93 := (R u109 (R u78 (R u77 Z654 77) 78) 109)
  have good : Claims4 f s14082 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6942 u70 70),(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1621 u79 79) u93 93) u127 127),(R u45 Z3115 45),(R Z4885 u8 8)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R (R Z7353 u16 16) u80 80) u94 94),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z2049,Z3613,(R (R Z5023 u76 76) u106 106)⟩,⟨⟨(R (R (R Z1094 u69 69) u87 87) u93 93),(R Z7599 u94 94),(R (R (R Z1094 u69 69) u87 87) u93 93),(R (R (R Z1094 u69 69) u87 87) u93 93)⟩,(R (R (R Z2484 u80 80) u110 110) u111 111),(R (R Z4056 u76 76) u79 79),(R Z5368 u93 93)⟩,⟨Z1254,Z2749,(R (R Z4735 u8 8) u76 76),(R (R Z5714 u93 93) u124 124)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z7003 u70 70) u94 94),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1672 u80 80) u94 94),Z3304,(R Z4937 u76 76)⟩,⟨⟨Z959,(R (R Z7377 u16 16) u80 80),Z959,Z959⟩,(R u102 Z2091 102),Z3710,(R Z5204 u79 79)⟩,⟨⟨Z1110,Z7743,Z1110,Z1110⟩,(R u49 Z2523 49),(R Z4114 u76 76),(R Z5429 u87 87)⟩,⟨Z1410,(R u63 Z2807 63),(R (R Z4772 u8 8) u79 79),Z5781⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7151 u64 64),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1841,Z3378,(R Z4957 u76 76)⟩,⟨⟨Z996,Z7411,Z996,Z996⟩,(R u107 Z2229 107),Z3830,(R (R (R Z5232 u79 79) u87 87) u124 124)⟩,⟨⟨Z1155,Z7834,Z1155,Z1155⟩,(R u49 Z2576 49),Z4332,Z5477⟩,⟨(R u90 Z1450 90),Z2871,(R (R Z4802 u8 8) u93 93),(R (R Z6775 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u80 80),(R (R Z7324 u16 16) u80 80),(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,Z1889,Z3500,(R Z4998 u76 76)⟩,⟨⟨Z1025,(R Z7467 u64 64),Z1025,Z1025⟩,(R (R (R Z2294 u76 76) u106 106) u124 124),Z3882,(R Z5280 u79 79)⟩,⟨Z1216,Z2651,Z4572,(R Z5549 u87 87)⟩,⟨Z1578,(R u90 Z2979 90),(R Z4847 u8 8),(R (R (R Z6919 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R Z6959 u70 70),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73),(R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73)⟩,Z1626,(R Z3181 u64 64),(R Z4894 u8 8)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2066,Z3619,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨Z1098,Z7605,Z1098,Z1098⟩,(R u113 Z2506 113),(R (R Z4068 u76 76) u87 87),(R Z5379 u124 124)⟩,⟨(R u90 (R u74 Z1347 74) 90),Z2771,(R (R (R Z4740 u8 8) u76 76) u93 93),(R (R Z5738 u93 93) u106 106)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7008 u64 64) u70 70) u94 94),Z141,Z141⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z3311 u124 124) u127 127),(R Z4942 u76 76)⟩,⟨⟨Z971,(R (R Z7386 u16 16) u80 80),Z971,Z971⟩,Z2095,Z3756,(R (R Z5211 u79 79) u93 93)⟩,⟨⟨Z1114,(R Z7772 u94 94),Z1114,Z1114⟩,(R u49 Z2529 49),(R (R Z4212 u79 79) u93 93),(R Z5455 u93 93)⟩,⟨Z1419,(R (R Z2837 u87 87) u127 127),(R (R (R Z4778 u8 8) u79 79) u106 106),(R Z5838 u106 106)⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),(R (R Z7303 u16 16) u80 80),(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,Z1853,Z3434,(R (R Z4963 u76 76) u124 124)⟩,⟨⟨Z1001,Z7419,Z1001,Z1001⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3859,(R Z5256 u79 79)⟩,⟨⟨Z1161,(R Z7851 u64 64),Z1161,Z1161⟩,(R u113 Z2603 113),(R (R Z4412 u87 87) u124 124),(R (R Z5496 u106 106) u124 124)⟩,⟨(R Z1489 u13 13),Z2879,(R Z4809 u8 8),(R Z6817 u64 64)⟩⟩,⟨⟨⟨(R u43 Z519 43),(R (R Z7328 u16 16) u80 80),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R u102 (R (R Z1993 u70 70) u101 101) 102) u110 110),Z3517,(R (R Z5003 u76 76) u93 93)⟩,⟨⟨Z1031,Z7507,Z1031,Z1031⟩,(R u45 Z2309 45),Z3886,(R (R Z5301 u79 79) u106 106)⟩,⟨Z1240,Z2670,Z4608,(R Z5659 u93 93)⟩,⟨(R u63 Z1582 63),(R u43 Z3009 43),(R (R Z4854 u8 8) u93 93),(R (R (R Z6924 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6967 u70 70),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1647 u64 64),(R (R (R Z3208 u94 94) u110 110) u125 125),(R Z4899 u8 8)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u102 Z2079 102),Z3641,(R Z5047 u76 76)⟩,⟨⟨Z1102,(R Z7617 u64 64),Z1102,Z1102⟩,(R u113 Z2511 113),(R Z4088 u76 76),(R Z5419 u87 87)⟩,⟨Z1362,(R u102 Z2777 102),(R (R (R Z4745 u8 8) u76 76) u106 106),(R Z5745 u93 93)⟩⟩,⟨⟨⟨Z173,(R (R Z7026 u64 64) u70 70),Z173,Z173⟩,(R (R Z1781 u66 66) u106 106),(R (R Z3315 u124 124) u127 127),(R Z4947 u76 76)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z7391 u16 16) u64 64) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2178 u10 10),Z3761,(R (R Z5216 u79 79) u106 106)⟩,⟨⟨Z1128,(R (R Z7781 u64 64) u94 94),Z1128,Z1128⟩,(R u113 Z2550 113),(R (R Z4232 u79 79) u106 106),(R Z5462 u93 93)⟩,⟨Z1423,Z2843,(R (R Z4782 u8 8) u79 79),(R (R Z5860 u106 106) u124 124)⟩⟩,⟨⟨⟨Z320,(R (R Z7312 u16 16) u80 80),Z320,Z320⟩,Z1877,Z3463,(R (R Z4970 u76 76) u87 87)⟩,⟨⟨Z1005,Z7429,Z1005,Z1005⟩,(R u43 Z2245 43),Z3866,(R (R Z5263 u79 79) u93 93)⟩,⟨Z1172,(R u113 Z2616 113),(R Z4528 u93 93),(R Z5522 u87 87)⟩,⟨Z1528,Z2886,(R (R Z4816 u8 8) u87 87),(R Z6851 u94 94)⟩⟩,⟨⟨⟨Z573,(R (R Z7333 u16 16) u80 80),Z573,Z573⟩,(R Z2017 u47 47),Z3572,(R (R Z5008 u76 76) u93 93)⟩,⟨⟨Z1036,(R Z7545 u64 64),Z1036,Z1036⟩,Z2435,(R (R Z4006 u8 8) u93 93),(R Z5324 u124 124)⟩,⟨Z1244,Z2677,(R Z4676 u106 106),(R Z5669 u124 124)⟩,⟨Z1586,Z3056,(R Z4859 u8 8),(R (R (R Z6928 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z6981 u64 64) u70 70),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1651 u16 16) u64 64),(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R (R Z4926 u76 76) u79 79) u93 93)⟩,⟨⟨(R Z908 u26 26),(R (R Z7371 u16 16) u80 80),(R Z908 u26 26),(R Z908 u26 26)⟩,(R u102 Z2087 102),Z3684,(R Z5193 u79 79)⟩,⟨⟨Z1106,Z7647,Z1106,Z1106⟩,(R u113 Z2516 113),(R Z4104 u76 76),(R (R Z5425 u87 87) u106 106)⟩,⟨Z1403,Z2787,(R (R Z4749 u8 8) u76 76),(R Z5758 u124 124)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R (R Z7062 u16 16) u80 80),(R (R Z189 u66 66) u76 76),(R (R Z189 u66 66) u76 76)⟩,(R u107 Z1827 107),Z3357,(R (R Z4952 u76 76) u87 87)⟩,⟨⟨Z992,(R (R (R Z7396 u16 16) u64 64) u80 80),Z992,Z992⟩,(R u43 Z2214 43),Z3799,(R Z5220 u79 79)⟩,⟨⟨(R (R Z1145 u70 70) u94 94),(R (R Z7795 u64 64) u94 94),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,(R u113 Z2554 113),(R Z4248 u79 79),Z5468⟩,⟨Z1433,Z2856,(R Z4794 u8 8),(R (R Z6766 u16 16) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z7319 u16 16) u64 64) u80 80),(R (R (R Z350 u69 69) u79 79) u87 87),(R (R (R Z350 u69 69) u79 79) u87 87)⟩,Z1884,Z3488,(R (R Z4991 u76 76) u93 93)⟩,⟨⟨Z1019,(R Z7453 u94 94),Z1019,Z1019⟩,(R u43 Z2249 43),Z3876,(R Z5268 u79 79)⟩,⟨Z1206,Z2645,(R Z4540 u93 93),(R (R Z5537 u87 87) u93 93)⟩,⟨Z1572,(R (R Z2942 u105 105) u125 125),(R (R Z4824 u8 8) u87 87),(R Z6880 u64 64)⟩⟩,⟨⟨⟨(R Z590 u16 16),(R (R Z7339 u16 16) u80 80),(R Z590 u16 16),(R Z590 u16 16)⟩,(R (R Z2044 u101 101) u111 111),Z3589,(R Z5016 u76 76)⟩,⟨⟨Z1044,(R Z7577 u64 64),Z1044,Z1044⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z4032 u8 8),(R Z5357 u106 106)⟩,⟨(R Z1248 u87 87),(R u49 Z2694 49),(R Z4700 u124 124),(R Z5702 u124 124)⟩,⟨(R u63 Z1590 63),(R Z3075 u64 64),(R Z4871 u8 8),(R Z6934 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6945 u64 64) u70 70),(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R (R (R Z1622 u79 79) u87 87) u93 93) u127 127),(R u63 (R u45 Z3121 45) 63),(R (R Z4886 u8 8) u124 124)⟩,⟨⟨(R (R Z750 u13 13) u47 47),(R (R Z7354 u16 16) u80 80),(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,Z2054,Z3614,(R Z5024 u76 76)⟩,⟨⟨Z1095,(R Z7600 u94 94),Z1095,Z1095⟩,(R (R (R Z2485 u80 80) u110 110) u111 111),(R Z4058 u76 76),(R (R Z5370 u93 93) u124 124)⟩,⟨(R u90 Z1284 90),Z2762,(R (R Z4736 u8 8) u76 76),(R Z5715 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7004 u70 70) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1674 u80 80) u94 94),Z3305,(R (R Z4938 u76 76) u87 87)⟩,⟨⟨Z960,(R (R Z7383 u16 16) u80 80),Z960,Z960⟩,Z2092,Z3713,(R (R Z5205 u79 79) u124 124)⟩,⟨⟨Z1111,(R Z7747 u64 64),Z1111,Z1111⟩,(R u49 Z2525 49),(R Z4116 u76 76),Z5444⟩,⟨Z1411,Z2819,(R (R (R Z4773 u8 8) u79 79) u93 93),(R Z5802 u106 106)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z7294 u16 16) u80 80),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1847,Z3388,(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z998,(R Z7414 u94 94),Z998,Z998⟩,(R u107 Z2230 107),Z3831,(R (R Z5247 u79 79) u93 93)⟩,⟨⟨Z1158,(R Z7845 u64 64),Z1158,Z1158⟩,(R u49 Z2579 49),(R Z4360 u124 124),(R Z5478 u124 124)⟩,⟨(R (R Z1464 u76 76) u124 124),Z2875,(R Z4803 u8 8),(R (R (R Z6778 u16 16) u64 64) u80 80)⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u80 80),(R (R Z7325 u16 16) u80 80),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,(R u102 Z1981 102),Z3501,(R (R Z4999 u76 76) u124 124)⟩,⟨⟨Z1026,(R Z7485 u64 64),Z1026,Z1026⟩,(R u45 Z2299 45),Z3883,(R Z5281 u79 79)⟩,⟨Z1219,Z2652,(R Z4580 u124 124),(R (R Z5572 u87 87) u106 106)⟩,⟨(R u63 Z1579 63),(R u90 Z2990 90),(R (R Z4849 u8 8) u93 93),(R (R (R Z6920 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6962 u70 70) u94 94),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1627,Z3195,(R (R Z4895 u8 8) u124 124)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u102 Z2076 102),Z3620,(R (R Z5042 u76 76) u106 106)⟩,⟨⟨Z1099,Z7607,Z1099,Z1099⟩,(R u113 Z2507 113),(R (R Z4078 u76 76) u93 93),(R Z5403 u106 106)⟩,⟨(R u90 (R u74 Z1349 74) 90),(R u102 Z2774 102),(R (R Z4741 u8 8) u76 76),(R (R Z5739 u93 93) u106 106)⟩⟩,⟨⟨⟨Z161,(R Z7012 u70 70),Z161,Z161⟩,(R u113 (R u65 Z1720 65) 113),(R (R Z3312 u124 124) u127 127),(R Z4943 u76 76)⟩,⟨⟨(R Z984 u87 87),(R (R (R Z7387 u16 16) u64 64) u80 80),(R Z984 u87 87),(R Z984 u87 87)⟩,(R u45 (R u43 Z2103 43) 45),Z3758,(R Z5212 u79 79)⟩,⟨⟨Z1115,(R Z7776 u94 94),Z1115,Z1115⟩,(R u49 Z2531 49),(R Z4216 u79 79),(R Z5459 u93 93)⟩,⟨Z1420,(R (R Z2838 u87 87) u127 127),(R (R Z4779 u8 8) u79 79),(R Z5853 u106 106)⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),(R (R (R Z7306 u16 16) u64 64) u80 80),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,Z1856,Z3437,(R Z4964 u76 76)⟩,⟨⟨Z1002,(R Z7422 u64 64),Z1002,Z1002⟩,Z2242,Z3860,(R (R Z5258 u79 79) u93 93)⟩,⟨Z1162,(R u113 Z2604 113),Z4494,(R Z5500 u124 124)⟩,⟨(R Z1490 u13 13),Z2881,(R (R Z4810 u8 8) u124 124),Z6843⟩⟩,⟨⟨⟨(R u43 Z522 43),(R (R Z7329 u16 16) u80 80),(R u43 Z522 43),(R u43 Z522 43)⟩,(R (R u102 (R (R Z1994 u70 70) u101 101) 102) u110 110),Z3519,(R (R Z5005 u76 76) u93 93)⟩,⟨⟨Z1032,Z7526,Z1032,Z1032⟩,(R u45 Z2330 45),(R (R Z3984 u8 8) u79 79),(R Z5303 u79 79)⟩,⟨Z1241,Z2673,(R Z4612 u124 124),(R (R Z5660 u93 93) u124 124)⟩,⟨Z1583,(R u63 (R u43 Z3018 43) 63),(R (R Z4855 u8 8) u93 93),(R (R (R Z6925 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z6970 u64 64) u70 70),(R u1 Z42 1),(R u1 Z42 1)⟩,(R (R Z1648 u16 16) u64 64),(R (R (R Z3209 u94 94) u110 110) u125 125),(R (R Z4901 u8 8) u124 124)⟩,⟨⟨Z883,(R (R (R Z7366 u16 16) u80 80) u94 94),Z883,Z883⟩,Z2082,Z3654,(R (R Z5048 u76 76) u124 124)⟩,⟨⟨Z1103,(R Z7622 u64 64),Z1103,Z1103⟩,(R u113 Z2513 113),(R Z4096 u76 76),(R (R Z5420 u87 87) u93 93)⟩,⟨Z1365,(R u102 Z2779 102),(R (R Z4746 u8 8) u76 76),(R (R Z5747 u93 93) u124 124)⟩⟩,⟨⟨⟨Z174,(R (R Z7030 u64 64) u70 70),Z174,Z174⟩,(R u43 Z1789 43),Z3322,(R Z4948 u76 76)⟩,⟨⟨Z989,(R (R Z7393 u16 16) u80 80),Z989,Z989⟩,(R Z2179 u10 10),Z3762,(R Z5217 u79 79)⟩,⟨⟨Z1134,(R Z7782 u94 94),Z1134,Z1134⟩,(R u113 Z2551 113),(R Z4236 u79 79),Z5464⟩,⟨Z1430,Z2846,(R Z4787 u8 8),(R Z5863 u124 124)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R (R Z7314 u16 16) u80 80),(R Z323 u8 8),(R Z323 u8 8)⟩,Z1878,Z3464,(R (R (R Z4973 u76 76) u87 87) u106 106)⟩,⟨⟨Z1007,Z7430,Z1007,Z1007⟩,(R u43 Z2246 43),Z3868,(R (R Z5264 u79 79) u93 93)⟩,⟨Z1201,(R u113 Z2617 113),(R (R Z4532 u93 93) u106 106),(R (R Z5529 u87 87) u124 124)⟩,⟨Z1534,Z2887,(R (R Z4821 u8 8) u87 87),(R (R Z6855 u64 64) u94 94)⟩⟩,⟨⟨⟨(R (R Z587 u10 10) u16 16),(R (R (R Z7334 u16 16) u80 80) u94 94),(R (R Z587 u10 10) u16 16),(R (R Z587 u10 10) u16 16)⟩,(R Z2020 u47 47),Z3575,(R (R (R Z5009 u76 76) u93 93) u124 124)⟩,⟨⟨Z1037,(R Z7563 u64 64),Z1037,Z1037⟩,(R (R Z2456 u47 47) u64 64),(R (R Z4008 u8 8) u93 93),(R (R Z5334 u87 87) u106 106)⟩,⟨Z1245,(R Z2679 u124 124),(R Z4680 u106 106),Z5675⟩,⟨(R u63 Z1587 63),Z3067,(R Z4864 u8 8),(R (R (R Z6929 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z7000 u64 64) u70 70),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1656,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R Z4933 u76 76) u79 79)⟩,⟨⟨(R u90 Z920 90),(R (R Z7372 u16 16) u80 80),(R u90 Z920 90),(R u90 Z920 90)⟩,(R u102 Z2088 102),Z3686,(R Z5196 u79 79)⟩,⟨⟨Z1107,(R Z7656 u94 94),Z1107,Z1107⟩,(R u113 Z2517 113),(R Z4106 u76 76),(R Z5426 u87 87)⟩,⟨Z1404,(R u63 Z2795 63),(R (R Z4768 u8 8) u79 79),Z5772⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),(R (R (R Z7067 u16 16) u64 64) u80 80),(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u107 Z1828 107),Z3359,(R Z4954 u76 76)⟩,⟨⟨Z993,Z7399,Z993,Z993⟩,(R u43 Z2224 43),Z3823,(R (R Z5223 u79 79) u87 87)⟩,⟨⟨(R (R Z1146 u70 70) u94 94),(R Z7811 u64 64),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,(R u113 Z2555 113),Z4296,Z5469⟩,⟨(R Z1435 u26 26),(R Z2862 u64 64),(R (R Z4796 u8 8) u124 124),(R (R (R Z6770 u16 16) u80 80) u94 94)⟩⟩,⟨⟨⟨Z385,(R (R Z7320 u16 16) u80 80),Z385,Z385⟩,Z1885,Z3491,(R Z4992 u76 76)⟩,⟨⟨Z1021,(R Z7455 u94 94),Z1021,Z1021⟩,(R u43 Z2250 43),Z3878,(R Z5273 u79 79)⟩,⟨Z1208,Z2646,(R (R Z4544 u93 93) u124 124),(R (R (R Z5539 u87 87) u93 93) u124 124)⟩,⟨Z1574,Z2946,(R (R Z4838 u8 8) u93 93),(R (R Z6892 u70 70) u94 94)⟩⟩,⟨⟨⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z7342 u16 16) u64 64) u80 80),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,(R (R Z2046 u101 101) u111 111),Z3591,(R Z5017 u76 76)⟩,⟨⟨Z1065,(R Z7588 u94 94),Z1065,Z1065⟩,Z2478,(R Z4036 u8 8),Z5358⟩,⟨(R Z1249 u87 87),(R u113 Z2708 113),(R Z4712 u124 124),(R (R Z5711 u93 93) u106 106)⟩,⟨(R u63 Z1591 63),(R Z3077 u64 64),(R Z4872 u8 8),(R (R Z6937 u70 70) u94 94)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6950 u70 70) u94 94),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R (R (R Z1624 u79 79) u87 87) u93 93) u127 127),Z3158,(R Z4887 u8 8)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7356 u16 16) u80 80),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z2055,Z3616,(R Z5025 u76 76)⟩,⟨⟨Z1096,(R Z7601 u94 94),Z1096,Z1096⟩,(R (R Z2486 u80 80) u111 111),(R Z4060 u76 76),(R Z5371 u93 93)⟩,⟨(R u90 (R u74 Z1341 74) 90),(R u102 Z2763 102),(R (R (R Z4737 u8 8) u76 76) u87 87),(R Z5720 u93 93)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z7005 u70 70) u94 94),(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1677 u80 80) u94 94),Z3306,(R Z4940 u76 76)⟩,⟨⟨Z962,(R (R Z7384 u16 16) u80 80),Z962,Z962⟩,Z2093,Z3716,(R (R Z5208 u79 79) u87 87)⟩,⟨⟨Z1112,(R Z7762 u64 64),Z1112,Z1112⟩,(R u49 Z2526 49),(R Z4192 u79 79),(R Z5451 u124 124)⟩,⟨Z1413,(R Z2834 u127 127),(R (R Z4774 u8 8) u79 79),(R (R Z5804 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u14 14),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,Z1849,Z3432,(R Z4961 u76 76)⟩,⟨⟨Z999,Z7415,Z999,Z999⟩,(R u107 Z2238 107),Z3854,(R Z5248 u79 79)⟩,⟨⟨Z1159,Z7846,Z1159,Z1159⟩,(R u49 Z2588 49),(R (R Z4380 u87 87) u93 93),Z5479⟩,⟨Z1468,Z2876,(R Z4804 u8 8),Z6801⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u80 80),(R (R Z7326 u16 16) u80 80),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,(R (R u102 (R Z1990 u101 101) 102) u110 110),Z3503,(R Z5000 u76 76)⟩,⟨⟨Z1027,(R Z7500 u64 64),Z1027,Z1027⟩,(R u45 Z2300 45),Z3884,(R (R Z5282 u79 79) u124 124)⟩,⟨Z1238,Z2661,(R Z4600 u106 106),(R Z5653 u93 93)⟩,⟨Z1580,(R (R Z2993 u106 106) u124 124),(R (R Z4852 u8 8) u93 93),(R (R (R Z6922 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6963 u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1630,(R (R Z3205 u110 110) u125 125),(R Z4896 u8 8)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u102 Z2077 102),Z3632,(R (R Z5043 u76 76) u106 106)⟩,⟨⟨Z1100,Z7608,Z1100,Z1100⟩,(R u113 Z2509 113),(R (R Z4080 u76 76) u93 93),Z5408⟩,⟨(R u90 (R u74 Z1353 74) 90),Z2775,(R (R Z4742 u8 8) u76 76),(R Z5743 u93 93)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z7015 u64 64) u70 70),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1731,(R (R Z3313 u124 124) u127 127),(R Z4945 u76 76)⟩,⟨⟨(R Z985 u87 87),(R (R Z7388 u16 16) u80 80),(R Z985 u87 87),(R Z985 u87 87)⟩,Z2176,Z3759,(R Z5213 u79 79)⟩,⟨⟨Z1122,(R Z7777 u94 94),Z1122,Z1122⟩,(R u49 Z2532 49),(R Z4220 u79 79),(R Z5460 u93 93)⟩,⟨Z1421,Z2840,(R (R Z4780 u8 8) u79 79),(R (R Z5854 u106 106) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z273 u8 8) u14 14) u38 38),(R (R Z7307 u16 16) u80 80),(R (R (R Z273 u8 8) u14 14) u38 38),(R (R (R Z273 u8 8) u14 14) u38 38)⟩,Z1858,Z3460,(R (R Z4967 u76 76) u87 87)⟩,⟨⟨Z1003,Z7424,Z1003,Z1003⟩,(R u43 Z2243 43),Z3861,(R (R Z5259 u79 79) u93 93)⟩,⟨Z1163,(R u113 Z2605 113),Z4496,(R Z5506 u124 124)⟩,⟨Z1521,Z2882,(R (R Z4814 u8 8) u87 87),(R Z6849 u94 94)⟩⟩,⟨⟨⟨(R u43 Z531 43),(R (R Z7330 u16 16) u80 80),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R u102 (R Z1995 u70 70) 102) u110 110),Z3524,(R (R (R Z5006 u76 76) u93 93) u106 106)⟩,⟨⟨Z1033,(R Z7532 u94 94),Z1033,Z1033⟩,(R u45 Z2332 45),(R Z3992 u8 8),(R (R Z5307 u79 79) u124 124)⟩,⟨Z1242,(R Z2675 u124 124),(R Z4664 u124 124),(R Z5661 u93 93)⟩,⟨Z1584,(R u107 Z3041 107),(R (R (R Z4856 u8 8) u93 93) u124 124),(R (R (R Z6926 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6973 u70 70) u94 94),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1649 u16 16) u64 64),(R (R Z3210 u94 94) u110 110),(R (R Z4922 u76 76) u79 79)⟩,⟨⟨(R Z905 u26 26),(R (R (R Z7367 u16 16) u80 80) u94 94),(R Z905 u26 26),(R Z905 u26 26)⟩,Z2085,Z3680,(R Z5052 u76 76)⟩,⟨⟨Z1104,(R Z7626 u64 64),Z1104,Z1104⟩,(R u113 Z2514 113),(R (R Z4098 u76 76) u106 106),(R Z5421 u87 87)⟩,⟨Z1385,(R u102 Z2780 102),(R (R Z4747 u8 8) u76 76),(R (R Z5750 u93 93) u124 124)⟩⟩,⟨⟨⟨Z186,(R (R Z7033 u64 64) u70 70),Z186,Z186⟩,(R u107 Z1815 107),Z3337,(R (R Z4949 u76 76) u124 124)⟩,⟨⟨Z990,(R (R (R Z7394 u16 16) u64 64) u80 80),Z990,Z990⟩,(R u43 Z2212 43),Z3763,(R Z5218 u79 79)⟩,⟨⟨(R (R Z1142 u70 70) u94 94),(R (R Z7790 u64 64) u94 94),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,(R u113 Z2552 113),(R Z4240 u79 79),Z5466⟩,⟨Z1431,Z2852,(R (R Z4788 u8 8) u93 93),(R (R (R Z6715 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨Z333,(R (R Z7316 u16 16) u80 80),Z333,Z333⟩,Z1880,Z3465,(R (R Z4974 u76 76) u87 87)⟩,⟨⟨Z1008,(R Z7433 u64 64),Z1008,Z1008⟩,(R u43 Z2247 43),Z3874,(R (R (R Z5265 u79 79) u93 93) u124 124)⟩,⟨Z1203,Z2626,(R Z4534 u93 93),(R (R Z5532 u87 87) u93 93)⟩,⟨(R (R Z1544 u14 14) u26 26),Z2889,(R (R Z4822 u8 8) u87 87),(R Z6862 u64 64)⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u16 16),(R (R Z7335 u16 16) u80 80),(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,(R Z2021 u47 47),Z3579,(R (R Z5010 u76 76) u93 93)⟩,⟨⟨Z1039,(R Z7569 u94 94),Z1039,Z1039⟩,(R (R Z2457 u16 16) u47 47),(R Z4012 u8 8),(R Z5335 u87 87)⟩,⟨Z1246,(R Z2680 u124 124),(R (R Z4684 u106 106) u124 124),(R Z5693 u106 106)⟩,⟨(R u63 Z1588 63),(R Z3073 u64 64),(R (R Z4865 u8 8) u124 124),(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),(R (R Z7001 u70 70) u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1660,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z4934 u76 76) u79 79) u124 124)⟩,⟨⟨(R Z932 u66 66),(R (R Z7374 u16 16) u80 80),(R Z932 u66 66),(R Z932 u66 66)⟩,(R u102 Z2089 102),Z3707,(R Z5198 u79 79)⟩,⟨⟨Z1108,(R (R Z7659 u64 64) u94 94),Z1108,Z1108⟩,(R u113 Z2518 113),(R Z4108 u76 76),(R Z5427 u87 87)⟩,⟨Z1407,(R u63 Z2796 63),(R (R Z4769 u8 8) u79 79),(R Z5774 u106 106)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),(R Z7086 u94 94),(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,Z1833,Z3372,(R (R Z4955 u76 76) u93 93)⟩,⟨⟨Z994,Z7401,Z994,Z994⟩,(R (R u43 Z2225 43) u47 47),Z3826,(R (R (R Z5224 u79 79) u87 87) u93 93)⟩,⟨⟨(R (R Z1147 u70 70) u94 94),(R Z7816 u64 64),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,(R u113 Z2556 113),Z4329,(R Z5470 u124 124)⟩,⟨(R u90 Z1440 90),(R Z2865 u64 64),(R (R Z4799 u8 8) u87 87),(R (R Z6773 u16 16) u80 80)⟩⟩,⟨⟨⟨Z389,(R (R Z7322 u16 16) u80 80),Z389,Z389⟩,Z1886,Z3495,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨Z1022,(R Z7457 u94 94),Z1022,Z1022⟩,(R u43 Z2252 43),Z3880,(R Z5275 u79 79)⟩,⟨Z1210,Z2647,(R Z4548 u93 93),(R (R Z5545 u87 87) u106 106)⟩,⟨Z1575,Z2958,(R Z4844 u8 8),(R (R (R Z6917 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R (R Z7345 u16 16) u80 80),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,(R Z2047 u111 111),Z3599,(R (R Z5018 u76 76) u124 124)⟩,⟨⟨(R (R (R Z1089 u69 69) u87 87) u93 93),(R Z7596 u64 64),(R (R (R Z1089 u69 69) u87 87) u93 93),(R (R (R Z1089 u69 69) u87 87) u93 93)⟩,(R (R Z2482 u110 110) u111 111),(R (R Z4040 u8 8) u124 124),(R Z5360 u124 124)⟩,⟨(R Z1250 u87 87),(R u113 Z2714 113),(R Z4724 u124 124),(R Z5712 u93 93)⟩,⟨(R u63 Z1592 63),(R Z3078 u64 64),(R (R Z4873 u8 8) u124 124),(R Z6938 u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),(R (R Z6958 u64 64) u70 70),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1625,(R Z3179 u64 64),(R (R (R Z4891 u8 8) u106 106) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7358 u16 16) u80 80),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2057,Z3618,(R Z5027 u76 76)⟩,⟨⟨Z1097,(R (R Z7604 u64 64) u94 94),Z1097,Z1097⟩,(R u49 Z2495 49),(R Z4064 u76 76),Z5377⟩,⟨(R u90 (R u74 Z1343 74) 90),(R u102 Z2768 102),(R (R Z4739 u8 8) u76 76),(R (R Z5722 u93 93) u124 124)⟩⟩,⟨⟨⟨Z139,(R (R Z7006 u70 70) u94 94),Z139,Z139⟩,(R u49 (R u1 Z1688 1) 49),Z3310,(R (R Z4941 u76 76) u93 93)⟩,⟨⟨Z970,(R (R Z7385 u16 16) u80 80),Z970,Z970⟩,Z2094,Z3719,(R Z5210 u79 79)⟩,⟨⟨Z1113,(R Z7765 u64 64),Z1113,Z1113⟩,(R u49 Z2528 49),(R Z4196 u79 79),(R Z5454 u93 93)⟩,⟨Z1418,(R (R Z2835 u87 87) u127 127),(R (R Z4775 u8 8) u79 79),(R Z5808 u124 124)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),(R (R Z7301 u16 16) u80 80),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,Z1850,Z3433,(R Z4962 u76 76)⟩,⟨⟨Z1000,Z7417,Z1000,Z1000⟩,(R u107 Z2240 107),Z3858,(R Z5254 u79 79)⟩,⟨⟨Z1160,(R Z7847 u64 64),Z1160,Z1160⟩,(R u113 Z2602 113),(R Z4404 u87 87),(R Z5494 u106 106)⟩,⟨Z1471,Z2878,(R Z4806 u8 8),Z6810⟩⟩,⟨⟨⟨(R (R Z405 u70 70) u80 80),(R (R Z7327 u16 16) u80 80),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,(R (R u102 (R (R Z1991 u70 70) u101 101) 102) u110 110),Z3505,(R (R Z5002 u76 76) u93 93)⟩,⟨⟨Z1028,Z7502,Z1028,Z1028⟩,(R u45 Z2307 45),Z3885,(R (R Z5299 u79 79) u106 106)⟩,⟨Z1239,Z2664,Z4604,(R Z5658 u93 93)⟩,⟨(R u63 Z1581 63),(R u63 (R u43 Z3005 43) 63),(R (R (R Z4853 u8 8) u93 93) u106 106),(R (R (R (R Z6923 u16 16) u70 70) u80 80) u94 94)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6965 u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,Z1636,(R (R (R Z3207 u94 94) u110 110) u125 125),(R (R Z4898 u8 8) u124 124)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u102 Z2078 102),Z3633,(R (R (R Z5044 u76 76) u106 106) u124 124)⟩,⟨⟨Z1101,(R Z7611 u64 64),Z1101,Z1101⟩,(R u113 Z2510 113),(R Z4086 u76 76),Z5410⟩,⟨(R (R u90 Z1355 90) u94 94),(R u102 Z2776 102),(R (R Z4744 u8 8) u76 76),(R (R Z5744 u93 93) u124 124)⟩⟩,⟨⟨⟨Z165,(R (R Z7021 u64 64) u70 70),Z165,Z165⟩,(R Z1754 u38 38),(R Z3314 u127 127),(R (R Z4946 u76 76) u106 106)⟩,⟨⟨Z986,(R (R Z7389 u16 16) u80 80),Z986,Z986⟩,(R Z2177 u10 10),Z3760,(R Z5215 u79 79)⟩,⟨⟨Z1125,(R Z7779 u94 94),Z1125,Z1125⟩,(R u113 Z2549 113),(R Z4228 u79 79),(R (R Z5461 u93 93) u124 124)⟩,⟨Z1422,Z2841,(R (R (R Z4781 u8 8) u79 79) u124 124),(R (R Z5857 u106 106) u124 124)⟩⟩,⟨⟨⟨Z300,(R (R (R Z7311 u16 16) u80 80) u94 94),Z300,Z300⟩,Z1866,Z3462,(R (R (R Z4968 u76 76) u87 87) u93 93)⟩,⟨⟨Z1004,(R Z7425 u94 94),Z1004,Z1004⟩,(R u43 Z2244 43),Z3863,(R (R (R Z5262 u79 79) u93 93) u106 106)⟩,⟨Z1164,(R u113 Z2614 113),(R Z4520 u93 93),(R (R Z5521 u87 87) u93 93)⟩,⟨Z1523,Z2884,(R (R (R Z4815 u8 8) u87 87) u93 93),(R Z6850 u94 94)⟩⟩,⟨⟨⟨(R u107 Z558 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z558 107),(R u107 Z558 107)⟩,Z2006,Z3540,(R (R Z5007 u76 76) u93 93)⟩,⟨⟨Z1035,(R (R Z7538 u64 64) u94 94),Z1035,Z1035⟩,(R u45 Z2335 45),(R (R Z3996 u8 8) u87 87),(R Z5316 u93 93)⟩,⟨Z1243,(R Z2676 u124 124),(R Z4674 u106 106),Z5667⟩,⟨(R u63 Z1585 63),(R u107 Z3045 107),(R (R Z4857 u8 8) u93 93),(R (R (R Z6927 u16 16) u70 70) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6978 u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R Z1650 u16 16) u64 64),(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R Z4925 u76 76) u79 79)⟩,⟨⟨Z906,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z906,Z906⟩,(R u102 Z2086 102),Z3683,(R (R Z5054 u76 76) u124 124)⟩,⟨⟨Z1105,(R Z7629 u64 64),Z1105,Z1105⟩,(R u113 Z2515 113),(R (R Z4100 u76 76) u106 106),(R Z5422 u87 87)⟩,⟨Z1391,Z2782,(R (R (R Z4748 u8 8) u76 76) u124 124),Z5756⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),(R (R Z7036 u64 64) u70 70),(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R u107 Z1819 107),Z3353,(R Z4950 u76 76)⟩,⟨⟨Z991,(R (R Z7395 u16 16) u80 80),Z991,Z991⟩,(R u43 Z2213 43),Z3764,(R (R Z5219 u79 79) u124 124)⟩,⟨⟨(R Z1143 u94 94),(R (R Z7793 u64 64) u94 94),(R Z1143 u94 94),(R Z1143 u94 94)⟩,(R u113 Z2553 113),(R (R Z4244 u79 79) u124 124),(R Z5467 u106 106)⟩,⟨Z1432,Z2853,(R Z4790 u8 8),(R (R Z6730 u64 64) u70 70)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u79 79) u87 87),(R (R Z7317 u16 16) u80 80),(R (R (R Z347 u69 69) u79 79) u87 87),(R (R (R Z347 u69 69) u79 79) u87 87)⟩,Z1882,Z3467,(R (R Z4977 u76 76) u87 87)⟩,⟨⟨Z1016,Z7448,Z1016,Z1016⟩,(R u43 Z2248 43),Z3875,(R (R Z5266 u79 79) u93 93)⟩,⟨Z1205,Z2628,(R Z4536 u93 93),(R (R Z5533 u87 87) u93 93)⟩,⟨(R (R Z1545 u14 14) u26 26),Z2892,(R (R (R Z4823 u8 8) u87 87) u124 124),(R Z6877 u64 64)⟩⟩,⟨⟨⟨(R Z589 u10 10),(R (R Z7337 u16 16) u80 80),(R Z589 u10 10),(R Z589 u10 10)⟩,(R (R Z2043 u101 101) u111 111),Z3585,(R (R Z5015 u76 76) u106 106)⟩,⟨⟨Z1041,Z7574,Z1041,Z1041⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4016 u8 8),Z5353⟩,⟨Z1247,(R u49 Z2688 49),Z4696,Z5698⟩,⟨Z1589,(R Z3074 u64 64),(R Z4866 u8 8),(R Z6933 u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),(R (R Z7002 u70 70) u94 94),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1669,(R u63 (R Z3237 u47 47) 63),(R (R Z4935 u76 76) u79 79)⟩,⟨⟨Z941,(R (R (R Z7376 u16 16) u64 64) u80 80),Z941,Z941⟩,(R u102 Z2090 102),Z3708,(R Z5199 u79 79)⟩,⟨⟨Z1109,(R Z7666 u64 64),Z1109,Z1109⟩,(R u113 Z2521 113),(R (R Z4112 u76 76) u124 124),(R (R Z5428 u87 87) u124 124)⟩,⟨Z1408,Z2797,(R (R (R Z4770 u8 8) u79 79) u87 87),Z5779⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7140 u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1837,Z3375,(R Z4956 u76 76)⟩,⟨⟨Z995,Z7406,Z995,Z995⟩,(R u107 Z2228 107),Z3829,(R (R Z5225 u79 79) u87 87)⟩,⟨⟨Z1151,(R Z7829 u64 64),Z1151,Z1151⟩,(R u113 Z2558 113),Z4330,Z5471⟩,⟨(R u90 Z1441 90),Z2870,(R Z4801 u8 8),(R (R Z6774 u16 16) u80 80)⟩⟩,⟨⟨⟨Z398,(R (R (R Z7323 u16 16) u80 80) u94 94),Z398,Z398⟩,Z1888,Z3498,(R Z4997 u76 76)⟩,⟨⟨Z1024,(R (R Z7460 u64 64) u94 94),Z1024,Z1024⟩,(R u107 Z2273 107),Z3881,(R (R Z5279 u79 79) u106 106)⟩,⟨Z1212,Z2648,Z4570,(R Z5546 u87 87)⟩,⟨(R u63 Z1576 63),Z2960,(R (R Z4846 u8 8) u124 124),(R (R (R Z6918 u16 16) u70 70) u80 80)⟩⟩,⟨⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R (R Z7347 u16 16) u80 80),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,(R (R Z2048 u101 101) u111 111),Z3601,(R Z5019 u76 76)⟩,⟨⟨(R (R Z1091 u69 69) u87 87),(R Z7597 u94 94),(R (R Z1091 u69 69) u87 87),(R (R Z1091 u69 69) u87 87)⟩,(R (R (R Z2483 u80 80) u110 110) u111 111),(R Z4044 u8 8),(R (R Z5367 u93 93) u106 106)⟩,⟨(R Z1251 u87 87),Z2734,(R (R (R Z4734 u8 8) u76 76) u79 79),(R Z5713 u93 93)⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R u63 (R u45 Z3108 45) 63),(R Z4874 u8 8),(R Z6940 u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14082 ok14082)
