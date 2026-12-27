import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s24818 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195245) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 1144001175226941470) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823350956087) (lf 936823494652854280) (lf 69823350956087) (lf 69823350956087)) (lf 6778560549)) (node (node (lf 92918464454789) (lf 1116999922052169780) (lf 92918464454789) (lf 92918464454789)) (node (lf 15772115115) (lf 123156845821996) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 6936714440123032567822) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1949904)) (node (node (lf 26939175837705) (lf 98965710602256) (lf 26939175837705) (lf 26939175837705)) (node (lf 32439150206995) (lf 622656) (lf 32439150206995) (lf 32439150206995)) (node (lf 102762089264516544363790356) (lf 1071950180540858410) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 140204578824383)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (node (lf 3691421737) (lf 950352990869733412) (lf 3691421737) (lf 3691421737)) (node (lf 2056415) (lf 8707709970787567370278) (lf 2056415) (lf 2056415)) (lf 3244337))) (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 10847144912192706764834) (lf 7822194198753371848744) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1144019321196298398) (lf 720654015100207116) (lf 1144019321196298398) (lf 1144019321196298398)) (lf 1108016365720617126)) (node (node (lf 2885804043) (lf 116559171977280) (lf 2885804043) (lf 2885804043)) (node (lf 33538393350157) (lf 12080218164) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344237589254090412032012) (lf 87970863185940) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 136905641320629)) (node (node (lf 114909770817673) (lf 116557896908816) (lf 114909770817673) (lf 114909770817673)) (node (lf 8929061900174174208146) (lf 116561655005256) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974871) (lf 1071960076145508412) (lf 974871) (lf 974871)) (lf 3285391)) (node (node (lf 3959676955) (lf 1116991671687872540) (lf 3959676955) (lf 3959676955)) (node (lf 8120508441) (lf 1004410480452206634) (lf 8120508441) (lf 8120508441)) (node (lf 15034196180) (lf 936846584397054000) (lf 15034196180) (lf 15034196180)) (lf 3195205))) (node (node (node (lf 11074084997) (lf 107212584779800) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 11274813480) (lf 26940786663433) (lf 26940786663433)) (node (lf 55530505183301) (lf 738667307924226060) (lf 55530505183301) (lf 55530505183301)) (lf 16846282987)) (node (node (lf 81000834017453136196747268) (lf 14227767363) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130304812884109) (lf 12214337590) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712209) (lf 81370840170516) (lf 1712209) (lf 1712209)) (lf 17114800375)) (node (node (lf 46732801155093) (lf 756688304577249304) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171285) (lf 9371954912317672259668) (lf 7852171285) (lf 7852171285)) (node (lf 5973385289) (lf 846766893926055972) (lf 5973385289) (lf 5973385289)) (lf 3227925)) (node (node (lf 10551960982613777399830) (lf 123151745384476) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138001394393267) (lf 1098994320172548156) (lf 138001394393267) (lf 138001394393267)) (node (lf 1013431976714698912) (lf 9002857882564526833714) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3408207))) (node (node (node (lf 11208351879) (lf 107212987432990) (lf 11208351879) (lf 11208351879)) (node (lf 92919873962120) (lf 136350717116456) (lf 92919873962120) (lf 92919873962120)) (node (lf 15503777927) (lf 1062926485121531916) (lf 15503777927) (lf 15503777927)) (lf 17114718443)) (node (node (lf 9731956871) (lf 900799095143366672) (lf 9731956871) (lf 9731956871)) (node (lf 104465014505614) (lf 12482871354) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448465) (lf 765702107344224292) (lf 14027448465) (lf 14027448465)) (lf 136905708437720)) (node (node (lf 954862087250813060) (lf 83567984508952) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098981675319574676) (lf 1004417075240370184) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16711885001) (lf 8707745998485074772004) (lf 16711885001) (lf 16711885001)) (lf 3178789)) (node (node (lf 88521290481808) (lf 6862999530218191224862) (lf 88521290481808) (lf 88521290481808)) (node (lf 35738221977629) (lf 6125057697579801018376) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892515) (lf 7674728344649111994430) (lf 1892515) (lf 1892515)) (lf 3318163)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 1116979577060163614) (lf 125905692598437) (lf 125905692598437)) (node (lf 69823216705567) (lf 7674647250169005228040) (lf 69823216705567) (lf 69823216705567)) (lf 16443547845)) (node (node (lf 110511187435657) (lf 107214598144054) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350187) (lf 100067638165556) (lf 33538393350187) (lf 33538393350187)) (node (lf 972891882211803272) (lf 6936777490517815869454) (lf 972891882211803272) (lf 972891882211803272)) (lf 16846332147)) (node (node (lf 10035389073414974177288) (lf 8264979093723850162192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 92487031319405306755432466) (lf 13825065024) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134704470204565) (lf 104464342564912) (lf 134704470204565) (lf 134704470204565)) (lf 1148553160883421374)) (node (node (lf 88520954929301) (lf 10603446300) (lf 88520954929301) (lf 88520954929301)) (node (lf 4362526745) (lf 950357388916310052) (lf 4362526745) (lf 4362526745)) (node (lf 2056395) (lf 882798990016774186) (lf 2056395) (lf 2056395)) (lf 3277107))) (node (node (node (lf 1089541) (lf 3277185) (lf 1089541) (lf 1089541)) (node (lf 15503532199) (lf 7822230227550390878248) (lf 15503532199) (lf 15503532199)) (node (lf 532543) (lf 7231790286609372577804) (lf 532543) (lf 532543)) (lf 108807751456828358694338600)) (node (node (lf 13624254603) (lf 1597504) (lf 13624254603) (lf 13624254603)) (node (lf 59927477723173) (lf 116560312827956) (lf 59927477723173) (lf 59927477723173)) (node (lf 100949364644900102929465414) (lf 6936714443421567451156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905641074869)) (node (node (lf 936836693155233928) (lf 139647641436176) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 3557187621) (lf 1117005965339246668) (lf 3557187621) (lf 3557187621)) (node (lf 1777863) (lf 747687701318516772) (lf 1777863) (lf 1777863)) (lf 3227913)) (node (node (lf 12550627475) (lf 1008906378532012060) (lf 12550627475) (lf 12550627475)) (node (lf 34638710399027) (lf 1062965521945559082) (lf 34638710399027) (lf 34638710399027)) (node (lf 778271) (lf 103361072824368) (lf 778271) (lf 778271)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 1008913529116033048) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 1008898681950797864) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 8707601870102859120652) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15772246187)) (node (node (lf 79174300680324) (lf 16643981347) (lf 79174300680324) (lf 79174300680324)) (node (lf 1062952877763674252) (lf 1144014369366573110) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412361) (lf 7231925398996240449556) (lf 53331750412361) (lf 53331750412361)) (lf 16577880247)) (node (node (lf 83418980840616371454885892) (lf 6715425574329711493144) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 103915996995749) (lf 136354475212896) (lf 103915996995749) (lf 103915996995749)) (node (lf 8120967257) (lf 1062939679261065252) (lf 8120967257) (lf 8120967257)) (lf 3375389)) (node (node (lf 88521357615247) (lf 1144027563506122780) (lf 88521357615247) (lf 88521357615247)) (node (lf 7010609527555859234970) (lf 7231754255613330292744) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 827459) (lf 7674701321951836094524) (lf 827459) (lf 827459)) (lf 3375445))) (node (node (node (lf 22541666230281) (lf 1008913529518686238) (lf 22541666230281) (lf 22541666230281)) (node (lf 11342741640) (lf 810742496027377708) (lf 11342741640) (lf 11342741640)) (node (lf 57729796874309) (lf 7674692288364302270476) (lf 57729796874309) (lf 57729796874309)) (lf 16040911055)) (node (node (lf 13892722831) (lf 1143993478645252112) (lf 13892722831) (lf 13892722831)) (node (lf 130854635749518) (lf 116560715481146) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206673) (lf 882795697656070180) (lf 15101206673) (lf 15101206673)) (lf 8523833403)) (node (node (lf 3691192343) (lf 10201071640) (lf 3691192343) (lf 3691192343)) (node (lf 4228309043) (lf 950352989259120652) (lf 4228309043) (lf 4228309043)) (node (lf 761883) (lf 1071946878650482724) (lf 761883) (lf 761883)) (lf 3309861)) (node (node (lf 123156108083344) (lf 819741998700740638) (lf 123156108083344) (lf 123156108083344)) (node (lf 11658630518499585720364) (lf 7674584199774221926408) (lf 11658630518499585720364) (lf 11658630518499585720364)) (lf 1990819) (lf 3473761)))) (node (node (node (node (lf 1335429) (lf 3195253) (lf 1335429) (lf 1335429)) (node (lf 125906229436549) (lf 113260301500446) (lf 125906229436549) (lf 125906229436549)) (node (lf 140200551866551) (lf 8707709954294892953608) (lf 140200551866551) (lf 140200551866551)) (lf 7449944167)) (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 98961147297844) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893197963) (lf 8707709957593427836942) (lf 13893197963) (lf 13893197963)) (lf 9224480056519836713138)) (node (node (lf 88520417992845) (lf 1116971880478670864) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816485367955) (lf 14227767360) (lf 102816485367955) (lf 102816485367955)) (node (lf 9002984002601856041108) (lf 130852622024752) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523620417)) (node (node (lf 720660063086346376) (lf 900812289282998300) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362510377) (lf 950352991003951142) (lf 4362510377) (lf 4362510377)) (node (lf 1810525) (lf 7231970447087142141994) (lf 1810525) (lf 1810525)) (lf 3359035))) (node (node (node (lf 1409392645) (lf 878301992559493136) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298439) (lf 9371765736944066543656) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362575921) (lf 801728703997820940) (lf 4362575921) (lf 4362575921)) (lf 7449976939)) (node (node (lf 7453250302387237781643) (lf 113262784528460) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858267791) (lf 738671709728833556) (lf 114912858267791) (lf 114912858267791)) (lf 9150688575524852891828)) (node (node (lf 10403094675) (lf 900803493189877784) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 16643981388) (lf 33538661834773) (lf 33538661834773)) (node (lf 2023635) (lf 765702099828031524) (lf 2023635) (lf 2023635)) (lf 3195149)) (node (node (lf 10478020865789331144716) (lf 109955995140124) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550665754) (lf 116011093688368) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826975) (lf 936856480001851440) (lf 1826975) (lf 1826975)) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 100066497314844) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 2751766537) (lf 8265069178910537269288) (lf 2751766537) (lf 2751766537)) (node (lf 1026930679425286276) (lf 765688905688498188) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 13429720636300764741676)) (node (node (lf 94567664820356) (lf 17046986878) (lf 94567664820356) (lf 94567664820356)) (node (lf 16040419495) (lf 136351656640566) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 7674692292762348781588) (lf 44535388905489) (lf 44535388905489)) (lf 2039929)) (node (node (lf 99516071190661) (lf 98966247473176) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573477) (lf 1004379691844468744) (lf 134702322573477) (lf 134702322573477)) (node (lf 8120901657) (lf 7010564478907416199204) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 15033171996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9224227823600260169882) (lf 7674485120582419595272) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106994141370981130044981282) (lf 8781532987974186729532) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539285))) (node (node (node (lf 79790579942186610048679940) (lf 13087522846) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736873683535806474) (lf 102266124582956) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 99135754527527676485877828) (lf 9002857861673805905932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1958095)) (node (node (lf 13892837519) (lf 6641584550441164013584) (lf 13892837519) (lf 13892837519)) (node (lf 11215908654132547092496) (lf 109956263641152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679955) (lf 1071946882005975076) (lf 679955) (lf 679955)) (lf 16846315707)) (node (node (lf 10268893319) (lf 109961363914776) (lf 10268893319) (lf 10268893319)) (node (lf 105015642841255) (lf 1071979316256817164) (lf 105015642841255) (lf 105015642841255)) (node (lf 614427) (lf 846767993437683750) (lf 614427) (lf 614427)) (lf 3227943)) (node (node (lf 417827) (lf 102265185058846) (lf 417827) (lf 417827)) (node (lf 12685099180) (lf 6936723444023752441864) (lf 12685099180) (lf 12685099180)) (lf 7852597349) (lf 3260771)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 136350046027806) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292319) (lf 936823496263729160) (lf 12819292319) (lf 12819292319)) (lf 16040911047)) (node (node (lf 7379454317793767399556) (lf 12483584058) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 12080119860) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388921869) (lf 765699907515662356) (lf 44535388921869) (lf 44535388921869)) (lf 112434528969722038816768052)) (node (node (lf 114909770817679) (lf 1116971880478769168) (lf 114909770817679) (lf 114909770817679)) (node (lf 133603213598867) (lf 17046683712) (lf 133603213598867) (lf 133603213598867)) (node (lf 729111) (lf 855787294031331388) (lf 729111) (lf 729111)) (lf 3187075)) (node (node (lf 972865490711134344) (lf 11543085084) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8120606745) (lf 950362886877184042) (lf 8120606745) (lf 8120606745)) (node (lf 6241820749) (lf 8781496949281563050026) (lf 6241820749) (lf 6241820749)) (lf 3244349))) (node (node (node (lf 4630683653) (lf 107212584484888) (lf 4630683653) (lf 4630683653)) (node (lf 2751782949) (lf 92364077531176) (lf 2751782949) (lf 2751782949)) (node (lf 1630403) (lf 1062937482385784844) (lf 1630403) (lf 1630403)) (lf 16040960235)) (node (node (lf 42334217707533) (lf 13826023502) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 100060658925622) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191291231262545068174) (lf 7231889370199221420052) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8121147447)) (node (node (lf 46730922074131) (lf 6715326495137909162008) (lf 46730922074131) (lf 46730922074131)) (node (lf 4094074901) (lf 136353267253326) (lf 4094074901) (lf 4094074901)) (node (lf 1630359) (lf 765702103586127908) (lf 1630359) (lf 1630359)) (lf 3408145)) (node (node (lf 85837127663780156267462668) (lf 136347495432220) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559963) (lf 14966128688) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709622460577) (lf 134148204068912) (lf 123709622460577) (lf 123709622460577)) (lf 3457357))) (node (node (node (lf 9597689991) (lf 1597468) (lf 9597689991) (lf 9597689991)) (node (lf 7046832169) (lf 9150539916047970631720) (lf 7046832169) (lf 7046832169)) (node (lf 5302198343) (lf 8707628891700623392780) (lf 5302198343) (lf 5302198343)) (lf 1957999)) (node (node (lf 43432789811215) (lf 83572547584016) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 1116994970222854202) (lf 12819161231) (lf 12819161231)) (node (lf 14027448521) (lf 882786897804951572) (lf 14027448521) (lf 14027448521)) (lf 991337)) (node (node (lf 810731505810817156) (lf 100065759117336) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702859460757) (lf 1004396184519131144) (lf 134702859460757) (lf 134702859460757)) (node (lf 14564368537) (lf 7674692301558441803812) (lf 14564368537) (lf 14564368537)) (lf 3440927)) (node (node (lf 88521357598865) (lf 756691603112132638) (lf 88521357598865) (lf 88521357598865)) (node (lf 35738222026781) (lf 765699906710355976) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876163) (lf 1062952873401057340) (lf 1876163) (lf 1876163)) (lf 3539287))) (node (node (node (lf 84122371432583) (lf 11275624488) (lf 84122371432583) (lf 84122371432583)) (node (lf 11611234443) (lf 11543347244) (lf 11611234443) (lf 11611234443)) (node (lf 114912455614661) (lf 1098955282677825548) (lf 114912455614661) (lf 114912455614661)) (lf 16040960209)) (node (node (lf 26939175854093) (lf 6715389541134645952528) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369129474381381648) (lf 13422362688) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1728659) (lf 846770199171924010) (lf 1728659) (lf 1728659)) (lf 8523833455)) (node (node (lf 10671546503) (lf 9150539907251877609496) (lf 10671546503) (lf 10671546503)) (node (lf 1107986125593821334) (lf 950352989795991572) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 7010609516003201613862) (lf 1810635) (lf 1810635)) (lf 3195179)) (node (node (lf 1466531) (lf 954849988058808350) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 6936741458422261956616) (lf 35738356244535) (lf 35738356244535)) (lf 7315693637) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3244397) (lf 90117) (lf 90117)) (node (lf 88255274414891845003001860) (lf 9150485867354883948574) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823350956063) (lf 74773770403848) (lf 69823350956063) (lf 69823350956063)) (lf 16443613413)) (node (node (lf 92919001325701) (lf 13087703092) (lf 92919001325701) (lf 92919001325701)) (node (lf 8633913990596238000266) (lf 136350985551916) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936859236700815496) (lf 6936723447322287325198) (lf 936859236700815496) (lf 936859236700815496)) (lf 1933520)) (node (node (lf 44531361882121) (lf 100065222246416) (lf 44531361882121) (lf 44531361882121)) (node (lf 92484965266054652776169490) (lf 954876376337989696) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632852) (lf 1098971778305130538) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1148555360443678942)) (node (node (lf 13745439023113) (lf 756691601501437980) (lf 13745439023113) (lf 13745439023113)) (node (lf 3691421721) (lf 1004396186398179364) (lf 3691421721) (lf 3691421721)) (node (lf 1728715) (lf 8781496947082539794470) (lf 1728715) (lf 1728715)) (lf 3260721))) (node (node (node (lf 1335443) (lf 3359103) (lf 1335443) (lf 1335443)) (node (lf 10847144904496058220550) (lf 9150359772062875484200) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362592317) (lf 6936615359831718608908) (lf 4362592317) (lf 4362592317)) (lf 66527500509225)) (node (node (lf 9597722763) (lf 116561319460928) (lf 9597722763) (lf 9597722763)) (node (lf 59927477755949) (lf 1144013269854945332) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827885064449117683724) (lf 1071944682177413140) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 134706483601589)) (node (node (lf 720655664502898824) (lf 123154966773776) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061901273685835922) (lf 123158724870216) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038938879508502) (lf 936853186835775550) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3293443)) (node (node (lf 10671579283) (lf 12080021532) (lf 10671579283) (lf 10671579283)) (node (lf 11511308769138041061416) (lf 950373881993625642) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 794719) (lf 97863514603568) (lf 794719) (lf 794719)) (lf 3227973))) (node (node (node (lf 13221568645) (lf 900827138058944536) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 8265042157312772997160) (lf 57727649128487) (lf 57727649128487)) (node (lf 42336097181701) (lf 6936714439023520940044) (lf 42336097181701) (lf 42336097181701)) (lf 16040943819)) (node (node (lf 95117487743115) (lf 14228676692) (lf 95117487743115) (lf 95117487743115)) (node (lf 846771849111306380) (lf 109963377180726) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535523156041) (lf 1098959680723877908) (lf 44535523156041) (lf 44535523156041)) (lf 16712130791)) (node (node (lf 46732801187861) (lf 8264898033328603856920) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661720085) (lf 136353669906516) (lf 33538661720085) (lf 33538661720085)) (node (lf 8120901717) (lf 882795691481890852) (lf 8120901717) (lf 8120901717)) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 622620) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 105015911276715) (lf 129757338239080) (lf 105015911276715) (lf 105015911276715)) (node (lf 1013431976446263456) (lf 882803390479368242) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3440975))) (node (node (node (lf 13355835527) (lf 900827138461597726) (lf 13355835527) (lf 13355835527)) (node (lf 11342758052) (lf 139649252048936) (lf 11342758052) (lf 11342758052)) (node (lf 8486430125394151096454) (lf 1098955282677366796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16040943823)) (node (node (lf 113809185431687) (lf 1008885487810871312) (lf 113809185431687) (lf 113809185431687)) (node (lf 130854635782310) (lf 9150512904345811009594) (lf 130854635782310) (lf 130854635782310)) (node (lf 15101206729) (lf 90170691289124) (lf 15101206729) (lf 15101206729)) (lf 16712122584)) (node (node (lf 1237015) (lf 927825091357048856) (lf 1237015) (lf 1237015)) (node (lf 1098977826827436180) (lf 122604674154504) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14564270233) (lf 8781532974780047196196) (lf 14564270233) (lf 14564270233)) (lf 3195173)) (node (node (lf 123156108132504) (lf 98966650126366) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738221912093) (lf 6272631650169745866760) (lf 35738221912093) (lf 35738221912093)) (lf 1990891) (lf 3375457)))) (node (node (node (node (lf 1106053) (lf 3342703) (lf 1106053) (lf 1106053)) (node (lf 125906229469349) (lf 10603823134) (lf 125906229469349) (lf 125906229469349)) (node (lf 69823216672799) (lf 7231970428395444469768) (lf 69823216672799) (lf 69823216672799)) (lf 16443547813)) (node (node (lf 110512261177481) (lf 954870335600754742) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 837768491838160948) (lf 26941055131661) (lf 26941055131661)) (node (lf 1663051) (lf 7231970431693979353102) (lf 1663051) (lf 1663051)) (lf 16443662515)) (node (node (lf 10035389090457605750796) (lf 9150422809263519252496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619602099) (lf 1144027563506122816) (lf 102816619602099) (lf 102816619602099)) (node (lf 9003002018649834406084) (lf 107762877497392) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9408965512754617893054)) (node (node (lf 84122774184073) (lf 1144001175226662940) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705079) (lf 950362886474530852) (lf 8120705079) (lf 8120705079)) (node (lf 1663131) (lf 93465468076074) (lf 1663131) (lf 1663131)) (lf 3178809))) (node (node (node (lf 872488965) (lf 878285499884830736) (lf 872488965) (lf 872488965)) (node (lf 12282290311) (lf 9150395800859894513704) (lf 12282290311) (lf 12282290311)) (node (lf 4362592305) (lf 738678309214519308) (lf 4362592305) (lf 4362592305)) (lf 13282196222757367775272)) (node (node (lf 11476787339) (lf 109964249628744) (lf 11476787339) (lf 11476787339)) (node (lf 59926403915789) (lf 123157382692916) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 7010501419716539875348) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 134705544077493)) (node (node (lf 936836693155217544) (lf 756688302966538264) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 3557187605) (lf 13825065036) (lf 3557187605) (lf 3557187605)) (node (lf 2023641) (lf 6936723459416915230756) (lf 2023641) (lf 2023641)) (lf 3293449)) (node (node (lf 12550627467) (lf 12214255644) (lf 12550627467) (lf 12550627467)) (node (lf 34638710399019) (lf 1062972119015325738) (lf 34638710399019) (lf 34638710399019)) (node (lf 1843423) (lf 1062952873400696880) (lf 1843423) (lf 1843423)) (lf 3375433))) (node (node (node (lf 11074183301) (lf 13087473688) (lf 11074183301) (lf 11074183301)) (node (lf 3288670245) (lf 1116985074618302504) (lf 3288670245) (lf 3288670245)) (node (lf 117111478853765) (lf 8781388846397831544844) (lf 117111478853765) (lf 117111478853765)) (lf 9224444023324234301610)) (node (node (lf 774698310208405636) (lf 16644333688) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062952877763625100) (lf 113261912113206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523123217) (lf 7674647256766074994708) (lf 44535523123217) (lf 44535523123217)) (lf 17114783975)) (node (node (lf 99516071190675) (lf 810731500105793560) (lf 99516071190675) (lf 99516071190675)) (node (lf 103915996995733) (lf 9372063005305799114848) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288921) (lf 1071946878650023972) (lf 6510288921) (lf 6510288921)) (lf 3391773)) (node (node (lf 88521357582479) (lf 1117009263874179100) (lf 88521357582479) (lf 88521357582479)) (node (lf 9224227824150620029098) (lf 7674476113383164837896) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827427) (lf 7674728343549600366652) (lf 827427) (lf 827427)) (lf 3391829))) (node (node (node (lf 40133852274697) (lf 1116979577059827742) (lf 40133852274697) (lf 40133852274697)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 44535120437257) (lf 846753702739410956) (lf 44535120437257) (lf 44535120437257)) (lf 1958119)) (node (node (lf 10671480971) (lf 9150296708473952649232) (lf 10671480971) (lf 10671480971)) (node (lf 26941055115281) (lf 123157785346106) (lf 26941055115281) (lf 26941055115281)) (node (lf 1008921229322158224) (lf 936838893184614436) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816755)) (node (node (lf 3691241495) (lf 1143997876692058136) (lf 3691241495) (lf 3691241495)) (node (lf 3691405351) (lf 122604942131212) (lf 3691405351) (lf 3691405351)) (node (lf 680011) (lf 1098968476817358884) (lf 680011) (lf 680011)) (lf 3326245)) (node (node (lf 303139) (lf 100066161770526) (lf 303139) (lf 303139)) (node (lf 11658630518499183001628) (lf 738665112659066888) (lf 11658630518499183001628) (lf 11658630518499183001628)) (lf 8929278100447367282850) (lf 3514795)))) (node (node (node (node (lf 1597573) (lf 3228021) (lf 1597573) (lf 1597573)) (node (lf 6641602578041397330052) (lf 9371873817837565493278) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325087) (lf 8781496930589865377800) (lf 12819325087) (lf 12819325087)) (lf 7047274535)) (node (node (lf 7379454313395251101828) (lf 1144021519950659638) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 954862082686713908) (lf 59926403964965) (lf 59926403964965)) (node (lf 15772246155) (lf 8781496933888400261134) (lf 15772246155) (lf 15772246155)) (lf 2007157)) (node (node (lf 114908697059469) (lf 9664200720) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213615283) (lf 15033172032) (lf 133603213615283) (lf 133603213615283)) (node (lf 9003002017000365523092) (lf 134151156957232) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8120967233)) (node (node (lf 7969714099905612644488) (lf 11274616860) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362510361) (lf 116009885630506) (lf 4362510361) (lf 4362510361)) (node (lf 6510321749) (lf 7674692304856976687146) (lf 6510321749) (lf 6510321749)) (lf 3506491))) (node (node (node (lf 2483134469) (lf 107212047908880) (lf 2483134469) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 8264979106917989695528) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 532529) (lf 846764700271607820) (lf 532529) (lf 532529)) (lf 7315742763)) (node (node (lf 1155085) (lf 1335372) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 102266795671606) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 9002749779680795328532) (lf 131405666967695) (lf 131405666967695)) (lf 1103514964915290292)) (node (node (lf 12013707411) (lf 954846689523630104) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1144050653250650188) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728663) (lf 6936741473815424745508) (lf 1728663) (lf 1728663)) (lf 3293453)) (node (node (lf 10478164980977407000588) (lf 5100797980) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558541550600218) (lf 122608163455024) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1062957271447273520) (lf 1843297) (lf 1843297)) (lf 3375437))) (node (node (node (lf 1006706695) (lf 107214597963804) (lf 1006706695) (lf 1006706695)) (node (lf 7046766629) (lf 9150512894450206359592) (lf 7046766629) (lf 7046766629)) (node (lf 8412670170696942895236) (lf 6936741460621285212172) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906726061)) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 12819193999) (lf 139650191573046) (lf 12819193999) (lf 12819193999)) (node (lf 53331750395921) (lf 846758100785922068) (lf 53331750395921) (lf 53331750395921)) (lf 8121131113)) (node (node (lf 117108257235077) (lf 819738699360550936) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322573461) (lf 950340894362599432) (lf 134702322573461) (lf 134702322573461)) (node (lf 15101272277) (lf 7674647265562168016932) (lf 15101272277) (lf 15101272277)) (lf 3522845)) (node (node (lf 8191210140627843104910) (lf 16643981340) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548349) (lf 6936642379230459625480) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 936852083566051388) (lf 1892581) (lf 1892581)) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 1144003926154002462) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 90068884532266470469812234) (lf 11543248940) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 99135164195684672269221896) (lf 7674701295563557027852) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 17114718443)) (node (node (lf 7600770206283894702214) (lf 756683906530738192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1369129474381414440) (lf 927851479636181056) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745107) (lf 846768000148668454) (lf 1745107) (lf 1745107)) (lf 16846250171)) (node (node (lf 12282175639) (lf 1116976278525280280) (lf 12282175639) (lf 12282175639)) (node (lf 855784546461073558) (lf 950352989393338382) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 936839987327270950) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3309863)) (node (node (lf 1351843) (lf 9371783745845017919518) (lf 1351843) (lf 1351843)) (node (lf 103916332548268) (lf 7674593206973476683784) (lf 103916332548268) (lf 103916332548268)) (lf 7047258181) (lf 3309923)))) (node (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 9372062969021915398174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325175) (lf 8707800026287440527368) (lf 17114325175) (lf 17114325175)) (lf 16040911015)) (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (node (lf 33538393350181) (lf 109963242962996) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388872717) (lf 87970862727188) (lf 44535388872717) (lf 44535388872717)) (lf 13724904574675183108148)) (node (node (lf 88520417976457) (lf 9664299024) (lf 88520417976457) (lf 88520417976457)) (node (lf 6863008549520194945170) (lf 1117002666804346952) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 680007) (lf 882808891795603516) (lf 680007) (lf 680007)) (lf 3195139)) (node (node (lf 972865490711117960) (lf 819754091852234780) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4362412057) (lf 1004406082405629994) (lf 4362412057) (lf 4362412057)) (node (lf 6241820701) (lf 7674728333653995716650) (lf 6241820701) (lf 6241820701)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 927833887450071080) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663171) (lf 1071944681640542220) (lf 1663171) (lf 1663171)) (lf 16846266603)) (node (node (lf 42334217805837) (lf 1117009268907638868) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915460010125) (lf 954863182198341686) (lf 103915460010125) (lf 103915460010125)) (node (lf 8781650092566125297806) (lf 801722100888240148) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523800679)) (node (node (lf 46731190509587) (lf 711652308303462424) (lf 46731190509587) (lf 46731190509587)) (node (lf 7852236853) (lf 9372062995410194464846) (lf 7852236853) (lf 7852236853)) (node (lf 2023575) (lf 8707628904894762926116) (lf 2023575) (lf 2023575)) (lf 3457297)) (node (node (lf 10478164998020038557708) (lf 524316) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 138001528627387) (lf 1098994319501459506) (lf 138001528627387) (lf 138001528627387)) (node (lf 1013431976714764496) (lf 7010609522600271380530) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3490125))) (node (node (node (lf 10134560903) (lf 819744752982736926) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 116559507521576) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893181639) (lf 846753699786522636) (lf 13893181639) (lf 13893181639)) (lf 69826438324303)) (node (node (lf 9961593089371192508422) (lf 756683904920027152) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583335) (lf 12482773050) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 8781532965983954173972) (lf 114912858284177) (lf 114912858284177)) (lf 136905708437720)) (node (node (lf 954846693886673028) (lf 8264979098121896673304) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134702322458773) (lf 122604673695752) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101272265) (lf 846766896878944292) (lf 15101272265) (lf 15101272265)) (lf 3473695)) (node (node (lf 123705863954585) (lf 92369580261406) (lf 123705863954585) (lf 123705863954585)) (node (lf 33539064504349) (lf 87970057420808) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876131) (lf 1071960072790016060) (lf 1876131) (lf 1876131)) (lf 3359067))) (node (node (node (lf 92918464454791) (lf 13087604776) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772000427) (lf 113261241024556) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 6936642382528994508814) (lf 114912455598217) (lf 114912455598217)) (lf 1949932)) (node (node (lf 26939175854089) (lf 774698305845559312) (lf 26939175854089) (lf 26939175854089)) (node (lf 11215908654132547092496) (lf 113254932774976) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1744981) (lf 882798996190953514) (lf 1744981) (lf 1744981)) (lf 8523800639)) (node (node (lf 12282224791) (lf 116558433779736) (lf 12282224791) (lf 12282224791)) (node (lf 1107989974220062870) (lf 950367283447365652) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 7231970444888118886438) (lf 2056413) (lf 2056413)) (lf 3244331)) (node (node (lf 1351717) (lf 1008893184392560670) (lf 1351717) (lf 1351717)) (node (lf 35738356244511) (lf 7674611221371986198536) (lf 35738356244511) (lf 35738356244511)) (lf 7315693605) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3309933) (lf 90119) (lf 90119)) (node (lf 99517413531813) (lf 109961766567966) (lf 99517413531813) (lf 99517413531813)) (node (lf 34638576148511) (lf 1062924286098276360) (lf 34638576148511) (lf 34638576148511)) (lf 15906676933)) (node (node (lf 110511187370117) (lf 878304194132918326) (lf 110511187370117) (lf 110511187370117)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 972888033719779464) (lf 6936741461720796839950) (lf 972888033719779464) (lf 972888033719779464)) (lf 7852679219)) (node (node (lf 44533509398541) (lf 9371765723749927010320) (lf 44533509398541) (lf 44533509398541)) (node (lf 92487031319406406334308386) (lf 1008919572671742016) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 121510330671253) (lf 97867272699952) (lf 121510330671253) (lf 121510330671253)) (lf 1148555360443547838)) (node (node (lf 1677893641) (lf 954849988058529820) (lf 1677893641) (lf 1677893641)) (node (lf 8120623157) (lf 116009482977316) (lf 8120623157) (lf 8120623157)) (node (lf 2056403) (lf 9002857875967457067046) (lf 2056403) (lf 2056403)) (lf 3162419))) (node (node (node (lf 1597587) (lf 3383707) (lf 1597587) (lf 1597587)) (node (lf 12282306727) (lf 94569274638376) (lf 12282306727) (lf 12282306727)) (node (lf 4362592317) (lf 720657313635139596) (lf 4362592317) (lf 4362592317)) (lf 13282196222757368004648)) (node (node (lf 10403029131) (lf 123158389325888) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416781) (lf 113261777895476) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947084) (lf 738671705970737172) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 136905641205973)) (node (node (lf 936828446616682632) (lf 136349106503696) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1482805) (lf 136352864600136) (lf 1482805) (lf 1482805)) (node (lf 1777875) (lf 936856485370658884) (lf 1777875) (lf 1777875)) (lf 3318163)) (node (node (lf 10671579275) (lf 1144013269854748700) (lf 10671579275) (lf 10671579275)) (node (lf 11511308769137906745368) (lf 116009886089258) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 778319) (lf 882808885621522480) (lf 778319) (lf 778319)) (lf 3260741))) (node (node (node (lf 10000375941) (lf 107212584878104) (lf 10000375941) (lf 10000375941)) (node (lf 2751782921) (lf 9150485872852442087464) (lf 2751782921) (lf 2751782921)) (node (lf 97926681079912863791333380) (lf 7674584201973245181964) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16040943787)) (node (node (lf 95117487743109) (lf 15033720928) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062952877763674276) (lf 9371846809433940754486) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 6936777493816350752788) (lf 53331750412365) (lf 53331750412365)) (lf 16712130743)) (node (node (lf 83417800140907063963435012) (lf 92369177608216) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64325524299813) (lf 9372062998708729348180) (lf 64325524299813) (lf 64325524299813)) (node (lf 5973385241) (lf 936838887815643172) (lf 5973385241) (lf 5973385241)) (lf 3408153)) (node (node (lf 10551960982613777367054) (lf 139646433067036) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 102816351084699) (lf 720652915320127496) (lf 102816351084699) (lf 102816351084699)) (node (lf 843877) (lf 8781532982476628590642) (lf 843877) (lf 843877)) (lf 3457359))) (node (node (node (lf 13356032135) (lf 107212987531294) (lf 13356032135) (lf 13356032135)) (node (lf 92919873962120) (lf 6715425585324827770924) (lf 92919873962120) (lf 92919873962120)) (node (lf 1646665) (lf 7010609501709550452748) (lf 1646665) (lf 1646665)) (lf 1958123)) (node (node (lf 10671497359) (lf 1116971880478375952) (lf 10671497359) (lf 10671497359)) (node (lf 130853293572238) (lf 113262180548666) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085524113) (lf 801730904363253796) (lf 123709085524113) (lf 123709085524113)) (lf 16712106200)) (node (node (lf 1677910035) (lf 954846689523925016) (lf 1677910035) (lf 1677910035)) (node (lf 1098981675319459988) (lf 1004380791624548364) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 16711884953) (lf 8707800041680603316260) (lf 16711884953) (lf 16711884953)) (lf 3227941)) (node (node (lf 123156108132496) (lf 6863008537417445982238) (lf 123156108132496) (lf 123156108132496)) (node (lf 33538661785629) (lf 738665108900970504) (lf 33538661785629) (lf 33538661785629)) (lf 1925315) (lf 3408225)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 99517413499013) (lf 1144001175227039774) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819325111) (lf 7674692286165279014920) (lf 12819325111) (lf 12819325111)) (lf 15369543845)) (node (node (lf 110512261243017) (lf 1008906383028650038) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 102266661453876) (lf 59926672416811) (lf 59926672416811)) (node (lf 5302231115) (lf 7674692289463813898254) (lf 5302231115) (lf 5302231115)) (lf 16577880243)) (node (node (lf 10035389090457605734408) (lf 900799095143661584) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 100617462112403) (lf 1008922871206674496) (lf 100617462112403) (lf 100617462112403)) (node (lf 8117540287063797563540) (lf 10738270256) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 8523817057)) (node (node (lf 88520954912905) (lf 810740295393411100) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691323417) (lf 1004406082002976804) (lf 3691323417) (lf 3691323417)) (node (lf 2056347) (lf 1062942977795948586) (lf 2056347) (lf 2056347)) (lf 3277113))) (node (node (node (lf 2483101701) (lf 107212047613968) (lf 2483101701) (lf 2483101701)) (node (lf 15503646887) (lf 98967321215016) (lf 15503646887) (lf 15503646887)) (node (lf 4362575921) (lf 765699906978791436) (lf 4362575921) (lf 4362575921)) (lf 13282196222757233557544)) (node (node (lf 13624270987) (lf 927851487487967304) (lf 13624270987) (lf 13624270987)) (node (lf 59927477723149) (lf 9371954894725486215220) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465358) (lf 7231862348601457147924) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1117027414004498612)) (node (node (lf 3422724115) (lf 810731499300290584) (lf 3422724115) (lf 3422724115)) (node (lf 7852171315) (lf 14227767372) (lf 7852171315) (lf 7852171315)) (node (lf 1777815) (lf 7674593222366639472676) (lf 1777815) (lf 1777815)) (lf 3326217)) (node (node (lf 837756402512576650) (lf 1144014369366392860) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 33539064487979) (lf 1071972721200316458) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 1071960072789655600) (lf 1827023) (lf 1827023)) (lf 3408201))) (node (node (node (lf 13221666949) (lf 107212987154460) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 11274911784) (lf 26940786647049) (lf 26940786647049)) (node (lf 1026937276696404162) (lf 9002749775282748817420) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1941613)) (node (node (lf 94567664820362) (lf 16643981379) (lf 94567664820362) (lf 94567664820362)) (node (lf 12819194023) (lf 116560447045686) (lf 12819194023) (lf 12819194023)) (node (lf 53331750412305) (lf 9002812830075578630164) (lf 53331750412305) (lf 53331750412305)) (lf 17114783927)) (node (node (lf 117108257235091) (lf 7379508360984463310872) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460787) (lf 139653010145376) (lf 134702859460787) (lf 134702859460787)) (node (lf 8120901705) (lf 1098968476816900132) (lf 8120901705) (lf 8120901705)) (lf 3440925)) (node (node (lf 105014166282383) (lf 14227767324) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227824150619963546) (lf 720654014831771656) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 882808888037507132) (lf 876647) (lf 876647)) (lf 3424597))) (node (node (node (lf 40134926016521) (lf 1116979577060089886) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994520700901422022666) (lf 819749695282135084) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 57729259970569) (lf 8707709956493916209164) (lf 57729259970569) (lf 57729259970569)) (lf 17114718415)) (node (node (lf 13892706443) (lf 86871082516496) (lf 13892706443) (lf 13892706443)) (node (lf 35737416605713) (lf 136351925076026) (lf 35737416605713) (lf 35737416605713)) (node (lf 696403) (lf 90170691747876) (lf 696403) (lf 696403)) (lf 17114816747)) (node (node (lf 10268893331) (lf 8265042148516679974936) (lf 10268893331) (lf 10268893331)) (node (lf 4228309031) (lf 855760900584882188) (lf 4228309031) (lf 4228309031)) (node (lf 679963) (lf 765703199339659302) (lf 679963) (lf 679963)) (lf 3162407)) (node (node (lf 319523) (lf 9371765731446508404766) (lf 319523) (lf 319523)) (node (lf 103916399665325) (lf 8707601867903835865096) (lf 103916399665325) (lf 103916399665325)) (lf 1876069) (lf 3539297)))) (node (node (node (node (lf 1138823) (lf 3277173) (lf 1138823) (lf 1138823)) (node (lf 8412526040113757855906) (lf 116558836432926) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325179) (lf 7674701293364533772296) (lf 17114325179) (lf 17114325179)) (lf 7449927751)) (node (node (lf 7379454317793297612932) (lf 107214866481210) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 1008905279020466228) (lf 33538124898317) (lf 33538124898317)) (node (lf 1053955576127045770) (lf 9002947934765865107470) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 66528305913909)) (node (node (lf 88520417992841) (lf 1143993478645547024) (lf 88520417992841) (lf 88520417992841)) (node (lf 102816619585683) (lf 16643981376) (lf 102816619585683) (lf 102816619585683)) (node (lf 729171) (lf 846774597218435122) (lf 729171) (lf 729171)) (lf 211114286383168)) (node (node (lf 972865490711134356) (lf 1144006672784883740) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 8120705077) (lf 122606955397162) (lf 8120705077) (lf 8120705077)) (node (lf 6510321741) (lf 846770195413827626) (lf 6510321741) (lf 6510321741)) (lf 3178813))) (node (node (node (lf 4630618117) (lf 10939924496) (lf 4630618117) (lf 4630618117)) (node (lf 1384489) (lf 102265856147496) (lf 1384489) (lf 1384489)) (node (lf 565315) (lf 882793497290637324) (lf 565315) (lf 565315)) (lf 7449960491)) (node (node (lf 24740957921293) (lf 1597516) (lf 24740957921293) (lf 24740957921293)) (node (lf 103915460059277) (lf 9371783759039157452854) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532684431) (lf 6936723450620822208532) (lf 131405532684431) (lf 131405532684431)) (lf 1117027413064843444)) (node (node (lf 7748434236364146507923) (lf 10200776728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987412517) (lf 17046683724) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023647) (lf 7231889378995314442276) (lf 2023647) (lf 2023647)) (lf 3293455)) (node (node (lf 10478164998020038606868) (lf 113254932676636) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105016045559987) (lf 116011630624816) (lf 105016045559987) (lf 105016045559987)) (node (lf 12986944728738600517712) (lf 1062963868517138480) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391821))) (node (node (node (lf 2617319431) (lf 13086752796) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 113260972589096) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026937276495052932) (lf 7231889365801174908940) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 15906676909)) (node (node (lf 43431850270731) (lf 684626312492679184) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583339) (lf 102259682181178) (lf 16040583339) (lf 16040583339)) (node (lf 53331750363153) (lf 8781496937186935144468) (lf 53331750363153) (lf 53331750363153)) (lf 991349)) (node (node (lf 117110136316053) (lf 8264961083723387158552) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 1004392885984198664) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368585) (lf 9002812838871671652388) (lf 14564368585) (lf 14564368585)) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 17046683676) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738222026805) (lf 7674512142180183867400) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 8707800054874742849596) (lf 1925349) (lf 1925349)) (lf 3424599))) (node (node (node (lf 79791760605869320014209030) (lf 810740296400142376) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 10994736881380117200906) (lf 109962706092076) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 99135754527527676485877768) (lf 7674728317161321299980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040911055)) (node (node (lf 1187857) (lf 92368640737296) (lf 1187857) (lf 1187857)) (node (lf 1369121227708629008) (lf 1008916274136809536) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1728707) (lf 93469226172458) (lf 1728707) (lf 1728707)) (lf 1144052310303654074)) (node (node (lf 10671546515) (lf 10201169944) (lf 10671546515) (lf 10671546515)) (node (lf 1107989974220161190) (lf 122605076348942) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 91266444820518) (lf 1827037) (lf 1827037)) (lf 3326247)) (node (node (lf 1368227) (lf 86866519392286) (lf 1368227) (lf 1368227)) (node (lf 12685050028) (lf 747672311913824264) (lf 12685050028) (lf 12685050028)) (lf 7047258149) (lf 3178857)))) (node (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 1368103) (lf 139648580960286) (lf 1368103) (lf 1368103)) (node (lf 140200551833759) (lf 8781587002582412951560) (lf 140200551833759) (lf 140200551833759)) (lf 16577781927)) (node (node (lf 1006739467) (lf 109964249595968) (lf 1006739467) (lf 1006739467)) (node (lf 26941055082509) (lf 954862082686812212) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928551661581) (lf 801728704534691860) (lf 59928551661581) (lf 59928551661581)) (lf 13724918087123332661300)) (node (node (lf 114908697043081) (lf 9150512881256066826256) (lf 114908697043081) (lf 114908697043081)) (node (lf 8929061901273753084066) (lf 13422395464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 679959) (lf 103364831281212) (lf 679959) (lf 679959)) (lf 3219847)) (node (node (lf 2080612379) (lf 98960341893148) (lf 2080612379) (lf 2080612379)) (node (lf 8120705065) (lf 950363986388828202) (lf 8120705065) (lf 8120705065)) (node (lf 6241755165) (lf 846774590507466800) (lf 6241755165) (lf 6241755165)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 878301993096364056) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 954855485616947240) (lf 57727112241189) (lf 57727112241189)) (node (lf 1613893) (lf 1098966279404814348) (lf 1613893) (lf 1613893)) (lf 15906726091)) (node (node (lf 80999653353768227677749252) (lf 14227767331) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304812884133) (lf 1008906378532094006) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125265038) (lf 846758097833033748) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8523800631)) (node (node (lf 29139004497941) (lf 86871619387416) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557072917) (lf 139651802185806) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002143725928598) (lf 8781415881189735350308) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3522833)) (node (node (lf 1302559) (lf 139646432968732) (lf 1302559) (lf 1302559)) (node (lf 103916399648939) (lf 116011094048828) (lf 103916399648939) (lf 103916399648939)) (node (lf 8302034753247350751392) (lf 846774593460338738) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3539277))) (node (node (node (lf 11208302727) (lf 878301993499017246) (lf 11208302727) (lf 11208302727)) (node (lf 7046766601) (lf 123156577386536) (lf 7046766601) (lf 7046766601)) (node (lf 15503794375) (lf 882782497342357516) (lf 15503794375) (lf 15503794375)) (lf 69826438291535)) (node (node (lf 87420906365067) (lf 810727101253779472) (lf 87420906365067) (lf 87420906365067)) (node (lf 16040386703) (lf 109963645616186) (lf 16040386703) (lf 16040386703)) (node (lf 15101206735) (lf 9002893894868871446548) (lf 15101206735) (lf 15101206735)) (lf 16712122612)) (node (node (lf 954862087250813074) (lf 102264782405656) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 846776247694688404) (lf 855758701561626632) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16711950553) (lf 8707709969688055742500) (lf 16711950553) (lf 16711950553)) (lf 3490079)) (node (node (lf 123705863954577) (lf 9371702681051725103134) (lf 123705863954577) (lf 123705863954577)) (node (lf 33539064438813) (lf 846764700003172360) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 1098981670956892220) (lf 1925351) (lf 1925351)) (lf 3391835))) (node (node (node (lf 92919001325703) (lf 11544059948) (lf 92919001325703) (lf 92919001325703)) (node (lf 102815948431499) (lf 9150539918246993887276) (lf 102815948431499) (lf 102815948431499)) (node (lf 119310502109321) (lf 87970460073998) (lf 119310502109321) (lf 119310502109321)) (lf 15973843152)) (node (node (lf 44531361898505) (lf 94567664025616) (lf 44531361898505) (lf 44531361898505)) (node (lf 1466419) (lf 123151745384512) (lf 1466419) (lf 1466419)) (node (lf 64327135043605) (lf 93469226631210) (lf 64327135043605) (lf 64327135043605)) (lf 8523735103)) (node (node (lf 12282159239) (lf 123155503644696) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 116009886548010) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810587) (lf 7674692302657953431590) (lf 1810587) (lf 1810587)) (lf 3178801)) (node (node (lf 88253503491431971867082756) (lf 1116979577060065310) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823350956091) (lf 846751500763267080) (lf 69823350956091) (lf 69823350956091)) (lf 7852564549) (lf 3342697))))) (node (node (node (node (node (lf 548875) (lf 3162479) (lf 548875) (lf 548875)) (node (lf 95119098552453) (lf 9371846796239801221150) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216705591) (lf 6936777487219280986120) (lf 69823216705591) (lf 69823216705591)) (lf 15906676901)) (node (node (lf 92919001391241) (lf 900827140072210486) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 9150404814656219037748) (lf 26941055131685) (lf 26941055131685)) (node (lf 972891882211819656) (lf 846754799298150414) (lf 972891882211819656) (lf 972891882211819656)) (lf 16577896691)) (node (node (lf 44533509398537) (lf 837748699823554576) (lf 44533509398537) (lf 44533509398537)) (node (lf 92487031301390908245950482) (lf 1117005965339246656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 134705007206549) (lf 103364830920752) (lf 134705007206549) (lf 134705007206549)) (lf 1148555359906676926)) (node (node (lf 10330573011789929414664) (lf 1008893184392282140) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 4362526761) (lf 122606552743972) (lf 4362526761) (lf 4362526761)) (node (lf 1728667) (lf 846770192460939306) (lf 1728667) (lf 1728667)) (lf 3227955))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766215) (lf 7600869298665473605672) (lf 11342766215) (lf 11342766215)) (node (lf 4362592305) (lf 6936642381429482881036) (lf 4362592305) (lf 4362592305)) (lf 13282128667113555558440)) (node (node (lf 11476770955) (lf 1335360) (lf 11476770955) (lf 11476770955)) (node (lf 33538124849165) (lf 9150539922645040398388) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939109294114897932) (lf 6567779561946705330196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 136905641205941)) (node (node (lf 936836693155233932) (lf 9372062961325334003728) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 4094074931) (lf 139651399532616) (lf 4094074931) (lf 4094074931)) (node (lf 1827033) (lf 1098992669026058320) (lf 1827033) (lf 1827033)) (lf 3350935)) (node (node (lf 12550660251) (lf 100059853537308) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 122606955855914) (lf 1531963) (lf 1531963)) (node (lf 1040479) (lf 936852081955274800) (lf 1040479) (lf 1040479)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 954870333587488792) (lf 11074117765) (lf 11074117765)) (node (lf 7046766631) (lf 109962437656616) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 738667311682322444) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16846250155)) (node (node (lf 774698310208405636) (lf 15033983072) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1062944631225090188) (lf 12214435894) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535523155985) (lf 7010564470111323176980) (lf 44535523155985) (lf 44535523155985)) (lf 17114783987)) (node (node (lf 83418980840614172431630340) (lf 94568200896536) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299797) (lf 139652204838996) (lf 64325524299797) (lf 64325524299797)) (node (lf 6510288969) (lf 90166933192740) (lf 6510288969) (lf 6510288969)) (lf 3424537)) (node (node (lf 86441664369572064459407374) (lf 13825064988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001260109995) (lf 6936606350433440595976) (lf 138001260109995) (lf 138001260109995)) (node (lf 876645) (lf 7231979464182001549372) (lf 876645) (lf 876645)) (lf 3539279))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 1122313) (lf 1122313)) (node (lf 11342758024) (lf 810742495222071340) (lf 11342758024) (lf 11342758024)) (node (lf 40136939708425) (lf 7231970430594467725324) (lf 40136939708425) (lf 40136939708425)) (lf 17114718439)) (node (node (lf 113810124972175) (lf 9663905808) (lf 113810124972175) (lf 113810124972175)) (node (lf 130854635782286) (lf 9371873833230728282170) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027399313) (lf 846766900637040676) (lf 14027399313) (lf 14027399313)) (lf 2056315)) (node (node (lf 2080579607) (lf 1116976278525181976) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 87970326142988) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 1062939679261524004) (lf 761931) (lf 761931)) (lf 3260709)) (node (node (lf 1008894837821472912) (lf 819741997895434270) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 95507501207548606221221916) (lf 6936714436824497684488) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1990851) (lf 3440993)))) (node (node (node (node (lf 1204357) (lf 3178869) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 9150512888952648220702) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309471) (lf 846751503716155400) (lf 105015911309471) (lf 105015911309471)) (lf 1892455)) (node (node (lf 6198790635083801870468) (lf 1008913531129298998) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 900818886352961588) (lf 33538124898341) (lf 33538124898341)) (node (lf 15772278987) (lf 846754802251038734) (lf 15772278987) (lf 15772278987)) (lf 16846315699)) (node (node (lf 79724190736521) (lf 79169937997840) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945179827) (lf 1117009263874179136) (lf 133602945179827) (lf 133602945179827)) (node (lf 9003002018649834406036) (lf 129753110380592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817025)) (node (node (lf 119307817394325) (lf 92363272028188) (lf 119307817394325) (lf 119307817394325)) (node (lf 8120623129) (lf 1098994318561935396) (lf 8120623129) (lf 8120623129)) (node (lf 9224371956932425629850) (lf 1071950177184907306) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3326265))) (node (node (node (lf 4630585349) (lf 878288798419763216) (lf 4630585349) (lf 4630585349)) (node (lf 15503515783) (lf 100066832859176) (lf 15503515783) (lf 15503515783)) (node (lf 532541) (lf 87970325856268) (lf 532541) (lf 532541)) (lf 1925227)) (node (node (lf 13624500363) (lf 13423370312) (lf 13624500363) (lf 13624500363)) (node (lf 103915460059301) (lf 136351522422836) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 7674584206371291693076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1117027414004367540)) (node (node (lf 10134659219) (lf 83567178907672) (lf 10134659219) (lf 10134659219)) (node (lf 33538661834789) (lf 15033172044) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728711) (lf 747687705076613156) (lf 1728711) (lf 1728711)) (lf 3178765)) (node (node (lf 33537050976269) (lf 12482723868) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576115755) (lf 1098994318964588586) (lf 34638576115755) (lf 34638576115755)) (node (lf 2089183) (lf 1098981670956531760) (lf 2089183) (lf 2089183)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 98960543219740) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 1144006672785178664) (lf 57727649128485) (lf 57727649128485)) (node (lf 954873085387358340) (lf 6936723446222775697420) (lf 954873085387358340) (lf 954873085387358340)) (lf 1639370194860933164)) (node (node (lf 94567463469188) (lf 16644595832) (lf 94567463469188) (lf 94567463469188)) (node (lf 11476983951) (lf 123157516910646) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 7010609506107596963860) (lf 53331750395977) (lf 53331750395977)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 9150395792063801491480) (lf 117110136283283) (lf 117110136283283)) (node (lf 99517816152213) (lf 139654620758136) (lf 99517816152213) (lf 99517816152213)) (node (lf 5973286937) (lf 6936777502612443775012) (lf 5973286937) (lf 5973286937)) (lf 3473693)) (node (node (lf 8191075032088930599054) (lf 1144030862041055260) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 9224218816401005428890) (lf 6936615357632695353352) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 942187) (lf 8707746011679214305340) (lf 942187) (lf 942187)) (lf 3473749))) (node (node (node (lf 40134926082057) (lf 10940039198) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736881380184383522) (lf 100067101294636) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 57729796874249) (lf 8781496932788888633356) (lf 57729796874249) (lf 57729796874249)) (lf 2089199)) (node (node (lf 10671480967) (lf 9371657637358869921808) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 139650460008506) (lf 35737416572945) (lf 35737416572945)) (node (lf 942163) (lf 1062939682751217700) (lf 942163) (lf 942163)) (lf 17114816699)) (node (node (lf 10671562903) (lf 9150485864056349065240) (lf 10671562903) (lf 10671562903)) (node (lf 34638307680295) (lf 1004410478438940684) (lf 34638307680295) (lf 34638307680295)) (node (lf 1007691) (lf 6936741474914936373286) (lf 1007691) (lf 1007691)) (lf 3211559)) (node (node (lf 352291) (lf 9150422816960100646942) (lf 352291) (lf 352291)) (node (lf 12685099188) (lf 747672308155727880) (lf 12685099188) (lf 12685099188)) (lf 7315726437) (lf 3162467)))) (node (node (node (node (lf 1204359) (lf 3342709) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 123155906297886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 140200551866527) (lf 7674728314962298044424) (lf 140200551866527) (lf 140200551866527)) (lf 7449927719)) (node (node (lf 7379454317793767399558) (lf 107214866579514) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 1116991671687970868) (lf 59927477723179) (lf 59927477723179)) (node (lf 44535388921925) (lf 738678309751390228) (lf 44535388921925) (lf 44535388921925)) (lf 13724918087124272316468)) (node (node (lf 114908697059465) (lf 109960827043856) (lf 114908697059465) (lf 114908697059465)) (node (lf 133603213631667) (lf 1144050653250650176) (lf 133603213631667) (lf 133603213631667)) (node (lf 729159) (lf 936846589766008882) (lf 729159) (lf 729159)) (lf 3162371)) (node (node (lf 972861642219094152) (lf 819749693805658140) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3557105689) (lf 950357389318963242) (lf 3557105689) (lf 3557105689)) (node (lf 6510321693) (lf 8707709972986590625834) (lf 6510321693) (lf 6510321693)) (lf 3195197))) (node (node (node (lf 2483200005) (lf 13087408144) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663461) (lf 900812289283194920) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 87970326315020) (lf 1614019) (lf 1614019)) (lf 7181262891)) (node (node (lf 42333143965709) (lf 139651063988300) (lf 42333143965709) (lf 42333143965709)) (node (lf 130304812884139) (lf 900819985864589366) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092566125297862) (lf 6936741465019331723284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 8523817079)) (node (node (lf 1220629) (lf 1143997876691763224) (lf 1220629) (lf 1220629)) (node (lf 4094074917) (lf 116562057658446) (lf 4094074917) (lf 4094074917)) (node (lf 2023623) (lf 7674611236765148987428) (lf 2023623) (lf 2023623)) (lf 3375377)) (node (node (lf 10478164998020038606860) (lf 116553870213148) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105016045559979) (lf 122608700391472) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709890896033) (lf 129749620686896) (lf 123709890896033) (lf 123709890896033)) (lf 3440973))) (node (node (node (lf 2617368583) (lf 1335324) (lf 2617368583) (lf 2617368583)) (node (lf 3288670217) (lf 8265096200508301541416) (lf 3288670217) (lf 3288670217)) (node (lf 1630279) (lf 765688909446594572) (lf 1630279) (lf 1630279)) (lf 130307833233580)) (node (node (lf 43431850270727) (lf 9150269686876188377104) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040419471) (lf 927843783054721082) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 9002857866071852417044) (lf 123709085573321) (lf 123709085573321)) (lf 8121131113)) (node (node (lf 117110136283269) (lf 9150404799263056248856) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702859460773) (lf 950352988990685192) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711885013) (lf 7231970443788607258660) (lf 16711885013) (lf 16711885013)) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 6715371534432717832222) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738222026797) (lf 738678308946083848) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 9002947960054632546364) (lf 1990885) (lf 1990885)) (lf 3473751))) (node (node (node (lf 79791760605869320014209028) (lf 107213658521640) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550774955) (lf 1116987273641558060) (lf 12550774955) (lf 12550774955)) (node (lf 99135754527527676485861384) (lf 936825695286984716) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 17114718415)) (node (node (lf 9346855575561) (lf 6641602564839673528336) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381414416) (lf 1117002666804314176) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1990867) (lf 801734202898137130) (lf 1990867) (lf 1990867)) (lf 2089087)) (node (node (lf 12282159251) (lf 113259898847256) (lf 12282159251) (lf 12282159251)) (node (lf 1107989974220161174) (lf 122605076807694) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 6936777503711955402790) (lf 1810643) (lf 1810643)) (lf 3162411)) (node (node (lf 1400995) (lf 927828389891932190) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 765686706665242632) (lf 1564735) (lf 1564735)) (lf 7852630117) (lf 3211625)))) (node (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 10846928731713944436742) (lf 774711499179786280) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 17114325151) (lf 9002947931467330224136) (lf 17114325151) (lf 17114325151)) (lf 15503777959)) (node (node (lf 2885787659) (lf 13086851136) (lf 2885787659) (lf 2885787659)) (node (lf 59926672416805) (lf 1116991671688069172) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344827939109294114947140) (lf 846764700808478740) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 136905641320661)) (node (node (lf 114909770817677) (lf 113259361976336) (lf 114909770817677) (lf 114909770817677)) (node (lf 8929043885775664726162) (lf 9150512912042392404040) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 581655) (lf 1062952876890751036) (lf 581655) (lf 581655)) (lf 3252619)) (node (node (lf 3959660571) (lf 927840484519739420) (lf 3959660571) (lf 3959660571)) (node (lf 8120705049) (lf 950367284923760682) (lf 8120705049) (lf 8120705049)) (node (lf 15101305045) (lf 882803388063301680) (lf 15101305045) (lf 15101305045)) (lf 3178821))) (node (node (node (lf 10000343173) (lf 89620398735384) (lf 10000343173) (lf 10000343173)) (node (lf 3288670247) (lf 1008898681950699560) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 6272631652368769122316) (lf 46734412161093) (lf 46734412161093)) (lf 15906726059)) (node (node (lf 81000834017446539126980612) (lf 14228414548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 1116992771199598646) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092016033906830) (lf 882786895388868628) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16712130803)) (node (node (lf 46731190542357) (lf 6641584554839210524696) (lf 46731190542357) (lf 46731190542357)) (node (lf 7852171301) (lf 123159530176596) (lf 7852171301) (lf 7852171301)) (node (lf 6510288981) (lf 801730896981262372) (lf 6510288981) (lf 6510288981)) (lf 3178773)) (node (node (lf 10551960965571011592206) (lf 13422362652) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 103916399648923) (lf 122608163815484) (lf 103916399648923) (lf 103916399648923)) (node (lf 1013431976714764448) (lf 8781496953679609561138) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3359055))) (node (node (node (lf 13355786375) (lf 89620801388574) (lf 13355786375) (lf 13355786375)) (node (lf 92919941079177) (lf 9371954888128416448552) (lf 92919941079177) (lf 92919941079177)) (node (lf 15503843527) (lf 76972793659404) (lf 15503843527) (lf 15503843527)) (lf 1648386740300103782)) (node (node (lf 9731956875) (lf 837748699420655632) (lf 9731956875) (lf 9731956875)) (node (lf 16040583311) (lf 1116994970222952506) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 9002947938064399990804) (lf 123709085573265) (lf 123709085573265)) (lf 136905708437720)) (node (node (lf 954862087049461892) (lf 900803493190172696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098981675319574692) (lf 950373879711924232) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 15101272217) (lf 9002857874867945439268) (lf 15101272217) (lf 15101272217)) (lf 3522847)) (node (node (lf 123705863905425) (lf 94568603549726) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738221977645) (lf 87970057879560) (lf 35738221977645) (lf 35738221977645)) (node (lf 1990887) (lf 8781713131959281877052) (lf 1990887) (lf 1990887)) (lf 3539291))) (node (node (node (lf 84122371432581) (lf 13087637548) (lf 84122371432581) (lf 84122371432581)) (node (lf 129205167038635) (lf 116559775957036) (lf 129205167038635) (lf 129205167038635)) (node (lf 972891882211819716) (lf 846764700405825550) (lf 972891882211819716) (lf 972891882211819716)) (lf 15973843152)) (node (node (lf 44533509398543) (lf 810727102864588816) (lf 44533509398543) (lf 44533509398543)) (node (lf 32439284441139) (lf 136347495530560) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632900) (lf 1062942981286101034) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 115457101795695841518534718)) (node (node (lf 6715326495144419672198) (lf 136349643374616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362526773) (lf 103364831109180) (lf 4362526773) (lf 4362526773)) (node (lf 1827019) (lf 846767996390572070) (lf 1827019) (lf 1827019)) (lf 3211569)) (node (node (lf 88255274414894044227608610) (lf 10603724830) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 35738356211743) (lf 855758700152225800) (lf 35738356211743) (lf 35738356211743)) (lf 7852564517) (lf 3178861))))))
set_option maxRecDepth 524288 in
private def p24818 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38fc15982bd18122fec1d68c0c8c630c9411881f30e4a08640258bd5008e2f2c0148619050a200c60b843502fa17f41a38c0d055e0af45fd8c1b0c62027c24e82711c961cba392c6190c16307c3928bcb057639da392c619050a08c4303872517f6306c31885ed064a200c60b817d16c3027c24e88fb8ca21e8e3ff87190eee09c230cc231064a30040f982150426181c0238c1b1cd21e8a118c17d04e60e9c19281f3046218646048b61183e0d0447d4b6183e638d247dcbd5009604cc10d85d7064120160f98e2e84632d84604817d04e60e9c19281f30462306c15e8c0d06720cec5ea8c1f026638fa118c80517f60a145b08c090462303415d8bcb013e18cc0be88fa96c305f4142880504e62fec1d68c0d05762f2c04f82bd18362fec31988fb9cc209c2402c2af181a08c45b08c08846308c409988fa846305f413983a7064a07cc11843c5903a1db20bec32503e607bc0f88bfb1812201471b8209055e303419c833b17aa307c0998e3f0d1609f413f83c3078e0f140be4e3783e230240f78bfb064a07cc71b8bd5009604cc10d85d70c160c8473c8c1e900b07bc5fd832503e62014392860705660852402c1f1181207bc5fd81f3050a399c109472581821e8c3928c1e84e70c9460081f304e6201414282150426181c0238c1b1cd30a945e54805864a09cc0f988050c0e085410c82bd0096303447dc33917a9201613980c1183e1e8c3928bfb183617dc6f787ff0e321ddc731480383e6013c30682188f47030460f832503e6084c025834117a918c60608c1f18360c9460081f30c6218cc60e8bfb0e4a38f41098c17008e2f2c16b8733893a23ea392c2af1ced030660d832503e6182c10a82190052011c027804b1796305c5ea80c10c6639a2060cc1b0bf2127421a86511006201438f87250f461ccc22481430182027c734ce6917f509ce1398c09064e0cac1968b610c3230345ea8c1f17f60a1410382bb057a398c5e58c1b0eee18cc38c87ff1cf619442f78c188ee31c7c3b84619864a07cc195832d17aa186460f4e7b893a39ce3218c1696c30c940f9832706560cb46068bd5183e0abc30cc04b0c16086a25ac43900c612d430c846284e70c9460081f304e62f54025813316c2086c2eb86070c160c8460d8c1f1ce639ec71cc28d054638e45fd4e7b846a0bcc3be87190eee39d45fd8e79877a39de19d8c0c9ceb18cc1374e7384e62f540f9832500962d8410d85d70c16307c099832118020cec60683b5084e3052738c7770e321df41794e6f8c7618f42c74b6196c22fec73187770e321df47388285046a30047398c0d076a39ba739c285046a39746004e63850a398c6004e7184e62f54099832503e638fc60f833b07de3032737ce5b18292d861398bd502660c940f982af181a2d84118ce3f04612d861578c0d04120f0c1e383c504fa09fc5b0868b046139b61798e6b8eda20743be4b61981a0c940be82318676307a0bec1f31bce04cc0258b5f16c205f421d858f0a0e057a0bec5eb004e08c42f580270d9e05f41bd427384e62fec71b8e69855e0ce46064e3783e60c9471b4e67808e2f2c0068c0103e60a841528c0d1836393e1de8e4e9ccb1a2c3564e5d88620bca139c2731cb9398e72f826f179618cc15f8c1a84e70a1419c8c0d05760af45e58c1b013e18cc1398e618eee1c643be8235180210cc1794e5d86720d046068e5d183d397e04f828b04d9397611a8325180207cc305821b001e011c71f8bcb076a027c1458c1504da1ddc38c877d1cb7109c1794e59903e1de272bc3ab075e30241a48c0c860704b418147898e421e2272ac1af013e0a541f3826d0f17392c3ca43a387461e1440e878a9c6307cc1a48e309ca710dc027860d08a1394627d84fd182e114e21b804f0c1a114a727c63f050539362ab85109c9720743bb4e498c261892723ce251c8b1db438c87f50c49390e3f087329c8320643d14e3f8d160c8271ec1f3009e183410b4e3b90321d9271cc3bd181938de19c832b068230346048c1f077a38d6305868b0642003c10d472f8e5e1e7c0608143089138ce303867c9c630ed4717c31b063a003c2eb821a9c5b0d5c60c8c1f0be238ae308862491f72f2c5e8812501f223ea714c59f0aa616f2713c49d15fd38960f780570445388e39b8e21904a1d5270fc5230eb2206c3ea4e1d80aa184c11145b98b5616e43818589096d1ec640687b09c3716ac27985530a7938662d5855d0b7d2ede2d68dfa976b2edc5da853c9c2f0f3c70ac6f30de217aa709cded03ae12260d280268907122429484828c8710dc284860908a9190632186410b1d38462b181969c1f158c0cc4e0d8fca18b641087ca8c5718b42e2862a9c1706940584e098b3614040d98e078f9a206c3a64e058b2e06cc2da8e038e9620843f24e01891a12826ffc491097d37e62ad85ab09ae37e42bc85ba9bfb09dc1734dfb88b612f26fcc45b0b56135c25c4df78dde1c1a6facbef048e300a6f9c565033137c63ae87eb104d0f2e0cf83db0761066e324858e8323066c296819087930f2c2c683c89bdf18cc3274ded82ea068c0eb4deb8b5206744ab4abf834e0742543c5370a560234242495787fe37a24a7c94f150e2afc1c18a96929f259c4ab837f129d2a1e1c98389150d37a60b581c081530294054858e9bcf04cc18f4de583d608026f1c0450191) (q (ReplayFast.packedGroup 6 0x171c0a28c1902fa08d460082f30f021c7c36c87f90c49001e0a287951832001c3088c1d0b962fec0f7817d046a300416d82dd182a2f4421380a11ce209c21d6c2db1829030636e852b0dc9001e1d68c0d01820d240038c08818305143ca8c010f2e305421385cb17f607bc0be8235018208945328369181220141d3879e87d7172c5fd81ef01820d541ab8bd5183e04b434283eb0c511e5e3ca83ad181a1e5c60481f3000e0b6416d871d008e38cc10d40079832172c5fd81ef02fa0d541ab8bd5183e1a142f886290e321ddc3f78271000e1742314c14518321b5c2f8823501821fd440786290d321194728479786e238c21d6c145183205f411a8c01085a1e5c1d68351183e17c436b82f30c4a204e3c087ff90321fe21d6c5cb17f630241d68145180210b42e58bfb03de05f411a879f9ce209ba0d5c1ab0352009a3cbcc01085a05f40608a668f2b099c0a2478b83de1db43bb82230f0f00141384731903e1cc23a0cc1d05be2f42399c77b0ee2389238bc71700111cbe07c82f08e3b2f2c0be80c118022f4409280f911ed172e0a2826705a21a021d1c5cf00ae30542e58222860b07b4110822306de015c60a82d317a105f6600817d0c0e306c1518c0d051a2fec2ea828503e60a945e580a705060edc60a8e3918120e9c3058c1f1832051411a80c10dae0c1421383690745172e30b82d5183905f6142817d181a30041518c1b0512172a2e7c1ed06da088410f861700ae307416b8bd0860b07c434285cf060918c602380ce8b9f0da41b58c15059a2fca0bec285180205f414285cf1796193c5ea804703e6086c1ab8c1f0c620d5c60f834918121a140a282350182195c31c8c1d183217c436b86991c5a204440f87f68d3710d42fe84fd0891193e0f9804b06aa086a2e7c28518020a2c2e5c3e717f50fae38c8785060d0d861428656828b30040f98145050a0d8410b804717960a2c1528bfb07ce306a1b0c145050a3004303817d98360a941468bcb17f6011c05380ce828f20743c24145828e30340a28c1f180210b43278bcb0d0605f42e385cb0bfa305c71e880305662fec04f82710eee1c643ca83eb17aa0d3c1b043eb9796303406081af07d505f634186070c9e2f2c6008147181a10b40a28c1f018207cc1b0871d02fa0864159834f17f62f540f7809f035e0fac3ca87990e321c7c3bb881304e2173c318869a8e3b193c5e58c01028e30342168145183e0304027804b182e2f540d784fd07d61e6438f88130daa1a721b0c6830c0e051c0a281f318121c740be821500960d8238ec1f10d0630040a38c0d085a0304159871d17f51c96032853c8e431e9440488148e3b0eb4731878b07d1193e023817d057e1a0a318c4fb09fa305c30cc43708a908c632782f304e620020bec1f3042e181c3414147828a307c6008b5f02fa0d545ea8147057638f460b8c1909fa096436b8a211c9a288a0a3c17d069230241aa8bd5028a307c0608bcb006208c471e8c17086a17f427e83030892051c24e8c1b0bef181c1f3c63f0cad051e5e582311c7a305c0a28c1f0bfa05f41aa8bd5006210d427e80c1069230241818449025a1a146008bfb07ce1c6439f877d101e051c0a48699016e0e841cf82f087cf027c0be835517aa0d24604812d028a307c34281f1018230043bb87851cbe09c41838e570c6a0dac60a8c1d05b62fca181c12d0d0a07c43cf87a50e321c843c28743102a0c0c183423182fa0d545ea8031069230240968145183e1a140f880c1055e0af4106820f17f6306c319809f0bee09c43bb877b0e321c7c39f87ff101e1e1c1838231093a305c21b845509f60c0e34c838f028d08c63288c1a82fb051460f80c11006305c2fe817d0c0e306c1818bcb093a29a4157823117f50c0e0f980470576084a118c63303de2d820bec145183e200c60b85fd086a07cc10a8219055e0aec15e802900962fec5e58c1b17aa07bc04f8633093a13f413884490eee20743cf414583e6182c0be8145181a0d5c1578214828b05f411882b305622f2c30c814504ee18c20a2c0c118020d6c1a88bd5181206bc018842d03e204b41f387950f2e1e6438c871d0e3e1e143bf874106060bcc1c681448c632f2c60d80c11006305c24e8a8a8c3305f411882b117960acc60d860b018230040f983a70c32200c10c8c17001e127471f8c09075230541698bd1024a03e447f4619979630041a88c09085a0ea460a82d3059a2f440928bf301f208fc4794273903e1dfa118c17d0c16030460081f31c7a085410b835b06a20034014804717aa30245e581af085a08c45e58c17180207cc1d383a90506305431f82d30e66306a118c1f1025a0f9c3ca87990e321c7c3c28741060605141c68a1e82fb182c0608c0103e62fec0f7817d042a085c1ad835106ae011c5ea8c09181a2f2c21683ad1ca905f65fd81ef180205f41398c0d0462398c3bb87190efa10b41798259183109ce5fd817d183618cc0f783570576200c5e58c17013e12742fc88fa84632fec30581f307a60eb41648c09008e0d4410c417d97f6182c0f982bd181a05f41d383ad18120d4471f800f043105f615f8bcb057a30345fd81ef01823004118835b02f908c615f8bcb057a30345fd81ef0c16030460081f30432012c0becbd508623952060c1f3064a05f413983a70462186414287250432003c3188c1f0182) (ReplayFast.packedGroup 6 0x173e40d87cc8b971f2c41087448b931f2c41087568b8f140c1f5c7cd10361d340da43e982e606521e1c7eb0eb90ebe410874a875306746f583a3836a0dbe3aa88250e910d360b78abe869716ac71443358d820c2635483058aae1b7a180c1a503a1080601d820084e7187c30e853c843f1bbc0bec6cd0e0901960fa861f00c9001e1398c09000e2fa40f58c01043e05f41428287053e0a745fd8c1b179618fc053830117aa00dc199812d07460c141018761103a1e1418486850c52307a182cc01000e2fa40be829f18360a1c5fd82850c7e17b432b4301808a033a13dc27b0bd505f60be8c01060a30540038be90496109c38f834a82fb09cc0be8c08856b029c063421f9802001c5f4824b180209cc60482b51796001c5f4829d069a30041828c1504e630241d78bfb043e0b3c5e882b5179603e40038be9053a1d8c40f877f05e90ad61828c1504e630241d78bfb075230341d382b507e1087e1828c1504e630241d78bfb03ee0e9c600800717d207ac5f9836f046e087c5e882d7183a185c110876d103a1d841808bcb08aa306c2fd829f06690c060038be9053a0f0a10fcc01000e2fa45f9823704e630241828c1506de0ea460683af17f60e9c0f580d300ae0ba410f86450eda1dbc40e881f0ec21c6c1f4834b06020fac5e58033013a08042e4800887d707dc05382b505050fa60fb800717d20a742e580a717950f0e1398c09000e2fa4194823906950c1618283a3800e0fac5f4430584e630240038be903d60c145f982cd05b60b646008bfb183a2f4414386e50ef620643b2834c866b09cc604800717d20d2c19a8c1f06662f540f58201005200ec739430584e630240038be907460ca41828bfb000e2fa41a585c70ec22f4440e82df0f1630721d1c30517f6001c5f4828718010c161398c09000e2fa40fb82d51802307430b83050eda20743b083a3053a0a6c14f8bcb181a306c1db8454874709cc604800717d20d36194834b800e2fa40f581fd03fe00a401d80370bfe305c5ea8643183d09ce0038be903d63004125834d102e0f0c1a58761103a1db41398bf307d230542e78bfb05a60e8c5e845cf87d230541398bf3069a205c1e1834b0ec220740038be91802092c3c585c70e810fa61398bf3069a205c1e1834b0ec220743bb876d000e2fa4600824b03d60db42e78221043e2fec2e6878684e709cc60a834d102e0f0c1a58761103a1ddc0038be903d60b3416d82d90ef22fea1e1cc01000e2fa414d871d181909ce6008427069a205c0038be9049607e40f583c317f60b3c5e883e91796115460d85fb053e0bcc13981fe87d30d3440b800717d2300412583e888ab18fc05382b905050f0e6008427069a205c0038be904960a1c1e143e9853a03e41a582f184e60bc21e1c71f069509ce1398762869b001c5f48c01074e0f0c60a8427069a2fec1de8c0d066e0a6c22a876510321e641f4434d98020f0c60a8427000e2fa41258287069a303438f8454869b0f0c60a8c01000e2fa41438427074e092c0f5834d06961d843b1881d103e1ddc3bf8e5f1cea0bc45e58c1b01ea0b04066434d9802001c5f48287049607ac192833d067e2f5460f8719069a08043b0881d0eee397c73a826f1796306c31782c10c53180c32b434d800e23ec5f4434b88aa30340038be91802092c1a5834c88ab001c5f48c0104960cdc22a43c3874e001c5f48c01049607ac1e183b517f63034143833708aa1d8440e87770c52307431a826e8c53001c5f48c010496303419b8bfb050e11543b0881d03d60b6c3148bf281a31b6431240cd819a00340684a1f82b606041d248ff8aca065a47dc601028a305a1a6c00717d207ac0ff81fd0bfe1c6460f434b800e2fa40f5834d0696307c5ea85ff006e080a346c68d0a7923de29d8196902f001c5f4833d067e2f5460f87a783f2205a3c5c6350f151de660e8bd10dcb18d440a4455800e2fa40f584548b8f015c0f585c7044617142e681ff0f4e20522e3c1eb0eda1dbc40e881f0ec21de40ff85c7102911560ff86e503fa17ec60f8455183516e6294852b0b71205e09983531c7d205605082708f17185c3c548058b3e143a3fcc5610dc11e9e72587608f3f1f843d34797878a1d823cac133008a0562393c43509fa111a38fc76304e60bca38ec1f9000e2fa4142829d050e0a7c5e58bfb1836029c7274719800e2fa4014803b006e305c5ea85090266057a22ac603000e2fa4014803b006e305c5ea84370a121152372c1eb0bfe0d140ff40bd813a03e405e46298eee1db4137826d0b9a001411145cb800e2fa4142828705062fea1f5c24b18010eb6026850902bd0eae32985ea82fb001c1948be880cb01941194145809a190a003cc01028a08d40be85cb17f607bc00383ad181a10b41f58c15075639c473143eb980205141d68c0d085a001c60c85cb17f605f411a83eb17960afc60d86330bde08c21f5cc01028a0eb4606842d0b962fec0be8235013e39c43ca85cb17f607bc0be82710c6a0b6c60e43ad828a001c3ca85cb17f607bc0be823518020af415d8c1b179618cc04f82710eee1c643be82f305ea109c07c8c1505b22f42003c7950b962fec0f980070c6618d460d8c1d0c0e0eb410d804705ba1c721d6c7950b962fec0038635183a17343148c0d069230241f5836907591b7639388168c53300421680070b9a))) (q (ReplayFast.packedGroup 6 0x11642554ead8086113a755c6030dc13aa605180ce9d4f15742dd4ea582ce06740df449f887e39a424f8ea38f721f3a750c175004d3a7e2c584be9d3b1dac3f086248d6b182422846af8d6a175c3574e9b8aba170a178c2f11bc93a662b884aa9d2f17d46f24e9582ea04d2745c7d30f911f7620c82e8801300243ee4e818ab616ea2e5c5cb030d0ba611282e89cbf08941bd4e1d8b3e154c2dd4e13809e183410d44a9891a12a2704c5971d21381618583729bdf14dc3714b5f809a1142534c6a9018120a61128372904b116c23f48218b3e16fa40fc095103b00fc021850c9037180c30286db0a6e11fa40cc5a51d1520562ac8e809023159473c45c78b36171a1d1c5a907451eb62cd87ac86070cb4181480d8b62384a405c4ed1c11168e2d18e0488ef150423b48098b5a2d7a403c5a314d108063008200900307b440a47eb849238720f7c1ef1cbd070e2d481c2860f07c4183422383da088a110c1ed044109c60f7827084db07bc136426f83de09ba13ac1ef04e9111621a8444888f10d42234449886a11220ffc1eb03fd12ae2d284aa8a0713b428144ff89da13fa0e3c5a9038d06fe2d481be838b16a40e246ff8b4e1bfa257c5a5095d12a62d284a8895b1694256420383d6080a0fec1eb03f91d463f587508e53206439447fd903e20423d0c81f0f411d8e40f87628fe7207c40047b9901a1ee239dc80d0e751f5640d87d48faf20843eb47b590421ed23edc8250fb51e4641287908f371e6c40547e18f361ff23d4c79b0f511cd63f087348e571f8439547f1901220a23c6c8090f191d0e40487428fbf20743ef4717903a1c5a3f7c81d100d17463f885d08fbf1fbc2e847dd8fe617422b9c7df0ae51f6e3ed85728faf1f742b945238fae148a3ecc7d90a451f563ea85228f4718cc0f787a31bdd3a4e0b581c18b520702748c54b0b6b168c2da49578b52255a747c56517a137ee26c8dfa860316c4180469b80721a6a372c1ef0dc938fe0fc8e3e9bef16bc6fb4dff8b5a37fa10dc1f3043508660f98218889b10dc226469189ee1a4209ac4f9026908560f98214842f07cc10b421383e6084a119c1f5046517062d585c08b7f16ac2df45bd8b5616f22ddc5ab0b75144e27985128a1b13cc286451189e6144224ac43b0929113e21b844e88a310dc22844b98b5a12e22e1c5ab0b85118e21c8462850707dc14144bb8b5a12ea25bc5ad096d12f62d684bc897f16b425f470b8b5e1c2a381c5af0e051c1e2d78706864307e4190432383f20c8a18fc1f9063d0c6e0fc831a863b07e418e4de783f2379a6f9c1731be507562d881d4839f16c40e74abf8b622afa0e8c5b103a1074e2d881d28e0b16bc38247098b5e1c2260fc40f183d288e3638a2288ab07dc22a4ded8b6237b223bc4d108ed3a363e580c083af16c40eb4e8b837e15c42554e89807a023a743c59f17d13a165e38c4f049231aa741c6c101313a060ca8199029a01fa3b2c5b10ec939fe207817b06ed1eee3f587ba9cfb1a4c06045ff88b2380423985ff0f6939ee0b981969cf31b043714bcb82de2f2a73bc1db032939d60ed8642869b16ac0ed834c9837055460d4e318b52059c0e047af8b3604fc40b479d90361eba280c4ed027e205c70385008ea71e743a94dfb8ce237ea5eac41f1c612f4636286e2880f1ba42038bd08c4716ac0ee8bd488ef188c036843f08ed05f62d8841d02f939ce3df87aa9bf716c40788dfa9cd313b42804e67816e06da731c5ab0b7e16ec730c4e903c1395e036810c9cab116423a4e518f7e1cda1bac59d06e9171e0a185c69c9f1b0436f4723828606d2004c0090fc21c8a536c08909ce04a247cc8f9016e29b26f4c5a9081637a210fc5af043d39361d787388e7b1e7439e47bf904a1efa604c5ab03b63022718c5af1c6138e626685970b46123471a87370e76209440687bf0fd212ac28b85b49c6f13b42a181430d2a166c2814e35816e131c0854e338c4615340368459099611d2718c66f0e0d38be07281e881bb05bc2d881d9039e06640ca80dd1c5d37d66ba825d1be938be0a5807e9c5b04fc0da450f89e6143a714c157029e009a60fc5b102f6069c0eb4c1d8a7214dc1bb4375816e06ca1b9c3730a760dd260dc1730ab20652321c5b10c851dde2d58c088aeb15f42ba877698330224707407f80fe01e40134c1789da10fc27f4c15807a032a604c55f0b7d19ce3398bf297f711643e9c8250fa6148a5f9c6c70d9617aa5f4c5ab09c6156c2dd47c5901a1f125eac4e90b812f4617f83ca979716c420b8abe8a1f05542874b6189ee163a5afc4e109792a2e36286de94d3151c26a85b4900b13cc402475f8f3a1d7a533c41906ed1d1e40d87468ef31b0c35f85ea8eab1de43aa4a658dda1bac2f54a2389ee1bac3484a2189e6393247dc4f30a1d208e2168d088a1713cc2854817833e0f640da4745875e1d121d1c19d02ce0e8c0e047cd82ce187a04cc5af083e19bc3844097812e002c04c47cb8d421a9c2f547ad827e171e27685c68ebb0bfc3ae83cb0fd61e4a3ccc2ff1b751e2e33087878cce17aa3c2c56503291de641287e28eef05ec0e8476d8aca0fa23b2c1a501ba073a3a5c6c50e831584371471f904a208a38ec0f703651c6e362817b0e330c2c1bb4643881e05ec55f4411845a0df210fc411043d187e2d483fb034207022ffc8210f59) (q (ReplayFast.packedGroup 6 0x10410b4e6b851639aa5aac61b046516062c08b8704a22d6a2c0c25704962d522bfc5810afe3f7a7fdc05d00b20b927fcc05d046509c631982709fe316bc2d58ff91fe22d3c3888b489ff316bc2d58b1916261c3458a4ff7807e024a7fac0f700a601c24f2cdf10dfd1006201840107fa27927f9c71114b93fc62d785ab0e1e3fbe3898b4c9fbb16b42d880a31fb93fb631a82709fbb043c7ee4f998bea18447cc81fe9fd718443134fe780ae3f9a7f4ce6d04413f9e30b82229fcb184432f4fe3833a165c0d94fe18d522a2a7a2c53f1e893f7e332864a9fbb01640794fdb806607f27ecc339067a357a0c5c5610aca0252097c18b025d39ae04f8e6a9faf00cc6f24fd59ca6114402182689fa711ec7294e6b8c6a0bd461082708f53015c309865185ea39ac11145c58b8a1734328472d8f521cb27e8c459099212aa7e7c53b0e060b6c3824fcd8d160c7a7e5c03d021e3eba6a9c33d065634fa665cfcb19960cf46a94fcb86520cac6574a8b8aca2a2a79ac4c71e693a8e2a08ea29f93138433e4fc798b635041558daa8c630ac43184fb59f6a34bc1228bea9f6b08e41288bf49eff004400f80c697df133c7bf4be197de093c121825b17c12fbe7da8255047a2fba7dacfb517c9318e6a682a718c5311e6238d5b18d60a746d44c479f8e317c14d8c469f8f0a9c1508d469f8b19b47e1c4eb0d053f0601f80949f7f0d9409983229f7b003400e815a9f77181c10b4eef8a7e3bba47cc8f9132d058629f81609f730f6c2e34fb7816e043210ac60b04293d967b287569c07380c0db4fb5849234a2666c01d02bd15a62b48d550682329a2b4c33f067a33320ddc04502bd06e62ce80bb037106c60d8856903753ece25685670b693ec638387090d9629927d7c0a301913eb605380c889671a0c259867a9f57012c027850c9f5319b427086809f4f19ac340456b8eb61f143ac85a901b211643ea856b09553e9628588fb009a05627d1c4e7090d3e8611486209f3f19bc38487070a561b2c2bd850d11f618245324f9d897a12ec29c858b03ad18f631e849489130114024850c81c33e440ea81d302f2122206fcbf30e11020606f80e1004d01ee040807b004d3dbe0238f6e8ce71c1433987069f37136433686809f33189c7cbc7e10ed53dfe21f84590b263dfa7cac1a703a53e4e296853909093de67c98f7906660cc46734f93993a34541a18ce49f23068c0ba81d09f1f3cc42224e9583463a52178c5f505e13e364ac82ff12b93e2e31380730ff71cac3fd4f89807a0322614c0b7087e30a27c3c27707913e162c487069d4305e47504f83816e30927c0c0e503a92fee2d28bfa9eff380479187b708e31e7436984708a471ec42914f7d833a38c27bdc4950b1d3a8e2cc843f1d453de664f832f192d30fe27384828b7f14b42df417f82fe3de461f8d87054e31427bcc287053a0a6c6294c3f851e0a4462d417f82fe350462082951a6105fe0bf8c3f054234ca7bbc287053e0a6c6cb4293851e0a4c6d5417f85160a24621412f825e05fa7bac04b1ee7182c10d4f718b26140a4b6c53f0a8a15044b64f6f8c0e0afc10d4f6d81ce073a7b5c43f1cd13da633884b69cb313742e04c7d84ee0f32610ce590efd2f366108bcd020231f27b3c45b09b2121a7b2c3af036d3d8e32c867a9ec315745e84f5f8cde1c223aac7510f2505863aa8f4482bb0584007815c9ebb134c05b85a29eb7158423f4f59862e0c2c3594f578d261574545471d82ce06742a2813f0b36172c28187c90fa238843a9871d037d3d563ed8748893f150424f4f5381e212fa7a8c4dd0ce21a027a7c5790b753d363c587029e97010c30c4f498cde37da7a3c6c10e813d162c985b49e8719b425b4f41887e372a79fca650e053cf6303804704353cee11282629e73089c1304edf9c423b7a79bc6030c7217aa775c0d91dd612b2140c28107993cd606c81089e6703640df4edf83423b7a798c7a90ed53cbe30284509e5b10fc0a1880a9e431c0c382865907ee3c842574f2b833a37a2794c19d03813c9e231853c9e4b03647574ea389fe3a8c2534f238b32380475184fe9e431f1c3af81c29e3f1d2471087bf1ddb3bb40df4f1d8bbe1ab278dc60908993c66377870a9e2f05cc0cc4f1588b612da789c76510293c460ce81b49e1f01f40b888fe9e1b12343ed4f0b8d7e1a42784c049089d06562b28f030a760652783c0d903853c1622c84a89e0715943714f0183ae3bfe07580ef004d08c632d82309dfb1d542da4efb8d821c0a77cc5290a72065a77bc4e7090609a4026860d8c1a186277ac4d30b691fa63e287e89de705bc0cc4eef9dde140a778ce691ddf18b43f285b49ddb147c2554e93880a06847494eeb8ae206fa410c55310413ba602e82629dcf156c27185c29dcb14dc25f4ee3883a0742770c43d09413b7e2048e309dbb01242284edb903a09a276cc0a301953b5e29d81d09d631364758447588b2036423a88188b97172c28144758f3a11d276ac04301213b4e366841d0e153b462528ecf8f721d3a766c05901213b2e20b8ec69d93024400b81589d8f1bbc3824ec58f8a1d6a761c0d302113b062b884a09d7f106472f430f8d920c3c3484ebd8bd6123c33184b69d77069c0eb4eb9807e024275bc01d02b120663ac87c310313ad628f84729d6700f4065801501213ac622d84b89d5f) (ReplayFast.packedGroup 6 0x19d633a84bea1b32be43888b26a1af0e4c1c18ac0a1ab2c5478cc711169d105620a8f18a1a719bc77d50d18c161aca867c2a51885433636186e2a1970ed41bd50c98c061aca863c4f909ee0c7a74cd0970d2d2ad63628ab50dc1147e3df8e2101b207160e281c30a3e3a6226dc11b0905116e26d845aa103011c840410b85da042a862c18d04cd1fae0b987eaa18708b417150c181a641f27a1cf43120542fe1148262a17b1e843fb4eeb81b23bac28f84aea177019c73d50b9899a16542da87e31c421efc85b4ef58b2a3bd25b0c5eb1c2a2d8285bc48d1ddb03647764fb38eb638843e287e31f653d0e1c289009be313847a141c79be2071a85ac3dd14e542ce09b8e68882310342084503827e140a011c01100460562858c0a9019d144e47d85130aaa394a857c04b02bd1e6e169810f05851dd63cd87748d6b143435a88faa15b10346fe431182960c42813c16b07fe07127c3c1f903ea0df24f6c40313d9109e1858f868847108c2138d06939f208c68c445b88b6409a4d2c9a50282273a855c3e3212911ce22c84c308e5038e07180c2a153018411950a78c0a180c28544438f8e1d7c0df400988860022852c66f0e053b862468ee08257021c095430f8d460c3a851c059004d42860b3816b12b1427e05b843f101542760ce880aa13727344df843f138542664908917087e246a188c1a90621425e3ef880ea12b167405d81b69c47388c0e1509380f2030c09348ad834222b2848c0b5036d3e1e2068f86a11f022c0954f8787da3e1a27fc43f09fe3c12846c489019119b6225881d09123eac02845b98b7219b426e85790af612dc29b87029e0b130c7824ecf891a3b3c250508b8cde41ba844c3e1135d19062c786410929421e27386829e3f03642468f1f036d421613b82c6a0cf13a42e14ed1816e3b44733494987160e541cf8948945b0e741ca8a2c89ff419c27f50838e7a1f4227fc5430b3213fa762c0d9091a3b12840c2b105691136302844ca0fb19c425d4ec5838a3b1483e46498c92125283fc4c71c0141f626384aa9e4b13442468f24a0f714c43814f49882a3d22402c553100941e62ad845b09ae120283bc4d1021938161128e04a0eb10f47fe50738aa6122482b50718d9a106c7af4e598b9e13fa711ce23021516e633684dd1cb216e42dd506d8b5241b2837c6cd0e0541b624680d9098e40d40df851b20d71f5c3ab5069891a01da833c7c50f9d1ab624687bf0fb6146c25445e98bb617a435650658caa182c1635063808e411278ec5d31e39406613982328bcb179c2f2843b20314186027860ca0bf19e4381505d8096086282dc20506c93efe7df835ea0b304cc19050578aa6201435a8ffc88a311ec40e8450a0ab18fc14144a783e607dc16144a38946159c2535053840a0b0a828c6070431413e295852d06ed1bd634486f48bab17542f186aca09b0164047417786e60dec0bb8320a09718240248618a0931b3438450378d1640da77bc08b1ded411e303821aa08b182c10c4a3380d228ca821c67101d212ea820c459206940fe13b82e29dd33ba41344bb7958601ac48144d989b22eda774cee901213f167e2867aa07b081479d4ec380ce3b0a816c4d9205940ee06c8f20a073017404950378c161ab255ac52b0a5a2e6a4f9c81d032527b61ff83fb1569100620089ed13e540d624680d9037e3b142554e05881a3812819cd490526363234aca990d2a2c42062c43909ea14f2061c0c3018a009a188c31102da04d26d9cda51a860aa46d9503183f207d41bc502f8a6213dc190837893db0fec4f6485180b200f4049407789da16643eb407590a62144013400180ea000403b502d8ce23c5272fc41b0d9a05cc72f4dff86ca0d74345832290bb03b46ff485b90b62174013486f90de21c4013502b88263e5255fc413157d16fe0e981d50afa16fa5dbc671176d40a60bd841903a9409e0748677097916f626f85bd0a5214b425c858b039d3dae2cc8f6a93db0fe41fe89ec9f33093c7cc47a984861ea2733c59d1ccd3bbe2c98eee9fb30d047ec4293850e0a4a788c5971e21407e2d7901e825f016c0974ee382f63b8a100c1eb04013bc629f85931de13ff62a98ffc9eeb0d6c7ba50259c36387427184b4a04707640b781990eca01fa810c8a90e26233a80fc4f508721594360853c9047108c4114c9581b2325280ec5530b3e142a80dc4370bce17642ac850d0a16055435650198dea163a45dc5410a9a22ea807c569065232ca7dac4e720313e4e5f08fb49e0f3e4c7074edf9dbe1f22458c6cd201d22b62048f06915722ac26284cf115922ae45884c91155406621b84390112158c240501789c2405a7a0c4c31e81405e21d84391e853d6e21b84391eb5380e2c98e031e8940560cf87aca027155c28650118aca13d421c86c5201f05cc29e500d82de1e120b0c161038140261f09008a017081413450098286166c1d45007913e10fc451482589b220927fec59f0a192e6e112840d06f52e5620a8ec68f5b15143d64b878aba39e25c1cb87172a2e6c14d8b82972b0a247fe4b8797662e1c1478b94a00b0124801c6050c31400633586650bd51fae11283788c63029c318465180ae19420f6c1ed0fd53ffe02e808e9ffb0a1c5c64fbb808e3eea7f8c63504dd14d654087111509149e29a85270dc63fc2718c1a11c612fbe2a68bee9fbf)))) (q (q (ReplayFast.packedGroup 6 0xa466198289185900c61428c390c0e085c11a9047064a33fc8a98349006230f4618868503e2394c306846509f630dc2f886d707e618aa0f8cc3d069230c434281f10c0e0a143278657187a30d42fe8c2509fa10d431c8c3b0c5e0c9461b86d50c22425a018cc39050a411c303864f22a6085c13a828b1a0632640a486391a0200c427d84fd22a10526142812d8c0e195a018c27505160d2467b8c390c0e0a143278c991a060c94096868503e200c430382850cae18bc1488e5319f610d42fe83030d3602ec0a4873f0fbe184467e4291846a119467e85f10c221b5c1f9862684eb33fc61c828519ea30bc14a82911a0e338c303864f193600c432b86391a22455c68982751ca638f4027860d08ca08d482384fb1a1a0c941a485f10c22341431386850dae0fce3fb87fd0d3109d614282951a0e0a4467186070c9e326c018865722ae344c3178d0b09fa09d449080b501721a6c3d2874307e60d0454e43f3864a0d240a4812d1a0909d66898d0b0bfa0a4467182951a0e0a14303864f193613f4018809f0a22155c13a904706923414181869b017202ec36a88e484eb17f4303864f193613f40208bdb04ea0d2468283030e4d09d60208bdb0bfa181c3278c9b07e60e9c13a877b1c821c9e393846d1a19455e2f18357042a454c2ea86b3046a013c02086d109f6342c5ed8d0d217b17cc2368447217a18aa8aac5e30cad33fe14280cc98730a1467f80cd1871454e1ab8f72a2a3183467d4cff99fe0a9414c8cf499ff33fc1458d0e987330bc61c828d1859453e0ee914a901b3bfc4064b9b82e62e6a78ac1551009135e2ad84d71e9e3c520e2c7c10eae0712798c601088e3cc41005147a28e3daa8a6cee30b1a05f28a5c0e520513aee0f481e502de3aea8a4c59b027e0fec1ec83a29d433a8429e434d88260d32734c13f1cd1451e3e487bf1e093e160d3858e8a07166c2814ee59f0a3b9288ec0b70b3e154c733874d0e8e061c09b911d20e62f1a79ac0b71d9e1cdc79a514588263aea8a1c015019106ce2cd813f036545062ce80b720fd3b2e3608eca9eab169c2cd84ed033e1ebc3748f549c5338a447d513f9c423ca288ac56501b942de0ef91149caf131c85b42eb85d6395a877c083032d01fe0b781d90eca43bc03f4f1f833a02dc2638f1ea27b3b3c3a4513b854a304289cc087032d40ae072902aa0bb05b43c244878ac2121a712c60b20b90dce0fc81f506e5105e0d386ef082e0f32400c3c51c9638942e688009c8b391411151378806059c7624e51891a3944255470b883e03c438585890b1a12fc29c81d6a26b133c7a24e0f811a383a0a5c16d02961e12899c0f7030d44c61fb8f5e814b0294064512f83f207dc1e8512d82de073a895cc2f01ee2f6a458c5af11611a5634a8b14a17707d40fb82e49abb04dc85d471b881e1c6a699c6c506111f6627687af0ea61f623f4cf050a8e16543f442939a663ddc1498d869a6735046ae828d1a6544a600783229bbb1b646ee5127865a0cfc6a74ddd8daa377203cc173032e0dec03c80891e4d1c8e2cd8722a24b076c88a51238d8a0dda6f9c76d1be600fc0af51218d661b823f4c7e90b69425e84b86988e331b1438c511f903a1ad288ec59f103a415a88dc17b139d38be87487e2939f074471781d68847108c4e750b587b242d2399c733100144663608708a22f1c4c3888a831df62a12390c5fd0e4144562af85c28e4313f439387210d39444e27e87270e421a62810d021118d444600a800d0125443e3428306a21b17d4101510b8472080a884c58d03ad441e20f867701e23e72882c40307453a062728e80a207077c3bb51018b2a134c74850ff826e3dc287ec6710cfd43be08b81a3039d3b3e3df8e21033a42da26fc59d100a407409b843d1d9e06c2073c4df01cd3b1e1a98de6826304c40d64df78b3a2cba2d1c19d0b4531268778c488e5b105c0d38ec71bee14ec16b81d6888b17cc23680010e5a111287dd0510592084a440d01f110143e627c84f302bd27ce2ac815313e543de345831ca0bb0d6c82e50f580a600ac07b80728f4317cc0f684450f421dba879c10117b93b7e7148804988338dc0a187d10ea606c2153c2a7188137060ee8ee68a1f1564287466d8aaa19b2323c5450b361b5476f85028507191c1414d55a1e6355419b8dc0a1e70c9c1948d5ea1e3127404e80bea19f015c1114fc780ba097c04a4c4999c6096467642a798920a9c14d829d18d90a9e6248c61054e3f1a624c2a905560a7c62d4c419892433c62082ad1f8d433e15190ce9893352462482a11ab943be12582531a193c9e1398f26a1db400433d50eb827a0e8a874c5a50b2a3c32728ce511c69439e27984f70d65439607281d7024a37b40bc80c28b7b1b3438540e781ce16f40ee85790afa12e429c81ce83ab05bc0ed81d4a1c7003c005831f0bbe08ca7dcc19f1f7143862748e9a81bb03740d19022a06304fc1d14b0b83420fec0e14ae782e61b148184ad795ae10241fd8b0a95af2b5c2018ae69f672c443888b4693db1efc7108eea895f1d6c7d987c50a2e12ba200c9ed080116f60ee85bc9037158440d4f718a7e3dc27b5c5411ed5214608788508ad7132c2b54f2d8a823cb22e5c5450b9517fe26185fe9dcb3b9438450df8cca1f2a86ec3511bdf1a2c35944ad8a5237ba221c0d9088612b286dc6ef1df5) (q (ReplayFast.packedGroup 6 0x20be0cf83d90026008445a80f50b4a12342ce8e67016e03243a48b670fb5179637488d2835b212453d8e51186220e441588451086211c1ec819f1cce10fc3a787b92281062645c84c910d21f3441d80250026006c01085ab2022216c36883a7086e13d47288a9d10ca218c41781ad109a167405b83d9033e06dc3a787b9228210fc4338ffd1042167c0aa81890bca0dfc44044c99cc221c474d83fb03421c442648ec71d7e234a763c16102c6407c4694ebfa03e058c36083fb086e4294461857b2026216409b83d903813a6e3e6884a9cc31c4446987cd1096220e0b7901e899322e426484c11eb622ba3e6ce9b0f9a3984463871111a60e4c44188c29d7b0ebc85548838d820c244414e9b90b23a661ec8e73833e39f43d64e61830230c42ae80c514f6394403a8e610712221a730c389111620c4405888880eb004c012802100360e2403a44738f6211ca728c4e31eb51f360c088710f9a30c442c914911851f363e68e210fc622e4463854b116a175626285d494df06047288c3110b229bc4614e518e22231a723c4e71eb530c621b8013004a3ff4618901c94d71aa45354e458b3e406a720c0b5186529ae2ac8a6a967715a4195900e818b1b142d8817b01892cce50d8b330e862cea6dcc0d90e6e38d25a5cdb921aa2d2a6dccfef163135ae08f80cc98f31b546dc86d91ad60a7463c4db98db236e21d5c6550755044608880cc9c5b182c86e4d73820a0bea61cc48d0fb61d247334bc581f22f1255fc459087e12342398e7309552a163dc84a08a47116429184729017067c2a7843f016e04fc405424197ce0904695409580820252541c0b71d4529fe2818e690bfa3a6253cc41d02f6273c2c6908a94eb10f48a04a6b82aa14424efc16f03b22afa4ccc55d0dc5251e354880491fb131c79a47df8f6612923d2c16f157d026604c86d10fbe1e94539447580d615340b386d908e91c9e27490b68a373ab463a40998a362a0c04c8a7b128e026474d84c11042182453c899914ea23f453f8727018202dc4ef4947813229ec53581db128d29ee0ee90e094d729ac04c860914e629e44cc8a7511fa29fc2688433187129ae04c8609104238740ee84dd14e629e44cc8a7511fa29ec2ce80b70a9e01ac2ff843d203a1aa453549df8d2610fc2a08f22932f05ec3628ebe8a372a0c4ef851b14f11be60ce85c68adb15ac3ea856d1e65146e4cb8a730a36251c54280990c9e26645378a7e8a37026454e88fc888716740ce85a7091a131c81a8f330886146c3ab86f90fad265e04c8609132d0dd60ce913d06e918262ae8be909c61d042cf80c10a6e18224cbca75150a026426889971332067405b8a73080629ec26e8ea70af210cc83e80d31c451c9e04c87271d3534b626e8e9a932f3c943e3875f14e6036454280990aba100c81381c3033a2f444cb4d1b88b244da537c59b027e10bc88247df8cde1f7c68d88fc8fbf02645378d2d0b7614ac20a8a730c461f7c4ef4d1b813229bc69685bb0abe14ac38485c101ea346a696c09914e629bc5f485b914f6130427488fd14f235cc6968a7508b238b41cf89469c7b10748244e2d94e602642dc8a7b03b626644ef859d1e3e03642188e509c2302dc0d8874f0e7610cc7db4d738dee2a1404c8a6f0eee251c541839f14e529be2bd906f14de29cc1c58d2d8dee2a145414d1b883e0782689cfab1ee533f635c8cfd204d342e2128e229a0b07d40f982629a07166c7164d018b3a02dc0ce8f6512ad33f60b5856a99eb10bc3cc40198032007c07990ba950b33d4542460988fe121c3048f4a99ef14dc35f8ebc99eb2e1c04c47258e4a3c9a61ec43f1a3530e609f806b1ed6420c7db4a81833a1eb2011c0110046415a0e0c19d1e220dbc0e04a71833a02dc7958757075e3f8c19c8e668337066c1e845358d163b1a04cc0990a6a29ca43fc6c30d7e183243ec87d1a8a08fc696487d8472092c6b947458a762a1c04681451c2118363418f370d01061e3a281868b2700fc7644099950230e42c98a730c1a1b043a08a75018221f447e88070fc638843378811082a251c53887cd0132277a43eca81187229cc30686c11e06251c43e8c3d14e121f6360887d10fe105433386610f9629ae1c98a6a987b29cc3608f03128e1b8c29486930e8229d443e887f0a7e30f435086a70f16445c2c48df114f61324777813f133130f65358fb9133130ee3608f5e987329cc53f860d0f871b04616447188e21f0a61bc08703c930c63548158985b155c37141bf837e1f8c28c85b497b310fc2ff444f809a113a54ec1df21c1239609e8f8287870f0c74947fd880e067c1ed87930ea21c8a3efc4e91c3a42dc4a38a711332452453f47a5950a1c3c54147998b3640c23a1c59d1e3d1cfe1fc87988e4f137453d469989821a02327c8211cc23872313c54d0ad518365408713150517562ca85b4886b11942268f4087e7014c23680730ff618aa148c6d90c5509d630982471c8d08561e2880e83e3184c722404f80863cba018ccff04ea0a441f980310082013c1458bd90202239c05d891a809f33fc13a83f3052200c4020804f005230e43038285186a2f140f88c3d06ae085432b82350bc6175435986d109f642f461b41f199fe09d41f982910062013c1428c390d2607c41fa43f387e630b41438c2a87e70a741458ce085230a44150828b19f1) (ReplayFast.packedGroup 6 0x2e7a06bc13f02722374758899f01ae213c38b475f917201c21e2c0011726092c5bc8037043a2e9488687670f1a2e4c1d2cba505571b6421983a4827700045bc80371726092c10e8ba5221a1d840148b91017e2d5c02e81f503f607ac2c184f509e613e443a8a2906da22e45d4829f144a0b1c061803d117623c4013809316e6263404d8eb102760aac513436d974a14c42928baf0dc21b5c51542ab81ae1c5a05fc21d0a4a00042998067032e2de40c28251127e07ec033826880e30b1c04c4001843a13cc0ae81810a66149427c815f007e06645ab8251009a2e7c300822116d200cc10187690e56390c1fa888716e613cc1428b93020201c4000800508d602fc5d1843f0edd0876192833d067e0ca45bc8baf172e2e94129822116d213e41d68353173e08745ab4221808a43e210ec8b917522e9423682ab0ebd00a610e836d00520c9419b8329119e211c5cc83b5172d00a611c802906da08841b58b9709ee0d9c27c8323076a2e643b1877f172610b414d82f2844300a43b083c504410d4e27984f9007e0d4c0af49ed831a2df24f2c03f21f1255e279869b09fa126c490812117451cd627984f9007e1cd23b7c119124100a6014823909e627921b6c239043a13cc298853306f6233c1b6876f0ec6255c4f2c6010bf62e7c5d4900516d23f6c14e8b9292af0db43b787630a6214cc10e837b119e00a68858029005a00dc5ab8b790ee71dcc5be48cf864a0ca48638b9686db2e741b68221847208843098ba4917700f427a84f90146428a3b9c4f309f21cd60c6815a824f076409340db8ee61cd406d42ad851231b214cc8bb0532314414b8c5a85330ab414c8d86917731846c682951b55142e7298e250a1522e630190e68e1b1b445a5889d0e1a2c4a45bc541182d22be09b8f6a9157227458a48a58af212da44ecb4b0e221c3c5a4489b885e372a44bcaaf0e1e2ac219dc33b1fb232a419f8cd691272be421f8b1091231c3c4ea488f955210fc54d433b9fb20cdc19d8cb28ebf12743af488b9e361b6a444c18d22863ae2390c0390e411e8601787a0888b00bc222475f80761d7a443c02b1fe9221601d8f3090df1514734484789f2211a050c28d0141140e2a2850290b701047e348558b2e37da324c2bf1f7502be057864890a7405c00946ad8b4a1ab2424c4c72069211e299902e893f166424f484581163e8a208c6cf0821210e2cf9072907b0dbc73348398d863c0a418cc2d0d6517962cb85e4905b08b41bd482b87c642423f4c03d1db11f1e15382cb01311d7e3008f8f0401028605082708e171c2c6fa825904ae2fd2385c23f048e09146014437886e08e411f82471a8d10de21b824b04a635d221bcd2904b234ba0dfc08711fd06b633b816f083e03c438581d70a6e3a7a009c01310de22a47a48848818b142c1ad850c80ef05bc42d40259d763e52009c013035a22a446787e91ec2233c3f480771172009444280c51e92224a062c8891ca2221c0df80c5106106fe54e8a6f1079031620180d91e4a1f1c3af885300eb06740e140258fd2233c45c88591bd61d6c3e28025106e2a7442a40259ca222d479288ae8037102c35e89e51e55004e0df88c70036223c46788b91122157406281db105630c40098839108e39442cd8845108602dc21f8541105a17fa009c55d018a01d42ae80c51056004c0128c3102b610dc01083891116394409f80c9111230a444348918036233c03b889b0aba03143d2889110ab0e24425401b911e233c44b84370026008400d8e51019220cc44f889d10aa02dc45281db108230c4048806b200e2f22452c833113e02dc21b8821200e30d244bc1bf1149223e4678a7b0fd3231c0dfc077119e06fc3f48896910709641298be48fd31fa403b888f0e22227a3f4ce47115622e432c87e91c8e22ba0dfc8cf00ee20dc44188970cb222e40df81ac912f226c86d883a911f225c43188b682131fb439e81089107233c41d8ecb10dd22062b08484837f06fc42c486f80ee226a434c53b1e05218e3608b94907722a438888d2895f13a470e41bf8b2e067426680d9095e27b40df407790d220ec454807711721c4c42c8881110622041cf888f0b360f6400980250042006c27188631f6a449441b88b51e3e21ba447c883111e3a1c423488f9c8a230a441c38b111d220643184f50872158c458884890cb07640b7886490e307640b78c1890d301dc4674865883e3e0242dc1d91f0120ee4548077117220ec457885910ca216a433c0e52259219627488b51c3a22ec85b884b1c3a230c2ce843f0a01216e46788b510b63914431482b90560e244184863873e212a42dc19f07b220dc733874f0f72230c21f9140909b167476848498e1e234a41dc077204103567fe8f752039002606a80d708820022417c52d0dc520b6425806b115d1f36062888e8ad32cec19685688b2b040473545159aaa0cec89341c58b2a123426685a5034203640e290b90a2a1f5a2f2cefd1e5113261ac80c0835b004c0128021003621ba03bc077115106260b3906c80ef1f344258077099216ac808889080ef22e43e681ad0312132442588b50342255c03b86e721a6179203bca9d1ca212340d085a50eae1d6c03b88af0f8a216479283d90b3a248421b8ffd0b3e04dc88183a91059132626488c6835b13243e688b9035a231c42c888303b617944178a7b106d))) (q (ReplayFast.packedGroup 6 0x2e04088804d030a2ebc5d286d70a4a14c4370803916d207f45cf80410436086415e825f175204e424e8b97065a2a7a0c2c4f709e614c4292860b06ae07aa0adc001170213dc27985310a4a06140ad8baf0c1607ae37186b082b707f45cf804d16fa1cd45bc84fd0d2606145d284f30a621494370815a830b01340888b9300722da45be873516f207f45cf8035174a17cc0008b8109e614c4292835706922ebc3708b9709fa096436b830314b21a6c10280b914f900e60008b8102220aec0c2803901ea03320c2c0011702013402081110576454c5d781fd173e2e9427985310a4a08845bc86e109fa056e1a086d7154d00e60008b81009a010408882bb22a62ebc5d281fd173e17cc279832506aa0d245bc8b970dae13f401c86851242444c08e8469174504ee24e8444809b2d5c0888001170214cc292813b16f2065c0c28ba502b607ec5b48047057607ac0269153129a0d045d741fb80022e04279906117262d5c080815b174a00045c0811102762de40c285250a66065c12b852f173e1214222846d093a25345d4834111722eba0adcba516ae00045c0811102762de40c285250a66065c279853106ae2ebc37086d712f213f48308b9e827713cc27c804b06aa057a09cc4f709f214c4299832121960c7a088c0011702044409c815b040a04ec0ff8ba4827704e40008b810276011c3b9415b83f600045c0813917322e4c3248ba90546056a0fdc23517322e4c0008b81022204ec216835b175e0d3c5cb86850272011c19284f309f22e942f886d70d2e1b743c78a1e827704445cc8b9300022e040fd8ba9054610b45398205172604ec52041ff96ae2e4c0008b8104b601340f58a4683f704e40008b810c9204445cc8b930a6214cc21681fb06a22e5c0ff825f17220de41b58ac083ff2de45cc8b93085a14cc2928b57032e06144b441fb97322e4c216813909e640145cf8001170219245bc85330a4a2ebc0fd84fd0bfa25940cb8235027204441928001170207cc45d825f16e62e945c886d701ae085434e41fd80022e04279906083f72ebc09c8b9300022e040f984f30a6214940c28b5716fa22ec08d8b7303f62e7c229847b174a1b845d186d701fe24920fdcb7d027206145ab811b03022ebc0008b81008e04445cc8b9309e613f40fd8ba905460264102808f14b6017411f8b9083f700045c08139030a2d5c5be811b0302044419282bf1d662e9423286d70e41056e5c9813b144904e65c98b9916d20a840888001170204e4106842d14e504e627984f90272056c09c8b9317322da4150811100022e040f985870b0613d427c8b79035e10b4539892f040a06144c78b5716fa08fc5c8805d004e023c08a80b082732e645b4813916f206bc5c982a1022200045c0842d14e608144c7813b84b22e9209ccb6913da00045c0811117262e64150842d14e608145ab8257148104460008b8109e613e48578b9909f213dc2c2858702220f3c18f8367079a0dc45c8813916d22e4c2168b79067206bc4ce4139972610b411f800117023dbc5d482a3174a184c7f4411189ee13e4190813902762da45cb8b9900022e042988533064e0de40888b570082097c87d413b972e2e6409d832703f504e627b84f906422e5c5cc832709ee13e41908b9702722da409d81fb96ae00045c08ba5009a2a6c0f5c4f30a5e1494830848482772e4c5cc800117023dbc5d482a3008e2e94193842d04b204ec12f8b910c260dac7f4413b97262e9412c8001170241141b6413989ee13e41908b97173200045c080b302722d5c02090fb04be2e441b58327173227945bc81af133504e627b84f906422e5c5cc83270223019c5cc8001170214cc292811116f2065c0d781851259044627984f9215d035e30990ce817f010c80140bd823a0b1a026c4f3017d00ee38688aa805311b43d0400180022e645c9829b049600a43b1877f172639745cc40299726092c0008b99053608740fe81ff005217ec5d4402989e600ec0198b9f200a2da2000cb7d17260004026811b19fe1cd45bc8037049608740fe876b0fc200a45d2824b052100a639a8b79006e087412581fd0ece1e340148b9100ba00f408d8465012206041d2404d80022e4c125821d09e62d5c0268ba5017a02fe232846d1e122e7a05ec02d043a092c0fe87690e5600a45c88f9900a62eb416e8b72809b00b42798285053e2ea4802804d173e2e8c300846b04061da4395805302222dca029c05301f601ca026c2c11ad500065b48033043a2e4c125829d03fa1d9c3c68ba505562e945c9824b000207ec27984f90a5e14c42928181017a2d5c134818516f20d640ad8baf0dc2013436b8b9f090a11b452240bd83022da40148b9103ea161c2c184f509e613e402e80bd017e2e7c021802701620454766892108f604145d140bf8bea2da4019821d04960a740fe87690f3e13cc442844908ca11a45d18121124202dc84d40bd8e6a2de42fa8033043a092c14e81fd0ec61dfc3b587e10ed2390c0148b91027e02f45b982dd175a1844312839f05e5000610e84f30a6214940008b79078a2e9405f8baf0dc21b5c553813f134102fe0008b79006e0f145be8b93049608740fd8029172202fc5ab8ba5221a1da43cf87610bea04ec0c0805d03ea07ac2c184f509e613e445c8ba9053e1d7c01e88bb0236009c7748b730136119406b904b088e) (q (ReplayFast.packedGroup 6 0x287e0b7914493db067c1ec81b693cb0f8c04c49a18392163a325c1dd2055123e247864a83333eb4162417182e206624cfc3ab0cfd2676270904288a71574229499b8caa1a0a4c6c00b22851f7e05b859d091a3b3c3ef4979898e1ab24abc4cf098a2c847cd8b36929b030435f86b2927f06843748409038d19ce06c845909963c82124c2490ce504360d88e4d021924be2d88ae720224452496cacd1d262852478c03d012123763a08b20919f1ba45a348b987c22aa2455c4bf0025105e1f68277082d1cb6396841691331de43a045e996861c4c5884475899611d2285c50b018b394c06245139f563b6a285cfab0a16411428945db8bb617a4224488d8abe076c0b78192910f226442b83d9114d22164238a98863716c418f831b218e1a3c7c2487582fe0b0c512484f89c2441a423c9a307b22a321b6c99d12962a4454a8a8f152604fc36b414186da0504497483d94823fcc53147938e222ac23a8cfb3161906ee3a881ba8ec31d8411b823b0f25201e2be83ce8f771eec403829b053a31c2403cc631b5d1eee6af8d4d054231321a3cca5068e35323d0c00b002a033a3cfc0550c263e2a3c9cbfd051e2fda2f8c5f10da607c23c7c5290a5618821f9c02f07e51cfe21d873e852b362c62f82951b511e366d28c5d052a36223c3c81305f11dce14582a11b291dbe3af82e2896f10e421d84b700250a5e04c829385261dbc14b8289054634ea14bcd49052e34c23b7c2931eee0aa48194299853202623b4c599116d1d9e3af867e8ec31d846b782871ae11d8614d828f1ad91cfe21c873f00251d7e338801320011d7628185c91ef91d562d29068855b133c2f2429985321d543ae828b05591d763aa8d97054231623aac2a3054a0a346294751803a003c067473f89c212e239ac0170016057a070ceff01c11cae0208f7301811c8620487988e33023413447178e2e0cf41948cba8e2f354c652470d801a3332196c32d17111bbe0c686ed807e056236ec17322450dae36e836b198d1b76194832b19551b5e21f84cf1de11ac613b80988d3b059c2a585e48d3733ac1948d168d231b040bb87048bf70c4c348458784a2095c6a34583907a3caa299c16b208114662bd8702838f12dc25c865901a6071c37f42eb816a0baa084c1091e8906460cb819102de079227ec0b70ea21eec7608e6689eb1c941bc447b82f610647804453818221fc3714449a03a2d7c402444783b64032222c3e102861c8c216ce071ed50fe62fa82551bc90f5614680fb01420f3661082f4878b07d40fb82e284931bac376824887871d2428c913e874b2b9c446436d828604f44b24355801a3ada181c27306f908662ab86a50db505060a089b682ef08640bb89ba84330864408817706aa19bc58a83851582106c82442198cde0d540bb86ef06da0e94181859715b627fc1ed838321d608645604303874a0d541b68177162615ec1cc830316290e961b6866f06aa38f486b436d82ee25a21b5c33d1aa10d560bb8a98869f003c04943498b2e201a0bbc17713460d24480834f15560d541b5870120e2278c2cb8a891bd6388434087e30982139c2da854715350dae0bb834f15561c4c61d8aae86ab1c4c7418aae869f05dc1a489010af6188c0bb834912021bbc54689a307b2278c1fd89e313461c9c4a8864f0f322aa21a4c1770dde2a344d1819f07b20d2420d841f1512278c6f58757075e399c550434982ee268c07a86ef151a0f641f7834913c60fec68c81e50b722a843a18aa4869305dc7418aaf06921c4c555434982ee3a0c557857b18120e7c4a841f180ae07c215bc60b14c909263c380de843b193c0ae421987ee41220e8c16f03b607420bbc249043205dc377821507de1bac10e82b708360d241c98f8d063a34521a4c21902ee09242bd81e30607157473142b79a322e1c0f1421d84921bbc1fb821d07f60e4c4ae4249902205da10ec2190dde27c410a83ef0dd641c418e873f13d505de10c86ef02ee08744f883f913d61b34898421d87ee1bbc1fd83ff043a2aca0bbc21902ee1bbc37382b7072a2bb4124841b15a21d746f542498dde0e5457683ef042a1bac1638249063a1cfc56842499cbe0922163c39312fd0af63a18aca856f0e5450c42af85860aae0bf809885230b14149809884930e445168a608433086420e821d8d9a3d7a10cc41f0dde1bac18e821d042a0fbc12482910dde085439f821885231bbc375831d0e7e076c56787131d062b42124c6ef04910876377858d1dc60874124c37f1565087637786eb0b1a3b8c18e821507de345417f821d083e074210ec16f04330e4c4ac41778dde08541f786eb135e05dc18e89ab07f20bfc6dd8219083e262210cc6ef135e0bfc1fc82150dce06841d883c30f2505de36686ef0dd6106c10c817684372ff41248da8843308941c88992842b0f54844420d881a1c62101c755076107fe2098f00839b073408c81e483fb11ec75641fb856e02620a4c63f029107ae1598098830b2e2c1278bbc81af090c06b415b855e026209cc0f90f5104462c2907a809b083404c4039857a0262000c001170204440268185175e056c0fe8b9f00722da401a8ba50be607ac09c835506922de45cb84fd0606255c5be41eb80022e040888185175e2e9436b8b9304b2149429886e100722da40fe8b9f0c0e2ea4152849d1496082453b41398002) (ReplayFast.packedGroup 6 0x126417e83571302452457745cb8e22285a24cc05905fa39f454a42fd80b20d5c2e5871105fa12643628999109512ee06984ba909725f41cd8a5c89330d5c02c82fd0b9613b4537855d0c12398c2bc8499173e25644b885411696115c22c897709ba3da224cc499071224f224cc4991271172e50e8981074704fc1d142fd80b20d5c17e87110b9620a64c087fd87261e4a2e5c5cb0ffa260467a8a1c8ffb0c2c36283f70f63413c37145cb8b662604223c38917310bf617e84fb088e2ad42068f3b1c5a20a2223cd0500b213ec537855d018226647318f51219a1afc00986b30c1a182c30185b704c619ec16d8a2c87971ec442584e90c190bf602c8e051a0a29bc2ae860901823d4486686930d4e1a84009875f0c1a19ec27483ab0f6227941c48a8111f227a2101c0b70859074639280f11bd903763af843b1ea6004a02cc5cb01ba076c02c87a507de2a444aa405982de076c604857d039e07447738a7b0aca111c77980591f963fdc060835912aa2794169905281bb172c1ab8a8701ba080c17e87110a7e2ac45778143033e3d7459a42fd84061c445588929028607640728a6d175e2cd2101ca9102de2d345758aab033e1ba41fe87fd0e462b3c3a486c50f220f2c17e8a6681bb037454385cb0e2205bc53e8aeb118e23140cf86e907fa44544918a83159e1b1420c8377165e0bf41018e669507231c462911512462a0c5d1c38714b92a0e46288c71e06030435f86930d4e21fc3af84c10cf619343a28b2f15062c8a469c2ef1c9a203206ec5cb150e0d5c5d18aef07b2067c468856511a603744948b7316692e8e1ab8b4c950f172c7478ba30b960d5c5d48a87177b1c445678bad86fe2aaa543cb4d12522a1c53182ef143e2e240698b3d1c722cd2543cab107c2050c29f85650b36287c5c480d3167a13342da8eef1de21f8c3f28693087a1efc1d786e10e462a1c2b88fd1164d2ea65d185cb06ae2eb45c4801317522ede3888a5d070e2b3a5d6cb8917592ebe36b8b26975b2d345d68a1f01a624a459a8b3d14c60bbc71c4bad80262ea618881a702de15945ab8d0503fd2e9659a8711165d2e8e4ef85ca928b25641c389448f631ec45d2480d89a201b47db45cb901a3d842e5880d17462e964ac837f12a110b621681b09747182453d87b112ea025c2cd88d912e2251405b8541087e1344177806d0bfe25dc26e8c008f63157406086930d4e1b8c8668d0512ea23644258971016e150421f84d11e4625dc26e8cf68b9720347b0813f101a29ec2cd80c10d260e2428187cf0f622b1c30489030a8a2edc56185cb087e134475a4b9f87120e6c51748f9827e23e40d8874d0b9e3dac56148f9817623e2571c561104920361ab880d15c61c444068a7d12fa39cc5754ae395de3a644c0480d86ae20340d38b7d173120361ab880d15c52e761c4897c97332e545694b97901a2e563888ace901b0e2427ac71112f910a60b785b10aca076481184f503463db21d1ccf5084a166c21483a2861b10641bb837b061a08ac406414b8aba05bc0ed844718123bcc0a5803f0afa3bfc0e74b93833a081415780b3085e06da447c59b09f602dc44784a0841b05cc1064b91834e104c63e4b8981e2287a497c9db070e27aa27ac16f0aca1b14497876d1be621c427c813309e92df620c911a87d70fac7b54b4b8d7a169c795816b1c3d2b8e1c4898095bf069c20989ce905705dc5ea43e395c61d0c56f4357a0e20d5a1b7c19d1bd60dbc415435786ae0f8c7a48b6687c70d5c56883e306ae2df45a5892514322e066808b30969728ac5a54b7d87c61c9c5a54b698a82427a5b3c3d915d9116e2d28c3887ff076c5e543e396ce0d5c1f18ad1143206746f5816b07fe38840b087e316d2249429f8b31226a1754592845b16712de6295853b22712dce26980b71c052da62698b3096cf0d5c5a443e396960d5c5a483e3035a004c20f88cb0cde092432a867a87c72d2c0d6886506ae02641f18f49124a2ce457680b5099a067c701410980ce04225abc15121dd2d2e838835712fe0d5c59dc38915a128b621984291a111c2638487070a7644224ebc41f05cd25b63498e590e991f7e26387de90a700f488880c88e3b17cc0f8435790220d5a14bc2c5052d0d5e5c3835689330e6c4eb4357928641c4516886310a603d438e8a59018212643608741214a16240f486e30a5219bc7af868112aa0d5c13184eb05b212fa38ece7d0e3925562198d0690a7214c4a1c17721a5214e516907101821a4c4318b3b0d421a9c42984998d821d044b6869315024294373819d0b52166c2768f5f07ee250c85085e51e521d5c1d787d7036e12644ba49439286255254aca95127a1eb40cf89f096770f6452c838915652c361d5867a90a71b043a0896d10a6166c27686e30a5234143c58efb0dce16245378b0d11b225746f8819f0d0225dc26085b51c5e25d2586c13f0d323bba429c853106d29be537897c92870e1c4a14a2da0e23a0c2e3ca2d12790f0e0ce87230786171a553c9012012240a33bc67700261e2a2bbc5650d8216bc0b78c090aee12b429e4a9f94ca3bea54ac3d913e11a4620f869095230f844424a8f8afa073a53ec3d915d529de1c4890294df0e245674a5987b22572525c3e113c529161f08aaa945b0e244f54a2b883e28a6604857d03a1289e5a18b11073e25ea512c3d915d1))))) (q (q (q (ReplayFast.packedGroup 6 0x2fa470c841309e6069c2ae85b104ee0b9c0e5837a87d70e4c54443a591b2240c1c1890086f719ec73787790cae1c9481f4309869a25ec1808acd0e360e4c5544301871225ea0e8c34d1d9626040e88e1d09820fac2cf8ecb17d229a45938ab107c204f40358e1107262a8a0e8cecb168d02161848711010a006c17f83090ad6155c27985b1060205bc25c83a5172a1b1420c837706f62a2c3a081d11c7d0e9637b84bc860329f42ab81e9074a1f345ca86c502f610644cb90291f220c042ba8f8701de3bfc40e844507de34645ee83fd121228cc4ad44458aae1aa471443a586ce111c4be40858612006c17f87110ad6111425c83a5159e2e2400985570d8a05bc2078377062a0dec27985b10a7a307c0d38b8908f6054c39280851df112e65348bac8897069c209912f03fd111637b81e90c862e745cc4309888a155c18484b90895162e1c88a62897b3f845cc44b9888a0c24534837f1561112e5e88b9886131b041848690888b006c7418b4682a705340a98efe87d73b2c494431b8896144217fca7b0972006c222856b097a1bdc2d883eb09ea05bc0ec876505fe116c5cc42ff83b22a441f7836710ce15f42c581a3063634543888aeb05fe2aaa1f5c56b07d613d225ec71113be25f2222c01b097212f40c0856b0b86111422345c38ad634cc223c6f7088d12f600d84b90ad6060425e456b8dee14067d98b3e897329ec741801b09722d3441d88d10a02260453487fc8a0305bc0ec8f12897b155c56f853b0dc512e67d98b4088b72b9c8088814888b05ec362855701ca10645be8ded0afa3e9471f837687d705bc0ec81550f090e6e25c801286af07d40fb82e0838f05ec362830c828f0f8455840598b360faa00dc01b06ae0e6c2e581c70b4e01d402c81470e4e166c2768b67143224945768b310dd21d0c7338b390e92137471087db0386122c860435780b2051c89284dd00360e6c5b3872706ae166c2768b4f124a2bb45988b39033e1ba422d41478736016400d8445097a01d40f08ee7028e0e4c46b896f12e602dc79644bd828e13ec192815d07c2050c2e5839b00362bb44bf83ef07fa2cec20c8cce828f172c1cd801b15da25fc46488cd028d111600d844500b2059400d8a18888b0e8c4bf41478712051a0b2c4e901ca188c0ee857d0b8614b40e741479eaa0ff4374819f07b21ebc3a48791076618dc3d683b10d0a1d342e7871f0b36151428085fd0b4e1a5c53f880f0d76051c37f910f0c2a05943ec439b80b212f4393834d07360f8400d8a19124a2cc40ce84450e862c943918b38897b0e6c00d82c687370e6c00d8aaf085e172c00d8059069a2864201819d16621c9c4928d011cce1d0c568874916720c2c2068e2109ba19c460e84bd03850e6e00d8aaf12fe15ac702839b14c11c8e33884d68b97006c1ab8b4e8adf15042618abe897b034c25e456b8036126659d897e8103004c04043c3915e223217ec5a51e19071e1fe840313dd01d60ce819f13dd01661ab889d0037016417e875d0036126454e85cb033a100c0e383e107861c8c34987491516388403a80d307c2067439187490f7e38848048aa7158e395c2228acb1bf22b0a0e3c5cb038e3a3c54441c788062a7435e8deb02d62a8448086090eae1ed43ac819d0b4e13b454d854109a215ac3ea888f154a115c2b7848b09ba071a2e5c9e307c2050c54e8a0b11da02dc21686091409172636285650fd61b8434590590eda30dc73d44a382e61b141d4c40d06ed006e17e8e8f00b20bf43ae83a90932128c0ce8565219a182454e859b1332030435f86930d4e17241ec86e90b96006c4818ac31cce381c45b401b833a0dbc00d85830132196441a88371619172e56388b3116a0dbc00d85eb01321964329867a8b93166c5598add15c237ac2e488b689472a74304859b13e2282c4768a05033e0f640608e670a8210fc4b6449985fa3a3c3ae835709322e643888ba28933126402c835705fa2e642cd842f1189126602c85cb0eb90ea617e875d00b20ea424c820d0c122a741ad84a312062b0c5638a2f00da23f47a88aca894718246f587570eb61ed43e28823109602dc1c38a4709a210fc79284a311f22952425cdeb02d61af42768b1d0a822d2c2b584571656137433888a51d4d208e1c388f486df06746f5836f0eae3af448d44999d1e0d6c49743a985fa08343ae805905fa172c2cd83a909321c440f28acf174637ac3ab83af13ca0f4c102882304c60b345c9449985fa01643ae83a913ca12645db43a98b96166c3888acf075204dc4258ba2927334044944905870e293a3aec35700b21d7417e43bd87b22bba1dbc3b7077a0dda3aece8f143a166c3ae8a9d0c122b4c59a8929164e37ac05b84d1087e1d5c3da8e0109462cf447cc64d09ba43f2469c19d14622b244828ac511a6399a293c7790dc50d6e2b289990a762d5c06086a70d7e14c48668a9d0a4e34147a8875f00261a0433d87cb0ca618fc04c80310b6e39bc0d58f0f00fa0d6c79c475d943a2d345698deb0eae18b43ae838714c51d7678180c10a761a4c87f875c918b0ea409b884b90d21d762b2913903ca1e1224cc08720150f2e36186bf07550bf61e58f6105fa1264425875d09e90f2e17e849910961d745cb89450aba433430489990182341435f83ca8ebb100c2cd813f0e2245241c491050eba2acc7ab8a7c9097) (q (ReplayFast.packedGroup 6 0x2d0c03c800904d6008c0da841900ea004c83888cb03aa0b1c44b426b80f2008c00481b5083241c48a780231662008c49280790aa6167c5f488210b3a02dc5a783a515da25fc592819f0dd20ff44f6854f00d61d242ff82fd087a2db45ae850d091222220eacc1f01de03ac0d3841902f6167c27985ab06163b7c35186ab064906d620c8075002605ec2cf81db03aa0d2c7c88c1b13e6138c2ed8efe80eb03c433884dd1f3900261f1802320e20024203807507c22794213889680eb01e42a9859f0b76137401183ea801301e42a9859f0b7613745f4907107c620840f0802300ea0d6c1c38009036a2ccc1358b1b1652106c183426b8dd20fec01187431cce2c7c3a4874f1c421e4438f873b1616187c1d980d30a4209ac37f8659083a2034208441d85de1046172822514a506d603c85530b3e16ec26e8be920e2008c48c8927123a167437484110e9206d420dc137223e39ea004ca0910d621b44758a1b1406283c2ce8e670b4e1ba424687490e9e25e43ed87bf0f72197432d84ef09e20bfc0049140870f0e1c48543eb924a2cc43a18b3887c712bc03c43b18eae1f0477541d782f61b3420e817d1c7a163481281d6870712bc1c143a58b3e154c2dd84dd16710e1e1f189ee860f22b406c84cb08b21d5c3ad83af0f8a205c2b384aa80f3008c5a48023003617a401190d500f20c1c01181ad083e004c1c388cb1f3d0e1e03c830702aa20aa1c1c023124901e601183b100f20e0c5b38a1915a22e04492438380f207941838c1b070605dc845438380463c6203cc30707060e1c03c83a4870f0e0c011801b0e2241c45a2438380460e0c557837f15a10e0e20d8023060e111c2038ad11bd638843f18383070e29821c1c03b02aa0fac5bc8b25214a151c2c48383133a2ce2223c8650075106e00d80230bd1104671082fd0a3a187a03cc55909e616bc366841b211616240bb899d02aa01e213fc66304fe123a203c02314310bfe24682fe87d702240aa85591df221121d8c02307621bdc01d43b180463d245a74307860e0e96011889c81bb17642f380dc860f41c418343838baa2cc21adc02316cd0c1e01184988603107c33780e50e11053e5f9905e828f266c04c410d82ae053c77f4085887210ec45540238036008c042830106b63a3c70e84dd0982167c5f48a69021a051c183819d07060f845508a89154a14cc54d4383833a0e0c2c182bc87072b1c1bf8aa0860f29a454e830706fe24020a3c37b125d0436086837b0b3e2fa45348a9d1286051c469893912090dee78180c10d4a1a7c70e84dd0026167c5f48a69104215747ea8d0506f63ff2086ca691496387426e84c10b3e2fa45348a9d0706250c50688ef140e284c4ee80b700da0bbc406810d0e7204dc3da8a751ff90e0e70e84dd0026167c5f48a69104215744088f03018221cc28986bf0d4a415c1bdd001031a19ec13483cb1a250d6e2ae8bd106f60c0450a8383117228941ad83a487072a741c18920874b2a744908b2d159a296c6f582ef0eb6182439d880d16410e0e0ce8b2d0b062b321bdc30110222d1a180c55d17a2193c1808acc864b10440cdce15033617aa183c59f2206240a10cc59f220507462ce8b2c838f1c444944085804602140e881c7060e0c94388821914ba0e4455543258f86071c10c83250b161e4a192caad0722297a183c30703a22ef2183c08503a20c1c3e1879306fe2e62190c01309c212da183c7c3169908663628b9b0b91071e3e181c704321c444148219969a25f42018a450431071e3e181c685ff130c75742199556215487541c7838e285a0e8ca690109071e3888a1c829719dc20a40858046006c59f808510223eca042cb3f165a052c04286c5142a2ba44bd83fb0d3a133c46e414b810a087c2804085810a2cfc2cb8b2d15d23ecc4968e2110221f8c4bd89571d21021643185008047021417f801b0046076c41085771242074451281db118622fc5748b47033e233c2d38e191a5a2cb40a58591166e399c1f7848d0ea62dfc2b9402380360bfc04281d1060e30c42cf84f30aba16c45f48309038e08640118321064a29644ae895912ea067c7338a690e9225443c88406864b08642ae83090b3e2fa419283d915222b8456e8ae50d52167405b806b0a9e407421e85fe864b08642cf8ea7098215741848be9064a067c53483ef07d60e0c0b48a9b154201ac2a7911c864b2acc5708ae5016e0e0c26f86a915190c862cf8be9077a2bbc4c08ad3166a2c9c0cf816900d6153c53483ef223908667b08a7711b1008e2cf8be9186215743608335043205dc72780230d3e3d320e3c6c502f610640e382190e4a11241be869f0f4e0c8400786b4838f1b140bd84191f0e1aa40e3815710090c1e00d82ff010a07444908ae912f6289418383ef02ba2aa409e832507062b32192cb8708322d1c1fe8cce860f2ba40cf88c1117a28942ae83251d062cb41848b47119e167405b8e67166e0ff43a4874f091a131c3c8897905fa1ee425084a50762196c32e84ef09e217e42e8878907120c1a184c4dd01e23d3c83e41d18612167c604830903a229a4618859f09e6069c2ae85b108263a9c5f484dd00460e94362817b183e086470d84b506f50e96534859f17d2008c2098c3101821a7c352875f074a111c4f28099019a0fd405a8c6f0dfa3192223c6a50d3e1d7c2cf8ea709ba) (ReplayFast.packedGroup 6 0x1ea463f45138a2610fc3a845d18ba237322ecc5130ea2451c58445d199161ea46bd44b38f8e394c34182990c8a159c27584b30cd207cc2cd80c10c1617ac34f84330a261d44489843f0b97319c07c8c8a838f244c0e389228b932b5c4fb45c783e61f2c83145c38ea230f428945bf8b623a822cdc83b118d0c76347831c8b171b6471344bb8976244a2bbcc6b0486313a2bacc8119120ccc63d4447888e303407f8bce897b12f463f43c79a5632046ad85f11abd0c8e1e3868f06450efe1df82688ad701047ff4567974a2c02299cc5b093a270a25bc4b7148101ce1148a64805700ac03945218a5214ac28ec6211e7d0e960ed83a48a27436457a450f937614364e8871113a913be2778bc701f22f3a27fc43313750a66164829889e344ec5e344ef81f6040461141e781e2079a270c0c11df61b04375883089af2c4c58a8b1115f22c245f78b00896f12dc53044bd81f62f7225dc9250e26248a25cc25904ae303a25bc71314b912665fc8c1101422f3a247cd95181e37641ea8c8e84830a7c6ec42378482093411b8bf08917396c6bc448990260bca23dcfe70f2e0802238c4391155014e2368052888f041c07d8c8c81b7182c3af4053805e17cc02987fb1fd5027607d82f480af027406b805701b5110e04f8fec885f181476e442791b624ac0358990884b1ffc315441d883e19bc384441b807a4132208c57d0af6107c76b8704874b05bc1d24409933a03a433888090af214a4731440791aa257c036894087c312341f043f98812100c56d43eb834241aa1f1c0090b3a2c021ecc55f07b10f862d487d70eae1f0477643d982de39da1dfc03d1dd10ef62eb915487731d0c58143a3801202d405d890e873f09e41738b5505c10e7624e8dcc872b28e43a18a3a8717244c1018af8858f1d0c584420987720efc1bb41d1a1e630ca0d1c1a311e601bc48641a380d601a451b41758d920c5c73f412b8d9e20b2011c1750346273a004c2c700121c3c01140e384120262011c02303a241c45a640d589c204ac07180d4870f021c133438397fa03dc64341d18046074400441ff834e07fa1b7c63504d7015430b82230eea197a0ebc285050e0a2c6738f3d186507461c58ace839f13fc2388f04836f166c0e84129827e0162011c0090e1e008a06ad093025101e6114876e804706dc3938079106a20dc00481b701aa0e540ce85a90046166c2a184ed0b7241c4337891f1206246c35c8deb02d60dbc3ab87590faa02643aa84590dce245c85284e31f4e1b1c4cf40d5836e035401180090a86166c03c8727125223b42dc816f03b6247c604912512363b9c2be84c1091a245c84c81cf01a63abc2b787c100ce18b4859888c836f06dc01183a300122604838838b12b106de0db81d720e2171a0ebc1d7036e077420f80e50b7d075e0db807911b241c453b41b7836e01e40118929143a2604577813f0f5e1d342e78dc1164e3dac59a41b780f206dc7a48394836f008c0db83a31e9226020dbc0791e9224a43258a1c80f306dc1c18f4900f210c40de85b920e219bc13584e30d0101e60de85b920e2075c1ec807915ca1d6c06c873b1c6a2b820ebc5b9037a075c0044383801206dc0118b35033a0e0c1de8e670e861d3459e85cf0ce21b5426b8769164d0e0e004838315620e1c702839d14c50e1e004838b15a506de00481b7070e41c41c589ea870f28ac0049071070e0e2c0044387873e25620dbca1d085e0024011859b0a8606dc4c081db224a3b9c26e8b35164e2cf405b8203087e04dc1c385fe878b04dc1c3c0671119008e06a8023144e0e1c3938920870f03541c3819d168e2cb42dc80b7166e1d0c06c84c70862342a1d9c48b09750e1e06a8023144e0e1c50a43a5951e30221cac72712510e1e5158b4687070e5400443759dc23ff21b9c4c706e90d6e1528d72869706744244215842a211a192c4c71d9d037621c80dc805b00b41fc430f8de217ea183c351206d0c0e2cd886e858f1c4c00440238da2008a162c6c319ed035606a8820857b2f3489580fb178907562cf855305960b14053908c81ab002438780d503aa076c50e819d043224a470e82bd0982137459a842508622cf405b80d91c450af606a81d503b6287410c89291c3a137459a874316790756004870f01aa26040dbc39f001104c60d3859f0aa616ac279830b02f6103c1b981310de20c3a0cdc2730edd04c60cd86cf060503562cf85530b723a1c70e801309d204c406280d503b6143c0aa86ab0d463ff488f86b5087a39ec008800f0f16075419182bd036e0f4c1ae41b784d6284450589f12282167405b819f0f7a1d4c0db42bd80120e2c48141d591ee105206ac13101aa193a098ce1d09d216e4004817703aa076c0988f4915223d0c0ebc38b03ad09ae00481d70d7234046f5816b1656189c58e41d793d60af456341319d0e16e42a9859f0b5613cc10f88b120de199c231800b002a415c098864083ab002432781d7129103562dc801304d501e65598deb13e1006e70980d48013006c0118009168501d636390a48013002401180791c3a137441081d503b62d9c0ef807484d7107c33783c5021906d620f8248821b107c3378f9f021a1c22004c1b51e9201e44108e1d0012008c26e8b3115a207540ed840702d62d3c2218b3883ab008c0048498836b0e0c03c407587d6101a004c01b0046))) (q (ReplayFast.packedGroup 6 0x1b94611420584361a3a015c00500aa181c0f9803b0dee08fc11a82e504e20c8413a8681022e08dc102865317e600aa11bc291046e026432b828b0c5e35bc6cc826b17f10a466378c4f18a60dbc5e3427580aa00141728047057e3aa211bc2371ae109c6172803b000a015430381f3048a408425d82490d0209c404c85f9039a3902138c60703e6194c5f9823b0e0612c4532845d09d5091602382bf1db108fe00280550c9212dc1728271048a17e4004828501ea09d408a8d0705ee1df411f8e4b1b0635bc2218c4e84eb1c2c25b424580aa001425b86490c0e026410b8041048909c600284b70c9212ec2fc8009160202dc2bb8c5a848b086c1228e85051635c20f6c11d0d01015602a82af03da0b92130caf509862c1211dcbf30a3908de6c38dad06de2ff202ac055055e0b9405182608447195c0e2c60301810156172805510ea07140f6c1130d01071602a887505c60fdc002883d096e3d2420f8efb0dce033432a8a5d0d8223d443d8879149a28d44ed8a9f038a188422f8a5480ab0b8c172805503da1e6c08782aa83db07b416180551f960b9202ac055046e35c20f6c2e5013205fc3f480550ec234aa0e8c20509c104e60e88d0681fb1d041df40d78c3a42a2063c4b91b5209745fe40058cf619bc002409b97fa321c6d28da90db20fca002c6830cf6026c004800505a20a4414c80c7210e047c729803b0ace030406d869f0b85031e00280c70cf60b44148825f0ce2004c33282dd013600240fa803b1226030425e860b03d21de478140c78cf619bc002867b018e001433d82d1052219ec33880130cca001430d85c70075031e16882988143111c07e8bfc806b062c3714005818e1b440028d811ae2026c004823b046a02843e38c4f054a35fc01a835b0e5e35f46418cf3039a122a01ac5ef0069028636780051b02026c004823b046a1a0c08e86c921023f2c05040358f021dfc3ff87f30c56189423280350b8902866b88d6f051a320c73880a0818f00146b88d810136002406382990f8e313c6bf867b05ae1b6464180f91222421c01a8afe818f1b3c0028d811ae2026c004823b1afe1a0c08e86c90c6235bc36c828d013208146798a9703d2431465a8341065636141838d76806b12747298d7a805f13bc1c1402b82ee1c0a014c5470559008605b8c40800b026c11d8235000a0a643e3802101ea421c01586d10d0619ec72980290242045c68381ed005e3764648871d1b9d00be15285da805303d434882d7005100ae01080f5000a1f1c04d8009047608d436786830242045c7e980c703da176c00482a50176088c6ec4029805e002401485d105f600d43c0877f0e521cc406b802b08da37648788c8e81af303c09c8bce805313c415280bb1bb200a46e7402f98d631b45e3802f18cd0086002823b0d9e1f1c11a80d70182182c33d82990d060b5c322809b0012185c7e9827103da00843bc8833016e227a010c741004109c604d80091b56316c6d2849d113e1de468381f19e0607a206bc67b05321a0c16b80d683db31ac6368c230db217bc0f840d78f8e026c0048fd3018e035c2e581ed01f202dc64782238db22bfa0f6cc6b18461b6438e40d7921e244436c8dd9073a31aa063cdab1b52316c2c58da4804319ec7e284b2800b0014341811d0d9d001604d8009047608d43648021050a0ac40638fcb04ea0bcc3c0877d0ee2392c06b88011922323c1388613000a088a06bcd9501ae3212063c047013600247d780470932031c0f6848e818f36ac27f86131b51008636480470cf6185c06380210d9e199433585e71d1a1caa367c26704751b26131823a89332ff4179877d1c963ebc24c40fd81fa369a25ec4bd1a0d1aee73680d68d6b010482242759b5635c46d48c871b0e17bc13a423b8476026c34bc00914811a466d58bfd1b523694017c5ef08da00bc3cf41ed9cda07b2347cd7104ae2fc22f3c66f007508ee11d8d7104b235fa123c91300da2be211dc23f048d086e11f821a847308e42f38d70847308e411f8d4080ab08dc11d8d408057015401546858c160302334c141129509166b7824517f1199e41e9119096d198e6ee894e856f07cc15b42758db209d232fcddb0dca323a30fc61f1825197632e8dcd08de302a32ec46908d6303a191cc231906323c1918c808c670c8c3098633178d196e1298d4f065632a2129c329067a3312128c2511ab609745f3425184a2094c60742b78d823bec06084ad0c420ada325c6110c650c8e30985f50c4a3e5c7eb428385061c1c00e83228c6717d412a8e9d0059187e5fc86e5179d12fe25f888109d5185621f85008a67117422f84ea85073d24141870689ff011c31880cd0192361c14280a30c661ccc643409b8c2a1a0c27184e909fe36a46d5867b0c3e394c6d285331b5617bc02380cd0c6203241428d8701361e8a30fcda905221f1c30f82d11326214c5f046439122274a320c913124a1c3c49446158c2a19ea31bc1e31a0d189e86c8b228c47321c0f88d70847708ec5fe43838706316a123c2471b5103f607e8c868c3f0a443e382d1014e098230bc1f303ee0a42130c26101910c1634f83048b8f171c06046158cde143a2fec4e90d05098601e82608bf700f416882648bf326ec4e9871313a117a64e989d50e1e26ea2f3cd2b049e35fa06dc1f301b5084e10982170d4e03022edcd1d19e6) (q (ReplayFast.packedGroup 6 0x5401884bb010a00bc02e90210076179c2d79071022208cc2e9861d04921c0c16685890b1a0abc058856b0082009c81c816d0ac64062045c18517610216018801500560014810803b0bce1a0404580cd0caa194c042408b805600c411285e700763d2420e808b04be1a04810801503ea0014157863f059a037c77285d70c0613ac7df808d0cc5022e00a84bb03ca12f2042c1f500e6053a018c015005600c4045805d01363a24042409b80ba3a3c2b290cd04650216002802b0116017401880150136021411f82af0c7e07d408f809682ff2efc5d9824f1719047e0e288988143067c426409b80ba0b445aa8e8f1d1215ac157408b8062001404d86490115026e0188015005e031c47a4031802a00ac0fa80050062097c04d8085014203f41e580cc81fb3c0c07e40a1800a00ac0fa80150062026c042822903a203040e2825f044e0abc31f85eb0ef21a7c78187410c4e140476a80a1087e159a050cda50b96071a04dc0c104be089c0fa867905a200b443f82af1e061d0447840358c2a189a018c09b002a03340158229006a00140fa80150d02028401884bd010a0f2c0f840a1810a434c54f85890c0a073425f409b802a00d4017809b2232071a04dc02f000a00ac0fa8229006a021416682af0c0e2a7c0184035802a001433c866f0142071a018c1c7002b00c40028035002a1924340811d01170944027c697132500c62f3802b05b60b4433780050c3618e439f8035002a19240fa883d04a2017401e811b16aa062c8a586c51d1e3aac36d85eb0d261f2c345869f079214040ae8f79047100560458085006a00ac0fa8005009e41c4018801504920b341578217001608cc02ac5dd0cad00562e9860704660abc00a829c8063022c01580050caa02140fa804f0ca62fcc3818a650d0208bc12482cd055e0a1420e803501ea00c425b80c70242255404d8d06806320440188054809f00d4002804f023e0abc31f82230075047e0028607042e0104063883c809f022c0428035005607d4002803b107a159c1e587410c4e3c0c06386e310b6013c2ab86151b4a37341278d5681370bdc3be8e4b04b208ea045c0350056001439f8679024a017433782d1055e08fc01d40578012143201ac03500ae07b4002802b03ea1cfc01a808b00ae02cc13486810982139c7b7811f02fe08d407a86071faa026c4aa82f90efa1fbc01d86570dee18bc1028d2118fe34740298bdc840b37447f28dcc82ff181c32680c10d52195c34985dd03a2159c3138ea30a01034613084cf098a2bca02bc08b013200d4015800500ae097c0bf86810c7e04844aa86570bae180c0e28c79007608941668f4905063efc28a8a9680af001401a808b013208d407a812509ce09a4729860707ce026c02b80ab0db210cc3c385f30c5618942368611182502ae1338c66811700d439f823501ea00ac0fa8005050a1954329821b04be022c0278681023a04844aa820504d62fcc3818a650c1e2c0457c8205088202ac3c082fb1a0d02ae71d87ff01a202aa135c03b0ace0f2c6168512840b319c6ab8dcd040a369210dc005006a086c15f826884370a1411a80f5024a139c1348e530566026c219823501ea0abc09284e71ca6026c17d87810efa1ffc3948e4b0436187c11d82670be611b47f590f51925099e6e88e6b1b2108ee32f8d948473268c4a88a810f5a067c4f0423797ce2f4c1998c06806b19bc01a420580660bc201ac0050cf200ac30d86390cb21cfc0fa867105a2179c74681c50ef21b8c78187410aae081413482af023625542b380350bb1081612f8f6f024907460e28a9e839b14a429b8eaa80ab078c091402b805619bc02a412d9ba630342368dca8157356c1008dcc80af36541458c6a80ab01540698005005619e416f82d70ce2004c02b86550076159c096806703a207cc02082bf0ebe0f2c1828f030dc61d0406086190a0214b43138ecd1c5a02ac2b7837701ca0f2420085c8825b0814133883c81573724632849b1b8d0276132883c80ab001401586790c7200b40e881f30c0e015c15f803b0ace1de43af830520c21d0431380550c2a322a02bc02b000a074431c812c80ab14043138615086a36946338d7b1b9a172c02b402d887210ec1cd402b805600141388263000a02ac32a8275005608ec04281f70c7e2fcc3818a65057208dc148868109ce1b4414282390646183c07a802d024209aa016c23900aa073404e86510f0234ac6bf8e3b005908ee11d902105a6446211dc1f705a63ec211bc0050156195401582750c7e07dc0428bf30e0629943408533047502ae002802b04ea0a740558236853b3d2482a423784ea3d2404c8005005618fc22a82910da208e411b8656852308e425b4237988e17b430187bb046e188c14e83c684eb00ac00281d104e30acc2fb426b809e176c6b88d411b5a321c23d8da483a3098c0e84237989e17c461141d1847220f20e6cbe717e218cc6074055847235c46a086331b5100d60a0836c80631b040e88041006900ae02a8237005600c40e68321056d073677d85890082204415b8f471d9a11c2018c055046e00ac00282e505c600c408b86808063166c02081f30d0200c41e587411e063b32018c099039a00c211fc0410c0e07cc10b818b07961b8a11bc02b00aa0814133823683af18dc0eb8cf8846f20f44c9800910ee0ada10dcc6f18a6) (ReplayFast.packedGroup 6 0x6144e38609137e134426e8e1d2136100c06689a31d1e0dfc4d540cd87da033404c80b918e631d41da844f1e3641841b141858806157430489bf08b2053e762816b17a226aa07ec055069a0fba02cc8e70302270c00a855d01fa0fbc1f88a6900b226dc4de84ed0a8a169c30489b100d610fc5e889a70d7a05a429189b51a5a0c240f040598302061402c814f135e27340f08989034216646968189138d06167b083891359053e4d789cd07fa1574304814f0612271a0a7c9bf00d615140c080610ade03e41c489ab207a106404b8bfe81fb26ec07e89d48273104c1734131881e13cc2ae85bb09ba2fa42d586c502f6307c3928e1b096a40fa07ec1811386005407e81e113123b9c69689bf1a36271a07ec01501fa0e4c4d140fd8e3603861c489aa80d3182400a4063830201a4213405f8d8a14f4392806306fa1b6c23185d31eb1016637489ae80ab13241ec401580be17a40048015122201542578b0e80ab17a4004805f002a244457f872712ce0f4c27d854509d2016457b8dc100aa27f434a86f9152d016609f800902ca01640ce89fc80ab1514276805f0bd2002458b85a715fe005448883d31b82156c4fe819d0f32059c07e81391a061bec1f680670e921f4c04c80e100a9039e0ce8058814313ec004813f0cd1017e2f48009163217a400480150c821c9c2748e1d144e0f8c58083d312d204fc050818511263dac3e4805f14e6039c56d83ed0261039e2768009033e1ba432382fd01ce27fa02fc13f1ed61f3c3dc80090176017c2b8819d094227fc26180e781ce2c22050cdc1030d017e21f8055827e0c0c70381b8802b00540488b14802b024400a8b188043063488f4015812200541e980211c3a20840ed89bb160227fc26e82c6805706742c140218d6e169c048801507a60154010805f137606dc5808adb16222be4449802b0dd2067c27684d113fe032c3a184fd1cce2c24413874909ba1bfc71087db0cb20ecc0e1405f80aa024400a855f01ea0f4c1f68a73019a26ec1d18b0116222be444984d1005627fc3a1819d0b0610b45848ac1026e137428d8e7a805744941d2802b09ba034c033805e804326ec5808b1100422a6202ac091002a0f4c4dd8b0117d2138c2bc912513fe1d0c8168b08802b02440508b1700aa2b64374896715fe03d41e989b9016e067c73387490e9a1d3c3a985cf0e76053c00a8af7101601ac5138e1d12ce153c57f89b90b3a0f4c1f784dd160e137c2ff835920e9053e4dc85a712ce053c7438a26829f02dc2ce84ed060615cc17e843d092e2c1c6fc8ec320f102860488969012201541e983f1050a2c644dd83e315b62c04374819f016e399c3a4874d0e9e1e742e7873b0f7207c45138e1d0982138c26e8185038e053c24691411c661ab40508441046107c64dd819f09da0c0c40582fd087a06140e3855b1049053e035907680ab024458a809112d2024402a813187322a6202ac09107a626ec58080b70262071c26e8e1d144e061c09f814f0406019c02a81848263024458089bb016e03d41f680cd11520f4c2638743031607c451384df0d5604c4102c38f158107c64dd87430316131c05b814f027e01ac0d881850e9a138c2e78c770da6140a0f6c99b0ecd079e22c854d0b5205ac35c856d1031075e2a680d919f907460048968839b274c0048b14838f271c0048b08831727fc0048988830f17a400489ff0daa2a02039c0730a41061657c8b270e1e2c9209cc19d02ce04e2048c0090c85017e5888af9161215bc580405b8aa62074048805b00be386a0a7c969137604fc21681b1029e2be43a6816909c6156c2e78ac10606103c185843d183a11fa0bfc0b715a9053e2a2813f030e06c209cc5451a0604fc0c3412f86ae0e7c013412d93f200244c2411f920e002446f4111921a0024470410f9532435c4b440fd962e1c8456c40e1887a115c233848115ed037e5ed8d0d04aa338a065c0cb1631035e4ff840b1581032e1fc89fe818f3e4407040ab81ca048a015c1db0055022e18c83d080c316645ec40558ab63d9a015c55f1de500564888af709a22bfa002c08b0056005402a806103ea0b3c16c8005055e3f7408788bb083621442b180ab007641c47af853b203102ae087841b1d1e043c20d883921510016015801500aa022c16c8005015641c406b8f5e8157181c7ef8653008201840fa803b0b36062c293408b802a00ac16c805505ba031c3334035806a159a042c65d0259015600a802b03ea001416782dd05b208a402a808504be0abc01e80a3011600ec81080cb0caa0922045d11901fa1afc2cd83ab0195021600a802b05b20214134802b03ea0014303803b20420922042c26900aa005400282450056005416e868105b2015404281390846244a042c02b002a0b6416e9119000a07d42cd80c1010a3dd40f48f030a7623fa042c6530796047c78181e709d501560158015059e0214074801305b207d400280550492181c134405580560054167808500aa00ea042c10f04be0aba02ac02b002a0b6416e911901d2004c07280f5059e08d40fa800504d2030434084e7022604642b38e5308460154135851301323dd4354819503ad01560558da48063174c02a4015802a00ac0028031010a037c32484b704a205fc045805d007a3a2481c856300763d2420e907120323f3c097816d1bfe05da06fc02b03ea)))) (q (q (ReplayFast.packedGroup 6 0x4fc36b8741040b002457c41a183a20684102821394d23eca106c0091581081600488a7107616cc09f85670dae189c2b084e713361a0c32985268343010c0d0872d040906862d9803b0b660684102c00914e6010c2d98005040700241ee8ada80431564010410f8986043a066c4c7019907f612186ba83f3011c109410b8a62042a0f8c45103f9077619b825280a7096c02941d78de609fa0e7c04320b5070e35f83048383010c1b241b980860d7a0d8c04306b906b602183f4834b010c1f741898086088206ec0dd021904c60b9845a825b2b9c214410b8a4a1b8a009c0f100263bfa03bc6f30501010e00a80fd00ee010c084cb1900122752021c711021601dc00a83d3008604241f68099007626ec4ff819d041a2b046f48757075e04b2084c8a71152042c03b801507e2047c01d4043821601dc00a813107da069c4ef83111712287c20980991376244c0e380d3016a133401d88a902de229c7808151008623fc0848b10826301dc00a803b137604c44898adb033e0f4c5348b1116e62c02098c8a71152042c03b8015222a00ea085c71100ee005401d896903122b040b489bb0a960f4c09880d713fe06e40ce8de903822c4471081370d52155c3f188fb160215e408585d5133a071a098c01502622b6c0d0cadf0a7620ba098c96913760f4c06086930d5204c20c4c077002a00ec1e986c512d226ec0d089ff03122b6c185840d0f6106263908188834326ec4b488a711521b1400a83d302f61c6c5be830d15b615f40d2800b088a2c44580813f202a1b5c34987f915f106266998b10823f3c0c1e5811e830f2af400489a882ff0054287416193160024500404382de1aa40aa8a6b11fe061c0218f00823f159486680c121be19ea050c9fb0012261a03bc0a1002a047c03b40738d82030485286a71cf209243808072814305fc40880a100ee00240bf8189126a0fb44d789890342059c1fd8335139a3d1c0b089bf099e270a0c4ce8302ff01dc034c00900d101de03b881120e225a40bf8188830f07e40f9836282ff01dc360817f018239e435086a71a0a19dc20a8efb112a01ca0bfc07712d20cd4060869313760f4c098c19f0f5a2c4203bc077162904b684a8b0080ef005403b80fd823e2c4a03bc7130a9201dc07e809903160fb44dd8adb025a41c4560412d9d2605ac2028e210bca1f8c58084d30baa244c7d48b0880ef005403b800913a21c4c03bc077002a2c4a03bc0fd14e6105c20f83d30a9226ec56d8597033e04b40d68077038e244c26685b50fca0ebc7338b00825b00544b48a790409047e00489d081fb0a14050cf4907e101b626a84d315e101a600a85f880bf155418d40198af619ca00ac0fd039a0064004806914e600541e9806d00be0604096811e80bf06f4004864f144e06144b485b9002600243cc805f07ee229c57c824909c6266a036c06d0142062a036c019001225a4036801900120812034c28500d20fc2096c5b90012071c4b4874302531c9c489411f830a006600c806907dd043e21f854108b2073a07ecb870029006600c801500c713a43378680803300545c380630032005483885b91376274c4e388e7137e075c4d5401980c606f40348be90af6138c00a85b9002619bc1f890a50d961b1c00c899e80d33d2400a406380d2262477380150b7220844e1806309d2039c84d89c7137e130c692406380c60286515801480c70054208806280d301a40ee898880db41c400a4069802a26240ed80630af62f52031c0151386216442b8063021a2732031c93511ce16e45f481c7137e107403580d30add017e0ce812880b31f3c2b88a8480ab018c213806d1261005602c8009002a2c62015c4e32249005602a805900560f4c004801500be1c9c327806901422c42073c44d0d0502860c280a10012062c0738af880bf0f4c0c2805f1d1e042a02fc3d3030a00240f0864f1a5a017c09683b91241017e1e981850c12017a02ac02b07de0d34015805500b2025e004810e80bf02840c34055802a01641fa83ef1cea265c02a818500be025c2cf8130812f00245498965072e28f202fc40f02f61b142ae8e75183e29ec00485ab09f602840ae888b012e0c2402f4097812e2d4c5bd81a3087e257a02ac40f02f61b147c381a70aba2fa4271857b0b3e1b6c13b83d1062e43240f6402b80b2005407e802b00aa0f4c54e81850217042c0ce80091226160c560410b801227fa02ac055002900ae07e8059002a05fc00483d30c9e00ac30489690012047c45088a30215047e004813f0362070c08f885f10c2042a0e1c00913ce039c55b41b98012062c06b87988363002455c89f5023f102c3cc402b8c9e00241e981b1023e24ec4a988d5005625820d8c009025a2484596802b15750626520838d158105fe02c8009002a157453d8a6900d205fc4af883f1082259446a8961087e150405b84d101821a4c35386e31e46258c26e82c482ff29a453d80091622047e06086930a061f443a9813f00120f4c3d681b1033e0e8c53983ed02fe047a0c3c009071506160048b0080b301644dd410b89d2114a02cc0590e4e24d407080fd9ec20052030c54100c1033606c851f0e6e02e4085405993aa239c02c89c3002a15744dd893501fa26242018185138e13743048e1d0b7626fc84d857909a203344d78bd11356108435e816b1bc224fc29b888a819b) (q (ReplayFast.packedGroup 6 0x15e42bd83d11f9a017c17382e103a60094058867916aa00b4092405f802a104c0d389cf01a200e410180e501e2072c2758d27067e33aa009c12f0aaa13cc0d281a7082616c40fd80430426004c50f816f02a60c1c2bd83d1015a0c5c18c805e815b0a3c0cd827680bf084c0ff8fcd00bd004e14782a50aaa13cc0d281a7082616c40fd82b10086084c00a89cf16fa008c29c853b02f202b4009857b07a23f340ac805f047e031a0acc55502b2141401f8484802715540d384130b62084c7d282671e3a19ac1738013103a0b4c336412f834a069c20985b10086084c00a85a1054a0a3c18389cf16fa008c0ae852d0a7205e405682670bbe432418440ad9bf6104c24a800d015a04bc4228024861300e40218203063e15a2183cdfb051e0a940d384130b6207ec0218213143e05bc2b180eb092a099c2ef866b0ede0be41398585218e0f4209cc66f13ad028600a81a502720282068c0d10d310c1612d841481a319c43378639042619ac14782770426005401d80570ace09ec0e180d10a02158436d8693050905fe865837880d301a4004817e80d301a443181a485fb021c04042fb8c7e0d8217cc21303f6430c13b42f189ce423a101c04304062a620c2c48d093e19340c242d38aae1b8428484848407002402189a28157080c169407f83b201fc05542e38cde19fa16fc50f00ee2c4a045c1a502b6022a169c9bb07ae26ba142c01500ae010c1e9850f16262a6403b814313fe3dc47038f10844f0a141de4099844e0262074c28501d100460088098826304c404c4031850a00c20f6c1ed01310b361428c14825f04bc04c42cb850a3dfa0fcc28503f1075e0eb809880370a1400d40d581aa0262164d085013107560ea809884ff09fc04c42c797220262162c285216106ee14281ba85870a143d040bd817a026213bc27701310b061428d6a857f0a14314426b84d6026215dd0ad01310ae683280988187030c04c42b7850a3dd215acdfd01310ace15f8098840f081c04c42b185820262156c2bb01310aae15c809884f309e404c4217850a085a152c6530131033e14280ce851f195404c41ad850a06b213ec27d013105c637481708247048c04c4183898610fc2cc84ed00c238043d987b717f6173c0c18f6a850f0c943ef874301b21cdc1518e34800300041478289050e2e2a147cbb1051e2e1214ec3311a7d083e6ea8d59053e369a0d7c20f1a3e339c14f8d068247048c0d74073824601ca063c123018d04be091812e8527048c54f42918246149a141c1231d19035609180d4836b048c0da41538246054a140c123089509fe09183ca84f7048c3bc41ff824607fa13bc123075509d6091860c80ff048c03f4271824643b2135c12321c9099e0918b608187048c06141ab824606aa130c1230f95096e0918bf284b3048c70a42558246385a129c1230bd5009e09180268483094c6ad82411b51094e129829b055236da129cd670546351a124c3471a8109161ef89ba848714ec29686df007508fe091853d0b7e072c70541cf847e0cf40e7423f993a0ca464b423b8c0637ba11cc1c500f908c6118832d171d08c6194833f1775089e09190cd0755088e28385a084373a540094213914e002442b41dd83ba196a108ca990012268a091c8a900122162040c0810245045657e8009138101ee4ec8009130500b60908115005a01ea107c20f05360aa4687420f99c60a8c67740e9854e0ad4149408181d202020eec1dd06720c9c65341d18bbe1b0c89041718b520fac718407d929a1b8a00fc07d02e1004600f80110192129a06fc0df03a22f5c12d8cec83cf03640f341d181be093c1268bde839f0cac67241af85960b24107827a8333005c1a741518fce1d1c3f283af0fc638840ce813f02ce3a9489981b2821b44d4706876880ef04347a48076821b04340048ada80ef00244538076823f050c36b40778b6601dc01d40979e061d140604077907616cc03b81d1012e15942cb8009023e244c50f8b8901a62c24266815102a6159c24681990f661ed43df87e50956145c77a4199891a02dc0e19141094a10f432685110cf61a943af4151801216cc0e8809717122c242668a991f66050c111411f80ee16cc0e889df012d01de04b8565219a20ec021810d02de002456d8311034e104c0ff807702a2149c3e582110381043608683a70b6607440218887000904362d983a703a2066408f85b314d240840864199823e16cc1d381d114d200ea08fc5b3074e047c0e841859ec6451a08fc11f0a921b442d9819f00122c4401d84ed033212ec0c2820516023bd43f18f9b161243a43738bd4830b047c36885b30086001485a8199097600245888549033e0d243f287e70c5a1e7458084771eba1da425b8137030906662d9803b00122c440218005012e213c580887109ae224c06881af1de1047e2d98043000a42d404b8009039a22a408f41858d26073a098c199059504b60b781d90eca16c40989011025905ee69183691a2d025e0bd8185012d04e6072813882f716cc0bd8adf030a16cc0e8c009034a001444281a187b62b6a0c2c1a10b6607a4109914d030a08340e6838f03a106161098185066a08820c2c1d10426086c0c242138b6600ec2d9800912d2244c2b391010fca18b473e85030425088e73e8eee83430c040d085b30075068674181a084430024588421b8d82) (ReplayFast.packedGroup 6 0x7e0d281730d8a008c00f83a88047001c0b986c5076e010c0078565007e00540f28023004e160401c402782e6001c1db8023032e01c40c480270a7a04cc2068c1c807f389435a8196804f05cc0bf83b7000e084c038822b0185008e08d8070803f0f0418a868b0d8a05cc104817f076e159402182131e2e1db46f9805d007e141c1a986a5004e007c116868b000e084c029401f8b1e09cc2498252802f3f3429a905c801f003c3058007003e19ec34184c10d26010c10989430ebe1a7c101801500ae14040a08eef1625003e00f80170106001c33d8263003a003c011908701920b44038408384d2010c10186ed039e3cec7e64023803e003c774826304d2001c341867b05a202f200fc0170d260054408801f02da1e140a682850a01007e00b8565003e084c0438083011a081c0138023011502362b2801f000e084c046408384260354156826901063e24052808a810f005c2b2801f000e084c00a8087055a030c38c8fc2811b09a40388083004e09f40d24087802e001c0218015034a1ac416482b9040e065410982fd010e057c34f84eb0ecd022e0d2827d002a16b4338849101da0ad442e80b1077614e429780a904461e12043ce0f011a05b41d68f06802f00540f18869008600540f181e5010e09a410388ff0c16001c109801702be1a7c13840538afe094a00bc1a5074e010c0438269040e23fc87c860b055a056c1c380f50aca060411a86d1000e005c0d4814d0d660744344868701160b6c16c8fc9028a3bdc23187250132024c5b28b7116de2dac0298b5081332f0c5d38b7717720f545b140938126027c1368e4b0efa0bd45ba8b5b07e62ed2049cbab174204ec5ac408f84060e4403fc39712d101a61258c02804b099401240398d2e00e2028c203002a07940e7403980d2263a016c1cf0405008e0d581a480270a3c1098def0d1639942ab8098800f001c14782a50086084c009866f04b60c14838831d0e05004e00a8043000e00ec147821304fe1b8c06085571bdd001e01180070cf20a3c152801303f600e41588213040600540d283050076159c02b850f04fe01fc0f1896911ca04f464c8c251936325c6518ca1049e39aa011c0070cf20a3c1528213002a008c0d28305005a00ec13f8f02805b00541098679051e0a940d283050ace143c02b8013011e0ac40f18051005a30ba047c6790072084c00a803b0da209fc03f81e31a1a2f6c671864b1a2101fe00a8f03007500967c9883c8047001c33c828f054a004c0fd8043042600540d28305004607940128ffb01260aec172807f045209dc01d827f1e06070c0ae407f807e023c03f82328127084c0d280070cf207ec00a8013004607940128ffb007e06ac14782a5060a00e402f826305b208a412c83d0804b010c1098679051e0a940d283050072005406f8025007620f413f8f03045205740e18276804b037c04e4023851e001c2738b5f01ea008c0d283a70cf2004c0fd803905620054028809303c60464012409381be0bd43c0877d1c76392c1008cfb03de30d2012c04304260a3c15281a5060a07ec01c801505760b94134807f04ee08cc012873480ff005441c803a80a3139c1098679051e0a940d2830503f600e400a8ffb022e04841728051010e017e624883c80a3010c109801502ba3f041148277004b070c01d4023842619e414782a5034a0c1400981fb00720ac400a80231ff6014407a84e7022e04841728c2b051e009433c81fb0072084c00a8ce919e23384735803b006a08d413f855701361b6c283881e80a30794615856700ae143c016c0b7122500965af847d017e14140f840238cf20a3c0fd80390562005401284e716be008a012c1e517ae33c46708c2b01be1652011c1a5074e19e40fd80390562005407a84e700460094725877d00ae0bda012c1ef04de18d4625402397c634e469a846d0c4d001e00980d103f600e41588015004606941d38025028a00b402881e303ca063407a800700be311469b81ef04ae0f3202fc24d05ea1e043be8e3b1c9608046cd81ef18e9014601c80d10d36080a016c2031a8a0ca46d040258072034466582028047008c14782131f4e09dc0d28213002a0964785803a80470a3c15282131446096c0a581a48027004c03b8213002a0a3c0da850e80270ac4109802d002601fc0728126802700b40b78013004611342d880390562084c00a80a1034a16840d380250f4a2e240758093015a07fc028808300bd02b60d385b109f23a5473783c11ef5024e00a85a1034a07ec01c80430426080c0c782a5051e125413385df025643246f382310159017e0098015005a00e40688023014206945c484eb004a03bc06987a50406010c03381990dde024c02f8ccb10fa0b74871817505f1028620981a480bf29245218a570ade2942016c023002600b40d281fb0086104c0d3805f2192180c6f786f107a100b601180d103f600e40218213002a06940ae8413034e2b7c01282e7005a19e4135402d834a104c00a80251f2a080c0218121199604e411d82428047069427980130b6207ec1098413034e008c50f816f1712156407780ad0bbe1bc4231868d07a1008e0d38413002606f406881fb0086084c00a89cf16fa008c2968187051e00b47d28fcd07a21a243af82e7014203c40e584eb02f500b600a8413034e273c0bc802316fa07ec15880430426))) (q (q (ReplayFast.packedGroup 6 0xcc74b4005800e00140038dab1ec6377c036803d182203ec0808c9118da001c05180c9008e0b5c14b403d800e030c01e80971b5601b42718dd919fe3f2c42981311922097c6c0843303f9030e0038dab1ec6377c636829901f20b5c6484097800e36ac6ea810518da03fc64881071f963042047c007052d020e0038e1d0009012602480ce80cb001c0324071800e10cc6d5406d800e1a0c032c4e90009011602080f104be174c10b4001800e180c15b800105f60aba000c007008a0adc3018031000201b40328361170618ec1628cff09d2088a036c0070c060adc0188001008a01945c182bf0c760b1467f80cf0446141c85b8fbc8003001c27b800103ee18fc12940658c060bea00dc885042a006a02fc0070a2a04aa029cb1300da244a021c007035d00fe0038004805b001c3e340158532001e0a78015000e00ea011c96909ea2602007c75f04f63e8412940078046001c0074023802a015c011801505bd008e0ac80c0803706844dd40178036084c00a802d044e00c400b860504a618fc15790051d0e10ba00bc02d044e006c00a8023055e005c86484af19fd005e80e81bb002d008e011802c8073029c067402d803617f4041401b803600762ae801c803f046414c401d8d0a01f200bc01501cd003e00a808f1079001e01c80c1003e0304021802d1d1e43dc0d680070aca003c7e68535002e00fc00a8191003a3e241644017805a0304021812d03b2005a028c05713fd00960328024805b00b401cc00f00a200e2016c02d018204b400fc1ad003d014604b8202805b069425180c1001e00542b2802d0322389440890cd035a001c3588071131a08cc012402d834a010c060800f0d6a017c01682030e2e1594866801500a2104c36e836b1ff210ac21b805280bf010c060800f0d6a204400a818d00bd025e1c883811581003e060800f1e0614ec0df86bf012e065441c8213002a079413a81ad000e19ec0d280c304f6182c13182dd143d030e00a80c309d5003e0d2814d031a03040d687a5001d05360608f03034a1afc29d88390086084c134804b21a20adc305814d001e09641404159835a003a0a9c077137503960728773052903ce07982bc807f15940b7803e829f3d240d2414b93960024587412780120bbc4c940cb8012143c04689d4814b2c4c084818b02ce26ec0ce80a507ee032c2058ac1024e38243f187ed1c421cf47998ea5038e034c26c867115f20aec17482eb1481049e2698b00814b26ec7be8757075e029458981270d3902964dd819d160226ec05b81b3014904a654c89bb170e053c70e8b110d5e1a540a18f51038e04a41ed8adb0296244c0a98cdf02ba1c3439a83ff031603cc64a414b95322e1c0e68727029504a65c3814f1c3a2c447a881c713762a640a186950d5e00546eb8cd702ba04a40a9c4c71601053e2dc8b87039a05dc54c81c7029e2c44357869502962e1c0e689bb1c6e1f24710862d0982054c0c5819d0e4e244c28f83b11e660fdc32c85bd02d62b020a9c55f1c6e1f243df84c1002a0ffc56d83db070a2f0456088b11da6115c32c84a91601053e5c381cd0b3e053c6048b87039a2a641c28ac102a605562dc81c682a713cc2a9814f1162115c366818b0432244c4dd819d098205dc81d414f9532052e1cc896881db131c0764059816e16745b48f6b087e01620a2c5031c0e06ca088c1f303ee0a5a078c25f1ff1022e107808b05460a6c6b240ed8b3a02dc1b98325026e1ecc1ba409b81e203b2037c55f1cf5015602a809b11b20444004806f084d04ee0ee81b1042104e64e488e9098e271206bc0d7163104ce004808d132904be2b28290825706e4108405383ca014c51f412789a6159a090c1211229048e3228639052d0486090891300121c4447141218126244a08cc6450cf5045e560838f12d103de4b28009126503c63c6828b05423642077c63906c103b63c6828918a9039662b80e518d503ae12e888281cf070419d821081cb0a2462f407980f20962070c23d1c910356057863d052d016e2cf805a81a3153c0c140c78996079a03cc5e100f1030e15281d6817f131c1f040bd802a0752046c6f7011a1824048408d8dee024400480bd137e387426e85530b3e024c04689c7017e062c604893501c202f42a98bd0817f11640048403029d02f600489bf011a1bdc0488009139a024c268843f017e02f40e340bf8a8210fc04980c10d261da43e780b108e502f62ae801509ba3a9c2bc8f690a6e222c44d40b18f9e1ee43e487bf087e166483f80f705fd024e00488e7002a02f42ae8a7b09d21c9c7318e1d0812164400489c310ae24d40c589c7139a123420184ed02e226bc0588fa7210e1a0440d86390ebe09ec1b080930db61ac411d80a8816300244e689c301ce027c84d8f41098602c205ec6f7012102c62188db0815b089403c876f04ee038c14b405d84ee048a010c15500ba167c2af80c50042415c0d88e7b225102a62bd8806814b2084588405581ea026c004805480f3177c2e980788143028412289a2814300241f28a98813f08144df409da0e226aa04dc1a3080d026600488e681270984187408d8012270a045c08b1b69021e0468093010e2f92049c29f05462f9a046cc0517da0a6c608408b85523512043c2a917f9020e00a8cff054d01763518f1480a701dc4c7402783560f3a011c1c505f5) (ReplayFast.packedGroup 6 0x643938a27038e2c04833852b09d217042bd87030cb21c9c5c3801f228e04fc4b34019803627fc2dc81c700e226ec0db8b87013e0064587802315fd006604f8459137601c40ce81b70036031c23a801911fa0d2c1b9802300ce058c09b809901ed006603885b9170e027c01e8ab90eee1b3400c4023816e0c9421f87b320fd007e83384e9021e14ac2e086590a31006e011801b0b72007c5c3809f162a2c040e3854d0b4a11640128b111126043c32c8e3d15821ae40148a2b12d100a627681691d160c0a012c12904260372011c9bb003f002404e8009013e006c00f83891269007e2dc81c71386076c1d287271042034c47389cd0ade019c05883c28037007c004801b0da217e200fc1531625007616080428037107c61d800913a5005e09f805880270534067846b031d003e04b837100bd002e230822f0c41000e0d48213001e09fc4cc89430a1e000c108804f001201fc0048211162601dc4ff894302122c04001800b1d1e2b0406b816b14e200a4489809f0112139c012400f8006002c4a18211005a023c33d8683003a09e416a8671007e17f427180bd1bc63e240d180130095000e005800f007e005c00185fd0065000e005800f0036000c0a7803f002e1574108821304fe1b6c00f8e1d0386138c13b822904ca13a402d401f82ba08ec0b8833302b5006e007803f002e15740058a9d06f608e40194003801e00fc7b080170aba08d4005821104261b4400f8003066600dc011803304fe0a3c36d801b21ee08ec03c864e803705cc2fa8e970ed61d8c3f0877f01c238ac72d80f103120b6c0b64003803e003c01f8f511ec2005c2ae85ab0016250c10986d100a201c402a803304fe0a9414786db021601e437a800302ba0d5400d8507104203545f4858f0b2607240174003800603ea019c02d011e19ec2fd8130800708d41088213051e01e487b8003031a19e40af8105020e03fc0bd81a11f96066a001c5f5000638ac0bc87f705561d8c019817a80ab08740f0817480a3003c01f80170aba13a40a38e1d00f9007e007803f1ea2005c2ae800b1286084c02a802d032e007c0c0827f0d6202bc36d86f500a229ec011821d030d01460c185ab00e2014408280f9025603240bf85b71341015601f89430422006c0c3802300ae050402a8e1c80af061c01f8009011a04e449b812b134a0156271884280a307840bf40239286084407a84e91c3a008c0a0401b86aa087453d8de2801f028400e82350016084410986d104fe0a94147801b1e060e9c358819700a21a0400780570ef6392c71d877d1cba01541978343040201ea02bc19700ae0cbc1a1806d00f639743c087ff010a1e5466d8cd9000632e2042cdc31b8a17d4715407b997e1e546cf406d8c0208043b587630fc21dfc72e806d0c4a1734308826f1b1d01b666087951b45015e02a805708621224036400f885e401423c81c3001d01b60368d691a7a17cc13785cd0c4901b67f88d390be638aa02bcd351fe2358a02ac1971a8e34c46a586350c2209bc3bd87ff0c56189423285f3085e350a028c00b003a006c3588197042609fc781828f046a084436886790ebe070c0ae900500a201540d28ca504760a7202ac43102820bcc6568cb1195e1e04234842480a30cbc1a1834500a210c417987811c7608046648def19b90146661823b19750076005808f01421ac400d40038bea38ac3fa87f71c961d8c7f680031d2d002e00581a9003a01b400a80b30d06130402a89430422015c287850102862c4c03b853f0b460142036c6b101090156005867b0386036c060401d801606a4109855d003a167c5f4850b01c6070c138404b80f604cc03640139452004a011c0930211004e53d807100aa05bc06781270281002e0d4800b042609fc4cc400d811a0422005c1a903d60acc147821304fe250c011880320a2002c0068041007e015c287801b162601dc0098c3f15c604840f280f28027250c2b390510096200c0f582110c4e047c28085570a16288400980a880473c0c4a18211042600fc02b850f0ace008c00d813d00f22c4c0f189ff014a059c09082f115f21b5c014850107ee035c0e180ac8353005c0d5402592860094243407988261ac403c81a88357028401f401f854a007a042c01b007d017e000805e800f001c042401f800e007a072c00701c9044600381108137001c04d4123800e048a06ac00701a9021e0038086815b001c056405d800e0172054c0070151009e00380268117001c04541a9800e0b1a008c0070021069e0038240834b001c12440e9800e03a2098c0070261068e0038250805f001c01741a1800e08da0cdc0070ae906660038db2832f001c1574195800e09520c9c00718cd06460038d90831f001c6d2418d800e33520c4c0071b7d061e0038ca88307001c5c54181800e310a0bfc00719cd05ee0038c2682f3001c65b4175800e327a0b9c0071b7905c60038cbc82df001c5e9416d800e36ea0afc00719a1056e0038d9c82b3001c6d4414f800e35020a6c0071b4d04ee0038c68825b001c5e3412b800e356208cc007181903ee0038cd281e3001c6bb40e7800e316a067c00717f903260038c808187001c6c940a3800e2fe204cc55f0325025e0038371027501d6375807480e30264489406d91e60e544c7403d95f6243c57f89f515e211d44b0400580e2001403689128067)) (q (ReplayFast.packedGroup 6 0x2c4409f80250017182404f4007800e04240028009042607340078b131ea2071c580800d09d21c9c4b48e1d162204fc0b2818b0c8e0e640128adb0422027c0058e81016602ec2be81471f4e1ac402e831303290036038800d000a00240078b13000e2c0405b8f51038e0734084818b033a0c941b988fd01da1d243d9813700ce2c440d9914109da150c4b4843d1126157c271806f09022b0422b8b4a801b0014004800f16262c047a881c700e2131c05b848d07c600342cf8b110026027c77384e303b625a400a84a50c9a1a0a00ac00500122c4458080b7039a1edc3de85cf0ea60e3c1d0850303662b040278695033e381456d4013800a00240078b1316023d440e38011898e02dc0308017078a0162006c0050012003c5898b011ea2071c03884c7039a30245f48969013e154403586d91caa1eac3df8f0505fe0e3c1d0865901a62b043ee804e800f001c000400b800a062c0048969033a193c58886d50289001e003806300e1001e0058007000a00247a4805b15b5002e00280090031001e0028009000e00cc5604007803600ac002800906ce2e1c08b81cc800b0014003818b0016042400d8ee70001001e4dd80cb000e26ac002800f13a22e1c7a88ee7039a071c4e1809f1042031c4e6801f00e1002e00589ba800b00140388011001900164dd80050212004c07a808d03c9004e00681db000100460ef8000800b000400681db031626ec1098f511e92071c4e18005135d003e2d98000801b24d400389ab071226ea005c08d0001001e00089bb20e20032002c3fb0e4e01c406c80cd16161d6c3e282ff013e2fa4271857b214a01d4365827703d900060008f4901fa00142fc800700ee00048388071000a07342fc80fd0a9200241068adb13fe10140b585e500a613347cd81c6800f00047a48001000e0c0400285f90012073407e820d1f5215240c581c715b605ac20285e5098a00da003d07100010016000800510c61b043a08943187600fc05582130036078c73c80730a5214b402780c10d421a9c00386770f1e3bec2c4858d05b209c40058c490d0219d47128351009a025415984eb026a0202003c94301821a9c14186610525001640880018076030400080fd000e00ec00186a70ace001413d86a90a021a4c3a08028800f229c38888d0800b178c152827080030004002863f03ee00ec001828300620016000803b0006001433d86450cd6003a000c03b00060004088808f000e082c06086a104e1001e047801503f200ea000c03b000e03040008010800f001c01d40118076000c35080db0c9a004435485010d2600fc34084c1002618ec2b39061003a027c01a8ea30166026a00ec003095a1a8406d835103e61a9c3a58881008201147fd82e50ede009c10d8420802700ec00186a706c1004601d80030d421a9c0fb875f05f619ea007c1f30505001e0018197000e0044007808f00260a3c4c6812f003a07a401090bf050500860278e8901bd00760cb800f000e023c009828f00221574148401399fe065a008c2cb0021001e0098197011e001c0e680b30d0219bc338809100761c9c0b2864f200a289c2a1801d013e015435b81c712d20344580401d89b63b9a003c0030026003c340866b000e07d41414013832e0474009400f801e048c340400f803a003c09185dd032e023c08e811305ca0a94161826904650076047819719fe0a92007c0130246065c7e582e505ce023c00782a4802709a402780eb0b0e01a45f5400784c60082002c02d011e001404380a700260b32002c08f005a029c0248067000a001c00e802d0906139c67f401d813e11ac045801d0059004e08d8042800f0664151819905363582002c02f000a001c8028083005e00140038013085d001e01c803f09d2001a01cccff005d004e271803e800b00bc67f908700ca0014017809f0096011c7298013051a00e401e80a28097027c043808b08de069a01ec19108d6030a017c03f007a13a4017403d807a00bc0288124807b012c0cb803d1ca600f404f804b01ca017c036846d00f100f601e802f09ca00fa03cc12d0516028a036c1930516064201ec04b032e181c01e404b805e019409282d70d0100be038802f0096005416b867a809701c4017806d032e0b3c025406d80e2052403c806d01ca00fc271809f1ca6017c2368101032501e6067812d05da02d405c89b280bf033c02f815880db01b403c814d0206039a03cc107020204ea036c0cf02320414096405f88da063a003c483000e027a02dcb0113760f8c4ff805b01ea0dcc07681370442002403881bd00be079407e84d31e8a14fc3f181511c4225a4749856307d22b0202fc22109da067c0048f5109c6071c3ef80bf0c9a1ba41718b1880b73d440e3405781d204c202ac9bd12d62cd40b0813f087e427200bc9bb1602005c4b440518cfa0b5c00a401789a2005a025cf9304ca013a01ec0ef0d0100de0e681150e262c02019c01b17d215ec0be4029821a027a011c3251b71008621b804e8033006c4ff801b0032193c3938071104226ec5c3809f033a05540768aff018e2ae410f86cd0ce600840bb40198b7226ec00d809f003200a40f089ff038e157c03881b7170e008c0a58b2d018e23f41b98d5d1575008e0388023160100a64dd8b87013e1c9c513815516021c9c012813f12d100962618184803316e44dd8b87013e) (ReplayFast.packedGroup 2 0xe000400580050012001c000800d14f63d440e38003001e2c44580801100e1003e2ae859f128e1aa45f48157089203148538056801b062c00386d1000216cc00280090e2a1fc43c18b011ea2071c0068071004623f414382f30c12091a006c005001200045808f51038e001c393864f12d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24818 : (runProg 6 (evenMask 217) (s24818,get4 s24818 0) p24818).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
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
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 30] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  intro h16 h28 h62 h64 h78 h87 h88 h92 h96 h102 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s24818 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3811,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,(R Z5276 u96 96),Z906,Z906⟩,⟨Z1579,(R Z6823 u88 88),Z1579,Z1579⟩,(R u49 Z2532 49)⟩,⟨⟨Z179,Z4460,Z179,Z179⟩,⟨(R u87 Z1083 87),(R (R Z5501 u62 62) u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,Z7073,Z1885,Z1885⟩,(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z365,(R (R Z4836 u62 62) u126 126),Z365,Z365⟩,⟨Z1260,(R (R (R (R Z5766 u62 62) u96 96) u102 102) u126 126),Z1260,Z1260⟩,⟨Z2177,(R Z7329 u16 16),Z2177,Z2177⟩,Z3252⟩,⟨⟨Z565,(R (R Z5056 u62 62) u126 126),Z565,Z565⟩,⟨(R u28 Z1415 28),Z6298,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2320 109),Z7535,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z958 u23 23),Z5321,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R Z1621 u96 96),(R Z6885 u16 16),(R Z1621 u96 96),(R Z1621 u96 96)⟩,(R Z2626 u116 116)⟩,⟨⟨(R u1 Z206 1),(R Z4566 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1109,(R (R (R Z5630 u62 62) u102 102) u126 126),Z1109,Z1109⟩,⟨Z1965,(R (R Z7183 u16 16) u116 116),Z1965,Z1965⟩,Z2976⟩,⟨⟨Z397,(R (R Z4892 u62 62) u126 126),Z397,Z397⟩,⟨Z1305,(R (R Z5805 u62 62) u126 126),Z1305,Z1305⟩,⟨(R u43 Z2224 43),(R Z7367 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3324⟩,⟨⟨(R u45 Z634 45),(R Z5124 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u28 Z1433 28),Z6424,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R (R (R Z2381 u78 78) u102 102) u126 126),(R Z7637 u88 88),(R (R (R Z2381 u78 78) u102 102) u126 126),(R (R (R Z2381 u78 78) u102 102) u126 126)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4084 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,(R (R (R Z5380 u62 62) u96 96) u126 126),Z995,Z995⟩,⟨Z1743,(R Z6934 u88 88),Z1743,Z1743⟩,(R u113 Z2718 113)⟩,⟨⟨Z272,(R (R Z4687 u62 62) u126 126),Z272,Z272⟩,⟨Z1141,(R (R (R Z5670 u62 62) u96 96) u126 126),Z1141,Z1141⟩,⟨Z2049,(R (R Z7233 u88 88) u116 116),Z2049,Z2049⟩,(R u107 Z3031 107)⟩,⟨⟨Z475,(R Z4942 u96 96),Z475,Z475⟩,⟨(R u28 Z1323 28),Z5856,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2244 43),(R Z7425 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3415⟩,⟨⟨(R Z747 u16 16),(R (R Z5167 u78 78) u102 102),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1499,Z6594,Z1499,Z1499⟩,⟨(R Z2485 u128 128),Z7703,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4216 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5415 u62 62) u126 126),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u107 Z1830 107),(R Z6978 u88 88),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u87 Z332 87),(R Z4759 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5730 u62 62) u102 102) u126 126),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2085 120),(R Z7294 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R (R Z3102 u92 92) u116 116)⟩,⟨⟨(R Z511 u78 78),(R (R Z5013 u96 96) u102 102),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1356 u92 92),Z6008,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2276 107),Z7470,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3488⟩,⟨⟨(R (R Z824 u78 78) u96 96),Z5236,(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1531,Z6779,Z1531,Z1531⟩,⟨(R u113 Z2514 113),Z7797,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5289 u102 102),Z922,Z922⟩,⟨Z1588,Z6833,Z1588,Z1588⟩,(R u113 Z2556 113)⟩,⟨⟨Z185,(R Z4484 u102 102),Z185,Z185⟩,⟨Z1097,(R (R Z5596 u62 62) u126 126),Z1097,Z1097⟩,⟨(R Z1889 u116 116),Z7119,(R Z1889 u116 116),(R Z1889 u116 116)⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z375 u16 16),Z4854,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (R (R Z5772 u62 62) u96 96) u126 126),Z1279,Z1279⟩,⟨Z2201,(R (R Z7335 u16 16) u88 88),Z2201,Z2201⟩,(R Z3262 u128 128)⟩,⟨⟨Z592,(R (R (R Z5071 u62 62) u78 78) u126 126),Z592,Z592⟩,⟨(R u28 Z1419 28),Z6306,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2325 109),(R Z7571 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3559⟩⟩,⟨⟨⟨Z35,Z3890,Z35,Z35⟩,⟨(R u87 Z969 87),Z5346,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u64 (R u28 Z1632 28) 64),Z6910,(R u64 (R u28 Z1632 28) 64),(R u64 (R u28 Z1632 28) 64)⟩,Z2652⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4584 u62 62) u96 96) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1113,(R (R Z5641 u62 62) u126 126),Z1113,Z1113⟩,⟨Z2017,Z7193,Z2017,Z2017⟩,Z2988⟩,⟨⟨(R Z404 u88 88),(R (R Z4903 u62 62) u126 126),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u28 Z1309 28),(R Z5820 u102 102),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u107 Z2228 107),(R Z7399 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3353⟩,⟨⟨(R u109 Z663 109),(R Z5133 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1467,Z6434,Z1467,Z1467⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7655 u88 88) u116 116),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4104,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R Z5392 u102 102),Z999,Z999⟩,⟨Z1756,Z6942,Z1756,Z1756⟩,(R u113 Z2726 113)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z4721 u62 62) u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1145 u88 88),(R Z5686 u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2054,Z7241,Z2054,Z2054⟩,(R u107 Z3041 107)⟩,⟨⟨Z484,Z4979,Z484,Z484⟩,⟨Z1338,(R (R Z5866 u62 62) u126 126),Z1338,Z1338⟩,⟨(R u43 Z2248 43),(R Z7430 u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3451⟩,⟨⟨Z752,(R Z5177 u78 78),Z752,Z752⟩,⟨Z1513,Z6724,Z1513,Z1513⟩,⟨(R u49 Z2493 49),Z7770,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3707⟩⟩,⟨⟨⟨Z158,Z4236,Z158,Z158⟩,⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z5435 u102 102),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,⟨Z1849,Z7003,Z1849,Z1849⟩,(R u120 Z2819 120)⟩,⟨⟨(R u87 Z336 87),(R Z4767 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z5741 u62 62) u126 126),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2095 120),(R Z7300 u16 16),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5019 u62 62) u96 96) u126 126),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1361 28),Z6050,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u45 Z2301 45),(R Z7480 u116 116),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3495⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5250 u102 102),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R Z1541 u62 62),Z6787,(R Z1541 u62 62),(R Z1541 u62 62)⟩,(R u113 Z2519 113),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3843,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z929,(R (R Z5296 u62 62) u126 126),Z929,Z929⟩,⟨Z1611,Z6852,Z1611,Z1611⟩,(R u49 Z2576 49)⟩,⟨⟨Z189,(R (R Z4508 u62 62) u126 126),Z189,Z189⟩,⟨Z1101,(R (R Z5609 u96 96) u102 102),Z1101,Z1101⟩,⟨(R u109 Z1931 109),Z7141,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2942⟩,⟨⟨Z381,(R Z4865 u96 96),Z381,Z381⟩,⟨Z1286,(R (R (R Z5777 u62 62) u96 96) u126 126),Z1286,Z1286⟩,⟨Z2205,(R (R Z7340 u16 16) u88 88),Z2205,Z2205⟩,(R u64 Z3274 64)⟩,⟨⟨(R Z612 u92 92),(R Z5079 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u28 Z1424 28),Z6350,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨Z2329,Z7598,Z2329,Z2329⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4004,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,Z5362,Z982,Z982⟩,⟨(R u64 Z1640 64),(R Z6921 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,(R u49 Z2682 49)⟩,⟨⟨Z244,(R Z4624 u102 102),Z244,Z244⟩,⟨Z1127,(R (R Z5652 u62 62) u126 126),Z1127,Z1127⟩,⟨Z2029,(R Z7197 u116 116),Z2029,Z2029⟩,Z2996⟩,⟨⟨(R u65 Z437 65),(R Z4912 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1313,(R (R (R Z5835 u62 62) u102 102) u126 126),Z1313,Z1313⟩,⟨(R u107 Z2233 107),(R Z7411 u88 88),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3373⟩,⟨⟨(R Z692 u16 16),(R (R Z5148 u78 78) u96 96),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1489,(R Z6458 u88 88),Z1489,Z1489⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7667 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3656⟩⟩,⟨⟨⟨Z87,(R Z4142 u78 78),Z87,Z87⟩,⟨(R u28 Z1003 28),Z5398,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z1780 u102 102),(R Z6959 u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,(R Z2757 u56 56)⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R (R Z4730 u62 62) u126 126),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u87 Z1187 87),(R (R Z5705 u62 62) u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,Z7259,Z2062,Z2062⟩,Z3052⟩,⟨⟨Z499,(R (R Z4989 u62 62) u126 126),Z499,Z499⟩,⟨Z1342,Z5956,Z1342,Z1342⟩,⟨(R u43 Z2252 43),Z7436,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3456⟩,⟨⟨Z773,(R (R (R Z5185 u62 62) u78 78) u126 126),Z773,Z773⟩,⟨Z1518,Z6742,Z1518,Z1518⟩,⟨(R u49 Z2505 49),Z7779,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3715⟩⟩,⟨⟨⟨Z162,(R (R Z4248 u62 62) u126 126),Z162,Z162⟩,⟨(R Z1065 u23 23),(R (R Z5462 u62 62) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1858,Z7007,Z1858,Z1858⟩,(R u120 (R u87 Z2823 87) 120)⟩,⟨⟨(R u87 Z346 87),Z4786,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1222 u23 23),(R (R Z5753 u96 96) u102 102),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7304 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z547 107),(R (R Z5027 u62 62) u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1397,Z6092,Z1397,Z1397⟩,⟨(R u45 Z2310 45),(R Z7503 u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3501⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5266 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),Z6797,(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,(R u49 Z2524 49),Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R Z5310 u62 62) u126 126),Z933,Z933⟩,⟨(R u87 Z1615 87),(R Z6869 u116 116),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u113 Z2613 113)⟩,⟨⟨Z193,(R (R Z4546 u62 62) u126 126),Z193,Z193⟩,⟨Z1105,(R (R (R Z5615 u62 62) u96 96) u126 126),Z1105,Z1105⟩,⟨Z1947,(R Z7175 u16 16),Z1947,Z1947⟩,Z2970⟩,⟨⟨Z388,(R Z4880 u102 102),Z388,Z388⟩,⟨Z1299,(R (R (R Z5788 u62 62) u96 96) u126 126),Z1299,Z1299⟩,⟨(R u43 Z2214 43),(R Z7362 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3318⟩,⟨⟨(R Z616 u92 92),(R (R (R Z5100 u62 62) u78 78) u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u28 Z1429 28),Z6414,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u45 Z2334 45),Z7602,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4052 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z991 28),(R (R Z5374 u96 96) u102 102),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6928 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2708 113)⟩,⟨⟨Z263,(R (R Z4668 u62 62) u126 126),Z263,Z263⟩,⟨Z1131,(R (R Z5664 u96 96) u102 102),Z1131,Z1131⟩,⟨Z2044,Z7220,Z2044,Z2044⟩,(R u43 Z3009 43)⟩,⟨⟨Z463,Z4925,Z463,Z463⟩,⟨(R u28 Z1319 28),(R (R Z5850 u62 62) u126 126),(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u107 Z2239 107),(R Z7418 u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3393⟩,⟨⟨Z696,(R (R Z5154 u78 78) u96 96),Z696,Z696⟩,⟨Z1495,(R (R Z6476 u88 88) u116 116),Z1495,Z1495⟩,⟨Z2479,(R (R Z7680 u88 88) u116 116),Z2479,Z2479⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4184 u62 62) u78 78) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1007 28),Z5405,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u43 Z1789 43),Z6967,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2787⟩,⟨⟨Z309,(R (R Z4749 u62 62) u126 126),Z309,Z309⟩,⟨(R u87 Z1191 87),(R Z5714 u96 96),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2081 120),(R Z7273 u116 116),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u64 (R u28 Z3070 28) 64)⟩,⟨⟨(R Z506 u78 78),(R (R Z5000 u62 62) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1352,Z5980,Z1352,Z1352⟩,⟨(R u107 Z2272 107),Z7455,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3463⟩,⟨⟨Z808,(R Z5198 u96 96),Z808,Z808⟩,⟨Z1522,(R Z6766 u16 16),Z1522,Z1522⟩,⟨(R u113 Z2509 113),(R Z7787 u116 116),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3724⟩⟩,⟨⟨⟨Z172,(R (R Z4306 u62 62) u126 126),Z172,Z172⟩,⟨(R u87 Z1071 87),(R (R (R Z5486 u62 62) u102 102) u126 126),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1864,(R Z7029 u116 116),Z1864,Z1864⟩,(R u120 Z2869 120)⟩,⟨⟨Z356,Z4801,Z356,Z356⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (R Z5759 u62 62) u96 96) u126 126),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7323 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u64 Z3213 64)⟩,⟨⟨(R u107 Z556 107),Z5044,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R Z1410 u92 92),Z6182,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z7531,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3519⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5271 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z6809,Z1573,Z1573⟩,(R u49 Z2528 49),Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3813,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z907,Z5282,Z907,Z907⟩,⟨Z1582,(R (R Z6824 u88 88) u116 116),Z1582,Z1582⟩,(R u113 Z2553 113)⟩,⟨⟨Z181,(R (R Z4464 u62 62) u126 126),Z181,Z181⟩,⟨Z1093,(R (R Z5506 u62 62) u126 126),Z1093,Z1093⟩,⟨(R Z1886 u116 116),Z7086,(R Z1886 u116 116),(R Z1886 u116 116)⟩,(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z366,(R (R Z4847 u62 62) u126 126),Z366,Z366⟩,⟨Z1275,(R Z5768 u96 96),Z1275,Z1275⟩,⟨Z2178,(R Z7330 u16 16),Z2178,Z2178⟩,(R Z3258 u128 128)⟩,⟨⟨Z567,(R Z5057 u78 78),Z567,Z567⟩,⟨(R u28 Z1416 28),Z6300,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2322 109),Z7536,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3880,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z959 u23 23),Z5324,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u28 Z1626 28),Z6892,(R u28 Z1626 28),(R u28 Z1626 28)⟩,Z2648⟩,⟨⟨(R u65 Z221 65),(R Z4568 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1110,(R Z5631 u102 102),Z1110,Z1110⟩,⟨Z1966,(R Z7185 u16 16),Z1966,Z1966⟩,Z2982⟩,⟨⟨(R Z400 u88 88),(R (R Z4896 u62 62) u126 126),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1306,(R (R Z5809 u62 62) u126 126),Z1306,Z1306⟩,⟨(R u43 Z2225 43),(R Z7371 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3325⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5125 u62 62) u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u28 Z1435 28),Z6426,(R u28 Z1435 28),(R u28 Z1435 28)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7638 u88 88) u116 116),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4088,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,Z5385,Z996,Z996⟩,⟨Z1744,Z6937,Z1744,Z1744⟩,(R u113 Z2719 113)⟩,⟨⟨Z276,(R (R Z4688 u62 62) u126 126),Z276,Z276⟩,⟨(R Z1142 u88 88),(R (R Z5678 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2050,(R Z7236 u88 88),Z2050,Z2050⟩,(R u107 Z3033 107)⟩,⟨⟨Z478,Z4947,Z478,Z478⟩,⟨Z1324,(R (R Z5860 u62 62) u126 126),Z1324,Z1324⟩,⟨(R u43 Z2245 43),(R Z7427 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3417⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5170 u62 62) u78 78) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1503,(R Z6676 u116 116),Z1503,Z1503⟩,⟨(R Z2486 u128 128),(R Z7713 u116 116),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4220,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R Z5417 u62 62) u126 126),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,⟨Z1833,(R Z6980 u88 88),Z1833,Z1833⟩,(R u120 Z2816 120)⟩,⟨⟨Z333,(R Z4763 u78 78),Z333,Z333⟩,⟨(R (R u87 Z1196 87) u88 88),Z5735,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u120 Z2092 120),(R (R Z7295 u16 16) u88 88),(R u120 Z2092 120),(R u120 Z2092 120)⟩,(R (R (R Z3103 u92 92) u116 116) u128 128)⟩,⟨⟨Z512,(R Z5014 u96 96),Z512,Z512⟩,⟨(R Z1357 u92 92),(R Z6012 u116 116),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2277 107),Z7471,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3489⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R (R Z5245 u62 62) u126 126),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1533,Z6780,Z1533,Z1533⟩,(R u113 Z2515 113),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3825,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R (R (R Z5290 u62 62) u102 102) u126 126),Z924,Z924⟩,⟨Z1591,Z6849,Z1591,Z1591⟩,(R u113 Z2557 113)⟩,⟨⟨Z186,Z4492,Z186,Z186⟩,⟨Z1098,(R Z5600 u102 102),Z1098,Z1098⟩,⟨Z1890,Z7138,Z1890,Z1890⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z377 u16 16),Z4856,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1281,(R Z5773 u96 96),Z1281,Z1281⟩,⟨Z2202,(R (R Z7336 u16 16) u88 88),Z2202,Z2202⟩,Z3263⟩,⟨⟨Z593,(R Z5072 u78 78),Z593,Z593⟩,⟨(R u28 Z1420 28),Z6314,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2326 109),(R (R Z7573 u88 88) u116 116),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3976,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z979 87),Z5349,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u64 Z1634 64),(R Z6917 u16 16),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R Z2653 u56 56)⟩,⟨⟨(R u65 Z232 65),(R Z4592 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1114,(R (R Z5645 u62 62) u126 126),Z1114,Z1114⟩,⟨Z2018,Z7194,Z2018,Z2018⟩,Z2992⟩,⟨⟨(R Z405 u88 88),(R Z4905 u78 78),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u28 Z1310 28),(R (R (R Z5821 u62 62) u102 102) u126 126),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u107 Z2229 107),Z7402,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3357⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5136 u62 62) u78 78) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1468,Z6436,Z1468,Z1468⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7656 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3652⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4116 u62 62) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z1000 28),(R Z5394 u102 102),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1772,Z6943,Z1772,Z1772⟩,Z2731⟩,⟨⟨(R Z296 u102 102),(R (R Z4722 u62 62) u126 126),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1147 u88 88),(R (R Z5691 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2056,Z7242,Z2056,Z2056⟩,(R u107 Z3042 107)⟩,⟨⟨Z488,(R Z4981 u96 96),Z488,Z488⟩,⟨Z1339,Z5867,Z1339,Z1339⟩,⟨(R u43 Z2249 43),(R Z7431 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3452⟩,⟨⟨Z755,(R Z5180 u78 78),Z755,Z755⟩,⟨Z1514,Z6725,Z1514,Z1514⟩,⟨(R u49 Z2494 49),Z7776,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3708⟩⟩,⟨⟨⟨Z159,Z4241,Z159,Z159⟩,⟨Z1042,(R (R Z5441 u62 62) u126 126),Z1042,Z1042⟩,⟨Z1850,(R Z7004 u116 116),Z1850,Z1850⟩,(R u120 (R u87 Z2820 87) 120)⟩,⟨⟨(R u87 Z340 87),Z4781,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1213,(R (R Z5745 u62 62) u126 126),Z1213,Z1213⟩,⟨(R Z2097 u102 102),(R Z7301 u16 16),(R Z2097 u102 102),(R Z2097 u102 102)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u43 Z531 43),(R Z5020 u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1362 28),(R Z6056 u88 88),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u45 Z2306 45),(R Z7481 u116 116),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3496⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5256 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1545 u62 62),(R Z6788 u116 116),(R Z1545 u62 62),(R Z1545 u62 62)⟩,(R u113 Z2521 113),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3845,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z930,Z5297,Z930,Z930⟩,⟨(R u87 Z1612 87),Z6853,(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2579 49)⟩,⟨⟨Z190,Z4512,Z190,Z190⟩,⟨Z1102,(R Z5611 u96 96),Z1102,Z1102⟩,⟨(R u109 Z1936 109),Z7142,(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2946⟩,⟨⟨Z383,(R (R (R Z4866 u62 62) u96 96) u126 126),Z383,Z383⟩,⟨Z1287,(R (R (R Z5781 u62 62) u96 96) u126 126),Z1287,Z1287⟩,⟨Z2206,(R (R Z7341 u16 16) u88 88),Z2206,Z2206⟩,(R u64 Z3283 64)⟩,⟨⟨Z613,(R (R (R Z5086 u62 62) u78 78) u126 126),Z613,Z613⟩,⟨(R u28 Z1425 28),(R Z6402 u88 88),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u45 Z2330 45),Z7599,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4012 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z986,Z5368,Z986,Z986⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z6923 u16 16),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,(R u49 Z2688 49)⟩,⟨⟨Z247,(R (R (R Z4642 u62 62) u102 102) u126 126),Z247,Z247⟩,⟨Z1128,(R (R Z5661 u62 62) u126 126),Z1128,Z1128⟩,⟨Z2032,Z7200,Z2032,Z2032⟩,(R Z2997 u126 126)⟩,⟨⟨(R u65 Z440 65),(R Z4915 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1315,(R Z5836 u102 102),Z1315,Z1315⟩,⟨(R u107 Z2234 107),Z7414,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3378⟩,⟨⟨(R Z693 u16 16),(R (R (R Z5149 u78 78) u96 96) u102 102),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1490,(R Z6460 u88 88),Z1490,Z1490⟩,⟨Z2435,(R Z7669 u88 88),Z2435,Z2435⟩,Z3671⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4144 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u28 Z1004 28),Z5400,(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1781,Z6962,Z1781,Z1781⟩,(R u120 Z2764 120)⟩,⟨⟨Z300,(R (R Z4732 u62 62) u126 126),Z300,Z300⟩,⟨(R u87 Z1188 87),(R (R Z5707 u62 62) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2064,(R Z7260 u116 116),Z2064,Z2064⟩,(R u64 Z3063 64)⟩,⟨⟨Z500,(R Z4992 u96 96),Z500,Z500⟩,⟨Z1343,Z5962,Z1343,Z1343⟩,⟨(R u107 Z2269 107),Z7438,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3458⟩,⟨⟨Z774,(R (R (R Z5190 u62 62) u78 78) u126 126),Z774,Z774⟩,⟨Z1519,Z6755,Z1519,Z1519⟩,⟨(R u113 Z2506 113),(R Z7782 u116 116),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3716⟩⟩,⟨⟨⟨Z164,Z4250,Z164,Z164⟩,⟨Z1067,(R (R (R Z5471 u62 62) u96 96) u126 126),Z1067,Z1067⟩,⟨Z1859,Z7010,Z1859,Z1859⟩,(R u87 Z2828 87)⟩,⟨⟨Z348,(R Z4789 u96 96),Z348,Z348⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5754 u96 96),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7311 u16 16),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z548 107),(R Z5033 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1407 u92 92),Z6118,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),(R Z7506 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3505⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5267,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1570 u78 78) u126 126),Z6800,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u49 Z2525 49),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,Z5311,Z934,Z934⟩,⟨(R u87 Z1616 87),Z6870,(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u113 Z2614 113)⟩,⟨⟨Z194,(R (R Z4548 u62 62) u126 126),Z194,Z194⟩,⟨Z1106,(R (R Z5623 u62 62) u126 126),Z1106,Z1106⟩,⟨Z1956,(R (R Z7176 u16 16) u88 88),Z1956,Z1956⟩,(R Z2971 u62 62)⟩,⟨⟨Z390,(R (R (R Z4881 u62 62) u102 102) u126 126),Z390,Z390⟩,⟨Z1301,(R Z5793 u102 102),Z1301,Z1301⟩,⟨(R u43 Z2216 43),(R Z7363 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3319⟩,⟨⟨(R Z617 u92 92),(R Z5115 u78 78),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u28 Z1430 28),Z6416,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u45 Z2336 45),Z7612,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,(R Z5375 u96 96),Z992,Z992⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6929 u16 16),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2712 113)⟩,⟨⟨Z267,Z4684,Z267,Z267⟩,⟨Z1138,(R Z5666 u96 96),Z1138,Z1138⟩,⟨Z2046,(R Z7227 u88 88),Z2046,Z2046⟩,(R u43 Z3016 43)⟩,⟨⟨Z466,(R Z4927 u96 96),Z466,Z466⟩,⟨(R u28 Z1320 28),Z5851,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u107 Z2240 107),Z7419,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3395⟩,⟨⟨(R Z697 u16 16),(R (R (R (R Z5155 u62 62) u78 78) u96 96) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1496,Z6526,Z1496,Z1496⟩,⟨(R Z2482 u128 128),Z7697,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4206,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,(R (R Z5406 u62 62) u126 126),Z1008,Z1008⟩,⟨(R u107 Z1815 107),(R Z6973 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2801⟩,⟨⟨(R Z323 u23 23),(R Z4752 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1192 87),(R (R (R Z5715 u62 62) u96 96) u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,Z7275,Z2082,Z2082⟩,(R (R Z3099 u116 116) u128 128)⟩,⟨⟨(R Z507 u78 78),Z5007,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1353,(R Z5984 u88 88),Z1353,Z1353⟩,⟨(R u107 Z2273 107),(R Z7456 u116 116),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3464⟩,⟨⟨Z810,(R (R Z5206 u62 62) u126 126),Z810,Z810⟩,⟨Z1525,(R (R Z6767 u16 16) u88 88),Z1525,Z1525⟩,⟨(R u113 Z2510 113),(R Z7788 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3733⟩⟩,⟨⟨⟨Z173,(R (R Z4308 u62 62) u126 126),Z173,Z173⟩,⟨(R u87 Z1072 87),(R (R Z5492 u62 62) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,Z7044,Z1876,Z1876⟩,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z359,(R Z4805 u102 102),Z359,Z359⟩,⟨(R Z1227 u56 56),(R (R Z5761 u96 96) u102 102),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2155,(R Z7325 u16 16),Z2155,Z2155⟩,(R u64 Z3218 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5045 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1411 u92 92),Z6206,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z7532,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3521⟩,⟨⟨Z883,(R Z5272 u96 96),Z883,Z883⟩,⟨Z1575,Z6812,Z1575,Z1575⟩,(R u49 Z2529 49),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3816,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z920,(R (R Z5283 u62 62) u126 126),Z920,Z920⟩,⟨Z1584,(R Z6825 u88 88),Z1584,Z1584⟩,(R u113 Z2554 113)⟩,⟨⟨Z182,Z4472,Z182,Z182⟩,⟨Z1095,(R (R Z5508 u62 62) u126 126),Z1095,Z1095⟩,⟨(R Z1887 u116 116),Z7098,(R Z1887 u116 116),(R Z1887 u116 116)⟩,(R u49 Z2902 49)⟩,⟨⟨Z369,Z4848,Z369,Z369⟩,⟨Z1276,(R Z5769 u96 96),Z1276,Z1276⟩,⟨Z2199,(R (R Z7332 u16 16) u88 88),Z2199,Z2199⟩,(R Z3260 u128 128)⟩,⟨⟨(R u28 Z579 28),(R Z5067 u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨(R u28 Z1417 28),(R Z6302 u88 88),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2323 109),Z7537,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3881,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 Z967 87),(R (R Z5325 u62 62) u126 126),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨(R u64 Z1629 64),(R Z6901 u16 16),(R u64 Z1629 64),(R u64 Z1629 64)⟩,(R Z2650 u56 56)⟩,⟨⟨(R u65 Z225 65),(R Z4572 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1111,(R (R Z5636 u62 62) u126 126),Z1111,Z1111⟩,⟨Z1967,(R Z7190 u88 88),Z1967,Z1967⟩,Z2986⟩,⟨⟨(R Z402 u88 88),(R (R Z4901 u62 62) u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1307,(R (R Z5814 u62 62) u126 126),Z1307,Z1307⟩,⟨(R u107 Z2226 107),(R Z7377 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3326⟩,⟨⟨(R u109 Z659 109),(R Z5126 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u28 Z1439 28),(R Z6430 u116 116),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7653 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4092 u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u28 Z997 28),Z5387,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1754,Z6940,Z1754,Z1754⟩,(R u113 Z2720 113)⟩,⟨⟨Z285,(R (R Z4702 u62 62) u126 126),Z285,Z285⟩,⟨(R Z1143 u88 88),Z5679,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2051,Z7239,Z2051,Z2051⟩,(R u107 Z3035 107)⟩,⟨⟨Z480,(R (R Z4950 u62 62) u126 126),Z480,Z480⟩,⟨Z1325,Z5861,Z1325,Z1325⟩,⟨(R u43 Z2246 43),(R Z7428 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3433⟩,⟨⟨(R Z749 u16 16),(R (R Z5171 u78 78) u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1509,(R Z6715 u16 16),Z1509,Z1509⟩,⟨(R u49 Z2490 49),Z7715,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u102 102),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1038 u88 88) u116 116),Z5431,(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨Z1837,Z7001,Z1837,Z1837⟩,(R u120 (R u87 Z2817 87) 120)⟩,⟨⟨(R u87 Z334 87),(R Z4765 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z5736 u62 62) u126 126),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2093,(R Z7296 u16 16),Z2093,Z2093⟩,(R (R (R Z3104 u92 92) u116 116) u128 128)⟩,⟨⟨(R u43 Z516 43),(R Z5015 u96 96),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1359 u92 92),Z6032,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2278 107),Z7475,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3491⟩,⟨⟨(R (R Z827 u78 78) u96 96),Z5247,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1536,(R Z6781 u88 88),Z1536,Z1536⟩,(R u113 Z2516 113),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5291 u102 102),Z926,Z926⟩,⟨(R u87 Z1609 87),Z6850,(R u87 Z1609 87),(R u87 Z1609 87)⟩,(R u113 Z2558 113)⟩,⟨⟨Z187,Z4494,Z187,Z187⟩,⟨Z1099,(R (R Z5606 u62 62) u126 126),Z1099,Z1099⟩,⟨(R u45 Z1892 45),Z7139,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z379 u16 16),(R Z4859 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1283,(R Z5774 u96 96),Z1283,Z1283⟩,⟨Z2203,(R (R (R Z7338 u16 16) u88 88) u116 116),Z2203,Z2203⟩,(R u64 Z3270 64)⟩,⟨⟨Z602,(R Z5075 u78 78),Z602,Z602⟩,⟨(R u28 Z1421 28),Z6316,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2327 109),(R Z7574 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3980 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z980 87),(R (R Z5350 u62 62) u126 126),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u28 Z1636 28),(R Z6919 u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,(R Z2654 u56 56)⟩,⟨⟨(R u65 Z233 65),Z4596,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1115,Z5646,Z1115,Z1115⟩,⟨Z2020,Z7195,Z2020,Z2020⟩,(R Z2994 u126 126)⟩,⟨⟨(R u1 Z414 1),(R Z4908 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1311 28),(R (R (R Z5826 u62 62) u102 102) u126 126),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u107 Z2230 107),Z7405,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3359⟩,⟨⟨(R Z665 u78 78),(R Z5137 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1471,Z6438,Z1471,Z1471⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7657 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4124 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R (R (R Z5395 u62 62) u102 102) u126 126),Z1001,Z1001⟩,⟨(R Z1778 u102 102),Z6944,(R Z1778 u102 102),(R Z1778 u102 102)⟩,Z2734⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R (R Z4723 u62 62) u126 126),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u87 Z1185 87),(R (R Z5696 u62 62) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2058,Z7246,Z2058,Z2058⟩,(R u107 Z3044 107)⟩,⟨⟨Z489,Z4982,Z489,Z489⟩,⟨Z1340,(R (R Z5868 u62 62) u126 126),Z1340,Z1340⟩,⟨(R u43 Z2250 43),(R Z7432 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3454⟩,⟨⟨Z758,(R (R (R Z5181 u62 62) u78 78) u126 126),Z758,Z758⟩,⟨Z1516,(R Z6732 u16 16),Z1516,Z1516⟩,⟨(R u49 Z2495 49),(R Z7777 u116 116),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3710⟩⟩,⟨⟨⟨Z160,Z4243,Z160,Z160⟩,⟨(R Z1063 u23 23),(R Z5446 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1853,Z7005,Z1853,Z1853⟩,(R u120 Z2821 120)⟩,⟨⟨(R u87 Z342 87),(R (R Z4782 u62 62) u126 126),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1215,(R (R Z5750 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7302 u16 16) u116 116),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z542 107),Z5024,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1365 28),Z6069,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u45 Z2308 45),(R Z7489 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3498⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5257,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1550,Z6789,Z1550,Z1550⟩,Z2522,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3847,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z931,(R (R Z5301 u62 62) u126 126),Z931,Z931⟩,⟨(R u87 Z1613 87),Z6857,(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2587 49)⟩,⟨⟨Z191,(R Z4516 u96 96),Z191,Z191⟩,⟨Z1103,(R Z5612 u96 96),Z1103,Z1103⟩,⟨(R Z1939 u102 102),Z7161,(R Z1939 u102 102),(R Z1939 u102 102)⟩,Z2962⟩,⟨⟨Z384,(R Z4867 u96 96),Z384,Z384⟩,⟨Z1292,(R (R (R Z5786 u62 62) u96 96) u126 126),Z1292,Z1292⟩,⟨(R u43 Z2210 43),(R Z7344 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩,⟨⟨(R Z614 u92 92),(R Z5087 u78 78),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u28 Z1426 28),(R Z6404 u88 88),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2331 45),(R Z7600 u116 116),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4042 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z989,(R (R Z5371 u62 62) u126 126),Z989,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6925 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2694 49)⟩,⟨⟨Z261,(R (R (R Z4644 u62 62) u102 102) u126 126),Z261,Z261⟩,⟨Z1129,Z5662,Z1129,Z1129⟩,⟨Z2041,Z7206,Z2041,Z2041⟩,(R Z2998 u126 126)⟩,⟨⟨Z455,(R (R (R Z4919 u62 62) u78 78) u126 126),Z455,Z455⟩,⟨Z1316,(R (R (R Z5837 u62 62) u102 102) u126 126),Z1316,Z1316⟩,⟨(R u107 Z2236 107),Z7416,(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3388⟩,⟨⟨(R Z694 u16 16),(R (R Z5150 u78 78) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1493,(R Z6466 u88 88),Z1493,Z1493⟩,⟨(R Z2457 u16 16),(R Z7674 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4152 u78 78) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R (R Z5401 u62 62) u126 126),Z1005,Z1005⟩,⟨(R Z1782 u102 102),Z6964,(R Z1782 u102 102),(R Z1782 u102 102)⟩,(R u120 Z2773 120)⟩,⟨⟨Z304,(R Z4741 u96 96),Z304,Z304⟩,⟨(R u87 Z1189 87),(R (R Z5709 u96 96) u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2067,Z7262,Z2067,Z2067⟩,(R u64 (R u28 Z3065 28) 64)⟩,⟨⟨Z501,Z4997,Z501,Z501⟩,⟨Z1350,Z5972,Z1350,Z1350⟩,⟨(R u107 Z2270 107),Z7442,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3460⟩,⟨⟨Z775,(R (R (R Z5192 u62 62) u78 78) u126 126),Z775,Z775⟩,⟨Z1520,Z6758,Z1520,Z1520⟩,⟨(R u113 Z2507 113),Z7783,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3719⟩⟩,⟨⟨⟨Z166,Z4263,Z166,Z166⟩,⟨(R Z1068 u23 23),(R (R Z5479 u62 62) u126 126),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1862,Z7016,Z1862,Z1862⟩,(R u87 Z2832 87)⟩,⟨⟨Z353,(R (R Z4797 u62 62) u126 126),Z353,Z353⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5756 u96 96),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7320 u16 16) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z3153 u126 126)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5034 u62 62) u102 102) u126 126),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1408 u92 92),(R Z6124 u88 88),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),(R (R Z7507 u88 88) u116 116),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3506⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5269 u96 96) u102 102),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6801 u116 116),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,(R u49 Z2526 49),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z936,(R (R Z5312 u62 62) u126 126),Z936,Z936⟩,⟨Z1617,Z6871,Z1617,Z1617⟩,(R u113 Z2616 113)⟩,⟨⟨(R u1 Z195 1),(R Z4556 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1107,(R Z5626 u102 102),Z1107,Z1107⟩,⟨Z1962,(R Z7177 u16 16),Z1962,Z1962⟩,(R Z2972 u62 62)⟩,⟨⟨Z392,Z4886,Z392,Z392⟩,⟨Z1302,(R (R (R Z5794 u62 62) u102 102) u126 126),Z1302,Z1302⟩,⟨(R u43 Z2218 43),(R (R Z7365 u16 16) u116 116),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3320⟩,⟨⟨(R u45 Z622 45),(R (R Z5117 u78 78) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u28 Z1431 28),Z6418,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2338 45),(R Z7634 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4076,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,(R Z5376 u96 96),Z993,Z993⟩,⟨Z1731,(R Z6930 u16 16),Z1731,Z1731⟩,(R u113 Z2713 113)⟩,⟨⟨Z268,(R (R Z4685 u62 62) u126 126),Z268,Z268⟩,⟨Z1139,(R Z5667 u96 96),Z1139,Z1139⟩,⟨Z2047,(R Z7229 u88 88),Z2047,Z2047⟩,(R u43 Z3018 43)⟩,⟨⟨Z471,(R (R Z4935 u62 62) u126 126),Z471,Z471⟩,⟨(R u28 Z1321 28),(R (R Z5852 u62 62) u126 126),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2241 107),Z7420,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3399⟩,⟨⟨Z724,(R (R Z5156 u78 78) u96 96),Z724,Z724⟩,⟨Z1497,(R Z6582 u116 116),Z1497,Z1497⟩,⟨Z2483,(R Z7700 u116 116),Z2483,Z2483⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4208,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u28 Z1009 28),(R (R Z5410 u62 62) u126 126),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1818 107),(R Z6975 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2804⟩,⟨⟨Z328,(R Z4755 u78 78),Z328,Z328⟩,⟨(R u87 Z1193 87),(R (R Z5723 u62 62) u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2083 120),Z7276,(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R (R (R Z3100 u92 92) u116 116) u128 128)⟩,⟨⟨(R Z508 u78 78),(R (R Z5010 u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1354 u92 92),Z5997,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2274 107),Z7457,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3465⟩,⟨⟨Z812,Z5207,Z812,Z812⟩,⟨Z1527,(R Z6770 u16 16),Z1527,Z1527⟩,⟨(R u113 Z2511 113),(R Z7789 u116 116),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3735⟩⟩,⟨⟨⟨Z175,(R (R Z4362 u62 62) u126 126),Z175,Z175⟩,⟨Z1076,Z5496,Z1076,Z1076⟩,⟨Z1878,(R (R Z7056 u16 16) u88 88),Z1878,Z1878⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z360,(R (R Z4811 u62 62) u126 126),Z360,Z360⟩,⟨Z1254,(R (R Z5763 u96 96) u102 102),Z1254,Z1254⟩,⟨Z2175,(R (R Z7327 u16 16) u116 116),Z2175,Z2175⟩,(R u64 Z3220 64)⟩,⟨⟨(R u107 Z558 107),(R (R Z5049 u62 62) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R Z6242 u16 16),Z1412,Z1412⟩,⟨(R u109 Z2317 109),Z7533,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3545⟩,⟨⟨Z904,(R Z5274 u96 96),Z904,Z904⟩,⟨Z1576,(R Z6820 u88 88),Z1576,Z1576⟩,(R u49 Z2530 49),Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z921,Z5284,Z921,Z921⟩,⟨Z1585,Z6830,Z1585,Z1585⟩,(R u113 Z2555 113)⟩,⟨⟨Z184,Z4480,Z184,Z184⟩,⟨Z1096,Z5595,Z1096,Z1096⟩,⟨(R Z1888 u116 116),(R Z7109 u88 88),(R Z1888 u116 116),(R Z1888 u116 116)⟩,(R u113 Z2921 113)⟩,⟨⟨Z372,(R Z4849 u96 96),Z372,Z372⟩,⟨Z1278,(R Z5771 u96 96),Z1278,Z1278⟩,⟨Z2200,(R (R Z7334 u16 16) u88 88),Z2200,Z2200⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z587 u16 16),(R Z5068 u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u28 Z1418 28),(R Z6304 u88 88),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2324 109),(R Z7569 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u87 Z968 87),Z5345,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u28 Z1630 28),Z6908,(R u28 Z1630 28),(R u28 Z1630 28)⟩,(R Z2651 u56 56)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4582 u62 62) u96 96) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1112,Z5640,Z1112,Z1112⟩,⟨Z1969,Z7191,Z1969,Z1969⟩,Z2987⟩,⟨⟨(R Z403 u88 88),Z4902,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u28 Z1308 28),(R (R Z5816 u62 62) u126 126),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u107 Z2227 107),(R Z7386 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3328⟩,⟨⟨(R u109 Z660 109),(R (R Z5128 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1466,(R Z6432 u116 116),Z1466,Z1466⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7654 u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4100,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z998 28),(R (R Z5388 u62 62) u126 126),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1755,(R Z6941 u116 116),Z1755,Z1755⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4704 u62 62) u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1144 u88 88),(R (R (R Z5685 u62 62) u102 102) u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2053,Z7240,Z2053,Z2053⟩,(R u107 Z3037 107)⟩,⟨⟨Z483,(R (R Z4964 u62 62) u126 126),Z483,Z483⟩,⟨Z1326,(R (R Z5862 u62 62) u126 126),Z1326,Z1326⟩,⟨(R u43 Z2247 43),(R (R Z7429 u88 88) u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3434⟩,⟨⟨Z750,(R (R (R Z5176 u62 62) u78 78) u126 126),Z750,Z750⟩,⟨Z1510,Z6722,Z1510,Z1510⟩,⟨(R u49 Z2491 49),Z7769,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3688⟩⟩,⟨⟨⟨Z141,Z4232,Z141,Z141⟩,⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R Z5433 u96 96),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,⟨Z1841,Z7002,Z1841,Z1841⟩,(R u120 Z2818 120)⟩,⟨⟨Z335,(R (R (R Z4766 u62 62) u78 78) u126 126),Z335,Z335⟩,⟨(R (R u87 Z1198 87) u88 88),Z5737,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2094 120),(R Z7298 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z3105⟩,⟨⟨(R u43 Z519 43),(R Z5018 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,(R Z6037 u16 16),Z1360,Z1360⟩,⟨(R u45 Z2299 45),(R Z7479 u116 116),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3493⟩,⟨⟨(R Z828 u96 96),(R Z5248 u96 96),(R Z828 u96 96),(R Z828 u96 96)⟩,⟨Z1540,Z6784,Z1540,Z1540⟩,(R u113 Z2518 113),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3842,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,Z5295,Z927,Z927⟩,⟨Z1610,(R Z6851 u116 116),Z1610,Z1610⟩,Z2575⟩,⟨⟨Z188,Z4496,Z188,Z188⟩,⟨Z1100,(R Z5608 u96 96),Z1100,Z1100⟩,⟨(R u109 Z1930 109),(R Z7140 u116 116),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z380,(R (R Z4860 u96 96) u102 102),Z380,Z380⟩,⟨Z1284,(R Z5776 u96 96),Z1284,Z1284⟩,⟨Z2204,(R (R Z7339 u16 16) u88 88),Z2204,Z2204⟩,(R u64 Z3271 64)⟩,⟨⟨Z604,(R (R Z5078 u78 78) u96 96),Z604,Z604⟩,⟨(R u28 Z1423 28),Z6342,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 Z2328 109),(R Z7575 u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3984,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z981 87),(R (R Z5361 u62 62) u126 126),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R (R Z6920 u16 16) u88 88),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,Z2681⟩,⟨⟨(R u65 Z239 65),(R (R Z4616 u62 62) u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1126,(R (R Z5650 u62 62) u126 126),Z1126,Z1126⟩,⟨Z2021,Z7196,Z2021,Z2021⟩,(R Z2995 u126 126)⟩,⟨⟨(R u65 Z434 65),(R (R Z4911 u78 78) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1312,(R (R (R Z5830 u62 62) u102 102) u126 126),Z1312,Z1312⟩,⟨(R u107 Z2232 107),(R Z7406 u116 116),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3372⟩,⟨⟨Z688,(R (R (R Z5146 u62 62) u78 78) u126 126),Z688,Z688⟩,⟨Z1477,Z6442,Z1477,Z1477⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7658 u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4139 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z5396 u102 102),Z1002,Z1002⟩,⟨(R Z1779 u102 102),Z6950,(R Z1779 u102 102),(R Z1779 u102 102)⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4724 u62 62) u126 126),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R u87 Z1186 87),(R (R Z5700 u62 62) u126 126),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z7257,Z2060,Z2060⟩,(R u107 Z3045 107)⟩,⟨⟨Z495,Z4988,Z495,Z495⟩,⟨Z1341,(R (R Z5872 u62 62) u126 126),Z1341,Z1341⟩,⟨(R u43 Z2251 43),Z7435,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3455⟩,⟨⟨Z772,(R Z5182 u78 78),Z772,Z772⟩,⟨Z1517,Z6739,Z1517,Z1517⟩,⟨(R u49 Z2499 49),Z7778,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3712⟩⟩,⟨⟨⟨Z161,(R (R Z4246 u62 62) u126 126),Z161,Z161⟩,⟨(R Z1064 u23 23),(R (R Z5452 u62 62) u126 126),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1856,Z7006,Z1856,Z1856⟩,(R u120 (R u87 Z2822 87) 120)⟩,⟨⟨(R u87 Z343 87),Z4783,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,(R (R Z5752 u62 62) u126 126),Z1218,Z1218⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7303 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z545 107),Z5026,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1371,Z6076,Z1371,Z1371⟩,⟨(R u45 Z2309 45),Z7492,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3500⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5265,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z6794 u88 88),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,(R u49 Z2523 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3849,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z5305 u62 62) u126 126),Z932,Z932⟩,⟨Z1614,Z6863,Z1614,Z1614⟩,(R u49 Z2588 49)⟩,⟨⟨Z192,(R Z4524 u102 102),Z192,Z192⟩,⟨Z1104,(R Z5614 u96 96),Z1104,Z1104⟩,⟨Z1944,(R Z7173 u16 16),Z1944,Z1944⟩,(R Z2968 u62 62)⟩,⟨⟨Z386,(R (R Z4874 u62 62) u126 126),Z386,Z386⟩,⟨Z1293,(R Z5787 u96 96),Z1293,Z1293⟩,⟨(R u43 Z2212 43),(R Z7347 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3317⟩,⟨⟨(R Z615 u92 92),(R Z5090 u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u28 Z1427 28),Z6406,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 Z2333 45),Z7601,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3599⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4044 u62 62) u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z990,(R Z5373 u96 96),Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z6927 u16 16) u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2700 49)⟩,⟨⟨Z262,(R Z4648 u102 102),Z262,Z262⟩,⟨Z1130,(R Z5663 u96 96),Z1130,Z1130⟩,⟨Z2043,Z7218,Z2043,Z2043⟩,(R u43 Z3005 43)⟩,⟨⟨Z459,(R Z4920 u78 78),Z459,Z459⟩,⟨(R u28 Z1318 28),(R (R Z5841 u62 62) u126 126),(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u107 Z2238 107),Z7417,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3392⟩,⟨⟨(R Z695 u16 16),(R (R Z5151 u78 78) u96 96),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1494,(R Z6468 u88 88),Z1494,Z1494⟩,⟨Z2476,(R (R Z7678 u88 88) u116 116),Z2476,Z2476⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z4182 u62 62) u78 78) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1006 28),Z5403,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1784,(R Z6966 u116 116),Z1784,Z1784⟩,(R (R Z2785 u102 102) u126 126)⟩,⟨⟨Z307,Z4748,Z307,Z307⟩,⟨(R u87 Z1190 87),(R Z5710 u96 96),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,Z7263,Z2080,Z2080⟩,(R u28 Z3067 28)⟩,⟨⟨Z505,Z4999,Z505,Z505⟩,⟨Z1351,Z5978,Z1351,Z1351⟩,⟨(R u107 Z2271 107),Z7454,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3462⟩,⟨⟨Z776,Z5196,Z776,Z776⟩,⟨Z1521,(R Z6764 u16 16),Z1521,Z1521⟩,⟨(R u113 Z2508 113),Z7785,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3721⟩⟩,⟨⟨⟨Z167,(R Z4276 u96 96),Z167,Z167⟩,⟨(R u87 Z1070 87),(R Z5485 u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1863,(R Z7022 u116 116),Z1863,Z1863⟩,(R u87 Z2833 87)⟩,⟨⟨Z354,Z4800,Z354,Z354⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z5758 u96 96),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7321 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3211⟩,⟨⟨(R u107 Z554 107),(R (R Z5040 u62 62) u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1409 u92 92),(R Z6152 u116 116),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),Z7513,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3517⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5270 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,(R Z6806 u88 88),Z1572,Z1572⟩,(R u49 Z2527 49),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z957 u23 23),(R Z5317 u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u87 Z1618 87),Z6872,(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z4560 u96 96) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1108,(R Z5629 u102 102),Z1108,Z1108⟩,⟨Z1964,(R Z7179 u16 16),Z1964,Z1964⟩,Z2975⟩,⟨⟨Z394,(R (R Z4887 u62 62) u126 126),Z394,Z394⟩,⟨Z1304,Z5799,Z1304,Z1304⟩,⟨(R u43 Z2223 43),(R Z7366 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3322⟩,⟨⟨(R u45 Z628 45),(R Z5120 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u28 Z1432 28),Z6422,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2356 109),(R Z7636 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4082 u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u28 Z994 28),(R Z5377 u96 96),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1742,Z6933,Z1742,Z1742⟩,(R u113 Z2714 113)⟩,⟨⟨Z270,(R (R Z4686 u62 62) u126 126),Z270,Z270⟩,⟨Z1140,(R Z5669 u96 96),Z1140,Z1140⟩,⟨Z2048,(R Z7231 u88 88),Z2048,Z2048⟩,(R u107 Z3028 107)⟩,⟨⟨Z472,Z4939,Z472,Z472⟩,⟨(R u28 Z1322 28),(R (R Z5855 u62 62) u126 126),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2243 43),(R Z7423 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3412⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5163 u62 62) u78 78) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1498,(R Z6584 u116 116),Z1498,Z1498⟩,⟨(R Z2484 u128 128),Z7702,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4214 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1018,Z5411,Z1018,Z1018⟩,⟨(R u107 Z1827 107),(R (R Z6977 u88 88) u116 116),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨(R u87 Z329 87),(R Z4757 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1194 87),(R Z5729 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,Z7281,Z2084,Z2084⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨(R Z510 u78 78),(R Z5012 u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1355 u92 92),Z6006,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2275 107),Z7459,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3467⟩,⟨⟨Z821,(R (R Z5220 u62 62) u126 126),Z821,Z821⟩,⟨Z1530,(R (R Z6774 u16 16) u116 116),Z1530,Z1530⟩,⟨(R u113 Z2512 113),Z7791,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3741⟩⟩,⟨⟨⟨Z178,(R (R Z4364 u62 62) u126 126),Z178,Z178⟩,⟨Z1077,(R (R Z5497 u62 62) u126 126),Z1077,Z1077⟩,⟨(R Z1884 u116 116),(R Z7059 u16 16),(R Z1884 u116 116),(R Z1884 u116 116)⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z363,(R Z4830 u102 102),Z363,Z363⟩,⟨Z1255,(R (R Z5765 u96 96) u102 102),Z1255,Z1255⟩,⟨Z2176,(R Z7328 u16 16),Z2176,Z2176⟩,Z3237⟩,⟨⟨Z559,(R (R Z5054 u62 62) u126 126),Z559,Z559⟩,⟨(R u28 Z1414 28),(R Z6257 u16 16),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2319 109),(R Z7534 u116 116),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3546⟩,⟨⟨Z905,(R (R (R Z5275 u62 62) u96 96) u126 126),Z905,Z905⟩,⟨Z1578,(R Z6821 u88 88),Z1578,Z1578⟩,(R u49 Z2531 49),Z3810⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24818 ok24818)
