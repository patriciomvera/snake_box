import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539297) (lf 1153055656837546032) (lf 57349)) (node (lf 1044936279761125512) (lf 123156845821996) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 81372987424776) (lf 1630279) (lf 1630279)) (node (lf 8929278100447367282850) (lf 1153029266679037972) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13490004101) (lf 11544059948) (lf 1153029269497610302) (lf 13490004101)) (node (lf 34637770743847) (lf 1008919572671742010) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769924) (lf 140747420631052) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 130307833233580) (lf 17181376568) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 936845489248256136) (lf 83572547584016) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 93696104730988573316399126) (lf 139653010145376) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 679955) (lf 1071957873766367244) (lf 679955) (lf 679955)) (node (lf 16443580601) (lf 8560136017098110894116) (lf 16443580601) (lf 16443580601))) (node (node (lf 120958896783508) (lf 864774695634288664) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823216705583) (lf 140752455024682) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007643) (lf 8781505941087655018510) (lf 1007643) (lf 1007643)) (node (lf 3408159) (lf 8560118005998136262698) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597579) (lf 3482023) (lf 1153029268692303922) (lf 1597579)) (node (lf 1053936882281627786) (lf 1008911876090232878) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527527676485877768) (lf 17180983304) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 17181212708) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 1144014371850010678) (lf 8707908152260916215888) (lf 42332338626571)) (node (lf 62125695672337) (lf 900825486107148352) (lf 62125695672337) (lf 62125695672337)) (node (lf 131405666967695) (lf 765702099425329164) (lf 131405666967695) (lf 131405666967695)) (node (lf 139654017663182) (lf 134153572876356) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10268876933) (lf 819734300911386640) (lf 10268876933) (lf 10268876933)) (node (lf 9076626847213796245654) (lf 116011227922444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1044949469739221004) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884496544902529118) (lf 1153049058962374692) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552427150) (lf 123155503644696) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139650796011678) (lf 1099000916571226162) (lf 139650796011678) (lf 139650796011678)) (node (lf 9224371956932425629850) (lf 104463537258516) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3244331) (lf 1153029268155433002) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221666949) (lf 107212047761424) (lf 1153025970560024632) (lf 13221666949)) (node (lf 33538393350157) (lf 917550) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769540) (lf 7231970428395444469768) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 127554758180906) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 113809185431691) (lf 918844288233209928) (lf 113809185431691) (lf 113809185431691)) (node (lf 133053122240674) (lf 1144019866925006912) (lf 133053122240674) (lf 133053122240674)) (node (lf 44535523123217) (lf 140748628738060) (lf 44535523123217) (lf 44535523123217)) (node (lf 1990771) (lf 17181868148) (lf 1990771) (lf 1990771))) (node (node (lf 12282224791) (lf 109960827043856) (lf 12282224791) (lf 12282224791)) (node (lf 1515673) (lf 14161362986) (lf 1515673) (lf 1515673)) (node (lf 2023635) (lf 104463134605326) (lf 2023635) (lf 2023635)) (node (lf 9445881518900173848766) (lf 8707691956389057855526) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10846928735012479320070) (lf 918821190502924318) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197744825) (lf 1062965523690389572) (lf 141300197744825) (lf 141300197744825)) (node (lf 1827023) (lf 1153011674492731412) (lf 1827023) (lf 1827023)) (node (lf 3244351) (lf 7231952435987167510576) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1122313) (lf 107212585173016) (lf 8707718990081450033212) (lf 1122313)) (node (lf 130304812916909) (lf 9371954895824997842998) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710789) (lf 792711602964119564) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 101167015591986) (lf 15906726091) (lf 15906726091))) (node (node (lf 26939175854089) (lf 14228676692) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825508373) (lf 123158993305676) (lf 3825508373) (lf 3825508373)) (node (lf 114912858316945) (lf 936845484885409804) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023655) (lf 1153018272636338212) (lf 2023655) (lf 2023655))) (node (node (lf 972861642219094152) (lf 7084261376612771282968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12886450348) (lf 1004400584444756004) (lf 12886450348) (lf 12886450348)) (node (lf 15101272277) (lf 8781415869095107444750) (lf 15101272277) (lf 15101272277)) (node (lf 3326217) (lf 7674638261661448142890) (lf 3326217) (lf 3326217))) (node (node (lf 12416508041) (lf 927828392173748254) (lf 12416508041) (lf 12416508041)) (node (lf 97926681079912863791333380) (lf 936823494652559368) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876647) (lf 7674647256766074994708) (lf 876647) (lf 876647)) (node (lf 3440975) (lf 1153025970023153712) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178857) (lf 7674674294856513683506) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 100059450884142) (lf 32438747504683) (lf 32438747504683)) (node (lf 15503794375) (lf 93467615510536) (lf 15503794375) (lf 15503794375)) (node (lf 7047258181) (lf 9003074038853966594068) (lf 7047258181) (lf 7047258181))) (node (node (lf 13490135177) (lf 105564055535662) (lf 8707908142365311565886) (lf 13490135177)) (node (lf 34637770711055) (lf 1008922871206674490) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062970472298815684) (lf 11811553292) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 130307430383788) (lf 127555966140476) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 82814444134824463330082835) (lf 7600770206279531741200) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 140751649439752) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 882808885621522444) (lf 1728659) (lf 1728659)) (node (lf 1153056760913527000) (lf 1153024869706203172) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1302559) (lf 105563317338136) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 950362887279837232) (lf 69823216672799) (lf 69823216672799)) (node (lf 1810635) (lf 8707800029585975410702) (lf 1810635) (lf 1810635)) (node (lf 3522847) (lf 7010609518202224869418) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1153035865762168882) (lf 1089541)) (node (lf 33538393350187) (lf 13422362670) (lf 33538393350187) (lf 33538393350187)) (node (lf 110514274869385) (lf 6936741458422261956616) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 104464745218086) (lf 15369543845) (lf 15369543845))) (node (node (lf 9887797105876965343236) (lf 1335354) (lf 1153051260938453072) (lf 9887797105876965343236)) (node (lf 11216124826914795126800) (lf 918839884616663104) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8781650092566125297862) (lf 846766893925957644) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129856946257) (lf 130855843250256) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 954846693886673028) (lf 9664151568) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362543159) (lf 17181597708) (lf 4362543159) (lf 4362543159)) (node (lf 729111) (lf 1062977062656868364) (lf 729111) (lf 729111)) (node (lf 115457101795695841518534718) (lf 1153055656032239652) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 352291) (lf 819741997224280094) (lf 352291) (lf 352291)) (node (lf 35738356228145) (lf 1004417078461595704) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820749) (lf 129752305074196) (lf 6241820749) (lf 6241820749)) (node (lf 3391789) (lf 9003074050948594499626) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617319431) (lf 107212048302096) (lf 1153029269094957112) (lf 2617319431)) (node (lf 59927477723173) (lf 1008906378532044854) (lf 59927477723173) (lf 59927477723173)) (node (lf 8560262142083443769480) (lf 7674701293364533772296) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040712) (lf 17181261866) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 113810124955787) (lf 13423370312) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825623077) (lf 918844282663174216) (lf 3825623077) (lf 3825623077)) (node (lf 53331750395977) (lf 846770192460890124) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 7010528450110397169700) (lf 16577880243) (lf 16577880243))) (node (node (lf 31337759285257) (lf 112159850332176) (lf 31337759285257) (lf 31337759285257)) (node (lf 67624059232299) (lf 14161428530) (lf 67624059232299) (lf 67624059232299)) (node (lf 1826967) (lf 130851414065166) (lf 1826967) (lf 1826967)) (node (lf 17248821441) (lf 1153024869840420902) (lf 17248821441) (lf 17248821441))) (node (node (lf 12282290311) (lf 1144001175226892318) (lf 12282290311) (lf 12282290311)) (node (lf 141300197728433) (lf 1099008065611399276) (lf 141300197728433) (lf 141300197728433)) (node (lf 12986944728738600517712) (lf 6789167512429386874900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408193) (lf 9002839867066505691184) (lf 3408193) (lf 3408193)))) (node (node (node (lf 9740205143287027277830) (lf 878296495940796446) (lf 7674728343549600366652) (lf 9740205143287027277830)) (node (lf 1062946280693907620) (lf 918839882200645690) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928820162573) (lf 936826793187459084) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 114361155321906) (lf 16040943787) (lf 16040943787))) (node (node (lf 44531361882121) (lf 15033983072) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852236837) (lf 116562057658446) (lf 7852236837) (lf 7852236837)) (node (lf 123709085556937) (lf 1098975073886666764) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 7674647265562168016932) (lf 17114783975) (lf 17114783975))) (node (node (lf 972878684850651272) (lf 7822131139562495524888) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 35738356244511) (lf 950373881590972452) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272265) (lf 7674638246268285353998) (lf 15101272265) (lf 15101272265)) (node (lf 3293453) (lf 1153018273038991402) (lf 3293453) (lf 3293453))) (node (node (lf 11879620745) (lf 10604118046) (lf 11879620745) (lf 11879620745)) (node (lf 125907840344261) (lf 140746615259144) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 6936804515414115024916) (lf 1990885) (lf 1990885)) (node (lf 3375445) (lf 8560226095687728234544) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 7010609522600271380530) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 105557411708974) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 15503777927) (lf 103363220307976) (lf 15503777927) (lf 15503777927)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605))) (node (node (lf 2885787659) (lf 1335342) (lf 1153051259730493502) (lf 2885787659)) (node (lf 35737416622125) (lf 15033172026) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644900102929465358) (lf 12751192076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 114361960628286) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12013723795) (lf 7527046280379342618640) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 122606955347980) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 1071960072789655564) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153056760108089528) (lf 1153025969217847332) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 10551960982613777367054) (lf 109961363914776) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200686117047) (lf 950360688390766642) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 1153049057485979662) (lf 2056415) (lf 2056415)) (node (lf 3326245) (lf 8707709972986590625834) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1153052358436831282) (lf 1409392645)) (node (lf 24741897609229) (lf 113257214492718) (lf 24741897609229) (lf 24741897609229)) (node (lf 128107132035269) (lf 6936768480020026228744) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 17181229094) (lf 7449927719) (lf 7449927719))) (node (node (lf 9887797121270329483268) (lf 918841539252813888) (lf 1153051262549065832) (lf 9887797121270329483268)) (node (lf 106114751766673) (lf 113262583201856) (lf 106114751766673) (lf 106114751766673)) (node (lf 8781650092016033906830) (lf 1062939679260966924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856716849) (lf 130857453863016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3691241495) (lf 8265006115321614434320) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719513) (lf 140751649488910) (lf 106115288719513) (lf 106115288719513)) (node (lf 974871) (lf 140753863868428) (lf 974871) (lf 974871)) (node (lf 141304358953199) (lf 7010555472807673069606) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 86868935163934) (lf 1400995) (lf 1400995)) (node (lf 1441187619047702584) (lf 1071972722139840568) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 6493992585651732906004) (lf 14832804045) (lf 14832804045)) (node (lf 3244337) (lf 7010564485504485965872) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208302727) (lf 878288798956634136) (lf 8707908139066776682552) (lf 11208302727)) (node (lf 97318390292645) (lf 105565330604086) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893214411) (lf 1153029265873731592) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 104465416306736) (lf 15638241481) (lf 15638241481))) (node (node (lf 927820697673220230) (lf 13691805772) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4094058517) (lf 1008916275210747976) (lf 4094058517) (lf 4094058517)) (node (lf 53331750395921) (lf 1062942977795899404) (lf 53331750395921) (lf 53331750395921)) (node (lf 16443662549) (lf 8781415881189735350308) (lf 16443662549) (lf 16443662549))) (node (node (lf 84628054252196339615170568) (lf 116557896908816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 94905178124558541550665754) (lf 14966816828) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9076798002143725928598) (lf 8781388847497343172622) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3252619) (lf 1153049059096592422) (lf 3252619) (lf 3252619))) (node (node (lf 1035927981061849222) (lf 105563719991326) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1153027620096901296) (lf 639585914816921608) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1585320401457315920) (lf 6567833605142233874452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522881) (lf 8560136023695180660784) (lf 3522881) (lf 3522881)))) (node (node (node (lf 110510650499207) (lf 864780749256523806) (lf 8560226102284798001212) (lf 110510650499207)) (node (lf 26941189349415) (lf 105560632983610) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724082885) (lf 9932275724) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 103366441533496) (lf 1941613) (lf 1941613))) (node (node (lf 10035389090457605750792) (lf 139651063988336) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 9371954909019137376334) (lf 1499191) (lf 1499191)) (node (lf 1008921229322191048) (lf 1062947375842476044) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577896681) (lf 6936804524210208047140) (lf 16577896681) (lf 16577896681))) (node (node (lf 1269907) (lf 927825091356901400) (lf 1269907) (lf 1269907)) (node (lf 69823350956087) (lf 1098994318561935396) (lf 69823350956087) (lf 69823350956087)) (node (lf 14564270233) (lf 8781451897892126474254) (lf 14564270233) (lf 14564270233)) (node (lf 3457297) (lf 8560090984400371990570) (lf 3457297) (lf 3457297))) (node (node (lf 15637717129) (lf 100067101294636) (lf 15637717129) (lf 15637717129)) (node (lf 125907571875973) (lf 6272532570977943535624) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990887) (lf 8707691946493453205524) (lf 1990887) (lf 1990887)) (node (lf 3391835) (lf 1153035865627951152) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 7674701316454277955634) (lf 1335431)) (node (lf 129204227498123) (lf 475182) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535120437257) (lf 127552476479496) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 104464611000356) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624270987) (lf 878307492667850806) (lf 8781587035567761784900) (lf 13624270987)) (node (lf 62126769446959) (lf 17046683706) (lf 62126769446959) (lf 62126769446959)) (node (lf 131405666967755) (lf 15838576652) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 134153170223166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074131) (lf 864770297587679248) (lf 46730922074131) (lf 46730922074131)) (node (lf 135802505322663) (lf 116010825220108) (lf 135802505322663) (lf 135802505322663)) (node (lf 121510330671253) (lf 1071961172301299724) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114816755) (lf 8707800041680603316260) (lf 17114816755) (lf 17114816755))) (node (node (lf 105014031999119) (lf 927825093638864920) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650863194294) (lf 950373882530496562) (lf 139650863194294) (lf 139650863194294)) (node (lf 1728667) (lf 93468420816916) (lf 1728667) (lf 1728667)) (node (lf 3309863) (lf 8781505956480817807402) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000343173) (lf 3506559) (lf 8707709980683172020280) (lf 10000343173)) (node (lf 59926403964941) (lf 14227767342) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 1153019370268934152) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 103365502009386) (lf 15638257831) (lf 15638257831))) (node (node (lf 43432789811215) (lf 12886237248) (lf 1153055660864077932) (lf 43432789811215)) (node (lf 3691405331) (lf 116561118134336) (lf 3691405331) (lf 3691405331)) (node (lf 62127843434573) (lf 792724797103849484) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 134156257230956) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282175639) (lf 7527172381168909221904) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 1062965520469164052) (lf 12416639129) (lf 12416639129)) (node (lf 1777863) (lf 96766553096206) (lf 1777863) (lf 1777863)) (node (lf 140204310388927) (lf 6936777503711955402790) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11611185285) (lf 7084369466302363254814) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421881) (lf 1062965523287736382) (lf 106115691421881) (lf 106115691421881)) (node (lf 778319) (lf 7010501419716539875348) (lf 778319) (lf 778319)) (node (lf 3424567) (lf 9002812845468741419056) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 878307490654584856) (lf 1153052358839484472) (lf 13355835527)) (node (lf 130303739125925) (lf 113261912113206) (lf 130303739125925) (lf 130303739125925)) (node (lf 13893197963) (lf 1153055654153191432) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 129754184122416) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187857) (lf 13826023502) (lf 1187857) (lf 1187857)) (node (lf 7852154901) (lf 8265069198701746569292) (lf 7852154901) (lf 7852154901)) (node (lf 62127843385361) (lf 801737494051029004) (lf 62127843385361) (lf 62127843385361)) (node (lf 7986896951) (lf 6936768495413189017636) (lf 7986896951) (lf 7986896951))) (node (node (lf 101715094462613) (lf 1143993478645940240) (lf 101715094462613) (lf 101715094462613)) (node (lf 35738222026797) (lf 2097375) (lf 35738222026797) (lf 35738222026797)) (node (lf 5973385241) (lf 8781397854696597929998) (lf 5973385241) (lf 5973385241)) (node (lf 3178761) (lf 6789194546121779052586) (lf 3178761) (lf 3178761))) (node (node (lf 15637733541) (lf 900806794409476126) (lf 15637733541) (lf 15637733541)) (node (lf 1630403) (lf 792708304429219848) (lf 1630403) (lf 1630403)) (node (lf 1153045214564942040) (lf 1153018271562596372) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3342661) (lf 8560145030894435418160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 84122371432581) (lf 10940039198) (lf 8781695117560772362300) (lf 84122371432581)) (node (lf 34637904994343) (lf 1008916274136809530) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 801722100888010764) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 127555697705016) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114910844559503) (lf 7084234350616960499728) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638307680295) (lf 14227996756) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008921229322158224) (lf 882806686598234124) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248985321) (lf 9002839860469435924516) (lf 17248985321) (lf 17248985321))) (node (node (lf 12684845205) (lf 819738698957897752) (lf 12684845205) (lf 12684845205)) (node (lf 34638576148527) (lf 950363986120392742) (lf 34638576148527) (lf 34638576148527)) (node (lf 761883) (lf 7674692289463813898254) (lf 761883) (lf 761883)) (node (lf 3408153) (lf 1153019372550635562) (lf 3408153) (lf 3408153))) (node (node (lf 15637880969) (lf 112161729380396) (lf 15637880969) (lf 15637880969)) (node (lf 7822338331541218279556) (lf 7674485120582419595272) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925315) (lf 9002857866071852417044) (lf 1925315) (lf 1925315)) (node (lf 3440993) (lf 8781713125362212110384) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 90117) (lf 3162467) (lf 6936804531906789441586) (lf 90117)) (node (lf 1044936280432230536) (lf 11543642156) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 5302198343) (lf 1153002877594271752) (lf 5302198343) (lf 5302198343)) (node (lf 1876069) (lf 9002947938064399990804) (lf 1876069) (lf 1876069))) (node (node (lf 10268844169) (lf 13087637548) (lf 8560226103384309628990) (lf 10268844169)) (node (lf 25841409253391) (lf 113257214492730) (lf 25841409253391) (lf 25841409253391)) (node (lf 1062963875027697860) (lf 11006148620) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1067481769849749676) (lf 104466221613116) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 114361021636750) (lf 711647909048991760) (lf 114361021636750) (lf 114361021636750)) (node (lf 105015777091763) (lf 17046683760) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 1098979471933243404) (lf 1745107) (lf 1745107)) (node (lf 17248887001) (lf 8707709969688055742500) (lf 17248887001) (lf 17248887001))) (node (node (lf 14765490330) (lf 10201022488) (lf 14765490330) (lf 14765490330)) (node (lf 69823216705567) (lf 950357389721616432) (lf 69823216705567) (lf 69823216705567)) (node (lf 104576584825608356753915930) (lf 1153025967741452302) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3440927) (lf 8707691958588081111082) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3506545) (lf 8560226096787239862322) (lf 1335443)) (node (lf 128654337392778) (lf 105560632983598) (lf 128654337392778) (lf 128654337392778)) (node (lf 99135754527527676485861384) (lf 1153011673687425032) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 93469628776486) (lf 15906676901) (lf 15906676901))) (node (node (lf 42332338626565) (lf 1144021519950659638) (lf 8781695128555888640080) (lf 42332338626565)) (node (lf 62126769446929) (lf 109964048269376) (lf 62126769446929) (lf 62126769446929)) (node (lf 131405532717255) (lf 792723697592205324) (lf 131405532717255) (lf 131405532717255)) (node (lf 139654017630414) (lf 17181474884) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 14295441557) (lf 8264961079325340647440) (lf 14295441557) (lf 14295441557)) (node (lf 9076653869361651826838) (lf 122608297689100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1062963868517138444) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 14093884496544902398014) (lf 9003074047650059616292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 10201464856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 140751649783858) (lf 1581121) (lf 1581121)) (node (lf 1810525) (lf 107762072190996) (lf 1810525) (lf 1810525)) (node (lf 3260715) (lf 8560226092389193351210) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221798021) (lf 878301992559493136) (lf 7674728341350577111096) (lf 13221798021)) (node (lf 59927477755949) (lf 139646433361966) (lf 59927477755949) (lf 59927477755949)) (node (lf 7969930299079227113608) (lf 7674692286165279014920) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 129753781469226) (lf 1908841) (lf 1908841))) (node (node (lf 87420906365063) (lf 954873085252239432) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089971177395601554) (lf 139650862661696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192783) (lf 792726996127137804) (lf 62128917192783) (lf 62128917192783)) (node (lf 16577896691) (lf 6494019616045590200356) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159239) (lf 7600977371862391160848) (lf 12282159239) (lf 12282159239)) (node (lf 34638710399027) (lf 14966669354) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728663) (lf 114358739402766) (lf 1728663) (lf 1728663)) (node (lf 9408965512754617893054) (lf 1153022670817132582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10847144912193109418018) (lf 954849988058759198) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 141300197744817) (lf 1098994320709419076) (lf 141300197744817) (lf 141300197744817)) (node (lf 2089183) (lf 1153012774004375572) (lf 2089183) (lf 2089183)) (node (lf 3277119) (lf 7674674293757002055728) (lf 3277119) (lf 3277119)))) (node (node (node (lf 40133852274697) (lf 10939990040) (lf 8781505966376422457404) (lf 40133852274697)) (node (lf 130304812884133) (lf 12214730806) (lf 130304812884133) (lf 130304812884133)) (node (lf 42336231399437) (lf 828740400519954444) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 103366038880306) (lf 15906726059) (lf 15906726059))) (node (node (lf 44531361898505) (lf 1144030866671910996) (lf 44531361898505) (lf 44531361898505)) (node (lf 7852204069) (lf 13691125836) (lf 7852204069) (lf 7852204069)) (node (lf 123709085573321) (lf 1044931877552914444) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023607) (lf 6789203550022498926628) (lf 2023607) (lf 2023607))) (node (node (lf 972878684850667668) (lf 7379409281792660979736) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 1564735) (lf 950360687451242532) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 6936768483318561112078) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 8560081977201117233194) (lf 3178765) (lf 3178765))) (node (node (lf 15637880999) (lf 113260301500446) (lf 15637880999) (lf 15637880999)) (node (lf 97926681115941660810297348) (lf 1044909887320064008) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 8707664924895688933396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457359) (lf 7674728336952530599984) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 8707691962986127622194) (lf 1106053)) (node (lf 25841543503883) (lf 864791188308672558) (lf 25841543503883) (lf 25841543503883)) (node (lf 13490512007) (lf 96766150443016) (lf 13490512007) (lf 13490512007)) (node (lf 7047258149) (lf 1153051256911921172) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379382255801213173892) (lf 107215269134382) (lf 8781695118660283990078) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 116555749425210) (lf 61026049777679) (lf 61026049777679)) (node (lf 1695823) (lf 11945787404) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 129754989428796) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 8264852992934283558928) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 116008409006092) (lf 105015777091735) (lf 105015777091735)) (node (lf 1744981) (lf 936852081955274764) (lf 1744981) (lf 1744981)) (node (lf 1153056760913526968) (lf 7674701308757696561188) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 10551960965571011592206) (lf 9371810764144247308312) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823216607263) (lf 1004406082808283184) (lf 69823216607263) (lf 69823216607263)) (node (lf 2056413) (lf 8781587005880947834894) (lf 2056413) (lf 2056413)) (node (lf 3178789) (lf 7231970447087142141994) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3219847) (lf 1153049059901898802) (lf 872488965)) (node (lf 26941055131661) (lf 13690830894) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035271) (lf 7231889363602151653384) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 114360350015526) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017446539126980612) (lf 1597498) (lf 1153052360450097232) (lf 81000834017446539126980612)) (node (lf 11216124835161333661712) (lf 112163071557696) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 8191291231262545068174) (lf 855774093314916364) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856946225) (lf 134154378182736) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 7379562399781945344016) (lf 1237015) (lf 1237015)) (node (lf 3825655833) (lf 17181696012) (lf 3825655833) (lf 3825655833)) (node (lf 778263) (lf 140753058463756) (lf 778263) (lf 778263)) (node (lf 141304358985975) (lf 6789167522324991524902) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 417827) (lf 86865311285278) (lf 417827) (lf 417827)) (node (lf 35738222010417) (lf 1044951124375568440) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101305045) (lf 130851816718356) (lf 15101305045) (lf 15101305045)) (node (lf 3457327) (lf 1153051258388316202) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617368583) (lf 10939924496) (lf 8560226100085774745656) (lf 2617368583)) (node (lf 59926403915789) (lf 12214288438) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443753096) (lf 8560145008904202862600) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1621353597059760200) (lf 97868346441776) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 113810124955783) (lf 1144024269602144328) (lf 113810124955783) (lf 113810124955783)) (node (lf 3825623061) (lf 8265069196502723313736) (lf 3825623061) (lf 3825623061)) (node (lf 62127843418185) (lf 855777391849848844) (lf 62127843418185) (lf 62127843418185)) (node (lf 16846315699) (lf 7674611236765148987428) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330428896601853558792) (lf 8265069165716397735952) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 34638576115755) (lf 14966734898) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 17181032462) (lf 2023623) (lf 2023623)) (node (lf 141304291655872) (lf 1153025969352065062) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 15503646887) (lf 7600923336363444011038) (lf 15503646887) (lf 15503646887)) (node (lf 141300197695665) (lf 140753462091886) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 8707628896098669903892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440961) (lf 1153022671488221232) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9740205143287027277828) (lf 107212987285534) (lf 8560172059089269456956) (lf 9740205143287027277828)) (node (lf 1062952877965025450) (lf 927847081589604410) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59929625468997) (lf 1044913185854963724) (lf 59929625468997) (lf 59929625468997)) (node (lf 16846250155) (lf 129754318340146) (lf 16846250155) (lf 16846250155))) (node (node (lf 44533509398541) (lf 1144037463741677664) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236821) (lf 9371900865823608832078) (lf 7852236821) (lf 7852236821)) (node (lf 114912724066449) (lf 140749299908620) (lf 114912724066449) (lf 114912724066449)) (node (lf 17114783927) (lf 8707664933691781955620) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 86871619387416) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 1004417077119418404) (lf 69823350956091) (lf 69823350956091)) (node (lf 1843417) (lf 8560081961807954444302) (lf 1843417) (lf 1843417)) (node (lf 3326221) (lf 6789203553321033809962) (lf 3326221) (lf 3326221))) (node (node (lf 15637815461) (lf 1144001175227334686) (lf 15637815461) (lf 15637815461)) (node (lf 112713432342661) (lf 78074452492296) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 7010591491709087449108) (lf 1876163) (lf 1876163)) (node (lf 3391829) (lf 8707800048277673082928) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 8707709977384637136946) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 112155286781998) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 104462731952136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852564549) (lf 97867541135396) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885804043) (lf 1597486) (lf 1153052359242137662) (lf 2885804043)) (node (lf 26941189365777) (lf 1144037459110920250) (lf 26941189365777) (lf 26941189365777)) (node (lf 100949364644900102929432590) (lf 13153894412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 127556100358206) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12013756563) (lf 94567664025616) (lf 12013756563) (lf 12013756563)) (node (lf 105015642841239) (lf 116010288283660) (lf 105015642841239) (lf 105015642841239)) (node (lf 134704738771141) (lf 140750105313292) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153055660596461752) (lf 7674728330355460833316) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 86441664369572064459407374) (lf 8265060162915189489688) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117023) (lf 1004403883919212594) (lf 140200686117023) (lf 140200686117023)) (node (lf 1826971) (lf 8781713106670514438158) (lf 1826971) (lf 1826971)) (node (lf 3162407) (lf 8781496949281563050026) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3408255) (lf 1153055656971763762) (lf 2483134469)) (node (lf 59926403964965) (lf 13825065006) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912455598217) (lf 7674638242969750470664) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040927463) (lf 96768432144426) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171471) (lf 954870336271843392) (lf 1153052362060709992) (lf 1171471)) (node (lf 12953460881) (lf 9371873836529263165504) (lf 12953460881) (lf 12953460881)) (node (lf 1712209) (lf 1071946878649925644) (lf 1712209) (lf 1712209)) (node (lf 62129722695761) (lf 134155988795496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893331) (lf 864770300809052176) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 14161182740) (lf 12953526455) (lf 12953526455)) (node (lf 103367511432038938879508502) (lf 1153002877996924942) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141304358887615) (lf 8707655927592038826022) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1466531) (lf 10603577374) (lf 1466531) (lf 1466531)) (node (lf 1441187619047702576) (lf 1098994319904112696) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810645) (lf 6567779561946705330196) (lf 1810645) (lf 1810645)) (node (lf 3326257) (lf 7674647272159237783600) (lf 3326257) (lf 3326257)))) (node (node (node (lf 13355786375) (lf 878296495538143256) (lf 1153049060304551992) (lf 13355786375)) (node (lf 103915728511147) (lf 9371810780636921724982) (lf 103915728511147) (lf 103915728511147)) (node (lf 15772262603) (lf 1153035862943596552) (lf 15772262603) (lf 15772262603)) (node (lf 1908965) (lf 107763951239216) (lf 1908965) (lf 1908965))) (node (node (lf 927828394321764490) (lf 1144026468625399884) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 7852236851) (lf 123158724870216) (lf 7852236851) (lf 7852236851)) (node (lf 62127843418129) (lf 1071950177184858124) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443547861) (lf 1153014974101405732) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330573028832560988168) (lf 1008885488885170192) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 14966833214) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777753) (lf 1153011674090078222) (lf 1777753) (lf 1777753)) (node (lf 3293443) (lf 1153051258119880742) (lf 3293443) (lf 3293443))) (node (node (lf 11879637157) (lf 9371810767442782191646) (lf 11879637157) (lf 11879637157)) (node (lf 565315) (lf 9126903816) (lf 565315) (lf 565315)) (node (lf 141302345441489) (lf 6789194534027151147028) (lf 141302345441489) (lf 141302345441489)) (node (lf 3547567) (lf 8707709976285125509168) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10268778631) (lf 878307491057238046) (lf 8707800054874742849596) (lf 10268778631)) (node (lf 34637904994347) (lf 12885426234) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323595) (lf 738671705165299724) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722466349) (lf 104465953177656) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10035389090457605734408) (lf 17046986878) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 34638441930803) (lf 13825343566) (lf 34638441930803) (lf 34638441930803)) (node (lf 8265082710607389065360) (lf 1098976173398310924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577896633) (lf 7010591500505180471332) (lf 16577896633) (lf 16577896633))) (node (node (lf 1269899) (lf 1008889885857529880) (lf 1269899) (lf 1269899)) (node (lf 35738356146207) (lf 1099000915631702052) (lf 35738356146207) (lf 35738356146207)) (node (lf 1777817) (lf 1153019370671587342) (lf 1777817) (lf 1777817)) (node (lf 3522833) (lf 8707664936990316838954) (lf 3522833) (lf 3522833))) (node (node (lf 12416589961) (lf 11543199788) (lf 12416589961) (lf 12416589961)) (node (lf 125908377247941) (lf 6493893499862860808200) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892547) (lf 9002839851673342902292) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 8707908134668730171440) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 8707718984583891894322) (lf 1597575)) (node (lf 94569476931722) (lf 139646432919598) (lf 94569476931722) (lf 94569476931722)) (node (lf 57729259970569) (lf 129751499767816) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 114360215797796) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476885643) (lf 1008913531129298998) (lf 1153035866970128452) (lf 11476885643)) (node (lf 62125695688721) (lf 7527172407557188288576) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912858300559) (lf 15972810764) (lf 114912858300559) (lf 114912858300559)) (node (lf 1144045712696983758) (lf 17181425726) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 5704458261) (lf 79172353769488) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 122607894986764) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 140750239547404) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114816747) (lf 8781587017975575740452) (lf 17114816747) (lf 17114816747))) (node (node (lf 999886538786652302) (lf 113259898847256) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1144019871287656606) (lf 1004417078058942514) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056395) (lf 96766955749396) (lf 2056395) (lf 2056395)) (node (lf 3326247) (lf 1153025969620500522) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074084997) (lf 3539327) (lf 9002857885863061717048) (lf 11074084997)) (node (lf 33538393350181) (lf 1144030862041055278) (lf 33538393350181) (lf 33538393350181)) (node (lf 128107668971721) (lf 8707691939896383438856) (lf 128107668971721) (lf 128107668971721)) (node (lf 16040911047) (lf 104465013653546) (lf 16040911047) (lf 16040911047))) (node (node (lf 43433863553039) (lf 13087801408) (lf 1153055660998295662) (lf 43433863553039)) (node (lf 7717969971) (lf 1008911877164236864) (lf 7717969971) (lf 7717969971)) (node (lf 44535523155985) (lf 828753594659684364) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510795824) (lf 17181802604) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546515) (lf 7600959357463881646096) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 140752454844436) (lf 12953526425) (lf 12953526425)) (node (lf 2023641) (lf 97866064740366) (lf 2023641) (lf 2023641)) (node (lf 9445881521099734106334) (lf 8781451911086266007590) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 15369347237) (lf 100066161770526) (lf 15369347237) (lf 15369347237)) (node (lf 106115691421873) (lf 1071972722542493758) (lf 106115691421873) (lf 106115691421873)) (node (lf 1040479) (lf 7674584206371291693076) (lf 1040479) (lf 1040479)) (node (lf 3506487) (lf 1153019372953288752) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 900827138058944536) (lf 1153055657374416952) (lf 11208417415)) (node (lf 130304812884139) (lf 8265096208204882935862) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772246155) (lf 9529573388) (lf 15772246155) (lf 15772246155)) (node (lf 7449960491) (lf 130853695766576) (lf 7449960491) (lf 7449960491))) (node (node (lf 9346855575561) (lf 1008922877850550356) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094107685) (lf 927853680941187148) (lf 4094107685) (lf 4094107685)) (node (lf 62128917192721) (lf 828759092217905164) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523800631) (lf 7674638258362913259556) (lf 8523800631) (lf 8523800631))) (node (node (lf 101715094446217) (lf 139647641436176) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094124077) (lf 950356289404665892) (lf 4094124077) (lf 4094124077)) (node (lf 6510288969) (lf 6936741461720796839950) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 6936768498711723900970) (lf 3211529) (lf 3211529))) (node (node (lf 12416589991) (lf 109961766567966) (lf 12416589991) (lf 12416589991)) (node (lf 1663171) (lf 828737101985054728) (lf 1663171) (lf 1663171)) (node (lf 1153045214564909264) (lf 6789203541226405904404) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3293511) (lf 8707718983484380266544) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9731907717) (lf 13087522846) (lf 1153051259596275772) (lf 9731907717)) (node (lf 26941189316623) (lf 109958679560250) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960662733) (lf 828743699054886924) (lf 130306960662733) (lf 130306960662733)) (node (lf 130307900154029) (lf 129754720993336) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 114910844559497) (lf 7526956208386795044880) (lf 114910844559497) (lf 114910844559497)) (node (lf 93694038668630720082395158) (lf 1144030862041284692) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229187940496) (lf 936849882931986444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17248985305) (lf 1153022670682914852) (lf 17248985305) (lf 17248985305))) (node (node (lf 14832607381) (lf 7084369463003828371480) (lf 14832607381) (lf 14832607381)) (node (lf 34638576148511) (lf 1004399485335765034) (lf 34638576148511) (lf 34638576148511)) (node (lf 778267) (lf 8560136005003482988558) (lf 778267) (lf 778267)) (node (lf 3424537) (lf 6936804527508742930474) (lf 3424537) (lf 3424537))) (node (node (lf 828759099600830600) (lf 927836088755142700) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412634141899923931268) (lf 8559928836122088685576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925283) (lf 1153024868632461332) (lf 1925283) (lf 1925283)) (node (lf 3473761) (lf 9003074054247129382960) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3228003) (lf 7010591508201761865778) (lf 90119)) (node (lf 1044936280432214152) (lf 1144008871808729132) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 90169080578056) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315726437) (lf 1153035863748902932) (lf 7315726437) (lf 7315726437))) (node (node (lf 110511187435657) (lf 107214597963822) (lf 9002947961154144174142) (lf 110511187435657)) (node (lf 61026049810471) (lf 13825065018) (lf 61026049810471) (lf 61026049810471)) (node (lf 1062970472298815690) (lf 11140382732) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 130307833036972) (lf 107764756545596) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 114361021636744) (lf 711647909854298128) (lf 114361021636744) (lf 114361021636744)) (node (lf 101717107957927) (lf 950356287525617672) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 140749836845068) (lf 1728707) (lf 1728707)) (node (lf 17248886969) (lf 8781496945983028166692) (lf 17248886969) (lf 17248886969))) (node (node (lf 120958896783508) (lf 1143997876692008984) (lf 120958896783508) (lf 120958896783508)) (node (lf 34638307647519) (lf 950360688256548912) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827037) (lf 7674728318260832927758) (lf 1827037) (lf 1827037)) (node (lf 3473695) (lf 9002839863767970807850) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3252619) (lf 8781587025672157134898) (lf 1597587)) (node (lf 1417261) (lf 12885426222) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 1153012773199069192) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 96768163708966) (lf 16443547845) (lf 16443547845))) (node (node (lf 42334217707533) (lf 105564055535674) (lf 1153049061915164752) (lf 42334217707533)) (node (lf 11215908654132681342992) (lf 7600977398250670227520) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 113813078204559) (lf 801730896981164044) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 127557308317776) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117108257235077) (lf 100065222246416) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 116012436029452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729159) (lf 1071971067906097164) (lf 729159) (lf 729159)) (node (lf 14093884496544365527102) (lf 1153051257985663012) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 303139) (lf 139648178307096) (lf 303139) (lf 303139)) (node (lf 35738356260921) (lf 140752455090226) (lf 35738356260921) (lf 35738356260921)) (node (lf 6510321749) (lf 114359142055956) (lf 6510321749) (lf 6510321749)) (node (lf 3309867) (lf 1153035865225297962) (lf 3309867) (lf 3309867)))) (node (node (node (lf 882795696851320965) (lf 878307490117713936) (lf 8707746009480191049784) (lf 882795696851320965)) (node (lf 59926672416781) (lf 17046683694) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560226109437932765320) (lf 8560136001704948105224) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129454227529) (lf 130853293113386) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 113809185431687) (lf 1008916280780783688) (lf 113809185431687) (lf 113809185431687)) (node (lf 133052920774802) (lf 7600977402648716738632) (lf 133052920774802) (lf 133052920774802)) (node (lf 53331750412305) (lf 801734195516096524) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846332147) (lf 6789167521225479897124) (lf 16846332147) (lf 16846332147))) (node (node (lf 6715326495144419672198) (lf 8265060158517142978576) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399019) (lf 14161412144) (lf 34638710399019) (lf 34638710399019)) (node (lf 1827015) (lf 127552879132686) (lf 1827015) (lf 1827015)) (node (lf 17249067233) (lf 7010609516003201613862) (lf 17249067233) (lf 17249067233))) (node (node (lf 10847144907794593103878) (lf 86868935262238) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557171377) (lf 1062965524495695952) (lf 106115557171377) (lf 106115557171377)) (node (lf 1826975) (lf 6494019607249497178132) (lf 1826975) (lf 1826975)) (node (lf 3350935) (lf 8707691961886615994416) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205138888510980100) (lf 13087473688) (lf 9002866895261339729980) (lf 9740205138888510980100)) (node (lf 846773498580123812) (lf 139650191573046) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928820162629) (lf 846754799297871884) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 104465550524466) (lf 16846282987) (lf 16846282987))) (node (node (lf 44533509398543) (lf 123158389456992) (lf 44533509398543) (lf 44533509398543)) (node (lf 7852204053) (lf 139651667968076) (lf 7852204053) (lf 7852204053)) (node (lf 114912858284177) (lf 1062946276330831884) (lf 114912858284177) (lf 114912858284177)) (node (lf 17114783987) (lf 6936777502612443775012) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969822186296669536392) (lf 7526983234382605828120) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738356244535) (lf 1004403882979688484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1777877) (lf 7010555459613533536270) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 8707655929791062081578) (lf 3195149) (lf 3195149))) (node (node (lf 15637733513) (lf 116558836432926) (lf 15637733513) (lf 15637733513)) (node (lf 97926681115943859833552900) (lf 1062924286097981448) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 9002812830075578630164) (lf 1892581) (lf 1892581)) (node (lf 3490127) (lf 8707746005082144538672) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 9002839868166017318962) (lf 1138821)) (node (lf 58827026571307) (lf 927841584031383598) (lf 58827026571307) (lf 58827026571307)) (node (lf 15503843527) (lf 97865662087176) (lf 15503843527) (lf 15503843527)) (node (lf 7852630117) (lf 1153055654958497812) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 123158389325870) (lf 1153049060707205182) (lf 1138699)) (node (lf 91277957943850287122137102) (lf 14227767354) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100949364644900102929465414) (lf 12348489740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 134153036005436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 116009482878988) (lf 135802505339063) (lf 135802505339063)) (node (lf 102762974726248130400632900) (lf 1044938474622779404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1153056760913395896) (lf 8707718976887310499876) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10551960982613777399830) (lf 7600959361861928157208) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 96114251527134608856891438) (lf 1098994319367241776) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1810587) (lf 8707908115977032499214) (lf 1810587) (lf 1810587)) (node (lf 3227941) (lf 7674692304856976687146) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 9003074055346641010738) (lf 2483101701)) (node (lf 59926672416811) (lf 954876376337989678) (lf 59926672416811) (lf 59926672416811)) (node (lf 114912455614601) (lf 7674611221371986198536) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449944167) (lf 129753513033766) (lf 7449944167) (lf 7449944167))) (node (node (lf 9887797121270329483274) (lf 139648916504634) (lf 1153055658985029712) (lf 9887797121270329483274)) (node (lf 12953460909) (lf 8265069192104676802624) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297806) (lf 936838887815544844) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129856913489) (lf 17181573200) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 2080579607) (lf 7527136352371890192400) (lf 2080579607) (lf 2080579607)) (node (lf 35737953558553) (lf 14966439950) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 1099008059235991564) (lf 974919) (lf 974919)) (node (lf 141304358985967) (lf 1153014974235623462) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351843) (lf 864777994169073694) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 1062965522885083192) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15101305037) (lf 134150351650836) (lf 15101305037) (lf 15101305037)) (node (lf 3178801) (lf 1153055656434892842) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9597689991) (lf 13087408144) (lf 9002947957855609290808) (lf 9597689991)) (node (lf 59927477723149) (lf 1144014369366425654) (lf 59927477723149) (lf 59927477723149)) (node (lf 1663051) (lf 8781505937789120135176) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 101166881374256) (lf 15638257865) (lf 15638257865))) (node (node (lf 711647915559436422) (lf 1008918479804039244) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7852204083) (lf 927851481917931592) (lf 7852204083) (lf 7852204083)) (node (lf 44535388905489) (lf 936842186350477324) (lf 44535388905489) (lf 44535388905489)) (node (lf 9224480056519836713138) (lf 8560054952304818077732) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573011789929414664) (lf 927820695592353808) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94902964506261946789871642) (lf 14161477688) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1630359) (lf 6493992582353198022670) (lf 1630359) (lf 1630359)) (node (lf 3162371) (lf 1153029267886997542) (lf 3162371) (lf 3162371))) (node (node (lf 15503515783) (lf 8265006123018195828766) (lf 15503515783) (lf 15503515783)) (node (lf 869299194305118384) (lf 140753864646772) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1585320401457348696) (lf 9002776801278559600660) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3473729) (lf 7231970450385677025328) (lf 3473729) (lf 3473729)))) (node (node (node (lf 84122371432583) (lf 819744752982736926) (lf 8781532987974186729532) (lf 84122371432583)) (node (lf 1062952877763674276) (lf 954868679756480570) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 51132458639373) (lf 1062927584632881164) (lf 51132458639373) (lf 51132458639373)) (node (lf 15772246187) (lf 134152364916786) (lf 15772246187) (lf 15772246187))) (node (node (lf 44533509398537) (lf 1335408) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852040213) (lf 1008919573745631310) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556881) (lf 828760191729549324) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781943) (lf 9002812838871671652388) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959676955) (lf 94568200896536) (lf 3959676955) (lf 3959676955)) (node (lf 35738356211759) (lf 1062965521542905892) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101272217) (lf 8707655914397899292686) (lf 15101272217) (lf 15101272217)) (node (lf 3375377) (lf 6936777505910978658346) (lf 3375377) (lf 3375377))) (node (node (lf 12416491657) (lf 139648580960286) (lf 12416491657) (lf 12416491657)) (node (lf 125908377215173) (lf 6051171642093026263048) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 7231952420594004721684) (lf 1876131) (lf 1876131)) (node (lf 3490133) (lf 8781587024572645507120) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1138823) (lf 3309933) (lf 9002857882564526833714) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 113254932627502) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1646665) (lf 107761266884616) (lf 1646665) (lf 1646665)) (node (lf 6778560549) (lf 101166076067876) (lf 6778560549) (lf 6778560549))) (node (node (lf 10403045515) (lf 139651063988270) (lf 1153055657777070142) (lf 10403045515)) (node (lf 62125695688749) (lf 917562) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364644899552838074382) (lf 13959299084) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 129755123646526) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 7748434236364146507923) (lf 819734300642885648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 122607358050316) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 936853181466918924) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056315) (lf 1153029267752779812) (lf 2056315) (lf 2056315))) (node (node (lf 87421577519247) (lf 918817894384107544) (lf 87421577519247) (lf 87421577519247)) (node (lf 140200551833759) (lf 1004407182454145074) (lf 140200551833759) (lf 140200551833759)) (node (lf 1728715) (lf 1153051256509267982) (lf 1728715) (lf 1728715)) (node (lf 3211559) (lf 1153024870108856362) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630618117) (lf 3441023) (lf 7010609525898806263864) (lf 4630618117)) (node (lf 33538124898317) (lf 1008922871206674478) (lf 33538124898317) (lf 33538124898317)) (node (lf 128107668906181) (lf 8707655911099364409352) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 97867943788586) (lf 16577798375) (lf 16577798375))) (node (node (lf 43431850270731) (lf 1008913531800387648) (lf 1153055660595642472) (lf 43431850270731)) (node (lf 105564995944592) (lf 8265096213702441074752) (lf 105564995944592) (lf 105564995944592)) (node (lf 44535523156041) (lf 1098968476816801804) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129722695729) (lf 17181769832) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10671562903) (lf 105562780467216) (lf 10671562903) (lf 10671562903)) (node (lf 12416639129) (lf 950356288330924052) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 90169483231246) (lf 1777875) (lf 1777875)) (node (lf 140204578889919) (lf 8781442903887011250214) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1351717) (lf 1144001175226794014) (lf 1351717) (lf 1351717)) (node (lf 1441187619047669808) (lf 1099000916973879352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810637) (lf 6789140490831622602772) (lf 1810637) (lf 1810637)) (node (lf 3506485) (lf 8707664940288851722288) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10134610055) (lf 107212584632344) (lf 9003074058645175894072) (lf 10134610055)) (node (lf 130304007577771) (lf 109963377180726) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 1153049057083326472) (lf 13758980235) (lf 13758980235)) (node (lf 15638241481) (lf 114361021104176) (lf 15638241481) (lf 15638241481))) (node (node (lf 927828394321764486) (lf 1008919579315667022) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 3422855189) (lf 13422690376) (lf 3422855189) (lf 3422855189)) (node (lf 62128917192777) (lf 1098971775351734284) (lf 62128917192777) (lf 62128917192777)) (node (lf 134706416615636) (lf 6567833613938326896676) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330573028832560971784) (lf 123154966773776) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 15973638254) (lf 1548349) (lf 1548349)) (node (lf 6510288981) (lf 6936723447322287325198) (lf 6510288981) (lf 6510288981)) (node (lf 3350935) (lf 1153055656166457382) (lf 3350935) (lf 3350935))) (node (node (lf 12416508069) (lf 7600959365160463040542) (lf 12416508069) (lf 12416508069)) (node (lf 581699) (lf 738665108095467528) (lf 581699) (lf 581699)) (node (lf 9445746397716005191888) (lf 8707655917696434176020) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3195205) (lf 8781496952580097933360) (lf 3195205) (lf 3195205)))) (node (node (node (lf 110511187370119) (lf 1008913529518686238) (lf 9002947960054632546364) (lf 110511187370119)) (node (lf 26941189349391) (lf 1144019866924613690) (lf 26941189349391) (lf 26941189349391)) (node (lf 130305886871749) (lf 765693303332175884) (lf 130305886871749) (lf 130305886871749)) (node (lf 13429734148749317144620) (lf 107764488110136) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 97316511015049) (lf 17047249022) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339772796967) (lf 139651802185806) (lf 31339772796967) (lf 31339772796967)) (node (lf 941365585509941392) (lf 140749434142732) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17249001705) (lf 7674674287159932289060) (lf 17249001705) (lf 17249001705))) (node (node (lf 10671579283) (lf 83570400280600) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956079) (lf 140751649669156) (lf 69823350956079) (lf 69823350956079)) (node (lf 761931) (lf 8781478919489890746382) (lf 761931) (lf 761931)) (node (lf 3358995) (lf 8781451913285289263146) (lf 3358995) (lf 3358995))) (node (node (lf 15637881009) (lf 105564659515436) (lf 15637881009) (lf 15637881009)) (node (lf 117111747289221) (lf 6936615357632695353352) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892515) (lf 1153022669609173012) (lf 1892515) (lf 1892515)) (node (lf 3375457) (lf 8781695110963702595632) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 8781505960878864318514) (lf 1204363)) (node (lf 128654404575394) (lf 927847081589604398) (lf 128654404575394) (lf 128654404575394)) (node (lf 57729796874249) (lf 130851011411976) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 129753378816036) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624500363) (lf 12215148598) (lf 1153049061109858372) (lf 13624500363)) (node (lf 35737416605713) (lf 7600959383852160712768) (lf 35737416605713) (lf 35737416605713)) (node (lf 131405666967751) (lf 16375513100) (lf 131405666967751) (lf 131405666967751)) (node (lf 139654017663206) (lf 114362363281476) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 10268876947) (lf 9664053264) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925158) (lf 116011093688332) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 936856480001851404) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139654823035114) (lf 9002947946860493013028) (lf 139654823035114) (lf 139654823035114))) (node (node (lf 999903581552459926) (lf 116558433779736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139650863194270) (lf 1062965522482430002) (lf 139650863194270) (lf 139650863194270)) (node (lf 1663131) (lf 97866467393556) (lf 1663131) (lf 1663131)) (node (lf 3162411) (lf 7674728333653995716650) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221568645) (lf 878285499884830736) (lf 1153024871048380472) (lf 13221568645)) (node (lf 26941055082509) (lf 15033172014) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311039013001) (lf 1153022668803866632) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040911015) (lf 107763548586026) (lf 16040911015) (lf 16040911015))) (node (node (lf 43433863667727) (lf 1144019869408149568) (lf 43433863667727) (lf 43433863667727)) (node (lf 63225610002451) (lf 123158187999296) (lf 63225610002451) (lf 63225610002451)) (node (lf 53331750412361) (lf 846767993437601804) (lf 53331750412361) (lf 53331750412361)) (node (lf 13577312605488242360368) (lf 134156391448686) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 12282159251) (lf 8265042144118633463824) (lf 12282159251) (lf 12282159251)) (node (lf 1581241) (lf 14161313828) (lf 1581241) (lf 1581241)) (node (lf 1777815) (lf 101164599672846) (lf 1777815) (lf 1777815)) (node (lf 9445881521099733975230) (lf 1153019372282200102) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026915284114751620) (lf 9371765731446508404766) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 141300197744829) (lf 140752455188542) (lf 141300197744829) (lf 141300197744829)) (node (lf 778271) (lf 8707601874500905631764) (lf 778271) (lf 778271)) (node (lf 3359035) (lf 6936804530807277813808) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 954870333587488792) (lf 7231979464182001549372) (lf 13356032135)) (node (lf 103915728511141) (lf 116560447045686) (lf 103915728511141) (lf 103915728511141)) (node (lf 8634004080183119200394) (lf 738668406630367244) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 134152230699056) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175854093) (lf 116561319690324) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094107669) (lf 116561923440716) (lf 4094107669) (lf 4094107669)) (node (lf 114912858317001) (lf 846773490995822604) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023667) (lf 8707655926492527198244) (lf 2023667) (lf 2023667))) (node (node (lf 119307280490633) (lf 711652307095502872) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575917) (lf 1004399484933111844) (lf 4362575917) (lf 4362575917)) (node (lf 6510288921) (lf 7674611224670521081870) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 7010555475006696325162) (lf 3227913) (lf 3227913))) (node (node (lf 11879637129) (lf 112160789856286) (lf 11879637129) (lf 11879637129)) (node (lf 1613893) (lf 846751500762972168) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 6936777493816350752788) (lf 843877) (lf 843877)) (node (lf 3424585) (lf 8781505959779352690736) (lf 3424585) (lf 3424585)))) (node (node (node (lf 10268778629) (lf 1144003926154002462) (lf 7674728344649111994430) (lf 10268778629)) (node (lf 61026184060967) (lf 13422362682) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306960629957) (lf 1062930883167813644) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 130854232637496) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 96766755192968) (lf 8264825971336519286800) (lf 96766755192968) (lf 96766755192968)) (node (lf 93696104730989123407855654) (lf 139652204838996) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 696403) (lf 1044936275599491084) (lf 696403) (lf 696403)) (node (lf 17248985273) (lf 7010609514903689986084) (lf 17248985273) (lf 17248985273))) (node (node (lf 12617728148) (lf 8264961083723387158552) (lf 12617728148) (lf 12617728148)) (node (lf 69823216705591) (lf 1004406082405629994) (lf 69823216705591) (lf 69823216705591)) (node (lf 1007691) (lf 8781496933888400261134) (lf 1007691) (lf 1007691)) (node (lf 3490073) (lf 7231952432688632627242) (lf 3490073) (lf 3490073))) (node (node (lf 1044936280432230564) (lf 113261241024556) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 8412670170696942895236) (lf 8707502788712033533960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990851) (lf 7674701299961603538964) (lf 1990851) (lf 1990851)) (node (lf 3490145) (lf 1153051258790969392) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548871) (lf 3309923) (lf 7231952437086679138354) (lf 548871)) (node (lf 1400875) (lf 139649520484396) (lf 1400875) (lf 1400875)) (node (lf 13893181639) (lf 91268592222216) (lf 13893181639) (lf 13893181639)) (node (lf 7852597349) (lf 1153049057888632852) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490069641) (lf 10939220014) (lf 1153035866567475262) (lf 13490069641)) (node (lf 61026049810447) (lf 1144027563506122810) (lf 61026049810447) (lf 61026049810447)) (node (lf 1062970472097464516) (lf 11408850956) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 114361826410556) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3422724115) (lf 7084261372214724771856) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 1004399483054063624) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 855787287454646284) (lf 1990867) (lf 1990867)) (node (lf 17248755897) (lf 9002857874867945439268) (lf 17248755897) (lf 17248755897))) (node (node (lf 14765490324) (lf 864774698855563288) (lf 14765490324) (lf 14765490324)) (node (lf 69823216672815) (lf 1004403883784994864) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 8560226076996030562318) (lf 1810643) (lf 1810643)) (node (lf 3490079) (lf 1153022671085568042) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 9002947954557074407474) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1144019866924613678) (lf 26941055131685) (lf 26941055131685)) (node (lf 128106595147973) (lf 6789167505832317108232) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 103365233573926) (lf 16443547813) (lf 16443547813))) (node (node (lf 9887652990688889487364) (lf 13087146042) (lf 8781713142954398154832) (lf 9887652990688889487364)) (node (lf 11216124835161333678124) (lf 8265060184905422045248) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 131405532717199) (lf 828752495148040204) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129856946281) (lf 129756331606096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14295408773) (lf 1008885487811117072) (lf 14295408773) (lf 14295408773)) (node (lf 1515577) (lf 134154579509260) (lf 1515577) (lf 1515577)) (node (lf 974937) (lf 140751447654412) (lf 974937) (lf 974937)) (node (lf 14093884494345342271550) (lf 1153052357497307172) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 319523) (lf 94568603549726) (lf 319523) (lf 319523)) (node (lf 35738356260913) (lf 950363987328352312) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321741) (lf 127553281785876) (lf 6510321741) (lf 6510321741)) (node (lf 3326251) (lf 1153049059365027882) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1006706695) (lf 1008913528579162128) (lf 9002893914660080746552) (lf 1006706695)) (node (lf 33538124849165) (lf 864791188308705334) (lf 33538124849165) (lf 33538124849165)) (node (lf 8560262138234951729288) (lf 7231979435594699227144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621357445551800420) (lf 134151828045866) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 113810124972175) (lf 109964249923656) (lf 113810124972175) (lf 113810124972175)) (node (lf 4094107699) (lf 8265060189303468556360) (lf 4094107699) (lf 4094107699)) (node (lf 62127843434513) (lf 828755793682972684) (lf 62127843434513) (lf 62127843434513)) (node (lf 16443662515) (lf 6936741473815424745508) (lf 16443662515) (lf 16443662515))) (node (node (lf 1253401) (lf 918813496337596432) (lf 1253401) (lf 1253401)) (node (lf 33539064487979) (lf 14966718512) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023647) (lf 129751902421006) (lf 2023647) (lf 2023647)) (node (lf 17249067201) (lf 7231970444888118886438) (lf 17249067201) (lf 17249067201))) (node (node (lf 10847144912192639614982) (lf 10603675678) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 141300197728441) (lf 1071979320820219984) (lf 141300197728441) (lf 141300197728441)) (node (lf 1843297) (lf 6567806583544469602324) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 8781478938181588418608) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9740205143286557491204) (lf 1144021517937393688) (lf 1153025970828460092) (lf 9740205143286557491204)) (node (lf 8707709976289488486564) (lf 900825483422728250) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535388872717) (lf 855761998686830604) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 107764085456946) (lf 16040943819) (lf 16040943819))) (node (node (lf 26939175837705) (lf 15033720928) (lf 26939175837705) (lf 26939175837705)) (node (lf 4093943829) (lf 954876378217087054) (lf 4093943829) (lf 4093943829)) (node (lf 123709085573265) (lf 1071953475719790604) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880247) (lf 7010564478907416199204) (lf 16577880247) (lf 16577880247))) (node (node (lf 972878684850667656) (lf 7600770210677578252312) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 35738356244527) (lf 950363985986175012) (lf 35738356244527) (lf 35738356244527)) (node (lf 14564368537) (lf 7231916388498450808846) (lf 14564368537) (lf 14564368537)) (node (lf 3244301) (lf 9002803834970951778346) (lf 3244301) (lf 3244301))) (node (node (lf 12416589989) (lf 123155906297886) (lf 12416589989) (lf 12416589989)) (node (lf 117111747322053) (lf 1071931485486940168) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 1153019371074240532) (lf 1925349) (lf 1925349)) (node (lf 3539279) (lf 1153029268558086192) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 1153022671622438962) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 12214255662) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893165191) (lf 101164197019656) (lf 13893165191) (lf 13893165191)) (node (lf 7315693637) (lf 93469494558756) (lf 7315693637) (lf 7315693637))) (node (node (lf 1006739467) (lf 13087146030) (lf 8781713133058793504830) (lf 1006739467)) (node (lf 1450033) (lf 123152819290170) (lf 1450033) (lf 1450033)) (node (lf 100948774286038799349235726) (lf 12616957964) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 17181409340) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 9371657637358869921808) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 122606552645644) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762089264516544363790356) (lf 1062952873400696844) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1108019664322756792) (lf 8781505953182282924068) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 10551960982613777399822) (lf 900803495874592792) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691372703) (lf 140752455073840) (lf 106115691372703) (lf 106115691372703)) (node (lf 1827019) (lf 8781695092272004923406) (lf 1827019) (lf 1827019)) (node (lf 3309861) (lf 8560136020396645777450) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3359103) (lf 1153051258925187122) (lf 4630585349)) (node (lf 33538124898341) (lf 1008919572671741998) (lf 33538124898341) (lf 33538124898341)) (node (lf 119311039013061) (lf 1153014972222357512) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 130853024677926) (lf 7047274535) (lf 7047274535))) (node (node (lf 9887797121270128132100) (lf 900827140743299136) (lf 8781713156148537688168) (lf 9887797121270128132100)) (node (lf 11879686289) (lf 927847083871420480) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125265038) (lf 1044925280483049484) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856913457) (lf 129757942218856) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691192343) (lf 7600923328666862616592) (lf 3691192343) (lf 3691192343)) (node (lf 4362543129) (lf 1004417075643023374) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 140753326931980) (lf 581655) (lf 581655)) (node (lf 141304358985919) (lf 6936768496512700645414) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 1368227) (lf 1008893184392413214) (lf 1368227) (lf 1368227)) (node (lf 11806208975238779568176) (lf 1062972119954849848) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843421) (lf 17181081620) (lf 1843421) (lf 1843421)) (node (lf 3211569) (lf 6789203556619568693296) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134560903) (lf 1144021517400522768) (lf 1153035866164822072) (lf 10134560903)) (node (lf 90673421238059478307602444) (lf 8265006136212335362102) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5302231115) (lf 1153025967338799112) (lf 5302231115) (lf 5302231115)) (node (lf 1908967) (lf 103365904662576) (lf 1908967) (lf 1908967))) (node (node (lf 7600770206283894702214) (lf 112163273179212) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4094058533) (lf 116561655005256) (lf 4094058533) (lf 4094058533)) (node (lf 62128917192781) (lf 1044928579017981964) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007157) (lf 8707628904894762926116) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 113259361976336) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558541550665770) (lf 14966784056) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2023575) (lf 8560027918612425900046) (lf 2023575) (lf 2023575)) (node (lf 3195139) (lf 1153035864956862502) (lf 3195139) (lf 3195139))) (node (node (lf 127005875298439) (lf 864777997390446622) (lf 127005875298439) (lf 127005875298439)) (node (lf 9445602264933595545776) (lf 140753864745076) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1585320401457348688) (lf 1153014973027663892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3506497) (lf 7674692308155511570480) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9731907719) (lf 878301993499017246) (lf 1153029269363392572) (lf 9731907719)) (node (lf 1062952877965025444) (lf 1008911876090232890) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928551661581) (lf 1071934784021839884) (lf 59928551661581) (lf 59928551661581)) (node (lf 9224444023324234301610) (lf 17181327410) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389090457605750796) (lf 1597552) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11363716799950966112276) (lf 123159127523406) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 123709085524113) (lf 936846584397053964) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249001717) (lf 1153019372147982372) (lf 17249001717) (lf 17249001717))) (node (node (lf 1302683) (lf 864774695634190360) (lf 1302683) (lf 1302683)) (node (lf 35738356211743) (lf 1062972118612672548) (lf 35738356211743) (lf 35738356211743)) (node (lf 1777865) (lf 8781442890692871716878) (lf 1777865) (lf 1777865)) (node (lf 3440913) (lf 7674647268860702900266) (lf 3440913) (lf 3440913))) (node (node (lf 15637880997) (lf 11543101484) (lf 15637880997) (lf 15637880997)) (node (lf 117111478853765) (lf 6124958618387998687240) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 7674674278363839266836) (lf 1925351) (lf 1925351)) (node (lf 3473751) (lf 9002947953457562779696) (lf 3473751) (lf 3473751))))) (node (node (node (node (lf 1204359) (lf 3342701) (lf 1153024870645727282) (lf 1204359)) (node (lf 90068884532267569981440010) (lf 116553870164014) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 57729796874309) (lf 114358336749576) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 103365099356196) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476787339) (lf 100066497347638) (lf 8707800059272789360708) (lf 11476787339)) (node (lf 35737416622097) (lf 139646433361978) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912858300615) (lf 15570108428) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203773485263) (lf 130854635290686) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1220629) (lf 79168729890832) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 116010422517772) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771093) (lf 1062953972912341004) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523833403) (lf 8560226089090658467876) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031887) (lf 112160387203096) (lf 105014032031887) (lf 105014032031887)) (node (lf 105565935550622) (lf 950367285460631602) (lf 105565935550622) (lf 105565935550622)) (node (lf 2056403) (lf 90169885884436) (lf 2056403) (lf 2056403)) (node (lf 3227943) (lf 8707718980185845383210) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630814725) (lf 3473791) (lf 7674692312553558081592) (lf 4630814725)) (node (lf 59927477723179) (lf 116555749425198) (lf 59927477723179) (lf 59927477723179)) (node (lf 119310502109321) (lf 1153018270757289992) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 101166478721066) (lf 15638257863) (lf 15638257863))) (node (node (lf 25840603766799) (lf 107215269527616) (lf 1153052362329145452) (lf 25840603766799)) (node (lf 3959873587) (lf 954868681635692608) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412365) (lf 140748494503948) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722499121) (lf 130857722298476) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10268893319) (lf 9371810759746200797200) (lf 10268893319) (lf 10268893319)) (node (lf 1515703) (lf 950367283447365652) (lf 1515703) (lf 1515703)) (node (lf 1827033) (lf 91268994875406) (lf 1827033) (lf 1827033)) (node (lf 140204578824383) (lf 1153018272770555942) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10773348923200854310916) (lf 819741997492781086) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1441187618913452080) (lf 140752455139384) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794719) (lf 6936714443421567451156) (lf 794719) (lf 794719)) (node (lf 3359031) (lf 8781451916583824146480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 878301993096364056) (lf 1153051259327840312) (lf 11208351879)) (node (lf 103915460059301) (lf 112162400469046) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772278987) (lf 1153051256106614792) (lf 15772278987) (lf 15772278987)) (node (lf 1908937) (lf 127555160834096) (lf 1908937) (lf 1908937))) (node (node (lf 927828394254614662) (lf 13825761358) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 7852154917) (lf 139651399532616) (lf 7852154917) (lf 7852154917)) (node (lf 53331750363153) (lf 140748897206284) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023543) (lf 6789194542823244169252) (lf 2023543) (lf 2023543))) (node (node (lf 84122774184073) (lf 9664593936) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575931) (lf 2097235) (lf 4362575931) (lf 4362575931)) (node (lf 5973385289) (lf 8560036925811680657422) (lf 5973385289) (lf 5973385289)) (node (lf 3514795) (lf 6567833617236861780010) (lf 3514795) (lf 3514795))) (node (node (lf 11208532105) (lf 8265042151815214858270) (lf 11208532105) (lf 11208532105)) (node (lf 1614019) (lf 765686706262343688) (lf 1614019) (lf 1614019)) (node (lf 1013431976714764496) (lf 9002803822876323872788) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3227973) (lf 1153024870511509552) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13490004103) (lf 107212987826206) (lf 1153035866433257532) (lf 13490004103)) (node (lf 61026184060971) (lf 927851479636181050) (lf 61026184060971) (lf 61026184060971)) (node (lf 121510062301381) (lf 792714901499052044) (lf 121510062301381) (lf 121510062301381)) (node (lf 110016382146554406048989228) (lf 114361557975096) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 114908697059465) (lf 684626311284719632) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638441930791) (lf 123159530176596) (lf 34638441930791) (lf 34638441930791)) (node (lf 1008921229322190992) (lf 846777889042399244) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249001657) (lf 8707691955289546227748) (lf 17249001657) (lf 17249001657))) (node (node (lf 10671579275) (lf 10200924184) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 140752454975524) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007709) (lf 7231970431693979353102) (lf 1007709) (lf 1007709)) (node (lf 3375385) (lf 9002812842170206535722) (lf 3375385) (lf 3375385))) (node (node (lf 15637815433) (lf 109962706092076) (lf 15637815433) (lf 15637815433)) (node (lf 8412670172896167502018) (lf 7010402333927667777544) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990891) (lf 7010609506107596963860) (lf 1990891) (lf 1990891)) (node (lf 3408225) (lf 1153049059767681072) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 1153025970157371442) (lf 1335435)) (node (lf 1053936882281627786) (lf 954868679756480558) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135164195684672269221896) (lf 134149546344456) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 134151425392676) (lf 16443613413) (lf 16443613413))) (node (node (lf 909820593553129611) (lf 13087719478) (lf 1153051260133146692) (lf 909820593553129611)) (node (lf 62126769446957) (lf 8265042170506912530496) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912858267791) (lf 2097164) (lf 114912858267791) (lf 114912858267791)) (node (lf 131407344877774) (lf 129755526299716) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 14295408787) (lf 1143993478645399568) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 122608163454988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 140750642249740) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2089087) (lf 1153035864822644772) (lf 2089087) (lf 2089087))) (node (node (lf 999903581552459918) (lf 1008889886931681304) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1144019871287656606) (lf 1098994319501459506) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2056347) (lf 101165002326036) (lf 2056347) (lf 2056347)) (node (lf 3195179) (lf 8707746001783609655338) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074183301) (lf 878288798419763216) (lf 8781505964177399201848) (lf 11074183301)) (node (lf 59926672416805) (lf 1144037459110920238) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107132035209) (lf 7010609499510527197192) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 114360618450986) (lf 15503777959) (lf 15503777959))) (node (node (lf 87420906365067) (lf 1144021520621748288) (lf 87420906365067) (lf 87420906365067)) (node (lf 100067571941522) (lf 12885819456) (lf 100067571941522) (lf 100067571941522)) (node (lf 62127843434569) (lf 1044926379994693644) (lf 62127843434569) (lf 62127843434569)) (node (lf 13577312604388730732592) (lf 17181818990) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10671546503) (lf 900799097828081680) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 14966620196) (lf 12953526425) (lf 12953526425)) (node (lf 1728711) (lf 103363622961166) (lf 1728711) (lf 1728711)) (node (lf 9445881521099197104318) (lf 6936804525309719674918) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1368103) (lf 864777994169171998) (lf 1368103) (lf 1368103)) (node (lf 106115691389105) (lf 950373883738456132) (lf 106115691389105) (lf 106115691389105)) (node (lf 1843423) (lf 9002749779680795328532) (lf 1843423) (lf 1843423)) (node (lf 3391803) (lf 7010591507102250238000) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 1008913529116033048) (lf 8560145037491505184828) (lf 7305658333200028598407)) (node (lf 130304007577765) (lf 123157516910646) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 765690004797243404) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 17181311024) (lf 16846266603) (lf 16846266603))) (node (node (lf 44531361898509) (lf 14228414548) (lf 44531361898509) (lf 44531361898509)) (node (lf 7852236857) (lf 1008918474234003532) (lf 7852236857) (lf 7852236857)) (node (lf 123709085573325) (lf 882802288551657484) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089207) (lf 9002803831672416895012) (lf 2089207) (lf 2089207))) (node (node (lf 828746454143238280) (lf 711652307900809240) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953559213) (lf 950357388916310052) (lf 12953559213) (lf 12953559213)) (node (lf 5973286937) (lf 8560054940210190172174) (lf 5973286937) (lf 5973286937)) (node (lf 3293449) (lf 7231916403891613597738) (lf 3293449) (lf 3293449))) (node (node (lf 15637815463) (lf 8265069173412979130398) (lf 15637815463) (lf 15637815463)) (node (lf 46734412161093) (lf 855758700151930888) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 7010564470111323176980) (lf 876645) (lf 876645)) (node (lf 3359055) (lf 9002866888664269963312) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110511187370117) (lf 1144021518340046878) (lf 8560172060188781084734) (lf 110511187370117)) (node (lf 61026184060943) (lf 13690830906) (lf 61026184060943) (lf 61026184060943)) (node (lf 8707854109071898132676) (lf 1098959680723648524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307833233612) (lf 134152767569976) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 114358941237384) (lf 684626315713904656) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407855638) (lf 15033303136) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 1062950674377408524) (lf 942163) (lf 942163)) (node (lf 16443580633) (lf 7674692301558441803812) (lf 16443580633) (lf 16443580633))) (node (node (lf 14765211796) (lf 100065759117336) (lf 14765211796) (lf 14765211796)) (node (lf 34638576082975) (lf 1004417077522071594) (lf 34638576082975) (lf 34638576082975)) (node (lf 614427) (lf 7674701296663068655630) (lf 614427) (lf 614427)) (node (lf 3359007) (lf 7674674290458467172394) (lf 3359007) (lf 3359007))) (node (node (lf 1044931881714614408) (lf 116559775957036) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 8412670172895966150788) (lf 8781289765007005958152) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990819) (lf 1153025968144105492) (lf 1990819) (lf 1990819)) (node (lf 3514795) (lf 1153052358302613552) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p30553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20b43df47b790621eda8e0c5b32381488e37286e90c0148868e583b4a25b140c89651bd8b0246f23e8c7d30fa1487e41b87e390421f8a90ec06302a5486e08d814ca3ab05bc8ea45c98ab613542e45219818e43b290bc03900da43dc0c1521580c6302a8d6c5bf0ad646b28f1c6e30e191ff6031814c8eff1f1c3e788310ffe1dfc3fe91e3031946ee8dd812d100206343c4c7d30f11484e7388e8d05c6385a908c5ad09da175a3dcc8270f71483e0a7920d8ff2482e413877aa4131b8436e8600a40f16bc8fb51f38e2e47cc86e91bca40b047c0135195a32a06328e1c7c70f9e20c43ff877f0ffa06342bc85cca36f0dc48db91c2a323464441752038b860e4c39e859f033948062e183932199475e8eb877ea3ff128434f51fd8e361c6430046cd8a0e1c6436651fb8f0e47241d951f9818e12aa290c5030b6214828fbc5030a4114761f3851ca3eb16d42708451090147ce09891a8a3e31f3c8cb818ea3df185c34051ed9ce60eac72851eb8a0614728f4c7ff0ff9479e08782bea1c7438c0a751e5825a46a28f1c5290b9947861938710a3bf0a641da51dd856e40428edc57302c5476619582fea33f16ec8cf51d790621fd28eac5c5071e474e0a0819ca33f17343fa88310efe20bc8cf51d180f243da8cdc5732335442609f9108a39f05dc05f819a8fd7156427e87eaa39b433c1d891cb8ffa47263ff87cea34f16fc2b591a6a38f1fd48e2c831105d470e2dd86db06e21c8a8e0c123030146fe0a982dd029946f62dd86db07121c8a8ddc55d0b9946e639191b7905e20c48dac7c7076146ce090811d004d46c60a090cca35f16fc8d6c5af0bb146ae2038448a343156427e85a5234146a62de836902da06328d0c11b2341469e2d787490bb146962b9833f2339468e27e85552343144487990ce8fd714440a787eb105a1de28cfc18d0a621c8a8cec13502c5466e09c8162a333140c36990fd0c01465e3ff8786a32b0ec48c9c77f232320c43e3518f82721bac18f518d88b61682344c5bf0d11462e2b2870c836f00dc0db51898ac616cc28f51878b620f9c28f479380ca1e4c4148758a30b19a434e51198dd61cf2880c6e1220120662fb85fb22311df63ff877c8f87026c2d047a38f8620643d151838cc608728c0c1b3021e0b148bfc5f70d0145f62a78164a2f70f241b051798ae61b7c3875129836644a28bbc65d04d945d632d82870126084a8b9c0550aa145c6319869ca2df024c1418212a2db1b8c8b5c56f0cae1c3a8b4c12922cf16cc0c15165812e087a8b1c79d0f1545860d986c70585457e33c878aa2bb18d4300515b8816009a8acc091015d455e2b18550a20318fc2a8471380824402385c70b0a761c4a406c8251019455632e8680a2a7105422f91368ecb20ac3b251518bee1a723a6c74d00111d3e3a78008a29f188c340512f8cd61682860c1ad218111f623e84750b4144962cd848487ff0f5c1ff405d80ba1542409c6590352024423788130425205e01a809108de44bc33b4797835a44923aac755102d19e641487928c1b183423786788ea31d443cb514d894e1682108c6590421452e33f91498cbe19842d0514782f616828a2c79310521eb20e7c601004e073c30080270dda450e0a18322837b06b431386c7037a003c16151418f2a1e7e415879ea27f198c10f513d835a00340de513b835a06f289cc79d0ec5447e0d6911ea26f0f5c021862907f544d61eb80430c520ff23cec8290f39122637183210a7a1c3a241c4890b12120a899d0f7030944c633c912f815e205640a87698fe61da2896c5b30a411f5e3b388250fad44ae0488239015d1e36412878c844319b404e8220a253043c893c6c70589449631386c7058a003c0de51238ec602ba402c751100a178a890c669043d204e33b879d1052204a88fc2bf0582003c2f481bc8d1316ac2b085d68d0b1a142f38688a23b098434051178352012c14181c4a22b1db406ac8310efd034e069801501a924ee49d9117222a132c25a894c9277447488a893f097224ea88ed11d159212ec566511d89a6131c562511b836644660b882c4a22f136426684c115b544564a18947097e24e2889c0490c5e0712888c1b321ee009c087817ea21f05cc04e85a0a21b025c3318222a21716fc2b484ef0bad442606190e892eb0a8c14b8974a20f16fc28185610aa144162df84df08a212aa874c16f033510d62e090e8884f10d42138550964719a434f4b2196422c8c2a8510382ee009a225c40908160742222c44b0a721112880c3d70a3618941ff50ff835a18a40de4967816e259a87ec6670cca168287dc4570b42199425850f98ae205924b3c95d0176259a87bc17102e6009a87ac57102cd43ce3fb90f1905a1faa877c177013d1f9622c84b08eaf1d5c3f2452b8a6214ac39150ed8b82101c22884dd095543ae2df84e321d3101c25750e7981e301c17a8c0ca1cb1b2c16246a38cd2088a350c6a30bde1a82871c77f10621dda870c3390ae6059a86fc72321bb1e1c3ff883882d31bb4300415f82d214f40af50db8136088286cc6590ce9435e1948365056e0bfa86ac54b0a76022422350d3856e0d5c17750d186de432a867c5b70aaa16942e650cd82de0672865c131031943262db84db0aba1742863c5a70b6e1344862c55d0b91430e2fd85e7218300fc0de50bf821e0b0a85ec1a5036d) (ReplayFast.packedGroup 6 0x1b7c39d52ff8ca6180297ec5730682059297dc62907fd4be609a90e8a5ef153c0b352f58fc61fea979c13502cd4bc6297848ea5df0dec0b69278a5db032406591b2a5d704dc93652e98d1a124c248852f25cf15fc0c552e5880e13da971c65d0d054b861ca819ca5bf1f8c41b8726a5bb0e0c9284151825e0cac0a852db825a02e40a68783a4161e0a96cc0cb21d14b5e2d781828843100c05c87830fba108296ac04102fd4b4e0a086eb072a0c7a968c3dd022e147a967c52f02a54b362cd8486a597072c3768640a5931b8c38843ed8ac61b4c1f691eaa58f1bac1ca8742a58b195c93f528d82da4a32961c7e30f091fae08d87eaa5831a3c39252bf8a961c4295ec4530c014aee2be8720a37b16042dd47ed81aa47148de87ec904300e404547838f061f84410521b8ab2486a95cc52f083d4ade87e84a708b94ad620384aaa56702ec6c552b1825e0cac0a952af88aa1202956c403091d4aae30f8680a21716bc885482b828620aa954c56b24214a9e06a87f50b9943ce879850ca54b43c43fb85cca54706fc0ff52a18926487c392529f8a1e43c43fb85ca904705bc0bf47578eae208a913c5af244d4a7609d8026a53715742e852998a7a43a294bc62507f54a5622884a8a5271a4424952918ad64a3e2d785d6a51b1c5c1bd90dea51715fc24752898c1642f2943c5cb21e61442942c13b02294a0e87e869ea50300243ba527f8c360fea8a1c1c92285499e0969266a1ff010c87f527d81aa498e3fa85d0a4af113c24651c38a961c3a8d1d1eb233301041fd51838d1e0e1c393447388e616828bdc68d091945be30d83f6a23b1b8c38750fb807200f428f50d3828620c60298550905b0fcc8f5482b827a009a414c57324ad20963689198904316e4931481b8b6e470a3bfc5b70efd204e2d291a2902308e440948078b8243ea401c32921a506de30a81b68fe706c48c147f1834e45ba3f7c26122f51c8e32f911c842306a4108418f8b7a063a0e0c1a7038117462db85d0838b069c0e241c3834e070a109c1a90425083e0d4820e842b06a410a42178352085a1f0c3d307c10f8e1e983e287cb0f4c1f2448f8b72123a288c4fd0a21143627e850c8b9f16dc2e745bb8b761c8a0c9c5bd0325062e2de818a832316f40c847258b761c92390c5bb0e411ca62dd8728892b16e424a44938b72124a246c5b9091912462dc84908ebb20943ae474f90561d3a3eac82b0fa91dc641087708b0720b42c147a9905a1ea2084c83102111ef641887bc8f8b1f1440d47db8f8a20423ecc7c50fb110163f984048ebf1fcc3af45e39052178a3a6c8290e99178e40185e28eeb201c2f145838fe2160a299c7ef0a6510163ed840482131dd408452378e2e05b491b527b8c5e071e0d381c68b9316dc2e45279826206362de818ca4ef15742e5c5b70b9549d600e82c48a3b158c2d8851ca4e705bc938c13503391c9e2dd8726a1a316f486852118b7e4842923c573248d49362b8924ca3370ce48cd51e78366479a8c4c503231145d60d49174a2cb06c48b2516d866e45b2884c5c5221143a62e290e8a21b06c488651278366449a225c1af089549be31e8b228fcb17043f250e583664392351c1b10d450fde1eb83f687fb0f5c1fe50db8362436a08ac509022907460d781d0843706c410d45d98b7e17622ebc5bf0bad17562df85d48a47140c291451f8a06147a22ec3db08b90fe61eb83f887f70f5c1fd44ab8b8212aa2edc5bf0bb5104e1ec8412844706c4111421d8362087210fc1b1043d12b62e084ac8953170425444af8b8212ba258c5c109611d0e2e187428e77170c39d473f8b861cfa162c1b305890b0e0d982c2857f06cc15f42c183660b0285fc1b3217d438609c90e0834317140d0419b8b8a066a0cec5c50339067e2e2819e8e7b170c39e47418b861d02929c56924a51b3637286cc844306c4110526d804e46cc0998160a4d700f424041a38b8a068a934c363219b171486652678236053a932c5b502fd498e0c5857f091d498600b8128a4bf04bc862c55d0b6e054c90690c4a4bb114424251b18b860e548d8525b8b66049c0bf52598b82101c2a8525782c6057c2a780610e1e190c21152558f7e1e028e7c5c5239d494e2df85ad09d2175a061c0bf0186009a2e6c5b70b9949462de812d031947269058152904f1f1c1d947dd904e1f723bdc77b104e1f2c1d847878f0e47241d6524f8a4e46e2926c135010a0582417c8310b7620bc391524b8e2e16ec1be86db0e45467e8cf92498a52149c86f52478dc60ce438852318a1215428fcc5c5080e13948fc51198b8a0e5488c450f89fa143a8ddc5bd24611d4e36f870c801300243f98752a24316f48dd50cb836244823ffc12d029d1fb62de838921951f4e3ff87ec8ee71f4c3b947df90621f7a89fc6330d3505560d8913e82970554294814aa48b053c921d20b0f951476281851ca30f140c8c3524190021f441db481f9042207a91fc53d0a9e1c3291ec7c707691eae41087aaa32b16f48ca523b86d204b491cc3b1232646a28f8c5bd052e02dc8f883b2a46f0e0c86fc5bb21bd46e62dd91b8a46b15342a5831e863b11442d0431b8636153c18e50dfa1be0632919c1230272159c0b15231831a48be8c983b4a45b1284069522ba3220eca8e9c58d0b0a474a914c08521e9489e87b817ea44b01e403680268f7f)) (q (ReplayFast.packedGroup 6 0xbeaa35c157273102a601a83e10fae02a2a34c02d2179519e31182590d0d5196331825522c9517e048945ea3ff197431e91fea8c700cc85e5461886644daa2fc65b04ee0aa48a2c79f042509ee025862f04f60aa48a281c4a8bb17742f08676a8b7024413882129bb7516c6ed82e71dc5516e16882cf1b6951662b69210a8af1a4c39254558d22130c24854538a9e1cec39e863d062e0742a28d4511bde3bd416a9008959b2b3456484bd15b55146a288de105c23ba2a28c2c9059636ea562c4cf1589513e25c84bf158d2b1626184d515892b3625b84c91599513632e867ea89736bc71082e11d0143be06490eea89310e430d803d07f9511e30b861f0e1151162ad84bd0b95510e2ad85d0a5831c5c96054418a4a14bc2e591d7031950fe0a0838f034150f6261868d28761c84293852d0b964bd4246543b906e20e43f191e9091a14942e554398d1a2bac36d92de824b159c03c812502c150de09194358b6605faa19c55b09aa20ba76cccdd1db2092c7e9543184de0872a17c03d0c3610e41fd4eb19d6e396c35a8eb0a85b048c28f542b84460992a14c81f0ff5509e1408886a84b509477f82311a15509611a822f1959508e7c68ccd048e3b2aa10cc9f048e3882a07d421281e33241198ca8a81f08e4a0754219a1e3c0c1188f90a83f507c11a82471d9d507e668822f1961507600c801b2445506e1a38f9aa8332354a0b88c7099e2302a0bc4d50992233a46ac8e5118a12fc46a52878aaa4a1aa0ac77310014d9e2aa93668bab137c2ea5413990e08bc64154119dfe342c11e8fcea81f092c7634f23845633b265accb51e46091476f540d85ae3832a05cee1196e0914792540986963922a03c2c91c415016334821ca80739cc1648e18a803188c8605309a612500477682e51b65500617182e11bc94c268068ddb05da3b8a4cac63d261123ee47d84d109b6265247dc8ff099e23ea9ffc44103f2110a39fc5750b951ba639f87410dd247f29fec5a70b954fee2d384cf0b954fe606580c9004d4fde0708d4aa7eb203c32453f3835e06b40ff53f1807e010c28f53ef8be617e434f53ed8bce1a7a9f5c1d10dd218f43a153e980f604129f3c5b323d54d4e9a985cca7cb1a3c7ee53e38afa12329f0c2c10d961b2439e53df880e128422453dda20207429edc459004d461e2b1918688bb198422e53d984ea09fc7224e2f84f638ba0c3c5b3024e061a9ebc16f0305030e9db80c2a7ab1f8c2995167a1ee459a061c0c322074edc0d0819f027e440a9e9c5b310454f460b98171279f01ec037802682fb05f42c68186a79b13ac08253cb8aba17329e4c0c702054f1e3ed8790a78b16d40c053c3898620ba9e0c717105d4efe7258e4f068e38ca9dec53d0a9a111a9a4d34924f14eee30590bd22be071292ad25506a14a962d292a4a7734cb41f0528582ea4a129dbc13b21994ed60b78180a76708f41258dd4a76325fc15b8982a75f19249d6c0650ebe203a9d5c4a109ed4ea625b929d889e12428bdc13f25392bae265844f080645ea51dcaeb0d2228ea901c53b0a7a480a9d3c3930e794e960308442a74705c422e85a0a74305c415f535ba6b6064a96dc40325b51f4e06b84e70199144638d874285df14443e982eea73f1e343b3539d84ca4434137539ba7364e7c9ce8f5b048e330a9cfc227047a08ec664539d845e08c466e539ba7363b6465182351d854e6e9cd8ca104823b1a9cdc22b045232a29ccc10b028949860059260a72f00fc9cac62722754e4e006801d0251438e09690e324a14e4602083fea5b7018c96d538f8aee173221dc727238e172a215c43b0856154231bc6370c6a15429c6c5a50a21248e15b8922a7171374240537b845e08ec7b44e8da6f63a329bec5a509b620be41785caa6f74dec169937ca71317142e183a0a18f483c863537f825e053a746ce8d26fe39b29c3c10f02514e161ef850ea7071b2485f53818d8e42fa9bfc2cf1c3d4df61748e12a6f7398c16b8e16a6f316d40c147d38fa61ed23bec77d029d4dde2b485d8a6eb0a9c3cfc79f0f5d4dce62d8beb01ce34e29b8c4db0b9d4dbe1b7813126db206c1d8518981120cd409c90f487df0fbc0939188a6d71d5433b5369a5de27ca417c82f0fe94d9e8eb934aa6cb18e40e85363801a022a8f1c33323c54d863478726a6bf025c013535d853603c28a7c663229d4d6e9618492a6b305348df815305960d429abc11b0656053a9aad0cf26a71fb43fa535187b616829a7c8010ee603c29a6c38b26754d2e2d285caa693475c8675347a1ba1c9a9a2c29b268702dc07853418c6647f299fc3330e7a1d043a987110e361c6431986190c014b061c092c0a67b0e1499dc0b703214ce68fe873aa66f433c1bd816d0fea035493c533582da4cce1bf818ea33f05b41c18717233d1d4e3a38752a66300342da9132a5cf02e49738490a65f195c38852dd82da4b72996c7d90f214cae34c86970c014ca60bb80c903354c9e37e815ea64b104c2a8528d82624a32978d2f103154c8e22a8486a64347a42e6531f8272059a98ec40709514c6e09b8160a5fb01cc09b92fca63302140af53178b3a121298ac62507f94c4e05c818ea623100c92b530f8b4a155426483df253d4c360628026a54b4a94288530b87fa1884242530980ae0742983c341260b020c0af5303826a473c88491b2a603) (ReplayFast.packedGroup 6 0x3082ac2c5e70bd21c72ac1c10f058956062078550aaff19cc15080a519c955f604e8222aaf7102c8ab5579835a06c41325577859e3be2abac35f0d0949fe218927eaae7043c18f55718c42198433f556f86be1a1475c556d8cc619faab5c5ef0cfd55a63318222aacf00fc09453f798424fdc72f55658a7614f418f55638d8a1c72ab0c0b9091d557e73d8da90292306aaaec25f0d09556e18d8323027a0b12a94c1fd2a520812aacc69909ed555e3758740aaab3f2c82c86af20a514de29b85a08a47187c3108522aaa717a42fb867eaaa3188c89d530d81824c3299dc0d52675553e2058440935f0de44d7554d81aa1012aa5cf951ed208ec7695549881e12c29fac5b30b410f561ea93f4aa8f0e841e6554586be05f2aa1cad725ba29f2aa0c37f294954fe36790f2aa7b0e2c50c553b81664ad2a9cc12d267554de38b84d1105d4936981924caa6b12dc55750c7825e431aa99c0c721d14b9622392e5088954c605984b0aa5f18849c850f389920f7c87985caaa5b12b4258840709f554aea2685110cfd54a602881d0aa4f13449fe5525899224faa5bc567296d548e2d393caaa4348349e554938b02063a526c36f06d229324ded493137a27223abc6912a3e1d5c35d551f8d224a72a8ec00b001a0332917c0b706e648bc0c8551b86ae48eaa8cc377232a16048dc5517858a0c92a8ac11f024e009a80dc46f1fc5404e0b981829f2f404c7cb901b068e4182809d0131f220d0c7b9501386960d14809551387b214142a853a3803a14249d155118ce61aeaa87d42d0ace4a5ca5b52eb8a7a4baaa86c40f09e13e7e824905708de34127afcf5f048a08ac7cf4f5f9fca08e47af411582660452a85c58b0b3e05faa84c17308b2027a639cc7d18e608fc63b5507836606bc19055058a82141c1628320937b0da44de55038892110c30d83fe9297134c26784b91295540641987bf06a101ae27e85a90b0501a6034800100d50496a1694b7024a4a5a437c13901060cd40b3486d90da21bc01354ff90f221ec01354fd826e01d40b054b7824644b295ac4e5256952862b484e30bad526e27385d70a7214f4255859d03354e162d49384937b0d941b589bca56f162495b51f186e647c2a48c663296d519e1c5949aa8b75284a48544f8456516a566cac515994cf6261944ea3071b6c8c152878b4a4a1a280c66328cd1016098933c8213140408443d587aa1012a79c5c329e50d3e312834e8bab16b42ea545380b6514aa35c04f28d543be22c90eea5c3025c10d52af8b6a4aba0dbc14125c106960d281b6a9f71b242fb85f10d3e1b2c3a1529f8aaa169494f53e38d1a4f8c39254f9a3f6063a9edc4af095a103c9ed51578a06455aa7bc5030b6653d62d092b781324ada9aec06326b953ce28283d90ae647b636f8550874f47b41d283a71c9953c608180fd29df021c278543d87ae50b42fe85eb0daa50f498254cd86be5332a70c88311a219cc47754dd856e4c22a1ec3d7285a538411291a729da1d4c08b88e111d223d4a6e943d11a153b62fc85eb0d02428aa1ec5a5261e2324a6584e511de50f446c54e1910617e42f594ed0cfe0ac41af83d70b6a47d49eb94e0a9db17e401094eb85620d7c111826aa7cf15949f350a38b6a428aa1ec44f287950b62d9942ca9d315842d591eaa9b70f6c2fc83d90be6139ca6d54e78b5a1762a72c33f0dbe1d1c17e54e38e3a1682a70c0210036035ca6fc08301f91d4e19f85730ea5537638b88aaa1470f5c1ed8486a14342847f486ab2145536e34e84a8a9b313ac2404df3a61237cc1648dbea9af1a7425848958d221a3444a54d58b4a20baa12c3d707b215c42235423a84a508aa69c38329a316eca67c5310319533615883d0a86306d4a078249283d099ea188266a97f1baca5f531387064c4aa16c5672859532e1eb83d9010a15c422154c999b633fc1168cc6a98f1594a62c5b30a3d530e2b2851ea98315cc28283d90dc652fe09c8550a97b0cfc8ed5367a6ce0632a5dc0b91a7552e60a08322a96f095434148e39b3a0b5c6cb48d3855a44ea465c8d311960f7c47154b58182116425554b3a89a19fc32f873a869f146c1fe434d869e16041a652ff8c9e4bfaa36c5af28d944862bb8581224152c623c9136a95f22444498600a95b02ec4f15113834e444aa55c81b076952a60d8821f0bf2009aa53d241219d2ebe5c0823116552e1e5c38245175d52960b69250a8bf08aca2f4b2d81722cb2408c60f1021528e32c8212a9431714a4394a107160e044df54a18b8617144e9837f14e9527e3468a32a9331a4c5795487a90e5262518c38b14e926c62e085c5123626c405c8a30a93b287405c8918a9370ddc1c48a0aa933170c2e2949914360ddc4d554998b8617141b4836b13694a3636d928ca92f1054278549386ee0dc41b589b68f1f524c3c754958b8616fc3a554938ed2029aa48c5c30b8a28444d68383144d523e1ce831ea8fb0124a3e548d86f629d2a45c5e7044552262e185c50739521e2e185c506ea0dcc1b389c8838f01240e3548581b2034aa41c04d01ad520632d8212a8ff18b4324404b80960a2ca3ec631038951ee33d8600a8f3445c8a09174a8ef025c35154758fea4d2e2aa934aa8e719248a2c7db0f350a968a282a4a8e317042e186a0a8df025c02b80d6a8db15b42ec42fd8ae61c4217dc2fd0a62))) (q (q (ReplayFast.packedGroup 6 0xcbc1d855718cc64592a8fc16703ba0f32a8dc16d06d2063aa46c1390dc652321d6c3290759523619c9506a5cf194432691fca49305b438b92490ba11f9e3ef80d525cd15d62e785d10aea1f9a945d28b0fea5232416c6d30aca20b293ed27d2949521e197951a949b12e4a8f49bd949a26f295bc59d256d4e362aa938c8a1b1554286447588ea55c29c2c5572709516ea43945aaafb19b4abe5123806a448a8b3c18722cd5106b028480a74b0a840785313870605b405c84c526265104247515b87ce0fbc8c38563255e045c08f915b274a0532b41c4530cdd5a0632b8446acff1b1c36a534d87164d3295fc539257d534e0b691c501aa1c5ca69565586ee1a34a67556189661212a49c1312ca94d3606a94932699523605c84c5291a17442bc85750a4a063c96195608fcf14a43f35493816e524ab3ec5790b9d1f9e05c87e7092159ee19483b4a54b155416e82df254957aeaf58800accf1fb4b335679a89200f41fe86250e1d59de26b9442a91b13142e7928b0fe9519ea33948d14a559d61949518ace71934b38c40908814a1e08d9286acdf0cbc1958a50a6df0ca49b754cf81aa471439287270b02533a9c7c6270da914ae1bb87c70f9e206c8e291e9271e14aab36c329236d59ae19b870ea69b471406a838b0a564d32654c245195159a63708710accf1fd42e75665804a004c0945663821e559a907d20f219159860098600acbf1874860520da41a0532b03c61f0da935a69c9960698d331a40738d68acbb142428382c2a7c71c9c29693e2acb71b3c40956578aba0cb49b756238eee482c06a87f92cad5536aa6934aaa931144aa44a9d953a588c5504a9d89aa2a72b2cd1e9232e595e9e5857924a1437e2ae812d07121b6c9a991210af2437ab2ac6db21bd14862b28520ac831554b2056538df20812b28c38b28ad4a2e3ef80d5017206440c7852f2515593e0968190ac9b136c8e5d1cb0ba1592e06d8c4eac930dfc52352a78b4e4a9c999564788aa027a9a8c50526a1591699989eeac87136c2e856418d9e4e32b1cd0f70b4124aeb1c892b09b62a82b1fc63b0d3d58f6243848308a213e2b1dc35b14e558e626b84d51265577631284868a1b1694286451f88a25774258431d8b820c721fac3f50a3d58de05e894ea5d302e497456358d161aeab19c54b00bd58c63ea880aa5cf02e4973562f86fe2472973d2e70a5e124a935d26b03094cce0b693328e7f114426e931c891f1e1406a87e30fea1cfc247554daa9a1fd2b16c6eb07221d02978c44f01724bc2999c0b7266525ee4c082b712f5567eacf8480ac471354b114a9d89862a72b15c59d02fd58a63498a22ac4f10342a852df8d1a4b7c92b56258246057aa9ac4cf2a694bde29d92f6a79b021c15793cc953713542678a9aac4712f4557434f80820d3ab10c1c900bd587e1258e58ac3b13542e8561ba1c61ffc2bc9520ac33147c94b91f6ac2f4c843e750ed81fa041427280d68183540c06090ecac2b04c41b78190ac27472c8674a4d86ee2932b08d4290d790e961d283a91c9d583e75687331d2158361d38e82ac170dcc8ef56098c42187c8f55607a4c2035a3f3c7e70f12062aaffc4bf080602f4aff56058c421a02541ca7306fe289253dc5ef0d0129de53b84d5097a2a0a53bca77098629ea86dc66321b549ae2da859d24d643dab01c59d030558062fd8680abff0dfc348935aabfb19c4a648239048a3d62949c403252545ce02c9172abf715c42758448ab6b29f4ada8a7ea6174c2c24055b3ab660a5c14c8956ab6756cc48e55f9853225daafbc36f026246eaafaca9505322862a5ac4e1296957ce51980b91239205640a8676abe30a5c07855ef89ae03caaf6c45109c21212af5c7d1076557a615183b2abcf490c1db5311854602e41b494f8a3f747ec0c64975896a4c4247fc97511ee0a6447f55e587ce50b2af1d0c9160557869308820abbf0d5c548531ba86e159c091942d02e605c41fa8027244a4c6aaeec53f0b41576e1f3856322b601c42214de987ce461c9578de8abb30a641d755d78efe575614c83b2a6870a5c9a155d389be175a6f4c3ef1bd25452ae8c37306de283a24ec49d0aa1573e97d8446ab9b50b4a878123007a057aae0c44f2b81572e31083f6ab8f04e419a8164a9fb15c409183ef29fa50b41eb95c6aa07101c2729502a1f304e4044833521f157268ad8446ab8f43dca1b55c5a03e37fc16a8f1092e302dc05c8970ab871d443b355c18976123a183c3070aa156fe3398912a40f1584903515b87b2456aadec76d01e11d5e269829b0ead56ee1b1831aab730ad472c55b7814a34baadac3df151948be9178a18ab670a8c52055b192820a8c56a55af8f960ed2ad6c77101e145be74e916f1d4956ae375873aab53160c3c055a786fe289aad2c4e70d11568e1138f0892e70a644b955a185323f82035c44f00d51e4e88980490f25567e2ce8184ab3b13dc220522f852e48baacdc7df0929566625c80bd2a3d565e351957d0f6b05cc2d0477d8efa1ed2acac105094203f2ac9c37f144137a6415957a9bb7376c778900305aa37a2ab5c5e52ad5538e2fe85f907b6538aac8c3db08b246ca869c1730b3204e4a83951321a646caa6bc5f307b217e41ed94d6ab1f0134066558d86460c6c37382c4ab170cf415683d0a5f7010c97d558987f201040be558780c6) (ReplayFast.packedGroup 6 0x57c2934d26907614aee3c4883b0f0a1f8c05c868d25755d762b786e3066e4cba996d32d03495d6e2938152aeb320840bf5739ae724e12babd17b0aa15d562da80271bca4c8aba9d34d0eda4d12ba8c1230ace0592ba4c5732e91537e15994deae9f100c2608492a5431a4c950574d8e2e1c92ba5c6932dc35b849a557498682059aba3c29707655d160b79264877316cc091856707715d0e874801b00420342ba0c5af026a43a40b78829019246cc0bf573facf2121ab9ec16f0b8a5cee28294e2ae731fa43ef8974ae6f0ac41e65735a5fe1c22b99d24302955cc61c5818eabdf018caf74fe387be3f8ab77d61306ae5bbab97c56b0bad56be90595aeae5b15bc92c543b8b4e12dca1d56d38b6a5b4ab95c13323b55ca69758166ae4f4c6ca7e950e8e530e0434987170e515c962b78448adb3128435056918b6a580c2435145836606bc18d51178c125a427cec6310cb60a14b6c47f18cf21e7488b85e10fe136160e291450c8d2fe66c38bf908363612616cf9d083630b2b91c6170cfd5c862e085b50a3d4b6637183390ae6491c38686192cfd43d604490f4917f53cc45f4829826e4b622abc3df0aae16a42e5930f0ff2045c3ee8828ae3f088433187c3043d5c76164902cae373a543538e96ae330d5c4e357178cb20244057913904255c560b081f302c55c4e09a819aaba30a6c512429d853a21227eec09901a13f6e64480db181526a6ae88fdb136e0d9c4d44fdb86ca0db44d54fd99fb23f743538fda8faf1f5c05740a9883602a2a5fc5c3297d21c60b7887310e243dab88c13710615c3eb878e109d8708e47614a7b8bca29eab87ce3304623222b86ca11135a0dec5054a0986960a0417c8a08ac7f154487e963eae1704e409a839693f71a3c34989fa8c6b469c4fa44278c6a18dc21397098aca0ff2b83c12302f95c161748ee29de33bc416682e31dc93bc677882d720054d6e20184c101724d6ab81c57306824cbab18d6310c95457e01681c722be42f284bc6110496518a789d0971e32183c78950978c2a184484b57018fbe471492b852d0e415bfe19986e3063d5bf609c831eaba716b4ae956fb899e173ab7cc5e50c725bde36a870eadeb596441c92c0aa031c5c1be82b72a02492aa1dc693089e50eca2b56f3ac2e0eca990c52726415bc62ae85cd10021f44b0256ef86d60ec2b76c5af0bb15bae14c836707655ba61a0916aadcf1d14a3656e586ae48e2b71c56d251d5b86b5387f48a571f1c295877f238a46f629391bcadbf0e6493956dd82824332b06c13700ea43d28dbc32d236d492692494d30fe9472e197855d23960ec2a67c10b025149e69c9926101a140561bb94cf104d1e1e194878724f13c1e87d9618874f185c38543a5ac1a0e9c1d28e709ddb1b7c3a04e2f8e661a826fcc45b0cde167c04f4de58c360ff26eec46508320f82341c2250d0536fe16a82d91c3d36de6d98e8306860d2c71c4db386860d1c71d4d378122196410a427d84fa396c7178d4884fb09f413f828b1c4909f669c827d1a6d0b3e6d990151bba0ba41678de49b6736cc6db8f0705b23b926dbc2d105d63bb26d9cdb31b6e0b4c6df4ddda02a377416b8df8a02b0bb417382d52029507e06f8c88a81f503ca0f824d046e3282b6dc79b0f4e5b660e2800504255b5e2cf81a2a6ff0cb49bf56d5817a04c40c8521d8abe4872aedc4eb07de461c1f392af023e576ca8a56d386be4f5ab68d21f28ad5b3e1c49438ad9b1fd48e292c0ad97367c8f38e608f33139c3cc41258ace53f498d8124a8133a6ca048e6ead930c0c15f56c7ad8e0b8416a900ead8f37d41648de6ad8b36bc16a8e6ead875af4493d2e509f5248e4918926ad835b04b618dc105a23bbab61c2e7059e379ab60cf091bf60b5480b56bf8812111ab5ec56f0ad613eab5dc45709615ae635786b5216d4b7e25c92dead6f0afc8f3811102c15056a0a80eead6b008400f801522cd5ace7398e3706963982900c13524015ac636382c0ad5f396c3998e5ead5b05b4098837b03255986023802b01b60192abbc60922260f843ea8794a077025c1114ed9801a0342654ced91951403681d8eed202a0b6c806503baaee3c1c164903aaaef0b1cabb563982be059c09085430a9204dcb1c48d3835a598446953518b8a05bc9a856abacba2e8ab54c12102f95a9e3ef91c525755a961989232a67f0e4437587470aca4cfa1dcd273276a0ee48ce45db8ad6176a256c4a9095a103c06656a38ae61c32b50d4c30da936d66da82d91df13c0e0b7819e9db33c0c76c823b047a343a76ccf0319ca091c76c4f038492092c11f8cdc99533c0c6548ca3049a3b62654c24319513c0e76e8cb104823c0ab4fd10126495a76335821cad371b14ac286d4ad33169c26885cead2f383482d82e11e5159f628185070da94d861ba9360a6bb13649ae51df86da477aa4dc6eb0e854aee24984910a5a4aea3f3c6eb044619ac39d4799818e526c2c4858d095615340cd4575898a1f9c3fa967d0ae914be0c8818f0a5e14c42bf8581092a487c394474f87a61e543cc87d50e9e1d7c1f080a100c95a56007800d04ae087c2fb82c4a24711bc891569380561814237969188360f82b47c2592aa15a3615f82c1002e17c40e8568b81b224ac54f84d915755a2687081f7248d17662b587450bb15a1e151924126e15a163468e5aac0b)) (q (ReplayFast.packedGroup 6 0x14344f880c1110622042da8139066215cc870919b0dc6478c0368079023a485c38783bd2eaa5bfc30b91808a1b046450080c113ee48544d3911713ea220c440833f254627fc2d289f306f614343a98a070db61c5ca198a028a1b445c4fa8119140203044fb833f1102220c95189ff25ce27e42d286cf26821fa43fa850d288a0f748fa89fca683445c4fa89f3242a269c06a96ad0166537a973c5a50ab61324a9f8556a5474c6cae640c1a22e27d419f81191402445c4fa8571010a4cec4f892a3022e2204a7e89ff0b4a15549739215134e220cb9480c113fa280c261934b0fee43c49c686cf0ea64d4c503533b86624c7a951c085222e4a8c4fa52e7810a445c4fa812125470cfc0af5215a22e27d409a888311024c0ca5e51178746046450083611102220c88b975f134d445e88b8a0513e1445e4f9816d06d20e8c4418881269227fcb938361030d28162b9886e904f534c4134191898e4b9a08cc1911226469c08c89f4832306442b59211140627e48d385af251e27d42ec84e7140e27f4502868d15d61f8c41b87250e2e27ca08cca0301b20e8c2b582a3251e16bc88b85d9134e281c5028a030966244c4f782b5016e1a3c08c5117922616bc50182a30bb2281c502856b0bae12cc0c884150746220c440816f13de0ad434781191cb602cc35090e92e8204fc4b6975924291eee8e287df0d1a131c9f142e7825a244c95189130fea064450090c914050b462ae961b023627fc2d9812d2c46054c03081172682159488b82d105ce27d43dd8913243a27dc8c389f92d321fd4951d33b13dd1eee159965328950b9e2ae812d2c46054c030881b05ce0ed477d828f2ca50b462ae961b025a588c0a980612cb21eec40d8701067a0cdc4fa89f107620ed4168828f25460bea9a0c117023627fc95dc56522590b9e096855d2c461ffc40d82e70761122e04497488323064424589f68c6b500c732448ba576280c31a85af2942442cb7382a30746122c4fe52e786ee244295dd10b1225244634692bb017214ba0c8c9f712da280c8d38190891727bc35082b50916396a0c8d10b24a61a140c8891113ea4b9c14c89eea5cf56fcadc41918ad216bca50910b25ce27d415185af0bae12cc4fe934113e24d744d3812d017206442ec92bb140d4d764fe91b1140e1a8415a9684a6830a8c2d7832d076a1f1c8e285d9140e1a3436d8726a5cf16bc9bb89f5140a1d145034a0586ea27ba4fdd22b0e49122e24589fb0d222812933c32f24cd1ff62af87fca3bb0e54aab478381721304201812d0f064872649c12d016e324c0c95117a7e24e52210c55f00c6108288ac1af035a07f2735c05d2d3d07960f283209c830264ac74e3d8aca4b22711c11702f93776162831e992744549ae4c8586563982372c6e505811d6e01791168e9b006c01281452a251b662b287108bc71b7c2b792e70e2115ee1c296d48a6713ac24244ff8dbe3bb49a0873c895b00e4094449180820fe2230c34f09050f561b291dc857b281c1ca89a6837b12b406940ef8eb606f411c8c8301de06f411c8c87192504261728e1e81df1d6c15e80ef037a08e464b81bd047219c40f5976281df06f411c822d0eb603bc20d810881df06f411c875b01de00bc64183d5047207a45e943d5847208b464440ef8eb606f4116823901de3224641862f08c103be0de8239045a322407781bd04720f54230c1d319090f563ad82bd837a08e464140ef81de383c0de8239045a1d6c084cbd302123222077c60f037a08e432c822d03521d6c1058283050a0a040778bd3057a192440587d507c2117c084976e857b1acc08481199a72396c7288e552d5e5b62084c1e9190503be30783d30092388c404880b101e19e42f1874d0faa1d7c0e384ff1bba445c1f1806700ca04bc15e86d90ce611842ac811901de1db43b887df021212442bd83d50a65388e307864a9c1f18bc20d802f0c1e55dc889867328e5321e11290fe837b1d6c7078225037a43fc71e41bd8ce21d6c7078e231c82079c60483dd037a391c7359631190d3a7e024927a9cd75df46cc4e418ce25da2711c6712ed21d6c0f48e0e8eb708cc1258c86837b08949cb93950052010c01d875b2eca5e1c0f581d303ce388c7218da91d3e5de4757955f1c5a06a404883d30c5e012403387590cf21d340e3810705e206f47354e238472366471e8e411c6e388c20d969302920124bc4c7d90ec2019a3adcc712ec632646498bd303d6074c0f3860f192e3214646841b0c5e01240a480670eb61d843ea87db07c219cc3245775aeea323c6438237193136163178d84af0f306c11c8c08af0b560c88d817eaf075e0c70782471c715e0e11a82311c2d5e062fb86d4ac63089486086030c4658c2bbfc225280205f2b18c1eb0056074cb1882391d5e3a7cbbc8e2d0c5e0124325880b101e1f543af83e1014a0192b18ce431c8238f47119693083618bcb18577d85ca38dabbdc627044a159489d85b327e15de6757841b1d3d5dde72082351d115dd6bba8e43046a3a2abbac24d047238e2bb9d773190e089c6415773847a08ac70757718452321abb7d7692d4308943424513a1824e5436a96a10a264fc2bb6c41501155dae40687a0aed35d94bb157679cba0b947265765aeca091411c8e32aecb390c1158e58aec7322464c822d190d5d860419748aebf4c0c0be55f180c6) (ReplayFast.packedGroup 6 0x23641eb88b5108a13142ba8873026a22fc38b86db06fa50b4459855529a915d645a84c506f64a2a143ca010ae61df446c802100360a1c42288992982281c43980cf16590a1e5008573235223642fc850507b200842f9801b0aea210ca5f94c1140e033c11186a510da13e414388d5097a1314261893e90db022432b9424850f2f1c5978b7f112a0a1c4d8484386c60cfc46c80130bf2009401085f30036226c42184c514c64a2c4369201026a155c34d90f501a222548ec457591b246a45008ddd1136210c262833f002617e401280210be6006c531857510da480409a88a30d3643d434684f91d51377619f85fd004a04e43718ddc8aeb4a2c2ba83830d16228c3a38eec94031df450088baa4670b8473051af80260094010801b29fd46a63be91a711751df63be8865235e46a42df94c1113d46be8d491af24661df491e96e7251a23d291ec2f10ad616fc3a686df251a219a8d4d1a911d146be8d4877d247a217c2b585c50a0a16bc0b791af0e8a538a91ec5c52982478c1d196dea46723648d488750efa214443b801b0042004c01285bf298221b41b283a30bf217ccb73887f0d360e6c3468e96a42b471c9a551a9a42a46a443d521986d6280a8d4d219246623d4a79812b235203543fa90cf07ae50b4470523386d2236492484c311dd48663be8864a42b1df490a91e310c948562e2877d0bf217f447a88650e3a530444f924b107247a490a85a326a1485646c94451192173c25984c50986532c4ab51e3826a53ca3bec8d90efa17e42fe948723c61c5c1b5887b0e3a4d442d785b511d22344a1d8892a3c71df447a51d989f24aca501c7170d1a1c923bec77d290e21ea3bec77d2362227a3bec365065a5bb43be88e906ae47323bec8e10efa00942fe86df0aca280c16185c307ae0e8c1ed850502de4f9c2d985a10dfa1cbcb37889f10070adc1b290048efb170c36f85652a2604ac50191d9022e15941eb83a3235e4f9c367966f11d2227c401855d0ef947661eb94c4a38315943719512a3030cbcb775117aa3e0c8a77cc0b717d537ce9848df305960b5477c50d181a243a276cd431281d281e3718a038b8a0504a894a01867e50f24ffc5970b2215424fecca7198e08cc67f49f995661a4451347a386d22a5a210c12d0841085e1c687a3042d27de8a491ee93e7189cb3f41698d8e5ac4893955b004a05a24f7c659289d155e4f791a70aae0e3c1c98a41143228f4522891d141e492c41c91e921920ee44bb49ef94820e4c5228557071e0d8c4f78a19123a283c51c87170db615549be49f1822e59024f7d1a71479269ebbb8c9692eb03745e9496d80163b62440c49102fd155e4408977072629144b683630aae28624b6c38f141d244e05990e8910707ec9b28204910304d4bb0481b865a477a3c0c29913f5178e92588350f7214361be850c8aaf492c41a87b90a1b1b6c15e42e7906e1f8c4ba4153825e054a168c3b5248648720a9c0630abe0cb4ad7815282330a8c1b887bb2479030686889f3018225b42ae8a0305a2269c2ab85d10fea471408c89f113de4b048d88a0685a303044b682d113ea280c4f7855d025a0dcc40d832f2c150b464f980c112da04644f891d5134e15741688a07072214344fb8a0305ce1e044fe84c30bc617423c0c0c112da220c44084e513de0dfcaa08e9101aa133c3fa891285cf03044b6878105cd244e86789f92bb627fa2f1c7f501aa55044f7433387221bac19987470bc61cf2286c11913e247544d3850d0f030dfc4f7450d818225b42ae94a501aa1fd4b0e8a0285a304644f891d5134e05b4060896d025a1574440919f29a64b7438b83830b4e16943bb87f50f0227e44ff85d10f7e12cc8ad935913ee018403189130566041208cd1170232280428689a7018225b419582d0a22f14344d3837b13e5143628690d182322802286d0d10a1a281c1c389ee8a1b14344fa90d106c63c0c178874727c227cc9709408a1a314344fa90d10db6281c1c987471d354346060896d0aba280c2ab85d10fea1edc15e89f28fd31324393455789b6133c26184d5122627e44fe921913ed1436060896d14060cac2ae89ef23be1f2c3e7920b23d24dfc867811727a627fa264c8350f720af609782b723b1030628689a7018227d44f982bd13e2046450084c9219e1fd48e2924b2402281a060c4c9023228040608913219e20043e882bd13e227cc1b289ef052e59ea15ec50d134e49cc19c85730992046450090cf0fea471428689a7026a220c4408363057a27cc38b89ef28ae43a48ce92ed13f914364f984c9023228040608913219e155c3fa44c993e6046450080c1122614344d387e913f25a643fa87df01aa13442d389ff099227dc2b3850302da467c97792f1140e27c44fe8407297d1fa64ff84c92bca27da2abc0d52c89143619889fe899303044898119140259dc3fa80d50662269c26496a526d227c2264c5670662269c4fa83410232280409187f501aa156c97e84c923820d54919936f13e11326441888102d643dc868807d2b8e27c2198c5b30246208a060d11713ea14344f884c901821b3c28689f10272445c4fa8331023228043f487f721e2155c9c647e98232433c5004557822e476a060d11713ea14344f880c109935a944ff40c1a22e27d428689f10662046450080c113ee1fa44fc84c90aad1fa6285911713ea)))) (q (q (q (ReplayFast.packedGroup 6 0x11962328d1f213611a484f44a58b8214fc25285a088cb119485484671a5d1196232846f1a4d395e1cb95ab0739391600b801d019937ce34e918522ed3776b1e84fa9b6b16d4aa94211838245041084d718cb60a146b84db38dc61b7c1cf4d758cb60a140488d71a8fa450410946e78dce45726acc3112d19324ebb9970e98ff0cdc1604c7babe602dcb1b4c79852e4d3405b95bc911f155c939488b826a5d22420c841116e222c14d88449083210444782971091210614c82a3108114ae1bb852a978f0dfcb7a489993525c3201bc0371131211e2af884691b308f4a31447f88fe576a352c5a70d49235628488d88c2b008446a43e58c2a0f92049c22d01252e5612c914e96ff169c4744b2f8cba47ba596c2610d09280618182c09363535c0a2499fa9b605124c9c595256d253612d90da905b16c441641cfa28a073a49fc59321a519a633495969223131c97448fd8aba431a28fc5c10a3d23ee2ae961a8eaf02ec3ab48d98a86541246ac01f266122fe2ad961c8e4315743ff43e5806e0f9202ec721243e5d3a02dd38903a2016c02e46d98bca17c4370864f0db21b5245ac2a323f60ecc294964c91630a8cafb83b50af21f3c8f49370915f16d42d983fe913318549dc81a4912b043c28a80410251024e13a80932945044e0899126911b08fc1228c82910b0b5416c8f2887eb16c41fa487f9dee091465348758b8a16842a1819c90e7179cbc04871a81a3702435c4b7129921a647d88fd133e134c4c9485fa04e380c165904c90bb31ec63f82cd18f1216675888590d561abc75748599cb21a9c72b485585aa48ca429c4150825213e3e791e92ced063e05e8373031d211e26092da90871a4c1ba8726907f131c4884119865a046241ec4b70b4e149c29685cb25ea495a3bec56f088d05160a288aa8e9b02f4b9847298b62530a264c14103410d1e1158c9e850f05b4aff418b872a44640a096d6828b1df445d91a9068e13240c5814501b21d1c46c84c509f23ab20a2c4c90e8e1b7c2e182870ade544c9f78025003658b43a083930289062e26486df23521df445a8747031615bc19e932e831746a41a380d909921b7c3be88b511b20a1c0c583930e8e4e9c2cf87291136217c00980210036022c462806301a2223405d837917ed1ca6010801b028203440d1418b8e8e217c36f85c310ea05b40c5868b2c5a1d043a683630ade22344628c9311c9062e43a885f025a05b405c818b0f0a1f8c394974f2eba2312394c85f10ea04b40b6889b0e9a0dec2b7935b11891a962aa90f28a1b219403188c88a0b3a0c6d98e64899346a447480250bfa0b1446c877d050e0d1c47a80d907ae17e4010801b11761c74432855d0992168c2bc85a526a2238406791af29860e0c05c8b2d2976045c45190e3058e34fa264c55d098a004c0128021003649dc98987f529fe1edc8ea850d113d0d1e26483470a0a213c8d48287107a2364010801b0d4a20fc1c980d11e051a96423855d1092130c2e887f501aa5504420448f880612f4247450589920d1c28288f48d0f19fca7545058e8e141419e94cc8a0b14148d482870d0d1a6e6f99309059a0b5c6da46878bf217ac34386df0e8e170c2f9869f29c258b43a083930e9a15bca0c84f1215114169f78747260253b42cf835f26f113263be88ba88ff0f5c1ed85b529b10d1e14391a90efa236438b8347116a21642ae847f10e6132444c86db06fa21cc45a871f11b2004c00d88710a0a22c42d393c3116d14162e285050b6a538a2bac3992199132645a87170282281c2b788af080612f486690e906c602cc950888a88ff0a1c3be8347099221621a3c3470aea11fc43591d5110911fe2f1847e8aeb11fc264c38302da49443c4883b11b2280c477447f868e0a1c42a43478e3e0a1c8d488d90bf217cc1c086930d4a213423f885f099217141a380b30aea050450391c10ade217442d84bd2dc115d634985fd004a17cc00d82c310ae07442ba820910a60ac434d82b71e751a6e1388fb7067a0bd47e345758bf20084111869a868f17e401082230bfa00942f9801b287e0b0c42b81d1068e15d434dc2b71ee915d6104828304ea214c1588f34868f36046b083471ab20efc1388d6e899317cc2fc86a50042236400d80d7099111fe38f85f30bf21a9401088d9003611fc06b869308fe13262fc8021044639146a48209017a4f6443482b11cb511fe349838108fe0e3c74b447f913e0e0436d84c90e510d1e6b88d7505ea3562143c575067e00942fe828705e20b0c500857307ae004c2fc85eb285a0d1c1af913b0daa1d4c38e847f10861a6c45194dc8d3700942fe82f10586151c38683bd056e2e5223fc1352e850d1e2ba8287068e11fc19f80250bfa0bc4161887f03e20adc34d487f8bf217cc2ba828708fe1d4c19f80250bfa0bc416185730bd64bcc15b869b11a6551a34dd00d0d365c14778469ba01a0b7c778447f87ae50b42fe85eb0da90d1e1eb942d0aea0cfc2fe85730bd60d1c2a796f6868f17e42ba94e50be62804143869b07ae50b419f80250bfa0bc41618573235223641ed83d90bd652f4ba183a10e3a1b54387854711460f3442183470966110449d82ad0b6a1a0423f484386f60df443f43478bf200841118843112a3e6480e834720c5228e1ed850510db05e48a348439092239494588768aeb0a1c50091a90efa) (ReplayFast.packedGroup 6 0x1a4c3468a36a6f717d42fd869ea6e31b7ca2394b2a65b54b427b53058166293296ec70b0dba1b52920c4d927490176346805c978b0d941ab82b7178a0eba91ed687076215e42bb8bc4a46f534c3fa96430a52149c91b517186ce5d1a5e2cbc506a1416e19c86e32d45403e01e84869f0b3e149b8500581ce39327eec0bd25253f5e30e86270e1d3f2625881449f8f1b7c3a14f9186e215741d88f91236d3edeb6690c89f2315dcb0b4f85854657aa7b1c2a324813bee19783b69def1a3c14c90149de70d5c0b691f09dd709bc13296092ad93b1618b83191cd537ee1c18a029bd737ac57a8691148937ae347949e894b016429f85a1094a3f721f2d32d07c930ee11c8c3a9ba737ac77982d5200936be6e98fc905b23eba4fecec51f0627f41188ef6994b36bc652823f1f6d36be16482cd1969226644c900f1dde0b8c8194ca5994a3b541228eea86770cec9824d0f9a1e0b1c6fd4d0fa02e0b746f34cd19d820bb46d7489991323bec16b905a990b012431793ae971716242c6809e96fb3d8c67182351fa12dee11582411f1d09e613c8f4b04e63cb213cc27104f23e6a58fd54b163e568c7eb4b1fa6f608a47704b1587b20f6c25481448b730adc642406b8b7201aa588cb1117162c5411a8b7a96232c7c5be824116212c7e1158229163d33267e38cc919a208ac6874cd199923e441208cd09993090c122822d19913dde2f886ed2a2d3b8e7d78ee3047e402a6e0c0ef1cf522366e0888d1c3a08f464c4dc19c22587c6444cb1996237027b5c21b25c2026c0cd4f67807607c49ca870a9b9b08ac6e88dd7059a374a6e4c2451ead371e6e38dc91f0a0b647b54dc79b8e37341658f769b8f0b941668dc69bab0b3466acf6719aa09147d44c7d98fa08ac11c8dd498fb31dc1168c7ca27b43042f495829f8b087410d85e722793ec67d8969522753b3e7e28ecea12f089c11e8cd69dbb50947704ec38cba45c26e0cedd1b82092c7614dc1994608cc6614bc181222f0484b4b6fad8e48f46e04b5d96de09145ae52558e2e05b41c1925525b950967b4823119d550667fe824b19d52d7e1668b5e9da732dc770822b1da52e161228b84a81f3f4ca07487f90fe3b5a7efc2451ded3efeb4b8df59bea0b8c1728dc09beb37d41768efa9f63179c2f49275043d3b9e15b901e9bbf3ec47df431f8a86150418f4db99b723b9c6ef4db985920b2c6dc4fb19fbe0b347d854158bce0872a07c1130b415036147940b047e08f469754039b420b2c73253fd855a0f329fad19f0b4a25429a7c4db269e43229f8c4db282a43229f7cda91b561a9c6d353e389b61afa90ac7190d861d0a909d2152581471e26791c727f91f9606487e4a2a317b42ff86d49cc717c48a84e35a42638d417482df1c2938d673f82db1c3d36de70d8e77059239a2282c5051b6e398c1a28e349bef40d477e93e305c60b8483291291bed4f8e81a8efd059240429ecc6df0e794f0e2cd873709614ee62d8856523d54a8605d92a0a74f16c4991525b818605bc92d537d8aca44729bbc7f52d3143562ab92709dbb32c476e8f6504623392401c32910053ca6b658e1505ae39fa44cc2c9059a3ca232ac65521a90e164d4889926ee0de41c289bea6ef59244dc4ec593fa08e41258ec4a6cb53d40d14edfa6ca4ddc7dc82c91dbd4dde17182cd1da94da666c82cd19d14d967e48ed705ae3eba7f7cfb31f860b347f7535d82da0da43bf83b0a6b31b1c5005349867a4bfc3855207a9d2466490352cf8abe1f7490592cf083d4d06307803507c14cbe9978c172663350c0708e54a65f4cbc5f5c0e501da2faa997cc0b01c634e2990ce55182e039c64a5313894213d2984c1e908f244d40f58448a5e3196c1428212a5df0a143c952ed812208c46b8479380561e4a974d67d0e114b9e3338484a5b716d492e52b781de326472182311c394ace399874aa54716c418e528b8aca1542185c30b0aa11e7e2b7844284eb188c13190c0812708b4070827501261e7c15452499e220b2480f4f49a0ce3e541408f489cc736dc7315243a0ce405c1a58f94a47b3bec1658eeea467582433f5225856e293a900c56524021b4c3844a09941238c28d4c53d235248fa900c61b0c3247aa8ecd48d11393b9e1708ee6a383042c992405ba202016a8d4c6190e2137ee1658dfa82c348940b0517786e60d9c4e35163a8821a128aec36d14312f163de87c6977f1c5c1b583b123724c843e7446788ce2efc5e2514f8b32161c0bf514784b61fca8a0c5950a06161c97d9135086212125e0d1632945119e2338bc0a233128471747c58bc2513a34ac65b21ea1abc31687a70f8a1a5287ac277290143ce2838503271d436e3ec876b0161434e2cc85870305431e2a1853502cd418e3178648a03b140c284815b095906162cc85870309403632e869e9fa7141c28482c48a6f14d429b4d0f8452343a63ac225045a430463a4fc79f8e3f4c661823719b93f4e12682391eb53f1e6728f65046a3f4a7e2d5fd299208ac7c14ecfabfa3f12658ccb1047a09141158ece99633284658822719a13286116823f19412db611e824516d93ede171971c9eeb202440586790eca49ec00080ae977f11bc5df4f3b8c3e59f279ac5e50bce1a725e0c46917812b2626b84db15913bc628193f49d63006c01080cc958f2b1c26984cf12792b1e49c84db158d)) (q (ReplayFast.packedGroup 6 0x18cc5654d3f991e036c69f4831809e20c26c2c0491b0956f602495bca24b162c89252cd8b164b3298bc58d262d57ae2da95ecabcf16d4aedd0130d4541d61719074988b13645634c41988a41ac20e8c40988b105c20c8c44a8c7056c17e4169836605a29e3c10b02b204a2323c62f0c16191c9e39462abaf092c68355d5ad3a1ceaae6cc7b13654a2e281928aa0e741cc77f824b1a15571e23787d6ab7318bc32351858c6646128c5c6d1231502c605895b8ab7f089410e46158c2a088a36cc6d90e154b262e29756916f45ec87441a3a2f6068a058c0ed01ce342a056c3372591000e056800301610a7614e88b6ab7b00ac03253398c824ce2adccbdd2b5f03ac60b40e181c22f7406e8bf481c303840738c64ab5705c409455978a721c227cec79d1f395546531832b130d551e20a84f487f710541fd552581b203328acc23122b106968ac939f034951a69cf9468a6d745649cf9462a2b300cc8ac4b2f844a2cba057c0912b2e02ba13dc0dd04f546a632c827126d65b6a3c7c02d0f1e46a249cc93915931344564486b90d6251aa8cc2710c5e19243ed96daa8ff1a9ca3f47d7806a1f5c1f050db806a091423790db1fb552761129550927324e42679524a8cf1624b01533d8c0a11bc0544939928e135449c49b9a8ce26e44d6838713a5499e317915e891f0cbc24752258ab2499a578c6db2a312b2e2508b22956b2a9c55a83df153d2a4e335903a94c34cf456584cb15b129262658944947f2924549836514c1272e4e5868f2a8d272e5788691147d241e483949d016e02f44974907920e272c05d89aca3f7489453749c582da47ea3c3c16d0f0d25a633187c3aafa1f0c1114965903216824b1c96512d20f7c4b1490586d624123d1c9c52b561e8c56055adab462b0a4e2c9cf13d60dac4e255ab86ee0e0c53855a387060ddc539559b82da56a2897d57d225d565e89c90f4ab1f1ad46c2c6051b0955ee4e3924b137545fe2f4917eaaef19ac38e555f9c8e39741158c9c9bf703bc6d4406b8e2e01ac4198dfaa573018c2af87dd24164ae270bc23d1c2d52e674594b91c2d552e11282b4a9935824a6455478d1a28ba7efc23d1fbd54fe1e19688aa5b144c0e8534787161d343499346a9272afc3398aaa9e0b3c1468882311f25455e212915687130e24a49521f95d6487c6fd533b94fe29f4b678a8483cb0cfc09c86e326764b640f29246aa1b4d34512529d8d1a4a72a29d453143b1a3c3468a1ca8a758a45574a0b8702282a81fc387207d099e33f8266a5734ae43fe4fbd87020b9a1e0c3c107863ef29edd6d114994d962e29364922f051406389b0922b245c48a53738456323a956c5032af654342a8520787fa121a521c00d240d2566a298200923f247c4ac82971485481e22a930aa3d74ab43c2461b86da1dea2d5c5610b5647ac90391370c3607fa0aec15b02b94d0658a93da978308cc5e04ca1848a3282916c0f9275546a601692889fb711bc9a049938a9e46a246cc60b11b1185600a86148b1f163c4c9493f81f248b23a7c02b0e9d144e2f896f8884f1794213415d82ba24fa260c6270a25108626084209cd716fc92995d31cd525d69b98fdb01c225d2a75d4eb13d9511ea238a4506ce2a62956c7e32559245e1b2836d122d27ee3559090908702ec3498375052e527c42189fb0f8e14b42be959aaa3f0cbc0a55517a50a05820c7c55b031d544e2e086ed2c4d541624f8550a55b113c9564161826a473c0b048278546209a7e4c3d907b63f22a7ec31d250547ee1b491faa9db0abc07e491f8546247aa75d48715310c860a181c9064153968e291831365538e74c8e1905ae3992a6ec32f0e41536e7258e5d05ae3842a6cc3752ba947de8bb89b291630dbc45851a38cde5a0c2c491a323ed535e2ad85cca98704b41979194a55b12d4956549986e6575a51bc2a3052e28da9d4d4c3123948ae91585baa5eb526452044b7896e4bd49d45191a30646448ef544786ea511aa2bc32f248b46e41d885310a4e4912173c69305ce515a543ca9714361a4454354d58a0658248a552f5a5ea173aa66c4ab028950ae33d942aa99713acb3954c9a2921a02a62c68d2e71530e38b8780904f0ddc41354bb86ea0dac4d54a4986e20dac52454b98496323a547c1350b8a4ca49d78a8f004d527e1ba9746908748ac4215481a61e2b5aa3ec375141d51ee37196fca8e7460c8c89424910700e44415455826e01b40b34f91865a3e42547ca8f2e214af69928483090a0fa495e491f8532247aa23c36b143151160e581fca8830a64b7947818d1e0dd43c0543f8afa0d42a1ed5ad0f994c9633e947a9fbb12fc7ee50038b5a137c92e4f3f865a579c9bf4bc58dd60e54a5c453b8a7614f45e24133802e04cc992497d865225fa247c32912f9063e05e848f031d2f1639e859f03391a7e2f8869e924347f4980491592420d9c48a42f9a0063cfc17c9034951f16640cd4a8186522f123c3c36f0f0d29e605d945494ef29dc5478a7714f229dc25f8a80931f12f44c754318ade1c2234fc5f70d3d509614c836d07651af614c84cf0d791dee196877b26fd4ebe99480cb004d4e9603184c101e1054e1b8815296ab2d542a851c98f9614c48e4529d89724a7222bc4570cdd2bee2b880852a052b9e09b816694771ad47524a2d94764e94573868f145928ee51d8afaa74b) (ReplayFast.packedGroup 6 0x2b045388355139e3c3c4c3884705964952908c56b2ba60c9c7de8d6912262cb27dec935107f487441f4f99a9a6495409680630abe1ddc165814c9e1f0c9cb12815f25ee059c98f8121026e486412e82611e1e3794243845511725ca2787c3272a5a08026dfd66f131120fe56189d1107e2ac26b4c56d25e516ae3a285aa969b1c5c7de45ab85a2469c2d58abe938b0abc1b04799a2f643322d5c2d1234e1e642d589c5066e2cb65619005131128766df8e6d05da384a2d5c799066e16aa4fcd45313f116ae4fa8225234e16bcb978b4d0f321c142b582d1126a139c90885ab165a096c13180fd13720e6c0ff8ac3132a28746268d1921163c3cb0e8f988b57469c1688b4d13ea24d42d7972f09ce1e6438286fd0dee15ac908899f221616bc2df8341055e4fcc07e921f03aa06e42d58d6902fe489c2cc9172a43f0abc134946f03fd2d364fa8799234e0b445a68261066e48661cd89b9207f394464880e718252d3616891a70f321c142d7972f066e0e6c4dc8e931922304cb8d80db2db235024fad1a706c11e664fa921f207e469c16885af2e5e0e640a090e9223224d43cc8ac328a639f24fac9f50fde303a4fad1a7207e487c1cc81410dc640fc8d3921f0b5e5cbc874911905a227d42b585bf1cf6303c129825d169a323471b8e151cfa15445e08691093e1a3c5594d3d991a036c69e49f5a43227d290fd03f234e0e723c1d25309be13b45518ab10f0624d281fd1a705a2487c56196271e065b745288a252db21a3c81f500594e6178c5284c0f981e4014646521981b20ad490c521da43a2b0a92bc3832c5148e628194c8a43f469c1688ac31ce64876ad189d0a4330a8472651f3822e3ca286bc367136924161bb8904922715acae9816f02821b8c489819aa02b05041cc4d718b5e137cb9749c5a4e643841cc49138b5e16fc929817f0bde4a2c93c45ef80b2129420985ef0be21c72413d4b702464c9a168c2d1104e5b9c93990e107460e62413c2d121c20d541db88272dce4384532832913da04c41b792391531209e1aa90e12dce15b41d189bd07365adc40189130f571eac1948925104e292a489d6e328b2442c273891323e64cea489ca4b14b2295c90f8a549007271c4dd834110051eae1d887c729a61fb452543b7adce27a45818a6302621b6cb3a42d1938a1eac80a87450b5e05bcb97835505a2442c3cc92a9288e0edc56b855f02fe045c3bd8a65028243a452296d91bd603e414c8e5a876f0d5495083b70f8e58121dbc7df238a486453e8aeb14fd0b462d7972f096615ac1aa91b705460b4405a8af52942574c56b8ae500c6302c5968c1b17a60cbc23783b7259e1f2a05ac32f06aa46dc15183b70f961f349058771016a494c56b93a51226487205ac355236e0a8c1db87cb24161f1c3ef87bd0f6e2a641d185af2e5e12cc57293a9016a29940a090e9260a291205ac12f06ca0adc86b82fb069a149c29692b12b82495c05a8d70a75308941b042d186aa0cbc2d7923b2542528415183b70f961f34905877105a229f4031921d01e2244e095891285a30a8c1db87c7238a0dac38b92c1237214c41688a28a5432a1438b8781146548ee08c92a10f8e57a41b1836b24754a868e287bb24320d8c91dd6dd149546de4ad91b5a75224a280ac9c50f5616bc1aa8a950e8a2c0cb97836b0e2e12cc173c5af236e298c0a090e9148202cc80a895722161e649548ad515e60b9c57150159086527c57987cd29421dc4af88ad4938b1d143d594eb0ad61eac94e85af06aa5cbc2599015138a484427390eb86aa0cbc875923b06d61c5c4ee89e307621a34b8087c6a1d7271c54283772caa46d280ac5af06aa0cbc15183b703221f1c91d836b0e2e1eec8dc89e30a625284950419185460edc3e380d5138e04b41bb8191202a593c1688a850d1602cc8759542938b56cc48689c512514a8616889daa53b27a4947d48715291eae3a2828d934a15ac4d185af06aa260c947972f09664a844cb9631106e1f8c146890122161e644c88aeb13350a364d1898306aa15ac947963110761f4441b87ab0fc612cc950899706d616fc15183af064e260c1b5832912fe1b8c0a0897721d21a3c059929d051a266c0df849f11aa1542b18d2c112ed4a862b5871706d6484492995d3120226444cd8403254225da947c96b2c62442c908928f1322265c273921f133558c64b5882712010c2e186830aac5b0d948ae531182da4c424e2c12d138958a61c089ac98c302ccb274c3b81d23182613cbdb1876309ab13c5af219a14f42eb52998b5e4a642eb561fa69a1f1ca4f4c5f98be31bc0748d8aac3b02443c74c5f81c6036c6924c41988233340718c5e9883036c0748d5c925b133c4964ac598822b12b01c2592ae1565e08d929e959b21ac4a944b5959a2b4456f84b515d950c62e187370cd141c636f9430a0d3044415f4ac5a0e2310c20d906894c32b145304d63ac06565c6b1561b8456342aacfc5b52b3d585e2b286d10e1153361ec83db2999580eb018c649ac7358c06f8fceac0733740728d0aa6c700549b1559781d603746bc526b8b6a49aa058c0b1186233740748fcea673488c99c4f8fab2e19021d3c61f074d3c067808d0d04623e3a7c4cefd1f1208c468355ffaf06323a689c24b1a2534fe69f8c10abfb089410f55f78a9e58ca070c0e11c9d57ce20a84fa9597))) (q (q (ReplayFast.packedGroup 6 0x13d60778eba892308ac7d5441f83e61c42202d1771431032e0658404832333ac0c88ffc876f132c7f143ad8536287a1b0cc5117d211bc62b419188de3f9a02ec05d235905461ee92b88197464c1d640b99fba4b0c99a40b5937a26e202ec0cb0e9202d40a8805d0322442c4c496e72dc601e41db84e72a1e02e20c8c74506c25b8c2b6805d016a16bc3a480cb0b7e0d540c884f5083e1e8c4c3441f89ea05bc414973b0e2906461b08089019502e65618aab14e62afc55c8ab100d6274202ed2a90e8a064405a874906c25b8c27484df157e2b0c49a8a7315462ac4ad6871702da02e4346805d0a624d6a1b0c74902a202d44c4419181961d2405a815103222afc4e8874924e60e64b7184e90b5e49cc97c9119026a05bc3a484df0ad602d42df86e313f217bc5aa419183222582146d24b14c505463a285bf051a1d2405a84910b5615842d780cb21f6442cb0c817929aa2a8cad28ab10806047c08b868901f62aac55f84cb0abe22e445d806115862bac3f087e30fba482c41b841f02a20f7452894e9279e0cdc36886d314e60d848948a030dae56ea2d5cabf221616bc3a2972f09ce16aa248c749016a0a345558abf028e16bc06589350e8a15ac5618727157243ec24889d1025a20fca5096191546022c08b87fd15421ddc37187ed14a112463a284908e4f02d43a48147051a1d14561893515562afc2d780cb00c2156408d849113a204b40a687770ef203543ef90f112224e1455894a1154512463a480b5158616bc06589f529422ac45398b2d0e2e0504b6e90e9144a0d8c05993da851b4aa40658147032202d42d7874900c224d44e8812d24a62a8c3a2856b15865cbcae984910f062ac43bb8dbf108e486c3718117051a2ae2248c0b50e922afc06a87df122235c455841918b5e494c4fa40b58196064405a84910e8a020c4d244ad82de12b48744491832212443a294ea892302d488581910b5e032c1aa816f12260d8c3a2972f15ae03dc2af817f21d2045c0a0877b14c902d63a280b4851b43ec8c38aa1011502d60c8891f0322256c3a4828d092202d42b681910b5e032c2df83550e4e1e8c4f68a990f0e2992393c35513da2a649888af48923124406580b525f201340b796e30b5e1d242df973b01121c569398715291a0e6238ac13509ea208c99491b28923032c05a92f9009a49cc0b7856d0b5e1d2492994372ba6124414682a31046056c38a839901a21b8c22a973e8e2b032c92992f9009a16bc411815b00721d241b0856d2ba6051409a816f0b7e098c13088030bde15447e98f3b1dbd12460c8895a851b064458140b5832202d4a75828c816b06442d780cb13ea5284581828d016a2bd20c8c1910922020c06546d7803e075c0e5826904321802248c1910e3e16bcb9784e709661b5c248828d21d64a7236bd2a9032118ae39287270e2e1b6c5254491832216bc06587490e3e5cbc48980f7202a43a21dbd6e301ee4be2173cb3517060b645c641918e3e16bc3a480cb0b7e0d540c8856d2dc60b9c1db95d329421e8c4de839b06c2210c01c815b02ae05e4091811d09225cec03987ab051e1fbc0f4825303ba07dc315870f2d361b5ca84915123651b5e2df93130fa6026424f85a116422ee45b38b7916822eec1428bc08c571c7c2d785bf2e765b8c2a0854b0dde18ac36b88072a12482444894ff2c3e212a36bc6d70a821c7c4de85bf0fa602642d0871524551eae06585bf0b5e06442b682e70e921c7c1db87a3073626f4ad98e508f471b8c09c948d23360ce43d5959102f2523c7e987a2876f0644b7180cb076e022427a43b78e921c7c173819101960d541ce884302b6055c08e88d523ce0eda401c1230dea44548d98455100523562b686e328f656347e98e6a90870b9c38f81910e920e742d78355233605fc0b882bf076d200e2a086e10dba16849929585240d1eae02888d52e211e8e2d086cb2b050ede38f89bd076e1eac401433582720cd40b142e783224be4059871f0b5e49ccb9e83632dc612cc065806106aa0b9c3d191b485cf4be409a8a9511da1c5cb368a63233600e408e93af05cd1e8e151943d07650b9e4ab8af3108629020c8c7490e3e0b9c065806106aa0a343d18191120a24a46b4890c83231c7c4e7832f0321273e38b836b139d1e8e3d189e9152a35a60b694c285cf16bc06589f50ad2175c259871f29420d54146871f05ce4a8491d91b685cf2a5438b836b05cd273e19789ce969b0ddca5d4aa1809e014c88344ad82fe04ec25649f582de27d400d975893eb05bcbac93630016006402688b6939f493c1d891c92371244e78180f72c4d0b46a548cb080d705b403540cb8196442c8d385af05a2244c3a2972f09ce2b0c5518ab1155629cc5a68a248b572ae408d85aa92274aa406545ab95862ae45518ab1298a2aaa065c745234e0b4455f82d1234e244c4e785ab064e16bc0b785bf2e7627d4b6e86e302820d8ca8390e901662b0c5398aab144a1c5c96093db10662ac40bf90f129424ca40658117154654549c28ab893eb0c9c6b48b2c939f469c1688abf0e8a469c2d782d11f7a528449a91a70b5e5cbc2e985ab064e0b441aa89cf158629cc55189d11f3226224e7c355263e261e4e88ac314e629440b695009227469c2d785ab064e0b4492987450ad6574c0a289f5242224cc55789871ad2244caa849879542) (ReplayFast.packedGroup 6 0x3f5c39385f90d0d1c9e2d981830b26061c8b3882b27a24ab4082410d82ba0ac419e83cd07a21d1caa29379021a164c2da9013079e55e41d0844b27a21b8c0dc80fd025243dc4158aea8e4b05742b9833d05620f341e8874710de0e82298c55d2c464f2c096814d0fea018406a8c6101f9112ea15826e887715bc04386570406144c22595ce87df05142728b14879f0f5c8fa81448773021c87641bd837a24e449e8a4912a50e4630795c6871315dc1c441e5a38e4b020dfcead037b2b240f2415da34e06fc8ea815d13ce24348ea89e9037a25ac1af839113da26cc7db89c6837b4754b52919b037a279408b89dd261e46244ed43018a6246fa0aec15d12aa06fc51e835f07222c041dc8ae1079e2b4c266838b016e2bfc27d829b060210ec5698ae106be0cf4b5283ef2a7e56247f18af6879f057451e835f037e0e44580838b12aa02dc57f8301079e10eeb2789a0879f46240df43b9871602dc0de89a12c9e2bfc180c78910764b0454841e593f22b442668ade837b1b8c1af843a82bb05740f2855d060206f438f8727077248dc2d38ae2837b06fc8ea835f0b6a4de40be901302d6167408b81bd055b0e0ca9e41bd8aba04b489096592c46494441c814d01aa1c9403087f50d160ab42e88975096606f2180c1e502ba0f3c54c8a45266603543fa95e283cb05740df81e50e3e0c043dc919f0e4d1ee62d38e6b2d4a265a393ca7f17062862180c1bf23aa0d7c3dc8ca5134507960ae81bf06be0e441af89a52d4a1ee457e855506010576425815d025a15740f2895b1252467ca6985a70b4a1ddc3fa894912a217442598333a2b6250426a895683cb213442581bf06664cfc4ab89291da62504393895082bb06fc371835f120215ccb52919b21c207944a8815d0e8e255c48e855526f2256c4a493fb0fea471496089288f731b8c21dd37902fa057487043ef8dc615cc09c9116879f06fc1af8391867a0e443a382ad079d0ee62e687f50602467c5b3430195ca29149538a98837f469c0df8a5f037e0c04531909714ca249450783b912fe3edc52543b994c6283c34796d314ae227444f8d7125f204d48d283b9023a20f49d78a58860306fc84b8a5f124a26ec5328c93149506fe84b81bf16021b6c51e8aff070e1a3c18089a10fd22a42180c1bf21f628f484b8b0115fe1a3c4aa96d315c2134c47488e71ae24be48d28a9123ce047415b93f9204906fe1af83012da606fc2ae909707de10ec3dc855721d51ee636d855d070e442c2d389ae88771b6c48e895712920e1c34785a7099e10ea1f7c33d12b62914581832b20790c060df9107212e24344f689e9219253943fa41bfa12e4054b69835f067a37ac3f086db02de0ee44d1897710c621944cb886913064ec48c189850b4e1c5c9e08835286614a42aa87b9055a2644180899d0cae06fc2d983ef0406404c0c0807724090ee60b796d31ae249c444792f9077246941b18e6b023a442c292855511c2237c57c8add27f24b7c574510b955e2a54a9b8ae2955f136c55747e18db62474480895712920e1c34783b90b4e133c3f0843a9bd74054b69909712b6269447a88f315ca2c0c6b892f9234a134454c91e7023a0adc9fc8deb204b1a8427b9024a02b441c84b89ed12d624344f484db2af620e48f4934b202a2792883c18921f7425c1af83a121d70cf49fe509786be1d1cac5503d85360ab4726501586be5c1a7f6c5f10c9e1b84b7b451383fa144ca944fdda25e088a7dec5bd2b3652927ccc2c12d621b243864f6b8c9e59a2787d2dd0e213b761ec83d708812b9e0398ae69da758bc4944eb18a7215340b34e6b8b4e169456e4d7186be5aa26b4ca9114be2c042f189a0994b26844c1896b120248dc4d249af94ae29fc2f18ae486f70dec4d74ca1a836407a649d23714c531d6aa982c08b1b16742c68480988b3f8462780e71a352eee23c826e977354843904b83a69a4dda4d8ceb113612de62ae812d241a4f2a5b3d34d143126f670982cb1c2914761f3851d137a13ac36892bc96ab58442e643c1878240f2596c2e31b2d2c8674082cd1cdd2bd62f985f90d3a2c52575c05925152abe347843a82c313c4082413382660582496c4db12592a862628aae9517501c73742f59d0239bc17a8e3082eb1a9c7f64133826a17140ba928503360b0406385f10d9204ca530d57d0b41287e6108e5f01ce327a4ccc061269d263e28192a2931b2634261898e931b266426a898c94071bf4b604985870e0de44c246d98c9e1b62057c22b015d24462a08910920b091448244b594c212d24fcc0d91889273e302947e8287050cb1043c1877a0f024dec56f299526e636e9616930f1b748c5491f8bce468a489c28f1949016e9c4805a8267142409949118a6a4ba2482cc751941144e3708512896f169c25b454580ba393a252c54509491a5698492fa84ef09dc34a43d586ae0f52315c68f0c5523566f592f5160502e605e80b89087153cb85873c907f4b3c3fc452b86ee14aa403c2251926055444648038792324a3f7c2250fda1fcca06941928151fb676e90971da51f862aa89508fa70dac92b47ab898a5d2a295c7c70a5603548e285790aee53423d1d0e9202a3c0a3c3d1cd15151e0e1b994408ef31594384472782da13549b347158b6a53f236bc39524e517bea028f6b0a9e5752264c395099116ae72483c91c65)) (q (ReplayFast.packedGroup 6 0x5142b784e507de3b7434586430d7909ae14988e8804b224c00d83cf052605141eb8013285a2bec01288e5118a233446d829904d60eda012c01b079e051400983d7285a2bec2fe80250b8253041618295119e231c46e941707be4a7c73382d90d490a5600d83cf028a004c1eb942d15f6224c14c826b1caa133c26a88c084d7224c14c826b23c605142e094c105a20e7c250829505a20e5a1cfc26b23c605142e094c105a20e5c2f585fd07ae50b413586d529e6478c36f8025028a1704a6082c30e8626a4a8581591bbd09ae00d83cf028a004c1eb942d15f61704a60889300420b442fc85f315ea1a7448b84b3073e09ac735850d11e2232c14c8e528a1b0dd4286829927c9143643b966714c509ae1aa829311ca23aca39889a8043008400d83cf0bf217ac33f40218a1a09ac2fc80210445176616888ba8a1b17e4010821f19920302168c01b0566228a14ec06b111a0302149c01b028a139c4cf87450bb5006e00d875310c9006e00d85af0bb2006c2d781450b82223c4d840f1882e312a00dc8ef109a1d4c38e855911d2136cb2187fb103e03c4338829300361aec3a3868b1f9202cc286934e81e30b44851884100372134474871d0ab2590c40087730b4a136c14e82250e42227c3458b550c0a006c07980f10166023ca6684fb082a22cc3eb9596916711bcacb401b909a23a426d871d0ab2169444f868b16aa190c00d83d700c2018c97288c8913f2134474801b07ae2c547e484fb01664d3c030865725c91c8642688e90e3a1564b2187fb103e136c1eb93e30d76190c3458b151f925b0c05989988e3b23a442682d10aba590c3fc920b0e421d1c44f88b305461c7244fc2d10ea60f5c394811711761434a8f472191a221342ae96430ff2482c00d82d107ae22ec47094c7065e045c39088fd235e281c44f4747828a0f5c1ed85b52715006e42682d1117623bc2b788c90aca15bc151871d0ea6004c00d808b00c613643a396bd182d1d1e851867111d2136403182a3028a0f6c1ec90cf269e1fec059881f2c6a12c238ec14507b60f6446188db00c61364864934f0ff602cc40f84b1299a1a2c27d86bb0ce2428a15ad39f22b10a762fc85eb0d020b44060829d056a428ca708e5885a3469c2fc85fd05a2237c38e8af51362195c9a885b509f50b4647a82d10dbe1d1c901833d0e210b4647a816f0bd601ac009913b11461d4c0a285c107b617e42fe871d1de2599436a817d05a20f1438548f59362237e03580c1003600940108013295203bc2fc85eb0e8e1a0475d48a380d617e401088a3043e01ac06080130bd644ec65848a380d617e42f58680911f05bcb9d47538bd6237c035801322760f5ca16833f0ae605142e085f90bfa1b543a982d11e1e48fc8f788a329790b4603580c1002617e401280210bd6006c340888f07920b42451c88f0e3a228a46fc1450b82530444f88df00260094010801b29fe22ec47a96e7065223a442688b111dd23d64d888df87ae50b40a285c1298204d40b790cd11260d8c42688ab11d222ec14b889f06520ed4b0988e09157017496b488f8bf2008410f826c85fb15cc8be82fc90f7332413580c0908b0e6c3a580b51d350a7614e82a1053e2112424ce671cea0b3475042958be6006c0e888930bf2008411183851eba3cc41418d648527224c420806b01820a4c14a884890df29b453383df14d121a671c93731c9d09b61368ed9018120fe41f89ab14360ddc508483f907e0dcc518483f93920dd44df483986d2435a1a8c365056e0ec43e387cf0f7a47a41a885cc829f4334095814e906b061cb9347e99de24e4a3f0c7f9241604bc9ab47b9ad8a3882393c32b11f91c9619788fa8aff15542d285cd0ff2482c91242bd856e0cac3db87bd0fbe0af417d834d0a5a0a1424a857f287d1ae619496e48d0f1c5c1ab966c8b971f1c3e787bd23d2172c1a8c5790aee0d42297d65121ba14ba315c4c50aba5a9c93145a980c659dc26b883e8b0744248b3443b851e10ec2264437885210dc2a84557946e2542298c4a5012a0164066451d94de564c4e6417582ea3fa47f986a91fe905d60ba86b30d5a3fe20bac1751fd5113685086b10d6e42ba21dc6af0d72429a1e8cbaf16ed0f363e8960a87430e84124824719310e86641824d1c390e4e5968d9e871f114c2424347868e39221afc2d71c290ac615093f0851b3224647823b1905099e1718ec083cb08e47b44193af06504caff415d9c423aec1258c9e821b16c428e406b86be0574158833d00d65cdc1c9838f0aae0d8c48b96d302de5514884810d0306045c8b393030b4616bc21d8d690f72064c2ae85cb0fea47140f2862b051a2a520f2cae529022bf20c9c4b3279212d2086c5ed035a17ec133406b821a1c940f2815d05620cf41e683632a8a045c1e88747234e0e844f38ae115fe26845808a3d15ee2a442de812d00d64b0427e85a902da1c5c57788331072160c8789197089a4e140c9953b15a50e8619e815d05620f443a383cd07421b8c0869579234e1a1a0f2c15d056255e419e83cd07a21d1c8d38725021a0794b5a856507421b8c393889310ca22ac477887b178e23d20f2c10d0e4a0574158833d079a0d8caa2811707a21d1c73587b90aba14c44f689dd138e27a40f289b28f73265c4c189a5134625dc4ce84cf24250436392810c8d0f16ccb5a85651dd6) (q (ReplayFast.packedGroup 6 0x2ecc16b8b908f331e645af8b708f330b241718b9e8ea72edc5bb82c917491c8e5bb82e3179d198678f82e3215913d6740826784ce38821a3d14700d6030427a8803068d148e2b9870e89eb01ac8bf821f0b6a5e148a383bb018209d426083bfaabe371c1df87bc868f01ac1a383bb0fde03021a3c3bb172a01ac06083471cbd0eee0358a7b22fe087c1e483bb0a46581c3cc8b950c4609d40e988d30e46198427a879f06361d4c3ebce9b141239ba3ccc06b22fe148cb0383c91132560c7df45ab80261e62291c06b043e16c43eb85230e521a0487f86630b551f5e10f85b1079201ac8bf80c104ea1f5c1e885172b0622621e8d60924721a0433183d08faf09d44a685ab87920a3c03580c1193e388411885aa877f0b9416c83be8f7b373442e479f8b6a1e5e7e989648ea716d45a085a110da446c6e340af88be3bc49e28b7716562f2c12d826100662e040578b8e8e8f3b441238cd28e431c847848cb7049a3c92390c7211a2641ea390c2490e411d1604d93788e43091c697471d9e32091c69143a1874252e235ece87049a325235ccecf0d3a08b411c936889770b6473f421f897601ac7e2806b018203bc10f45ff8bfe1a7416589051b891a766e48cc48bff31f41168239059633622fcc41b0f2517662fc8ece843f55d475d806b097643fcaba80c107920f1c2ec8627272e4e543cb800d0be6087c2fececf0bea0b2c2e545f38bee531c36a45258a4a17cc80582d920a917661e395751cf61764aba956f05ca36a22f9c52505ca0b2c81645d9879212ecaba806b018244f42ec85f30bf317d41668ffb1a5a08ac7d445f59f6a33c41158f728be712ec2f5c06b1f8917661e395751cf5173e70582cb205d172e63e8dca8a4b38246f182cd1be114360de8db684974ecc639423f970e2c6a11ec23f04963fec11e823e89eb16142c9817e898b21b45ae8b0e897755d4012449380d64adc06043ef96d22dac2d043db96b62db4586423f9a5a08fc67443d59dbe244c7718fdf1a060b5c65343cb869636da1e0cee91e3a0b3477a43bf9e463eba1a5c3bf06960f0425d84c515bd0f0656683bf92960efc26184c712890efe4a589430703136c56c434b95da21ac2688ada85f73e1c82b82391a090be627a80c085eb4b5424142f38026007cb9a42d18dbe1b8c1cc41b3802644248e79514803f007c0d988b8839f39247108231193d06ce45481b30bfe17ec2fa85ed039e23b4a57835706ce0b44431855d065e472c1a884c309b6227446b884b028254ca168d1d925f202cc09a829906ce0d5c19482b7075e48f43e3884b0f6e1ef43ef953305f60d3446b82850986124c29285ca839f21e4a43836910c6073c8ec42cf9c4239bc16b8ec084673d8cb2141cf82621ae20d9c8e72dda06cc00f88b88367239c010887911e608cc473805d039e0a3c179832f035a06cc1da82d1022e0b3c5018dda85e7239c119802100ba007c0d681b310c651b4a4688a906ae0e6c8088efd1bee0b5c37e90648467239c02e801f03660d8c11988bd115a0f541b488a12dba21f2119c01f046622941c0888884670dd41b58886839f073c4734227910a21c20e7c05d004706c40d695790781007e2fd85ed00d61a04113801f079201ac06081b1035a32c200fc01f00d603040d881ad0fd9007e00982270bfe17ec0118011003e17b41dd83c5039e227411383c5035e06cc17a422780d603040d881b3044e0efc2fd81ad0bda143417983db06963b9411986811f2d0bce00981b30bfe17ec0d680230022007c0d785ed07de221c2e783cb1bee073c44b82f305f1173e0d881af1e91089e113850d836206b403583c1a7360302113c06b01820f0c11383bf86b622a2113c06b018206c40d681b31e12405c7ca8b1f0592089c1df83c087df06c40d981af20223db4a138f3886970f6c03580c106b606b41a58df70796419a1edc06b01820d6c0d881ad03663db476382c91ef60f2c92143d984425a743f4821a87af04dc37786fd079f5c440b3439f8b5e01749da42d18f96482c3e391c501aa49448de87fe855f17949f6429d802606c49af4295802615cca2a815f23a205fa149c2471d9909ae009805d115605f409090f682bb080cb2f81fa828b492c41987bf06fa01ac060835b056e05141a6816b041243520a2c35b2a01009603580c1053a0f240ae402182de22aa00dc3630e7a1bac1c24013802609ac012814500360f3c56e88dd1186156c1f7401380360f3c46883d7285a17ac00d83cf0bf219fc00982931125004e00985b305a2576c13640138042006c00985eb055e44ea149c26b0bb20a541cf41458042006c0a283d707b60f6427292b501ea1e7a012c29311d2142c01282d10d16006c010828f079e169428688c1119e505c2e487fb103e0abca7086ba8a1b15541f788ee804b008400d83cf028a004c1ed802487df0b443458021051e006c9fd84cf0ff6207ca8883b7855e0302168c02100362c5407c8fc8804b15bc95a80f52a0500862ec802111260094168839f90c20cbc14988e50aba006c1e788cf16fe0d542e688010fa20ec41b388a685a30094449802100360f3c13588d1052b0a64149835516fe0a542e488010fa23bec1498b7f052a172440087d10ab60d54a6c8783284a219c42891b110ad0a56267829316fe173c14c835510021fec3e8881f052a3bec42d42958036) (ReplayFast.packedGroup 6 0x273602e8a5e8f6f260c4de87b713930dcc50c47b786aa1574096832f26d9149e1b9936c85ff27344e4832902620dbc17883552cae4dbc8e691950762149c0b587c70f6e0bfc9d8943715192736194813106de5b924e4c32902620dbcb7289bd80ba2a42421d4b70b66048c09282952a161bf442149b18c4a59e4b3e8436935f17947f649a9990e121a4cfc55d24f926662f995fc930b049c2818877115201644564945a7a6049c00f9109002606cc43b854d03324ea44c28999076e007c4a2805d29e126669e9801f0026442443b81b30a9a06644c293a90aca1b7c2d9850302de171402e825b04a655f44a5821901fa040c778871905e6146c9d394ee930b16cc28185c50fca54249e1866892cb12b407e49538a9e0b44866494d824e0fd24a5c72f14c105de3029062817f02fc0bb494582ee22a235fc6bf285217422faccd51ff608e4674444d9eae17d411c8cd88877223c0cd417582ea10ec35a844c9287227c945417782ee591a49ec6090836321249cc05d157921f643e85b50272438419c919b245201b4521885692571594a6a492182de4de248bcaf91346244e091919a844b08947d843d9844a0f62426c22522a90436112884c81830434060444b88960302482d39d018123f65dd80c080d701ac06045ef844a17ba47dc22522fd23d611292e291e753b406048a191420302478c2252cbd23be112913c91d708947e248e9844a3d9a473c2252e3d239611291ee91c337cc06048df844a458a0aac22502a9237611289f691b70894ab844c1844a130246bc2252d39234e112939491a3089495548cfa79a0302466c22528011fce11287f291970894a0248c9844a432a462c22525c1230e112939690b708948b24221844a08823a4c225223d19ee33d80c08e3b0894861426384c6030212fc25f018106e60dc80c08d03089489d426184c2030212ec25d0181096e12d80c084b30964060425784ae0302128c2510181095612a80c084a7094c06042198432030210dc225043509be13780c084d309a4060467d8cfa03020ddc1bb0181099613280c08cab0894340421d8caa2bfc10e8abf13464a3c01089e88d0b1c5c7de421d95fe0874a364655a34e2bfa249c55902361dea065c36d01950f0e41288a682bb057455f421d82ba007c1de8abf043a298c870919b00ba16bc42d80612dc612ccb738b0312ae31e4520421dadce087419fc35715290876194813115e22c0a0aec15d297a04dc19f815f02fa007c10f83470b6a05fc2ce900f077505763a4833f02ba01ac2b983c3043e0d1c2da821d0926430487f8fd70caa58f210ec01f02460484b4e821d0442221c2f38487090a10cc1fe43c3803e0474090833f02ba01ac060857328ce2b9c1dd93790d0a5dd497094050bd64cb49a0834b0e390ef64f4816f24e64be40ad806b077a0f0c97093790d0a21ea0adcabf118627a4b7386df236204d4ba48573118a048400f92f9023a22e48f388650246298c194813502b6013442b848b09f259e4957834b2012410c15b95b4918b0d048ce48c3918a0e8c46189ea918f007c42b48c593d20e8c38f88c380421d2a121cc8904863262460c109224e1ffa17cc06b05f122f633c8f9c86471b8c41583228027004c92d4835802620d22c1c0130b050436009810c9177004ca8b48b980264fe2099c013026522de00993389167004c93546e980261ba2456c013259122a600988b68347004c0d148a780262482451c013151d22860099324913f004c904489d80264d22373c0130dcd226e00993ce89ff004c27f489780265ca2449c0132619223e009917a9113004c9264887802658e2092c013024922160098de890fb004c98d487980264baa43bc0132a2920ae009882a90e3004c97f486b8026459a061c0130185219e009910290cb004c981486380264caa430c01324d9216e009921690af004c8d948258026209242ac0132445214600991fc9097004c8884601802644ca1ddc01321ed0cee0098600804f004c013415d867e004c035833b023a048400f815d077643dc9bc8685056621421ddc57328a9057615983bb00da0cec03580fd00ae05721ddc21f00260eec19d801f2366115419d817b0242048c03580c1068e14cc243913507fa505465843bb80260cec00f91b302f605e40908123023a01ac10f83bb109611542998537261603ecb1c485190f60a74a6f484d8bda580238ed0730e3a09241268cac9097004c00f859b0b3e449496680f90082009cb4e809e847b08f465a426784ce41a48f9869a8a930e5c40142679c6a1524133884180ba1d2a2a4c0130a7a153c71a870f0a92150c00f90690d361b340bd817922924bfa401c38529c50f463a1849929f505a60b490751dfd05a616d82df1e3904f63e995a713a502be00985b32c12140c1a3801f00ba531c23a80af0e9652543ff96b1224e503c09e871b0e5e47f4880816887272a7454f8aad097e2aea057cb6f0da2446ca6384750b66007c1e896b1224e1b8c09e8711015e0e4ca6a40af8026140c99286330c6e164405743d187a203021c9cbb716ee0b8459d41098726200c1708108900739fc1768e148fff1ffc42a89bc8fff36746cf82c91b2d0e4e1c98dac8fdf187cb3f47ed83960c6a391c723176d1fa6aaa8f871a0a416482780eb28bd1ef6495968b12611e7e7708fcb05923eea3ccc79916c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18d41c292352595099e42085c30b66140c2b296090dbe007c9f3870f08fa1cbc38c8851084e18e4aad8266815f1594057912c8cc3591c07e887700a2014c3204521803e12cc1fa8893020506960fd806b079e21044a2806b079e21042e181fb0b6605bc13182611256007c29085650dbe261422a8ef123621cbc86682670a36096c091845f0cc236fc0d286ff926a574455f466180d60f3c42085c303f616cc0b7826304c224ac00f85210aca1b7c4c284551de246c439790cd04ce146c12d812308be1984197897c8cc356cc0d2ced71eb2336c0d28fc08a4315940578520894f05bc8d8926518e90ad62b9919c83f70ad43f781fb04c6042222ecfd3072e0b04a7d871906390ad613187ff03f70f3c131826100d619840fd8fd30f3107ee035826104c60f3c33088410dbe45ac035826104c60f3c33088410dbe170c0fd85730e0649849c986ff056a55acae5875310da11743cf8733094e1264ab2810303a257840ff479f80ba1d0c1b1952925a621241af879f065e274455f886f156a2a6c4cf479f931203044b1435f9cfe0d7c73047538e5e5594a9442b584c2098c03583cf0cc221040fd87030ae649849c986ff0a7a0ad43979565219a200a15ac45f04c2098c035825b079e198442081fb0e0615cc93093930dfe14f40bd8179022e170c38f805d063a11cc3a992d3219a1ccc15a83931e520174197898d091d0ad64ef88d905691d4e1fa8db68dff05ec37f884a83f721042e1817902f6452436f870f2e461d4c93093930f3e560c8f386cb10960c7401c94fb1d8a07ea3cfc8410b86452436f870f003e1b3443847538c2e21042e1801f023a1d4c22a886d0e5e2144872918f04ce18da3a9c12110ae5c4444b466182f605e442086df0b86007c79d861f0df21bec3f796070d8a452c2f8847d063a21b4239871508aa19843a983d710ad1d4e93084130aa2042c09486ff80720812330c4410816144c02e92d3077236dc1d884bd0a510f3e12d826304c201ac1d389d502f205ec4c38a490ea6226479d960714621b148a4914b0be21b0c4968e63063a11cc33083cf0ade195c78743cf88aa22643a9801f07ea1bfc78783cf24c2104c2a888ad0282220a37fc05d072622643cf86ff0ae61fa419789a3131a25ca524c26313aa290e89484f493ab27545b749878b66261c28183a704c6007c0bc95830ea6452436c833a946f1b24ac14a318dbe52cc00f8f3b2c0e170c2f886c50e2a229a3f0c7e124ed28260198a0894371bf49dc449d8b821272504c09122b21d9c3b1878d0f3a42f42ef8212856b3bd47e18cfb1efe0ad482548d985923ecc6778f6f20460ad615a88d88cc321043308f1f209e44a41649028925b1d4c49643cf8de2007c42b81370dfe0f3a503ceab1cee0b8c70d447388f611ca4f5c9eb1b763c741728ef493d727ac70182e31bdd27ae17082ed20991986330904e93c32e6c1648ba8926324c44efccad1d963b6c78b8f1b012209da4ecc5a51771242602e89e6864b1bac1924227844e3bbc484903293af02d41cd90951e220b5c80f49d59f7e0e9cb3f8565015d266e84a8f1105da37fa4a6c8410f7b334471042d585aa3c7477482d91b750b563de902705aa380a499ce1b126339a416b8eaa925f402477a82d7209924b65b788992ac621b2484c2ed1bcd221672a8c9501ba350a43ed0851e160b5c80c47bd85ae0bb46f04529908614a43de4843908624c42698afe9087134426789328a53210c294873f125a2aa2294c529154224ca421caff154e1cfc29443b180ba14a406083b109b6130c48447b780ba2bba294c529155a131c498452989b6130c49743b18762131c0c744bd818227a2206d53509862a921fac05d072603041fa8aff13b212f44f043f580ba0fd41d884bf13ad0fd626a84c313a90ec602e89df01822ab217fcb3d16660b545a4418f80ba242c0608930824b3e04828823919f9030609289eb06aa1edc1b480c10b4a1554b7982ff21c2020cad941258f6e27ac06085a506aa521c0b6852912ed03061d887b7290e0bfc0b68355081a0304489897681830e8c3db93a9290e210c17f89eb02da007c1aa91f1024a24042b2887d132e03044a683f513221534415818f296a266a43ec7b7290e0d540b689eb0b4e14a6a4c89a287eb1bac2e1928b0aca16cc28180c1105a25344c8818f1336544c207885107760c72092c5b3064e210c17f87b702da0da400f83550272049409185672ea243e4783845f2b660fd4a7c440d933a28e409c91f12ec225421d8c7b7290e0bfc4f5816d06d2007c1aa935d232a0ec42d3812b0a521f1c3e780d523d21744259840d133a39ac51c91f110fa2542206c7b713d6546ca4382ff10861bac2e1816d003e0d5450391f107ea265c4428991117e268a1fac5030b860494a5b8123285a159ca5f8c7b12920fd43128451081a103c42883bb1de1281e4bb8a2b024a579448e96771451210e3db818907460e741b4805d0e963a6a17fc2ff06aa298c4218a0f1dee2992421c7b713d60bfc531948702da0da41aa88b50746007c507892512fe52642d2884314b928161728dfa93d7281402e89a113d61edc02e81392ec205b41aa895523e226f2502d4870f6d280ea4389a093f301744aa49bd80ba28f23dbc2ff14961edc50289bd06aa24a450c8a9506e647c42bc8f8493ef01744d049eb85fe) (ReplayFast.packedGroup 6 0xbd62da82f4852b007c14a44a78c9e129a1bcc36d06f10ebe07183ae91b300bc49e48d1810a57ea45dc4bf252522660f688e8912f4ea404648898d9655da112c22504ad2216658826890fb2344046486fa736099203cc309270501b603c806d0eeb0eec0c14133911221948ce8135219a22ec18181328e2b51c438a474f845a46a2297c0bd0d2614ba2ffd1eb2c9d09be654826e8bfb007c0b79713272622a21cfc117073d17ce06c896c8983036426095cc8b9721ec466939a898331eca56449192ce25c44ae431d910a0c7462d80eb1a710c76072941e857b0c7415e428d89220a341208e1689230a3472782471c2107960aa8258820f01ac51240099186041cbbd89f3271e17dc004832711a6003446881e4889b298c19589a2841b373c1658f7883cb57f42fe4107912e19c400488c30c4e17fc46186c7190e041a0d5ccf505963202004c8d3001a321c46186270be657f44618c87020e1b1c44c86fd0011041ea63938e80532c1c58285a0801321f424884c1089a079443e8c8709823d7c1e981ab113207bc0ea88d3007600a446185cb1eca30d47998ff3020e024420d80490c5e182443780090e9e0aec889820d0ee9124646c82450921236666b822d1a5d225e469800d112d2266469800d10fa3b3c44bcc871186189c4cc488396322e145d6487d9186321cb50872991f61ca4b03486f91a600ec64384c1186a3f947998ff3009249ec304841b0e9d21261658e4a8983234c01d8bd9118631dc014800d190e337c1e98ce50c1e13042fb86c10d8e33640d582cb020e336c0f781d519c632e442480490c5e57f4661865904164a02260c4c10b664e3a424c1ed190e2f647078cde86a30d5c1a848038dc6148a3f7c1790282066cabe8a9310d91fa611084848fcf5dacadc47d38fa6384a3ebc7d705c60b245d047d796e60b345b047b78fa61edc70f87d385c60b2473647b7859a384a3cfcbb505ae2d923c7d24920811d4e6dc8dd28e0345849c0972a8dff2cfc5a782c916950f2e27b83ca8cc30a045e04639816a18d230dca8b1d0115d62e190fd2601148635187e68a1f407c6ff82cb2081129e19b944488fb516c5a9445d8682148a213c14120d110462b9812887cb039c053437986f20e1c53a43af81ca037c5ec431d81c64cc215ecc6901da30ea131c83f027a1f4c1b380c1136902be0b781a10aa21294ab188510c761ba2046c263015e023415e83af011a02bc131806b063a0c0c184841107ca167c089873d129910462c585b30e7a1fbc4a643e5811a05fa1e7d45b17790c767e993a120d25ac416086cb2aa616d418e869f26020e644cd857507090ebe057806b10820ebc19b93a1058236d4160845d2aa50ebe035808d094e210215ec7b904cf1bf412d426194024edc162425b943a238c6d641a584ce5aaa0a7c14f034a0b5c7bc8cf518724bb479e41a59f5a34c47aa92ed18b1053e81882d72175023612d806b02f202341e791e704c20af4930814f0c3e581c51885f1073207440d242bd868202ba130c0af0dfa0d040a7c3cf23ce02340bd8117015e0c9c130835500d60f94208842708fa156415e90cf0ff247349058363029e0e1215ec0c1015e0c9c130805d15fe24244b280b3018e1edc4de805d05322a4402e835506ce297c15e83ae88fb01744d08977134602bc193826304c20d5414c847d075e0db41b3897888fb16942aa87c90f9e43c48f4850f27f617249d880371da9109e4ce80c100ba0d542138aff1212296c5448a3512ca0db414c80b3018e0ebc3db82bd857a1f1a213c3550aba297430d8a3888232afc55c8989127216945dc89d112ca02cc063835514a229cc5128ab106f2130c15e947487cb02bc193826304c201ac1f28411157e5744a6d44118822155ca6d44118822156402e83552b66529c79f8a5e882323fc9d88e4a87cb01ac4a88935015e0c9c1aa95b3294e27e2187cfd3061d0f3e19b80ae861f2e8c133cb7505ae2f320f1c4f1112603f2046c17b02f202bc035808d04ce2d64035801f015e05e40bd808d04ce1594b04850304b64524495833b0da226e49f3847d066e078c38c86cb07320692133c5652c12140c00f88410dfa170c42893e708fa24aa054d45b073a2ef2046c0af04c617c4ac1808d0e0a1c04167408d8be2560c370956b024605ec0bc80af04b6098c130805d00d6023423a84790a360f9c3bc88410e3e170c778872d0e5e02a405f82670a9a4a54320830f12620e4c53b94e306ca24541b38a63098e2832133c5650a0644040ff40bfaeb2014c027928a8153159408f8127003e02fc290887d066e0e12046d56b08be05e4057825b04c6098400f8a1b04ce47d404680a92c8e03dc95740a98aca1b8405f88772906014c027866128e24a2a046c0d90dc2142c07e80a9011a21dc02a841100ae4a2ca388640815302a461183e518a102a61e78cb71e2a3c8430480a8879f0f9468f878f213902fe05f898484cf02bcab58a1b0dc2048c0bd817904b6098c1308267079e39246108c9f1c42397c75a80e72c390f3ebac8053009e2d64945426780d602bcab58a1b08be098c130841503f63b8401b8fe683f756cc37f41a58fae3922057c263003e01ac1e788410b8607ec28185b30aca06940578179024e047c49582670df2449c368851b1142109c4c78ef108e611546db88772a9e0fd2213c72d0e5e)) (q (ReplayFast.packedGroup 6 0x18744788681077e00344644177851e56cc0bb8a4111220a7c2b68a3d038e25dc041883501fa041451c817d016612cc432934b13661fd406a90e12c2a283a0e3c1772b66290414f828f038e26cca438a18838f15b451e855d112205f49eb89210b06045c2c485a3145628e42e6930f0ff228a4905808723f24dfc07e8a33141e02cc25b91b111a905de14c95b3052215b457f88ed051e05dc4d18083106a03f40828af902fa12cc090811d10ca4d2c44989e90fea2bcc06a90e10af6298a0bbc3a32b660a442b681c702ee1d2c74741c786ae57d20bbc2992b660a442b68aff0aba0cbc0bb8a63236227a4096852682ef0a64ad982910ada2bfc2ae836d1c461dea033c6050d6a18bc024802f083605dc404880b101e19e43ea875f038e0f841f18067025e11ac3f547e18b4a15543f0898891f331cc1228dbc8d3b1a7417282cb1f711a766eb82cd1ba108b676785d926d208b46ea869c91ef23dc67982cb1a0523de17282d919d9222619494a68ddb3e9c62a90b31ea24bb479044c58dda19042a68f7687b70f6c2624883869e1e6eb1e875b89f61d6a2cad09313f63f820d3c5952cfa3cecaee4145828a03040d34795924e121cb1e84552b911d6e0de8eac8e9315cc3a44683a2921a0a3a4c3411ed515b62d7805d0b7e060c2cc859f076e099429c805d0b5e060c2cc83b700460eec2b680fd00b2015c02a85bf0ad646b42a886f50dee080a2b6c3b700ba008c2d78183202605c444d452f86c6526c1c2426584ca25a4137422f845e3e221e9c8890b4109ae1e9801f068209aa1e9c01f115601cc03e83ba84d715b40b3813704d50e2e4b68ce086bb0cdc88e42fb871614ba15dd6a912b90ae6090919a84930d74b1d420b92e6082c12682491955082eaeb8efc83f7134407987710ff65a620a2c145126d069e0a2890e824b27f40928ecf034e07a461341a785763b3c4fe81a703f608e40e98f2a83f7074c65d41a7857607ec01783d30c0a27f40d3862f0092383c3ad8e9f05e20bec663865904161d2415c8cec85f70aec0fd8049083600bc7678fdb0fb21d8403282fb01b20accaa541fb9d9e27f43ca8239049a3df40fd8f7a8f2b3b3c4fe8cf9198e07ec11b89708eb71e6c3ed87950faa106c3ad867302ed0aee76789fd1f0633fc0f48883184d0ae615c82bb2501220e11a903903f64114304841b03a63d04317864b0836202c40787d50ebe1d6c05295bc892312444804687846a3922123c1e7048d107e0fb841e8b2f07c40f687108aaf0da4b72453f954614ce1ab8a7c892b0d5c4c143338fc61252104c59910620eea0a2c355066624a40a2816d2a0224920a2c333124a243449482b706fa0d5492588330f7e0d3429982090bc60ccc47b871f028a5b7a299c3330e3e01acb6f806b1252178c34388f8866724a42ab80c1121a1c5c2ab836b0a7e25444fc9181066627e400f93a9120202342b9833921c24be4299919d009a02cc48e894f02f6215ca1d869301322524ab096e08a7f4f4c08b81230a7e24022abc935066727e449491d5121a4fd44fc91d5121a0e0c00f96a5120215748cf812d2c46267c2d384b30666252229fc35528ad14ce0a0882923364ca442b43ad8a061424ab3439184e20124ac742e792a2155c1d68ab683f7321c12e4185830a140c97d8391190e16542c3808d228214cc12e806b008618a428385090a8214d436a870f22da0d04b2e812903f60b9a1c8c1850a064bec2cc9378830b26642cb853f00760614469949d03da220c4ef89d516160b9459341858b2e10542838509030a43cc046825716820b144d489bd072226d204fc09f004d06162cb81848a7f14d429f968093bf220c59c82e517912756338824511062cd41728b8c937b2c2c59382d9162d26d659c8bc905b22e724d4cbc3166e0b645cb4597835a165c2ca85030a1214fc2c38535007e04a44d4844703de221a4d4c5090a0600fc0448128933314fc29a81e903d6111a1c8c0910721263e5a0898f163a08a4589498f846a08ac5c4424783d61c42117c98f1d92091c117498f9f1208d4117493d999e24f4686422f9f12332c1178caa931b2dd45bb85a092db3f3c1238eda8f6f327464182d719150d7e3db835e92633e34b0d8fce8e8f3c143a38235045e32ca434c93110d121d6866854d02de16d422892950e5a21d21e4cd611abe1ab46ae42b380d60acc1e4896d032525e642b857315cd219e9db88b910cd25b64b68978930f583442b497992f225f6b50806a92f301ac15983c9074125ce7868d17048e41824b8d039047233da465c41b0eb600bcbc442b387920acc29c949d00d50ace03582b307925dd2159c2b312da14041e4806b12e2088446588c5265a10d435e8971118a08844658435265a3a9a4b8c965115525b61e4896700d524ae110892b1351259e9bc896582e6086a21ac4b3069610d40de4539807e05f202fc5390a7a017a4b1c17d26f200e41dd495d8b6a1dd24a6cbad17621a9c5d542939e020a4c11a822f195d24f61148ce291cf064c47383a085270a4c667493192620904bb849319c6608d4644492d874e227a495c155001a5a3a315c6930c5524264159231004d23fe196922091f7169cb7d48e9ae660ed22ddc12d06ee0ed48dd87c70f9616048e2920b2eb616ea2bac71b0ae908c61188a0891c708c49b546e18dc23e3a191d1450645) (ReplayFast.packedGroup 6 0x30400f800f00ba1d2c0ad85c30dbe0a540b79273026a4be409983310e5e4ea404683890dfa0ad4979817b023a048418989871362129445193232b390c4e02e86fd056a4ea4046801f0ae604cc1988951062612cc26c8461158d0e2636f845c862701743a5813527520234939872f0662007c2b9813325f205bc36f85c30dfa0ad40bd834f1bba1294b1e855115ba119c5924159810a4c649148eb111a2056214ac0c102b601741aa89e513ce52dc09185b3285a1bf414a890d05b208ccb43855b0b4e276c1f389dc85b3030402e89e706aa0ca44dd90f91366276c4e3884f22e105660ac93bd0e2645e2055c05d157a0b644e8831307122b0c1d18935077e2a8c055919b14a102ae9aa80ab15721344af28aaa877f2b0c02e8abd09ae510ca8687f487470c4c983438986264c1c0ae805d157a24d426d82d90b860c4c4e88573003e466c52883891572140ca5b942d104e0f5c01e83bb28690e26aa68a2486270b644e8805d157a003c08b81231572204c367827d14a24cdc53942d98ae6007c0998331126a2ae416c919b0dae0c4c56142d9a4e60b641cc4313a5f202cc02e8abd003e047409088b9144a1eac55842d986622ae4939801f0ae604cc09a805d157a003c36f87330a524d2c3fb90f106821c3c4f891da853f15741a8427d8672200a092c1250bb108b653885e31581049635c8125045a0b3412285f48497398425d8d9e847f322c60680db1a7508f6357908e8423281475c416782de22a45c581828157599c2bc8388806b02d41cd8752801f003c38286f9006a0e8c34d823f049608f4055801f00ba193c3a586cd10a2084443840358df21c1411e8035047e092c04680ab001e007c02e81f104ae04143a585c30d9a195c0ec81b90c9e21c4428846b02ce1ccc333875f0636030c1c285b5090e2e9c89a886d257500d637c87050cae00d2108c08d0f3209a4336886c806b003c14f8211006a1a6a108c29f296e0f0400786cd04fa08f4046801f02f205ec0908de5042207c4189429f801e0d7c14f817b02f20f0400786cd0b8609f411e808d003e095c1d688710e3643f423584572d0624ec73b429f84fa08f4007869b25760b6213ec657047a003c1af8257011a007c1df83c10b861b3413e83ad007e1c0c37a816710e2193c38d891f08ae49848e0812884fb08f4007835f011a017495d913507c2017413e829e878302ac42043bf815601743a5800f06be07c40af800f0d9a0d7c0f8801f02f205ec189d0c70b8621c44bc871b231908fe11e800f04ba1be411f42e380ba3774b1e8211037a1f4c16483c084230174b1e82108497186430e800f047f1c141af423da75202ae007806b078e0acc1df80ab077e0acc1e3806b001e002447883e281571be41ea400f8df2003c03583c705660efc055822504423f4c11e824b2b061b2c43683db05c608fa125c24b10fe0b9447c8db08157003c1df82b32ed201aa01ac1f102bd003e42085c30df21bd438293a91fa600d400787330e5a02acac1817910da18cc12e8fd300ba195c1db871507a215b2055d3a9006a1c1437c825d0211003e01a8705108202ac18991e7001d0c4e0ef8bc4801f1c1437c92bb275200d412e808d00ba0afc00783b70cae379418983e189f616d46ee431380ba27ac13ec483037902ae9d48fd30e061bd442085c30626154401a825d011a1c1437c80ab021e560c0bc817b21ca17a42d08657076e14c413e91990a3e11c41fa8a0684fb0174b1e8ddd086a281a055c25d0e0a042201ad3a91fa6210438286f50e06170c37c80ab062618dc2a885250a4e00d4046826902123f4c2e1810f02f205ec8728a60806b0c4c7e985c3003e18740f8822510a20f84188803501fa25d413e89030182246201ac64308260414298951d02f622bc01a441380b210ac24f8412806b4aec046805d0a62034c2da972d0069149e292884101560b04365839707c114969d4884101560c4c046816f036e066c16085f72076221437c93a9108205bc0db91e725760afc00782c10bd25d141ff80ab0626066c2fb903b0e061c147e986f50b86154402c8637011a017432181f10cae104ca998035893e00d2189c11120d20c4c872949a81571c149d488410e5a02ac29286f90211058e0b1813920d114967e9808d0b86149443640ab90821cb43998fd30e0a1bd42e186f903e202ac08791e702f600fc43690e1228604a442593e708aa4b12055d3a9011a1be495d8527015616d4b15848681571c140f893a9011a1be495d8527044a017432186570ebe13ec01ac1bd22de32547558e77264200d4055475fab2a0582372c0c112d5092e176824a8d3b0afc2fb860d803a088a2bdc819044515b60de8a068a4b55f444240ab85ca31c46cc8da91b46024432c846f01561dac3aa860c86270c4c83443e18e86526c37242d987c2023429282571b8e024432c84b705b2149e32b9134896f00d4307846f22610b668238ded05b2401a235c01f00ba195c438968308ae13c21f2c02b07c90f8e29283e1048a1a746d743e191ee21721dfc3c7068d0e8e3eb879f1725084602e84fb037a24ba0e3c2810421059e0f586f9064e071c30e86330e061be40f8805d064e06b403594950e961cb4366833b10c6199c1d1886d0a86059c1d643a3811a017495d9135052213c425a829f864e217c17282cd1bc10a462da8486838f))) (q (q (ReplayFast.packedGroup 6 0x7cc3a582f5118204243ff856f0dbe0444b3f85512e5a0abc216834b27de39dc1708e1a87270b541d1817b07250e8e9d4825d001e1bf41004393a75209744e2810904b604ac9d4825d04a60cdc15f8397070a391471d8e291c323504648828317810e261908a8313a10c8606091f6863f1b944b7898106fe258217ac4bd157d0b667578c991c3a191c71642d585aa0b6417a86fd02564ea412e83370a910bd619b91e685b30b5437e93a904ba096c19b93a102fd0b569d4825d05aa01749d4874b0dbe02ac1db825d011a003c16c916b06be1c3c44a8ddd2c7a15b216cc00f02564ea412e83b700ba1d2c0bc85c30df644a416c872d0e6618d41c2831b0fda0c7c0ee92830e2a168424c91ab0a190b669d4800f015604ac12e83b700ba1d2c36f912905ea49849c980cd011a0c843a18635242a166c1c286d5063648d431281dd05b212c43be92cd09e636da190d3a9001e02ac095825d076e01743a586df22521bec17a9261272603340bc81170b860234147801f06c61cbc1cb8389025220ac28485a10aa20c8421a85292e4203041d889e8871349849c980cd022e0174046804100720e246db96c31bba0a44190877c871312cc2418434864301741aa8db7052a125c1898491120e03041c491cb12150bd60bc805d0e961b7c2e1812b003e003c2818565023e1c3c89386d305ea0e4c39783970b420c8443b845508b20f2a1c9c01f0e8618d442883850396131217ac6df001e159438785c30256007c39988250c6a1fb41c242d58ffe0424089817e85930174959423fa4c24e4c868419594ca269414f8a98817702ec315412b815601743a5819502564ea44a28f030e6643a409d854d003e0174479889b076e021c25687e5020616d4278412b80ba1d2c0ca93a902563c0c39990e90a8602340b785c5003e017425984350b6a0bd44a59647111d06de6918d210d4e34920d9c1b9110904ae02e874b032a3c0c399836327520234055800f06aa0a5442c8253001e065402e874b27520234781873306aa02ac0b781b706c60a54189885904ba0a3c8748427027e1534095853d0dbe007c0d987ff0e1e045c0bd82d5059208fc0ee8039104219042fe888f07da1b446fc833a85930e241c98dbf05910e4e02e8a6f0b72293a1c4c32f1a7a23a216ac05d06aa24d4480832f2396248c73041b3a75202ac02e8355064e1bf40d987b704b6045c16a823f11d2472c06d8954862735146a486a71a8d08fe48093b1047d0b5649a823f05aa0b244bd42d580ba47ea164c55d241d0a564d18aff23962afa0d9c08d03da07cc13441958366066409f814100ba1d2c00f800f032a030c164829527d603e407b81ff275206e2164d3a91526542c046803f076e09a20cac1b303320174055801f001e06542cd93a9011a0b2416a84f909f6219cba2804105210b560cc813b003e017416a93bd0626219c27b950b07ce04a2189c0412a150b56046859b003e0174219829109ee219c01c950a859301743a5819527520234396858b036604ec2a6853d0dbe02ac00f800f059227d422080812a164494094871307da1c3c42881e10c810b2602e874b032a1cb42cd81b30a9a12a49d4808d02764394164813f028202ac007972505aa3a9c7528ea90d4e05664d1815915fd0b5649a80d1011a02ac006950b224a04a416a8db704ba4c8216ac6fd27ce44dc4994195859206cc0cc81950a9a150c29e805d0e961b7c2e2801f001e1d0c9d4842707260c4c1c4888f10ce24d404c82af0d3e3bc443686d50e1e0b5412e81ed26410e4e2e284a109f24eac2da97450b42026423885ab00721df21c4c05d0e961b7c0d981990e86003c055853d0282065416493a9084e150c2e2801f0626223c4338099055e1a7c778886d0daa1c3c16a825d03da4c8448a890112a2046c6fe431380ba1d2c36f8743011a0bd42c7886d03720b5437e9450859306cc0cc854d0a7a01743a586df05920b643a1838927520c4a1c4c4b3003e003c02e887510ce06f404093de862702342598195003e01741a585b505ea121404c888e85b312cc02e874b0b361cb49d484a9011a44941a542c989660a5600f80c3138a4fa20d9c05d0e9602ac0b793a9011a06cc14a831302f643340db873312720b64259852905924974467839285b30b6449c431383660a5402e874b015643341ca873312725d1416482d995721f8452842c98a5254cc2068abe836701743a5816f0dbe171400f85b3251606cc866872f094906ce2d981b310450a5602e874b01560d5414a89a1065e49a402e89a115ee156408d87cb24164dfc8d889cc852b01743a593a9011a05bc0558355219a06dc1b18295065e1574b7891cb02b247341198e6b09862544af58ae8852b268c4bb899d12fe0a64444415b924a0a7c4944159865e2a5414f8a62815702ac060800f00ba0a54164874b02b605644f38555260e030402e89e706aa243416c823282b3045c060805d13ce0c4c4ed81592cb609f20acc0c100ba279c2aa835513760ca4119890d06820562189c9e70b4a1b7c2e487f721e24e34367845c8593007c2b9813325f204d4939816f0b8a003c02e874b02b61b7c36b872f0e664ea40468313071205d4129825d06821174b8a89790e0205ec1a790ef264602641a585a107de25341648b98871304d427c84fb10524ca442b9744862704d424542958ae6) (ReplayFast.packedGroup 6 0x20c00787490682007c10782110b42027422d892d1109083e9c7820e84231b7400f821128921bc4438865f05c50846371952881330d04091817902f6003c2b9822503ee107c2a085470dbe051404c95850b4102660918121044a0224007834103ee1c2c98a817b003e25e42b98179083e05141d39323248e055c0f480990336087c6d98210844b007c1a08979023a003c2b990e12e924bdc4c9923f2e06091c8b0812102460ff49798ae702f6007c02e88730daa21f43629323110e087cac883f509e236da108c00f068215cc7cc81f70112107c38586df262a05141d39323043e18e20a2c00f1e1d00261a092730ae6007c007820f0c4e0024461812300d6097478784ff03e202d481f81448013003c2b98f9924e600240f581e905f9083e1a0800f2d461c2c0f892f6801300240358385040b003c28741fda7b2162c36f920109fe1de20f2d3d90e323bb433286df0a760bca0f1c6250da903c60788c1720fa106c84140f181e2311c20e907e81e3106407841cd931227445288abd21be2b0a0e5cf61046a3382092c93d16f62df2077c2b300d6003c434800f00d60acc055828d12fa16d40c1817303c902ae0558e8b1cb2090464c40ab8156093412140ab9c9e091464740518b6a1202012d2fb24a644d2007c0ab00a20f1c159806b001e0094004827511de1c74adf8124804b01441e38347004902ae02883c7068e01441e382b300d6223400481cb044a03bc055418f8da24aea095c321239504467ec81110d6a1aac8454111847a4222066c01f00ba078c0824051a7520142055c2111b8101460c780cd00a20444007808d04ae02ac09581cd2ece07f41728e791cf639cc30386b5191a38dc139865901222044a518e750f4e1e743aa87ad0cee0aa422f8469181e518473b41fd9d663ae435a81fc839b369c6cd8da91b4231c46cc8d9f0d6a07320fece5d1d72391c73f8c9d1d320736139809107524dd4a51412b831e014412b8111001e07340fe82e51c9a323473c8e37012204ac38f873304ee39f20fec0cd00a2095c088800f1b4e366c6388d99012204ac38f873304ee36aa095c12b07390736055805104ae0444095800f1cba3acc7238c9d01220e7438f873304ee3af20e5c24b039636b41658e6c83970b341728d9c8157014412b81bb031e0334088812b0226072c0e680ab1c6e39ccb5982731356030450841cd839a0234088812b001e0dea055c111019a063c02881bb0226072ca8581cd0d9e06e409580ab003e003c02e9403070a14bc1d486eb228648d418d851d0776075ca1a817f0b6a22bc3be875f063e468417341cd80a206ec0c780cd02560e741318da11ce60b2c7328113822659fa0e5cd9b109239320c7c89700a207b40ea8388819b0144055800f007e03349c391e7225228dc2b2966a819b0174066874a81a718143f389ee819b033402881fd0c4e00fc05583ad04ea0444095800f0b86034c37e86fb0dde080c0e5818f0a3659e4a6784368397044409580ab001e1b14397872d2ab621641c2844d1ce5063e418817b02f2007c02e886d031e021c0e581cd10ee115422c84f0839b04a47f682f50216216424e9282839705ec0bc8483020653d4170418f8d9e007c02e818f120220848d089510da221dc22a845908b613dcb38833a81a703642e180cd00a207f431380ab003e003c0bc817b01a6072c36288510e5a1cac9c78641081202fa0e5c05101560eb40fe80cd0b86034c06c803f022204ac00f805d10da390418e86fb0dde20c4410842d0aa251ac415845508b213da069c111001e1bf410140cd80a207f4313803f01560eb4088812b003e075c10280d912ea015c0698e45019a170409480990a2e21b4107885103960732107c39d04c640fa102c20f00a2075c31386cf01560eb413a81110256007c007805d10b21d2ca38863d10a221b40bc817b0e2a163c41280fd04ce25420fec05103fa075413a81110256003c102837b073908160958205001e559488e41fd80a209d40fe805103da0e26088812b001e4ea412b8337070a0e5c7498e511c7638a474a8391182507f6095800f03fa08161c283971cca3a641668e7283fb0cdc24441098b825412028c051066e1bf4084812b23ce15220e6c1cd072e11f49cc93dc80a304249d4808d022204ac055801f001e07f4102805100720e2437d912904d21bfc1d1946b0762140c88083928763003c05581112752042410280390712023413483a30df6144a1d1c20503fa014400f84a707264e4c439822287271b44369887704320cea1c4c35f23ce4df49c3434b84461a8c2884267831e468448041098696099c08483370d3a31fa1bdc73305c3216417a410985c2042446088730c190d2e9d4808d022209a2133c2670ffd0b863ff81090227044ca1a42d99fa60f4a16ad27504450b2608d80c113b224e2107c12b05e9044609593a905aa044412e800f00ba27140ed81dd02f616d42d981090ffe59fc37d8d590c4a4b94b6181bd07123a42088c11102564ea412e8253011a003c02e8eaf1c86326470e8e2d0122182c019862f25121e2c3c886790f3a1fc445e87db1a8e3adc49f82c91d4e3a5414082d90c96070c10784d506f504469d483b705aa16d40bd83932752097402e811109f607cc0de8e771c360b846d241118256017416a85b30b6a05ec9d483930b0e161412e808d001e)) (q (ReplayFast.packedGroup 6 0x69c2fb86c90446007415f96c90e7a474c0ce41a7817e095c035800f0582280413083090e7a069a0a2c00f017e095c187957d00d606cc0de8591028906f6abe82d91fba168438c92748367003c8f3958306061b2c1e785a0834f098c4cd41a5801e1ef489387b8833b02fc12b806b001e0e74131899b224e57120bcd0cd0a86058e0b785c502f64e4c7ee40bfa28e02fa0a2c00f179e26341768b3a824f00340b140bf817e08849d481272b7e086c46b809b078a087c2da9323090a14dc0a2834f02fd05162f383e708620512093c1272b7e086c2fb9274824f02fc1e285eb06bd02fe8a388eb111902be32b800f017e15bc384975d00d6254c05740bf82f605e40938087017d049e0ce8873001e5d740049261272605ec0bc856f011a01ac00f81a50446049c44281b3271e0eb409486c5021649640d383b9119e17149d141a7847e02be1cb80ae824f0edc09341a58a96227c312877c833b05ec0bc856f082a0234035801f001e140c04e89b907da15d4838833b0a3610243be8441017e036407d8e5f1d76327c86d8ea2829f003c5b7967f1f7d02fe0bf800900d6003c5ac814f2bc2027436f80be829f002402e800f16b205fc046801f0ade01dc0a7841f0e221c2480e81e103da2214abe85a10d8a55dc3358223272648041c9851b08124e9c9ff9559116d053e007806b2eba479c36f814f03da1bcc4a989d6829f01ac36f809d0dba003c385938f0c35049e0bf808d001e0174093814f066e5d74441870a829f00240bf806b013a4e4c046801f001e01741cc80af0b560674020854d0efa1e6a093c06b076e003c5ac825304ba023436f8225029e244412281bf0be21b6419b80af024e1b540f2414f80d609741db86df044a094c046800f00ba17a430192012f0a08f40a78535034a069c31292e503790896007859f044a1cf20a7c6df001e480430185e500d62d64046814f27b23bb405781e51e0614ec941862527be4b340de423d801e0cdc30d414f86c6002436f800f240205fc93085e92f0a180c2f2806b16b202341cb81d104964c0411e859b029e15bc83882670c4a4ef411f4267a4b21cfc38993bc829f05fc046806b001e01741aa81bd2c7a12141a784b3029e0a5479286a71e4d06f6007805d110213ec0de424b82fe1b7c00792010c06179402e87370e2a4a0c2d094f5094612642fe9725008206f60de84651f4a3c7c4718d26848b01ac12e83b7001208940bf800f16b20b44129808d122206fc2f886d903b60cdc1cb81270daa1c24370853d0d3208fa112c00f02f205bc0b883970f720c0c46041bf803e214400788a700ba05fc2ba87152506168419d84a3093226e4b929391037a11947d281bf1e3d049e0b783b704a6097400f800f0a0616cc2b2920127a615d420f898521de049c32783c30449049e093811f0b66003c9008565011a007c02e87091372146c19d96bf274e1e54710893b08ca3e940dfcd271e26238a057c00f070a3a6a02dc24b064e01ac02d81d5015e06fc1cb801f001e26e42d986df2402140c0b785750676095c2b287090d9e023402e93d3130a146c87796bf274e13cc49d8ff1182e426c7a790a500ce42a202dc5b3001e1b7c90089b9011a007c44281ff00b605d6431926e80b707fc04688850b66003c36f92010aca1c24035801f00ba140c3a088a7260206fc1cb805b0c7e2a4c09d93f727a6146c3ca877d2c7a11940ba8946837f01ac0ddc945072d02be12e81ef03da075412b808d00d6007c00780af00260e14848908d1fc23d2c62786b504f23612057c25d03de06e40f6800f0376075412b808d00d602bc49a8915212242347f086b504f2246a057c24b001e007c37485c30b660234035805d0a0631141c2816f0aea159436f81fd015e091409d93d30a361e543be963d037d092e035809c848f003c740409d813a0e642b2800f015902762b2800f015a16cc2b2800f1372023400f805d05820654848908d203e091c35986b5210e3f8412e8f11013a571416b811f024e42540f983b70a361e52123c00900ba0d5457f844d1346298c1168f91053e2a5a0cac195048e51f45324247832a294c5058a46832b00241bc819515860df4508419580ba28fc1948371032902a62e280a8848b18ec4124243ad723ff435386b51ffd08f63768d2a844f0c0c113422f8fe608ba112c65303ea227c3864165873a059418d421182fa56ac0c1420f8c3e057a0b2c6c72ab65ac20b1c8732bf9057e3318654822b097427a40cd801e3aea04ec00f0f1d026669786b51a5500d684f86b5213900262b9800f06820264004870b247e05940f88fbe801302641a0815f001e002444c8099068215cc19a870116dd002604c8083068215cc8ce800f00d600d40f88597248e1b7c1cd8008806b00d404e83410132003c3638b6e806b01ac1a085730132467400781f7083e491c36f96b100690276046809925fa007c03e83bb001e1d241a08573013a0454013826904320cec43886d3248e144a04ec099068215cc0b140998682007c007817b023a0484091897901320274ba492f7132648fcb8183fd001e0174439887d264603343ad409d8132007c1a08979024604740bc817b001e15cc02e80830112083ca31870d2cf2165c329967d2cfe21cc36a887d0d8a22149918ddd013a06f42d089e107dd083e36e86e305861b742a385410112) (q (ReplayFast.packedGroup 6 0x274367800f006a0454046800f1d76327c72f8e310257196406e9139289d00d6046800f006a097409d812b193d04ee04e800f20ae0b941668e0b205e479c0878a3706224394b6e90910e7a098a01ac09d0d9e00d2095c091001e04aca5187a50ed2037472f412b801e397c04e800f04e604ac6ac8e9a8257003c590409d8002002400793a9011a027412e8c211c923aec64f8e5f01ba1d8c3ce89ef03aa38c208dc0dd0d6a205206ec09107c9034e6758ffd1fc2024414094a2818301240e08e9f04e23fda04ed3a9011a1b3c004800f0f7a388472482cf1d76479c64f8305060638c43308e9a80b7016c22f82f1013a000a05fc001001e30f41658c38815f003c82482cb204102a60079053059640aa04ed5c31d3d0176302865904e218bcb6d87db2b71004e004800f05f10006000800f193d000600480010026023413481f30002003c02e861a811702bc1a7405d80ba1b1c0009583001e512a02ec00900260234000826903e6000401ac00f09e9004e00780010012073a000c009001e39240f4800f1cbe07a40f6801303e2003c115808d017e022c0df8001006a1ad404680cc806b09c4115808d0122003c02e90b10cb227bc35b82a50f3a429406c80dd1b22128427c9123086600d2000c27104560234048800f06520a8c04e90b113de1e843d287510ed2070400080a6813b1ad475d408b817e09c4115808d012207a40f6801303e2003c02e808b216209ec3178d9501a6084c87a85df216e027422f80a908ca03dc25084f3082a192440487db0cf21ecc06040d38f421e743a887ad0183070c19482a6813b0304153809d0f6103061948f752b7102a6046806b001e017422f913728c2021c04490a913460cbc421408b817e09c411581e903da004c0eb81f1001e022c4f787a10f4e1e743a887550f5a0a9c19481c30bba02a4a2e40bf83ae003c71840a98cb208e422f8469226e518420a90a51e9e54647f8408b83e2003c0eb808b1fce42740698f4c813b2034adc408b847219643078816802700240078fcb1f0e08ac046826903e2414c82b86050d6a19640eb8f430c5e54643a7841508be44dc7cf4009813a030402e80a90026279c4dd89c706520a7c004896a802702a404e808b001e017493980131ad2297c54893e106ca3b9a009c09d02560cbc054808b24e6046c05f8257003e0d542ae8233028a004c8668179027606920a2c32f02b504ae04e80a9011649cc08d80bf04a6003c4bf898306ca57e47f0411b80ba0562054c09d0182022c007805d06aa046c0548aff13d22a5493981410342268ca3b832f2aae2efc58140a98152027404580bf04a6030400789b30642568208dc09d018202fc046806b003e01741aa85a3023604e40a0896b13ce27a42ae832f0b4e169411989dd13ca243423f95ed07ea04aa08dc5a3013a030404580bf011a007c007805d0152279c4e389e90b4e16944ee89e50a06046c4f685c32aae1bac39e859f0e324b341f98175037a0c9208dc5770af202fc0468253040e003c1aa836b1fc242441a986ab0f7e20ccba6409d817e01ac04e811b14a20514045800f066e02b4385956510e61b1c16a4145817e01ac08d809d14a2095c00783370ca6053c521861a8153022cb6e409d811602fc035800f028a02740548163032a3a6a054c0bf04a601ac00780a902f6098c7f040a98b66140c05f825700d6003cabe80a9152640ec131886d0f2e57120bdc0bf011a01ac007918504c6424c8488d830d5609fc51141458b66051404580bf011a01ac00f800f00ba4f6436f8eed03fa166c2cf87192402218c0bf80af0a362a7414884f11d59058e2d985030b8a05bc3f7817e8237046c0a2c0bf00d624e208dc2f1011602fc035800f023640145398ac327c2046c0a380bf00d6051455f808d04a6003c15b8fbb205e1adc3f041458236051405f806b157105162d98503028e0bc4045801f001e15940a285c303fa4f6436f8eed0da61b442cf817f28ee1a8c43180152c7e3c0c9cc414586560bc404580bf011a094c035800f013a08b40ca8fe121224104355909303f251dc62280fd1269046e00480bf00d62622045c0bf00d600240bd8989017e01ac045817b1572022c00480bf00d605140bd89390aba29441958257001e0d542d2811b0592274453982b72d560bbc0b186cf1bea208c0ce8de682f70d8c0458009028a05ec4e6897f06aa0cbc8e68a5c82f702fc0358363011600240a2817b040e01741aa8329031e06cc54482b7069a1efc51a87c92bb106ce1b18009031e27dc1aa8492831f0ca41b18355239a0d8c045818f001226720c7c32906aa0a7c8e68a8c82f701741aa8aff14c6268c2268abf053e1e1a0a2c08b017e095c0078145031e21cc0bd814f16de17a416a417b817e095c0a2800f06061ee20a2c337017e095c007861b02f644a40a2418f801e089c7df408b817e01ac0c7809d031e02fc03594892afa16cc2818253003e003ca1881b302de47747ee8ef1002a003410c80970e6a4be42b2920103761c44428805b0116078420488b6837f090c85990b10d563fda0d9c0bf00d6003c1cb818f0aca02b20c7c0bf00d616cc281801f001e0b44900818f28621cec3278850831f02fc03594892afa140c1cc839d02de1fbc778818f2aed05160d3800f017e095c18781450e4606f20d3c09b0af50676007858b02f6) (ReplayFast.packedGroup 6 0x2ae21a7c06b14a1083e237820e826715cc099434da75a273a107c0491195049e09380cd041e099a093c8c3190e0d3409385b11255049e4618c87069a049c469434d8e5209d200ac01f002a00349c9824a868f01ac1cb433d876e09d219ac58b0b3e060a195c11701310c862278a7885d71a94175930e863f2c8c0e3400180022b1218ec0012b3d05de0008176845f000411740ab800202aa108c0010421059e0008166830f00040c3431780021d1a092c001024909960008264861f000449843058002263a181c00116210bf6000970685f300043ba429380020a4a17ac00112c50bce00088e6851b0004146420b8002082a177c001134d0bb600085ca85cf00044b342e580024f5a171c0010a7101b6000806c85c30004bbf42bb80020aea16cc00120250b5e00086bc85ab00049df42d1800220d20b4c00102d1008e0008022859b00042c142cb8002519a164c00108950b060008904856f000447e40b1800202c2159c0011ac50aae00095e685530004aed40e180020382153c0011a7d0a9600088b2852b000430a427f8002343a13dc0011bed09e60008e3484ef00044704275800221ea139c0010a0909be00090d284db0004bc1426980025a42133c00104dd098e00083a484c300049bc425d8002508a12bc00110d5094e0009168849700043004247800232f2122c0011a19090e000905e847f0004683423d80023d1211dc0011a1108e60008d768467000482e422d800241ba113c0011f1508960008fcc84430004742421f800241aa10dc0011e8d08360008d78840f0004836420580023f520fec00120f107960008d1083c300046be41cf80023bf20e3c00104d906f60008e82837700045a841838002060a0c0c001030106ce0008c3e835700047e841a580023cba0d0c0011a1506760008bdc832b000464741938002310a0c8c0011aa9063e0008e4e82ff0004608417d800240da0bdc0011ce105e60008cdc82eb00046184163800235ea0adc00118c905660008f9282ab00046ad414f80023d6a0a4c001185105160008bf48277000481a412b800241da077c35b152101ae077813b12fa01ac09580010e8a055209dc13b00021c84035413b800214e400f806b0d02234c2f385e9113904ae000977f0325046e12690a8822b30b47d1411393962bfa06ec4550f69034e0008e86819b000443740c180023a3205fc00110d102be0008192813b0cb48c84099800205f2049c34505ee071a046c0011c4d022e0008e8e80d310541a7406780023a2a02ec0011241016e000941100020e2c11d8241195900d600f833a80630004744401380020e82007c0012ee9002626984d115fd0006000833d0012004c0004009868e00060078c9f275200c400080350012003c7608e490116024432c84b71d4500c644b80cc80030004004800f27520234034825d015e02640188c571f563ff47a980dd04e201243b387630ea21e743e281c480630264057803500ba4ea4034809304ba02341938009001e07bc02d80310056019c7b481911e6e02fc89540678012003c07380671e5a3d447a680912679019e0468009001e02747d080671f4d02760158271013900c604680010012003c6178c03186e30941b0827100625c5a02dc1ef0372024c313825d00020024007805b185e300c61b8c2518aa196413880310c0a1ad4b8b951908be0fea02dc25d001e016c72f40bf801e00247b4808d0ece1d8c3a8879d0182034c69b82b726b23eea02dc1ef0012003c02d8f5102563e9a02dc0e70126002400786050d6a016c79680dd0ed61d5486c405b805607bc0dc825d0002321420a913700b64c5204cc0af275201a412e808d00ba0c9c01a80010012003c5f48cd71a5e33ac660865903de026469586050c5e019ca8c874f22a6347a057c05d03aa01a2054c41b1f4d027604894a32e2e1e940c8876901b9024e12e808d000200240078fad18b234c480090b901ba1d8c3ce89ef03aa3d52034d3a9011a017401a8001001e3b0475d8c211c421ee430896b102260bc418286191c62499c75a405da752003ca25808d048e00d4004800f04ba017403481ab015e045405f809305963de406e87630f3a27bc0ec8f3c812702fc12e808d0012003c6e781d9013901a601a824700ba01a430e811280d3097404680010012003c7d68c59200234c485c80dd0ec61e744f781d91ea9017612e808d0002002400780691c1a3eb462c90011a6242d485c82cb0122037435a90330ec601743ce8f5529463564139909480d3003c03489f31c7a5ac2034c25d011a002400781ab015202bc08a86b5017e039c034820507520aac3d7876501ba0832034c0bf01520234057825d022a1ad4004800f02360b2c6e78b3b012601a4699411b817e02a404680af04ba045435a8009001e3de45d2809300d235ca05fc001001e02fc60140698152097408a808d015e18140738068822b003c6ec82cb1f7502be00785ce80d302a412e8009001e02bc1658dcf00d23762057c0a904ba00240078f791f7601a632c8069023502a600780a91c0d01a6048802b014e1dac3aa87670eba196412e808d001e117c2378469015e01a40df8674815f0974000820280d3003c4ca81b9062e0c6408a8149015e01a420a9296822b3804702929722ae4bea01ad3a90012003c7248001001e00d4610409d9bb2382c0958dc2806b))))) (q (q (q (ReplayFast.packedGroup 6 0x10420bcc57310f2560443041638ae204ca0adc3c306aa497c1a74159a842022a078c0f106650496092840c82ab23140e34125969a20e420f40f98efa04ca055c1c100cd02360bb83c680cb21441d4404b83720842023c1ad0b6a0b8c17c403185961202017c56522e621da009d3170305003e00787f30025003e0ca800f04d900ae06c83708027004c007c00f0156049401581eb000100ae25980ab051e06d401586710062093c3d4881d02fe065c1238049001e08ec01780d901f2056c0d0824502f2106c03287590cf2012c35d4031815605fc0cb802b006207ac00780ab0002011c09280f908d1011e311813306e2036407c84eb0472058c0c8949111ea17e40aa828503c100c60bf802b0c46065c00780db0246011c0d08001006204cc27588f5011a06ac145828302b106ae06d879305dd00c60078030808f2e54015c17f032e003c0d080ab00ce00040458031008e08ec10d821f06e20124015813301b203e42728793069a08e414482071c5e08ca023c13306e2036407c84e5008e3f6c3ec8761035656f40c841ab9fb61f643b09660808f00bc0ad8245048e011c707834d05120794717823e834307ac055419783a602aa0c9c0e301d2056a0a4c193041a038c06d81a0824b0dc405540e1888e04ca055c0ab0fe6033410b80e12962038409987f3032e04940d5820508360522070c21701c213acb504197842e1fcc182830301c25a8459788e508f613b4270865f2292022c1d486f50e063f1c07e8095032e45cc06b42178fe6033464396a10fe60334466831c829306741158148840b08ec115822681c3048c05580e111b602fa0d2c1a50a8907f639683a88383070410286b503f900c60bf8031083608820d5c175042e06aa0d2c0e7032905e611d88d90489053e0d581a5029e0814977817888d3058c20d823887e7161c0c1438d9f8e0ea218dc267221a033207ec0fd12ea048a131c0d907c2098c18d83f3070a3502112c62f2775085e20d822483831aac35381aa800311140008132804b1a240124005871a1f043a881c303821784002821688cf007c1dd44659a82036c6484461883604ca22ec16f072a132496388b90a124d9222dd1d72a450f6e2b983db0aa11166133956d019901de03b813288af097c241444d8df2022a225c3a90115043e1ca85c5021e0b147e990e529f6453496343d782de0f362d9818282472474091895b12521c5c1eb895708961e02091c3d70246249419483cd1202255c48e96ed12aa477c3e791e9219e23ec45f89511292579409943cd824624941eb891d079a20043e8881b12ad0f36b7689550aba433c2e689510b4e25241e69187026622fc4ab43cdadda25542ae83d70246249448e836d022e112c3bd43b3a4424a6a091c3d7123a05dc8d8890d07ae0dcc226890112ae5bb44aa812321f204cc45f88010fa2112c1d94123822e048c4a890cf0b4a155440988010f060b7c1e6444d87ae0cbc19b844b02f5101e2038132869723141a582192075112e1ab8928888315a4099429f865a0a7a1d8c3b1253e0f3a089c113253e28b221bc5c3262e163433d8855051a154221ac59904c10d461948350843b171c10e406b80d65222216c06b0fc105960358164839b01ac0e6442b80d614ba213c06b12a504f6035813c803701ac00d441f80d620fa20cc06b1089104e03587a2816b01ac05a440d80d648721fac06b1b7d0fce035890687df01ac55a43ed80d6524a1f2c06b28a50e16035838487c701ac72b43e180d636ca1edc06b2e150f5e035893487ab01ac55943d380d629aa1e8c06b15590f3e0358a6c879701ac55843c780d62afa1e2c06b15550f0e0358988878301ac4c543bf80d6291a1dcc06b14d10ec60358a6e875b01ac45243a980d61d2a1d3c06b15850e76035839c874b01ac51243a380d628421d0c06b14410e7e03589be873701ac4d6439980d627421cbc06b13a50e4e035839a872301ac513438980d629d21bdc06b14e50bce98b826085c31a1c64f428d8ade5c220c2c503030a44d2007c00f190e060c2cc85930b3e0bca124c06b0491003e2da96a1051a16cc04c800f00261c7446181e903d6079cafe939325ee148a057c0af05c61a042f3885b001d02be009828d05c25194057428d81560b841464085810a04ca199c44502650bee75a8ead082e3a8a044c089026502f617d8581017a0bec3a693470afa1e14296833286cb114498e813286c3191447142cd8c4619fa099cad514fa0d840998392837b23fc94d413386f604cc1c88365128206f41ab8f84837b0dec09995b1072215e42bb8a80826706f44ed801f00ba0dec1c882cd02660cb41c48ad31cd615742e688010fa2477c5144133826626421b5c3571df506f61b58a5500d606241bd836f06d60e5c29981bc87275bb4569439186d629521c5c3732a710e26b76836086d70dac1b0c36115ad0df61b4899e86d70dac8d889db06f6521c53e436b93225b9c09c836b2ec246c44a089db016e28a21b5cad306d62004867899112262b3a1b5c37b23621e244ed951b14f90d861bd8a7d06d61c5c1b0826b13220df42999487248a0e7c4ed436180d614fc035871f06c10df6197837b80d62a8a1bcd2f91052208c064885686e301acaa543618e96022a036c06d21c10d7e0b785c5258e53dc264435b8262157419694aa86ab01ac55e435380d6) (ReplayFast.packedGroup 6 0x50dc4e19343142d09f62ad86a507be1b3c211864304f90fc62e383f106f50b4e4c185c705a60dea1fcc3f900da0a8c04643f980da0a644e489aa87ef009c4159572878f0f1c195872487e304c452543ef811a5bb41b783bd80da04941ce86a11d2e2a1c346868f14290dbe2d7856b0502175a175c08306f609ac169c13121c2292a117c2390aa1003e124800e82630dbc1788131045e02648f38117003e08a45488329151a204c16983411cc104c61b782eb066204c44e342eb877a01741b78a91026a08bc5468a7f05d60224ba443bd845e5c64098c131065248ba117c3ef045e0cc41b7c3bd130508be1f7801f06de08a4548822f1522595c4c1422f845e257a1b7ca91138e0dbc0368f850af222d21f7c329151a2a448ae91cc87d70cdc2b98083263d0cb601c806f004d04be196812f245d0fa620384ae87cf0cb41e3836f077a0cac2d783e721c605ac45543e78aa6157c1edc21f0bad0ef61178a90853f0dc434485d7090a1204220867d00820cf2117c3bd053e0f1c0bb822e87b3018400743c7811a271a1dec06d09b60a8cb1681bc876f140c017433f844208761138407026501b610e806d07520cfc1e3406d878e01b40c483b7077a0cfe19f808a876f0edc03643d19052231a1dbc9a3043a2bfc1db80992362017408b8a630e4e2b8a1dbc08d00d90206040888e80db01b41e343a1880e12aa036ca9513d201b47798a4081b30364bb6438381b2551a1bbc0d92be50d6606c83588247036427b40cf81b2033a068c0d901a10416082812281ff03fc09141038206048a168c2d102450b361668122810f021c091407180e2048a042c08502450dc6276812286b71384091428189ce048a07dc0fb024501ee03d8122846f0edc091406f80de048a062c0c5024503d607a8122811b0234091406b80d60f6a002c2810009024e11b80928413164c10442e197f20cca14bc2e1011508be1b7835a841708bc10540cb852e032a06ec5b501b9006e00d812486b3105427c434d882a0fda19ec41507f90c7e20a83f882671124099431d888604ca187c4dd02650c1e2188132860710cc09942f987ce04ca177c3eb02650b462758132859b139409942c9885204ca147c4250265021e043813281030204099428b87d204ca144c3f102650a0e326813284ff1944099426d887204ca127c43f0265091e2178132848b10f4099407180e204ca03ac075026501fe03f81328477158c0994239881604ca115c4090265089e2b78132842f0e0c342420da8e24a0a0aec807059101b60ae8a6313d2048c476820d0b6a01b4115420d93d2089cb768aff02462b8c10689a32a461fd406a91e51529057611396ed13d20dbc57f815d134605dc1ad415d93d223b457f812302ba0b440458af9254a085a115d28f1345089e10e822684530b44091422787522bfc4f483c716060ddc2958227134608a428585a50aaa4d4c531905b25b21b3c4098177022e09fc1da4229844e245c531928d1529089e94783c682c3058462942218cae04ca10fc13309de048a041c083024502f634980bc8437403418f417b89d204ca0aec15d15fe05ec1de832914c604e410d97610245086e1948a63122629041b9829715f215542d292a52de505ee10d8339152a0d5c0bd421b877a298c09885571529083636f820c842f04c41b7855502ee52aa106c01f05a20cac57c8813261e1b3c103d6e90265081668d964b1b0507860f08bdf01be2fda0f0c0e301d2319a0eacd7f1a2a036c62441c18382396a080d32f0202048a0e5c275053a03f20e0cc1d01ce326a0dbc309060d06ae01380dd07761a0a0d0c30f039609041148ccc833f302c99080e9191105d66168417083a30aa0b3c46518250586852841b2135055606d81b6829f0d64007414b9a3a2f8469080f7888a118202fc05f2bee1c3a063d26f04e9030e2718132815f482c96792d1029502ae2158124811b017407b8155011a557405783b6811b026407b808d118a0bb2046c0f702aa05bc0c185b300ba02340e08873207502360aa81ad013200fc061836301ee0684432816f030616cc02e92fb018e02cc8d888ab01b2023419381ef03aa07b408284b309e210542b79071088e38bc200814f02c205dc1d981e1092a02aa0b0c5b7078e0f2c1a783c306a60f141d28691149a157409784fd107a4f520a7caff06aa05dcaef80ab815605d45ca814e811b055404c816f030616cc0d688652cc600fc06180f70342031c05991b1022e168c455805d02c2109c385916b1c5e12d4278813325f6023457f8167091e3aa482586af1f85059e27883ef02ce4262046cfef011a17243fa87df033e28e49878a2a833f0a6445d83ca82ab03dc02e81550582017407b83b702ab5a840aa40f782de026402e85c52e26067cb5080f707b2071a07bc0f70356067c874854f0a7a026446181eb03ce1c3a0cfc0f7076e06aa0b3caff07a21a441d040f7834205bc0cf90e90a9a0b2c258873301ee08140d08099035a00fc0b385ef04a108160b781a1033e0b2c874854d09621ccc0c185b300ba1a5c04c853d2e264dc40e39393044507864d183b315fd03de16590e90a9a12ac07b80fc838321cc166833c82c307c432b8160834306840638412835705bc455805d29e106860b788ab07521a8446a8ebe832f0c6c07e40f782de060c2d98099007203dc2fe41918aca)) (q (ReplayFast.packedGroup 6 0x70c00382f121ce04bc60a81510d821b1c4028613183d05460bf90bf05ba3002097c47924fd001607e84a12232197489f903f0e3e0d1417b8004821f306c13a8c0b011e03f40878acb03821aac036410f9836302c60c86b500d9040e60c8c0b02fe2f4c120808f04b2302461080fd00da1abc0e0911901db03dc81f40a7a76e033a047c0d3025e043c07681048067034c0198e5f011e03ac64f408f80662d640458099066a0b2c0118105020600e4026808705ea0eec77882d305f607c40fc8e2105b63a02019c1510066023c07f9465052e08da047c1511d76022c0478c9e806705440458c9f00663aec047c24d046d00ce64f80f51a96023c0f48e2102b200cc12a80a71c921d8c0ee87f11c61054603680d302a23aec3598eb5193e03a40fb8c2082a3034c269815104be095464f8e211c9203a4019915918421d9c0fb878d25123ad20a8c5db0116034c03684db01dd0536043810481a73ab40498e1b01a60ba416d8eab0dfa39da07bc3450029024e0a68e3f01a6024c11a8c94812705440f4815104be3a9c0a68e3f01a6305c0a98e7702ca3a9407b80251d5a074c0368e2b0d4e012475480932c1e0ea20b2c1eb02a1054e0f3815081ef3a9460b80f71d3905460a880d303da39dc16f82dd058e3aac6d291291cd10536069806d029a386c756815305d21bf4755415380da053470d815301a505360b2825104b239540a88ea703e205320b2c2d7172a3a9a0a9c2db1ced05469908104829b1adc51d41398b5e11042eb412f97a6302cad78104821f067c08240b584e60052057c407059a0c7200ac37b002a02bc5488139016a0fe41e340b582720cbc00a808d138e04b40578a91016a157c20294aa816b005405a8a91016f16bc15c40b58442089c08780b70d9e0d7400a808d016a04e41df857f136d043e00a8087001e08dc110808d02720fc419b82030392043c4e18a17079e04b42ae832f024f0dcca558119853201b2087c01f04ad02ee3719173028502de8d08138815f0fbc00ac0af02a60cdc05b83b90b6a04640b79265002a043c1c4401580da02dc08c83a3053602bc1dc816f24ca045c2da8139002a2a4486487fb103e1fe426d868f01761aec1e9867108a249741488151061d046605780b7077216d41d6813900da005454890c90ff2482c3fa80d509b6054c19b86e3073e0b641308099025a05ac08b87fd031a08840978363228621da05bc13900da005454890c90ff2482c05b8099022e53744e340b7816e05bc93281530b6a01b415180151522136c19b8139021e0cbca2383b2821f05bc264810f25a502de0578a7e802b01b419c80af14fe054c0a696ed066e1b8c03681390042005403184d9024a0e741de81651ca2137c0ee8c48802b02dc0108015023205340a996ed066e0a8200ac14d02a60cdc03680b7015e0ee40c48127098e136400a83d2824f05340c480b7015e0ee401096ed02a60cdc09382a1877a00560bd8021003e15acb7685af0b7e1b8c09c814708a2400c20384810cfa4414099839d05de0be4b3e9173054a00541fb4127827200841cf96ed071201b40318126831302bc1dc8021073e15ac09c864304421be421085d507a505360a9856b2dda0cdc371806d02721c3c110806309b2008408c8389073e049eba983a282330884010813900c60cbc08c85bb138d02de0a983370dc604e403682a1029a2a4486488010ee6049c0c480b7075202b438682212bde093422640b7827201b40a68a91024e0ab405b8152855b0a84158934f049a0f620c4c127027201b40a68a91219220043b982a1044e0624af7824d0895049e0578a7f027201b40a68a9121921fec40f88010ee6136c2ae82a102a60cdc35f86bb0c861a2c09383a9153202b495f868d044e2a14031924108a254c2093c14d00da0a8409c8a9109b6157435f8643015e29fc0a98337031244740158126831304e4036814d15224324400877302a6089c0319241016f286405980b70992271a0a6c37b015e046453f8249029a01b42b595e90f8e1eecae98a84829b0ab401089c6815f0dec0578227044205340a98337015a089c88e86cf00da2a441d486e302721574a9387f50fbe0354268822708be2864943838b06422a344e38a8506be050420389fe82a702d4525414d80da134c057822102322864010806d2dda089c4e383bd2ea6030c20384008263045ca6340af815e0464266813900c60dec0108a1918f2271a057c37b099a04e4031855f1522549c3fc813107be2a342d98565065e02ba098c13906f60cbc2d44119adda2a6205ac0b5138e0dec09896ed00da04e404682a315324a4408c815301862a12097c227079e171c09c929b0ff2482c2ae83b1029a204c1ee80610d9e470c07040b5816a04c41bd40b5831201b417881390b5e5bb405a812f06de0ae4948837107ce0e241e99439077104be09c812f06f51006030813287b71bac2e1890886730a6c15183a2863f11441d042d3807a0c7a15cc44107b509f610f86888273260c09c826b152104e61f8898305a6007c2b9813906721b8c13e85c502de4be419882b5009a0ae408e89af1146022442983f30aa109f64c1827d05a50bae00f82ba84fb007c03082eb00e6022403e967709ae0eec400877304fa0ff41bd82eb13824d0c50943fd80e60aea13ec2eb2cee20043b987f90fba135c13e837b05d6) (ReplayFast.packedGroup 6 0x39c04c4025801200940e38261034e0302012c561225a0104281800907f6071cb7685e70b5e16fcac287c2802f025c02680d0801318a4021804707f6002412f8017060e50bc0474017804a002412f80470a0206b40218629115e4bec00b83fb0476554ca26923308ea197c0428093047201dc0a184b102020b0c091808d002a0d1c01340938776027a042c23b2466197ca26955304ae08ec11c807700aa04cc0c19785002a164c0b792ad07c2009e1c69408804b011c97d862900860fec13e80210012097c0d68257004a01dc061948501f900263148043008e0fec97d800904fa002411b8275010a06b40218629115e011c97d801707f608ec0c28093053a031411c805500ae4b1413a8097011a080c03680270306040c2e181a706160c92049c085001208dc07e405f8b860d1ca18814307b64b2c428910e804f01b41d4805e801302140d680430c5222bc02392fb002e0fec11d8185012609440f581d3023e05240049509080e009c0a195f7115a0442004c06d035a048c0048133012a305c11c83bb041a02d20a4c14905ca52120a4c0170476170420388b9026624fc24d8257066a19bc076411f808e010c31488af035a4bec1fd8085012607ac00b82d90291005e00b811f04950526010823b004e08e409980c3290a04fe0a18111868e0e140b34093800a021602392fb0c52010c1fd81ad00ee095a023c0470131017e35081be808f01b402380170c52010c4578085030a498428d851505f2094c02e83350596164c049847900be08dc14f806f04ea03f4155917301560f841c6859480bf005c1298593066a01740d68111000a09440f381eb03a6017c49f91732d06227a088c05d035a07a40eb81ed009a082413a8a370222574c131411186b20aacaa44093810a010c023801704a6498417c806d262e097c08784d90125043e0378104816b05540884085810a18a4021810f035a0bf497d833d0576022457381e7000902160218629035a08a411b92fb067a0212032d485016900fe01c8208800300040d88021219a04fc0a0810b1e060a7454994772076095c834803f10e60e3416740358292022a000c0150042054c0a890cd0282153429e808d003e41a4877888f008200fc01c81c7006a0384000805d06ed00d600f861700ca19743198ec3006a1be436640658c2e193c032838c82a743340a09069281200520a8d0cd027e042c939816f011a3c0c068800d04a5052610283431ae633d406d8c38825f04bc00a414585360a8c1d240bf982e052405f8345188104de0d6810d038d03c618b82930d5a0972000c33301e200041a2834302ea3dc2048c091066504be650834506863de2004c06d0012131c1c0402f803e140c36f802e814f029c00041119b16361c3538d88821f058c2b3833c82070d1c1c286a3022103ae115828301c103a6250835881c7175c06984d90881021604280e281cb04dc11740e385a2041206fc06d09b2134c071810301d2039406f80eb0d521ab40878d2903ee3392087c12f19c609b413f81f119be03340878ca2825f00ac0ee825503ee32fc667863128f103ae06f80e503ca339c0f481f319660b6c68040e9896601b4071810309a603a463780eb1ade00ac0f481f71aa2363c359860b1b26238c12a83c881d301b407181030d621aa435680e91b1a07dc6b640e980da1ab435884b309b2038c08184d301d235ac13681f104fe359c0668d4d021f057c01b40e980da00ac0ee81e904aa07dc1e48d4f18d605146ab40e380da12cc0c980e901c60af462f802b0d521ab46368c6b04be07d462e82db18c5040e036810f025e1aa4356810301be0ebc5f28be30056097c0fa8bd505b62f6a081c06d0d5a1aa45f584d317e62f445fe8bfb0056095412f81df02062fb45f78145850a08c208ac4d907d2136c2638a2f022a0052097cbe701be2ffa08ac4c709b20fa426d83cb06ce02fc57792992dda0e72087c19d01be0512081cbd701be2fc207bc26b01321a24073c041042102fe0f081d480d709ac05a83a90dbe01ac3a140b581560f8c10240a7866603c426c80f7022902561158132812313640b04005812a07040488197000a01b450f80b5172a029c0738103032902d60028095038201b405f8b45168e065c42c810f143e02d404780fd04421bd41bb9173008d043e03680950382065c0028a1f034a040c5ca8859017e07bc37c810f1cb9040e04a81c10122065c00280a701ce040c0f786f9181e0b7c64e410f85be303a067d173019d02fe07386ab1931029e05f80a6818f12541e140b58122287c38187070405029e7198e251aea322204ac091032e023c07e8023018e188c42681b904b2287c88c903f021e089c88c80b5002a02540dd834516850256250812f012a007405340959fa60b1401386cb012a11cca26412f9fa6005c02c8055057e06dcac6410f81fa188c32e84a100460e0c1ac85bf0ba6011c21a80ed913e45ca063c0fd28ee09d2048c08f01fa024425091ff018d024607e8057032e011c0cb81d9000a0704048806d020603f4b01818f1c6603b408782d50029043e02b83112ad60742081c0e70d5e325a048c19703b2001e42c806c800b03f40028c0b02fe2f4c12082c0800b043c0818bd3181605fc120810f04b2302404881a90372023c0f781d9181e301c1d58271143e00140e086310cb64bc43d08751038a))) (q (q (ReplayFast.packedGroup 6 0x54046814f074a0e6405c83ca8087000c00682690cf619f413081710b26166419a80990b6a08dc132802305c60eec037804280ab280c4f3404d802a01940638357133e0d52021c0fd032203b200ec08f003900f613a87e9001d00c600484568027016c5ca81a0801f04fc24140038b6a004c02f800303d600c401e806d002a08dc0fb815f04ba053c25f84d507960dbc1aa40038596000c2da8481001e0132001c00300be01b42da81e904c20b2c0b984812ad203c402640318b6a1884018403d8b6a00f41458030807b0bcc2da803105f20bbc001805f011a16d419a8261009a02ac2cc859302e204340d5828d00ee08e407f869522e60f8410540038b6a000c13082cb262e120432e862105de0a3401e80ff063e01c49bd82f4807b1664a38804308cd000e02f85b50006114492e865d11be08da001c5b526f60abc34f803d000618cc80692e7067500f62da826101320b2c98b884d053d000e035800326f60abc3508731007a51c40468261013203fc0b993170082035c02c80550cba250c19e403d807a098404c833d0a2a0822001d37b000601e603782f4800701ac157806d08be022c03c8c53214a349c3228003109a046a001c009000651a478f407980da12fc26a8aee80d716d40184065ae320e6202fc023020a043c17a404d8b6a002419a82610b32164c11b8264808700640764035801a16d407b40278b6a19ec1c740259062036200ecd1b2126313c7a58f1125da3e6a006c01d004a00340bd80c3043e0a3c181802101325214097952e803b0094006821f00da030c1838009004200742609485062500762d782a9038d0036004802506060a3c18380b5018a003417c85b30a06071c091801d040204041e685c10b3a167c33484b0803b009400680c5060e16cc19b82e500da00240e385b3066a0aa41a3838501810036012801d001a0c3c088400d804a02d4064800d003a010c1478303024652141778477004e1644a38806b0421009e00e80b5024611dc01280c5019200340048043038e0c0c0c1859f0cd2009c032401d804a0a2c2f38009018a071c05a8123006a170400e950b229e1f0a00ec009018a179c0e3903b0bd2009414580b502460024062800d0192560c00e4035804a0a2c05a8123001203140e3800d01920c1c1478303048e161c2c48099006a12c479a804d02ce0d741c2404d8012032405a8025060e0a3c1818247028100d6012828b016a048c2e0800d01920c1c18182470012025ca92805722e6080403c803480870c0c2c3809f061e009ca428092801b04a4006850703c5003600480c50c4a071c06480b5004a0c0c25983dd03c617c436286c3008640ec111800d02e60ffc18792650e2a045c055874302260132021c0ad0192189400480c500861ccc0e38025060e0a3c1a392cb00be088c094c5f703c5017e0d88025060e0a3c1818247001a025c10c88af00be141c19d4043801203140e381b10c4a02d40128307051e0c0c1238043001a025c457809300bd02b60648025060e091c1c983a9015900d601a8025019202d4a42830f018a00240e380972a4a002ca4583fe806b02d40128009006a048c23b82cf004f0ea436f8207004d00d605a80c9018a0094004801d802a0c3c183828f0606091c0e3957d09621a8c006801d07fe3cd40a080350e62081c0948098828317041f083470e664f0c049849d0616256209fc00904cd032605a80c900ba048a064c025061e0324088411f9aa6308c06d8cb6819305bc01285ed051203242a185091172066a064c11f004a0a2431285ed0bd20c0c0b78307051e091c00480c9027e3cd40c58141003a0b0c1674141915a1ce40d1413f801200941238303051e0c1c08f8625051203242f6816f0fca10ea064c5ed0bd222e406488ad027e1ef485f82ce827f05041008319062a04fa0a0c309061a04fe0009284823f00941878307051e091c00481110bd217b43128289023e171437181410aa227fc2c3845d0751047e2e2811f06f2052413c86f7027e15420a4c5092cba04a417f413f82de4f1c0c0411f8b8a161c1d486df115a1544387801d278e0b0c12d4111a7220262073c35506a610b41a740c588f20314073811f02de170423c86210a0616cc8a540e7822211e4310809f01ce009406285c1016a0c1c181824700120264a97851902020b64a9291730dee0802088c025018a11e4310828f022104be00f813f04ad039e0738479023f54bc04c40e7804a031423c8621051e039c088c67f0cba5aea081cc9f1842036c6a540e781ce009406280b504aa140c181808b0b8211e4183828f048e0024916810104020f5c1e68173011e05c4a92812f22e61b240db82c28203015c0d7825681cf11e4310800908b1031605a8479024503061c6908d21261a9c84840b5804a0b341818009011a02d411b80cd28de03f205ac025060e0c0c004823703fd027e2819391229d0096012823700120adc13380cd0c42198c1fd800d0445023e2cf816f07c50096012835906ee11e423b805d011d024e5948b0901b62cc2047c08f024a0e741d48e9a811f00240e381b10b820264020808f067a0b6412b82ab005e5522047c5e705b2088a012c0250c4211e41fd8187069902166958d9101b63152012c02500d20262026cc4d1a32036c6c040258b5e09ac0128026808706c4351852104460d1c2f386e8804f) (ReplayFast.packedGroup 6 0x6600c803700ba00c40368047037a0db400d406d803200dc04f8053066201b401e409f8032155400c803706a20052036c329013d006600896ed003200dc135804700da006a04dc0cf01a5010632180c8806f010401b8047002a09ac0088357013600f436b844a813705b41b4809a80830104008855d0062174440087d100ba0dac00a404180820052001c00306ed035e0019496819f000c091409d80061162036c09d00d9033647d806c81931afc03640c580065a82060c78300d902fe557806c817755fc03640b980060fb205ad4d900d902b6a39806c81573edc03640a9a46e01b2053d34f00d9027e458806c813722d40364095850e01b2049d75300d902460019722811f5bac0364085a6c201b203ed34500d901e6001956a80ef1d5c0364073ab3201b2038c0032a5501ae001955280d3000ca26405fa58201b202ec2a300d9016e347806c80b319cc0364055800619fa029c00315b9014625c806c809f132c036404d899e01b2025c4d300d9011e0018996808b1a440364043853601b2020c06d00065bb4572871714560d5c3c0403d8006277201dc03101a500de0018a56806b0184031833e806301b400184d309b61364259813915c1001600283a480530c9c0ad402787ea056a012d2f9068201cc03e82b5023a0a7200ec13526520f4200dc003145500660018ae48027000c1e2401180062b82007c05506a900161e1839908b65502001c06d000a000c007801309b2037c1b2801c801f010c0029471006a004400c83a9005e1cc4007803103ba07cc0218005000616d401480990072000415582cb04c20b640e384810b320c8c33e828d004a51ac164800a801f010c002800f0cfa008c01a80190752004404c803905ea098402780530b3210da008c011004e0262008c0350086004400280030012006c048802f014d009e0088005004e089c10e80950435009e0138003000a00dc01d805d00a21144a42403b800a00ea01bc00309b2001401b803b80820cf431092db055d009e00184d90086001428185b1105a159400f80270da201a41798481006e19ec450845508a252142f9889f0c7622b2013c00309b2007c2b2882d0a0600d4a388043002200140018027113e1c240fe802f01ba00541db86a3017d00de008800500060b840a580db182d00d62d680052e5d00be39983a8805301cc1754013800a034a008c0110e0a0062008c06d002608840f580110005004e0098019800a00ca009c06d0026000c2da800501c5004e0178029000a004c03680190052001400184db01de0aca00cc037005e00a400c8305006900de2df85c3075100d6017806d0c2e00a442685b5000a000c46e816f006e0d9426c80128053001401480cd008e01aa014c5b5000a55f42408035007655f4017806d0006001412c85b502ba443404d82bd028a00a461981fd022900ee00285b52afa1204017825900da000c136801189b20042017c5b5000a00f200dc0050012096424140198c2e057a008c005002204ac0be86f902d100460028011209e3bd417486f92099004600282db02d21be478f400b8b8647b2002c043001a000c002817b04d6006c0088019001619ec22982908033010c006867d04d1004600c801101b1002e002817b003601b4022800b03d207dc025845f005d002e00d800b0076001413585b50ac2084201dc005008a539a005c0390076002a022c01b000a174c44f8261007e026201bd4850005006e002826b0042137c0bd85bf0b6a010c0068003003e006c2e9826901320b64137867d0cf6045c44f80cf054e0194063884700c63be4519401b800a09ac01084df02f6000ca4282a72b0e031a005c29501990016021800d0006002c00f801b04d2097c01b80048037010c02581c70cf619f404c801f0016098400d82450072227c104401b8006002c187801b00ba52146028d3501b6320a01bc07705e9006e2da8043001a09a416c9569036a006c00a8043001a09a433d867d066a098404c801f00160c3c22f8037008a227c1c68227043600fc075401b80ba002c1878363003a0d1c00d823900ee050a025c5b50086003413482d92ad10116840822d068a3e8200ec00300ba521200dc05d003e006c259800305ea0134153401b803e002c00d804300ba058c006826104d20aec2cc85930cfa19ec11c80e501c21b9ca0e8418803701d4175400b803a007c1fe801d0b6a010c006800306b21144243801f057609842cc82d9066a017433d867d00da002c1d4801b0089002e00583590b8221540bc40458b6a010c0068451090e000c9fb825f04aa047ca8480590096215c022824a80973b0caa4401d8006007402185b5001a0d6422884870cf619f42e080990072036400c840f009e227c9458210805f3ad47108e4906c2327a00ec003005e040c01785b50086098416c833500ba0034001835908a2121c00dc4a1000a097c12a801b2a4a015c00e402f808609842cc85b505b2026419a805d001a000c1ac8451090e17041d4805b01d200bc24f838d00be012c18d405f84be0d1ca9281c9066e02ec381820080b7010c001801500ba0a9c02d816700ca0da41bf810680b7000c153805d09660d8c02640598006117c04280590c8a238c02d4043800600ac021405b97d2106c68f40599f4202a4617404381320b9c176400380060b441ad806d04c2010c4b2813700f2)) (q (ReplayFast.packedGroup 6 0x9ac4b596ed134a031c02a400b84d6000401b80610026002c4b596ed01262692009c001006e034c03d80fb0045002e0308029000200dc003807d2dda27b4013800910761f44018801e8013017c00a40078002157c3b6876f0ee203548e2920b0f9a019cb7689ed009a0c040284001800e02dc000800911aa1a84005948509823522005c021000d0026b7680078002004c00c82370012001c13a809900d60054ac1805d05a9002600080fd0026021a003c0010016006400b8b95001200740438227044203ac5918006803b00fc067801c802f099c0008663012200b400b8086805b025c0ff804900ae034200cc03b018a0192005c03500722bba000c025059a02ac0008019004a030c0058407075200bc36f8227005a0b2c258402d82de00940cc83f30211000600580010131000e016800280d30df400140678716000a02ec177000500462ff801080b716ec00140598182000a02ad61f0005014605a8002809f023c001404d810a000a025d30f0021011e1ef80108087113c00840418b4e004201fc05d000500f61b4800280770164008403980a2004201bc04f002100d60268010806702940084031865e000a015c373000500a608c8002804f0dd4001401f876a000a00cc003004a0b3402e8e5f002200941668221001a002c0b78c9f1d463ad4051846f0c123aec12f82551c4243bc94487910fb6006475f84a100d2066c08185ed01010066316864a80170044110802501860b34203800b0752007c006802900f200ac12f825504ee009c05080a301163a8c75a8b571c42392475f846d08c64a2432d878b0f3a0064109805b13d900a601282cd0186002c1d48ebb0022327c00f800d0051007e00880c500b256da005c025059a02ac1378025059a08840618031080e0264113800b28d60cdc88e801f035a06c42fd8055038d007e11086df004a0b340618031080e007c04c8039044e002c085803f04a5007e113801f00ea01fc1dd83f30016055c04c402b8006017472f4027896600cc01380610061009e008800300ba009c0fd80f3134228f401b876c805311bc75140278006004402e81fb13cd0096013833f004a00ec07a82cb0741009e01e8010804b004401d803d0299006632d91750032085200ec0a919c1006600185bd02da546c1a495a8800b0d5c001c01d0006001409a842706625d240fb81f303d20094291806f038d0016008800304d600a400a83a506aa02f41cc4003803202ec01a801106aa169c00e80290056012c00c800300c207740f983a7000a2f1401340358022026c014c01500320234014826b2dda0dbc05b839707820f540968095072100a60468355000a0d540088099022e007c1148573009a02341a9934b015a4a7c3fa83dd0fbe02bc039401d80320e9cb768355008e023405596ed003a099c13a802900ce009444540298dbe0e541a584c8803b0044023808d074a010c026867100ee0f2c00e83c30aba01040088047011a0e943388077079600741e18079008602ac02685a72dda00d403080a70166132403380292a5100762b98341003a467201ac08d111600c41e180351865019e00883c3069e013400487270262039a023c047018a02e4032c24900cd011e0088005009a5bb40328089008e020a032c0050132047409086df068215ccb76806507d60d1c04e8ae700e2072a032c011000602c406691d700c9000e001809e80cb00540329333074902f699991d7019900160088005002901c631180708157004406280aa81775bb41d340af85960b3405783a101ea0532039c01107320e9403983ca815b0044195930e815700ac05d40a98022406c7f540138026004204dc04b01a501b600880d7007b013c069403382c60224019401980320f0c17e835304d60d54008806d00960054054934b0fea471402f826b00da00f404d839b003a466a036c011011a1c7c00a871700320f0c09e826b05fa0d541a985a7009a1554417806d0db643841a7403d803200f413583c2807b1c7c1d4803c8137026c1aa80110b4e0e941a78b830db60e1c1cc80bf066215541a9409b80320f0a019c133001a038200cc019004200ca01ec01100961c7c06783e50d4242aa019c3550032023400a80ab0749006600c8399079602f41d2401987321c7c096803d00320ea401984b3059a089c04d8061049e00441d4814706aa07342d390c50dc6478204dc3a90066026c04fc221006100f601e8011009e1c7c1d480d316ae327c04d800d1d4611b423182170029026e06280b91d75014e008804f008f000c069403d825a16bcb9782810132045c3fe877729a6005200dc28101a5006606181388027012c04d401180260064046803d0036014c008826b008d014ea4380148037014c01e812d0aba0cbc093801a80a70064029803d002a006c1b485a502da1dfc1ab808e80a7014c023801f04510276133809d00f2185ca94407b915602640b98171065900c6001803080ab187c02a406f80d6581a036c0d300c2023407d80230132020c03d806f022e0eec45581830b460f0c1cc8b7906a901260628b9504aa07fc046946e805b0054010839d024a00b41ab813b04f60cbc00481eb03d2074c12f8233048606cc11e823f041e019a016c35703e6079c0fa81db0366073c121823d005a182c317804922be089406580ad13d900de06a838a8063033c006840701f1) (q (ReplayFast.packedGroup 3 0xc0008977146626cc01e8010800b000c51e8005011a001c0018001006e26cc0348014800f000c51e800705fa000c0008099022e012c51c400792ee000e0018021011a00160298000800700040018053003200a40018009004a00340028001000e2bdc02382371ca5001ea16800f002900160008041000e156c02c8005002900260368000800f000c00089e70082535c40087d1002a001402740038006001c01596ed000200dc00d88d50d420e7474b4007800200dc001801b13c6010c2018045091a1f8cb768837001227b2001c00b0052000401b801700c65bb400380f30066000c60540078002005c0318006802f) (ReplayFast.packedGroup 1 0x640028003000200844d940018002001c002826b000625dc031803f2dda2914018805a800f001400a808d000200dc00d8013046e03f4059800504d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30553 : (runProg 6 (evenMask 217) (s30553,get4 s30553 0) p30553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h62 h64 h70 h78 h80 h84 h87 h90 h93 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3764,(R Z7687 u64 64),(R u1 Z3 1)⟩,⟨(R u84 Z1039 84),(R (R Z5501 u62 62) u126 126),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1784,(R (R Z6748 u16 16) u80 80),Z1784,Z1784⟩,⟨(R u113 Z2521 113),(R Z7277 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4362 u62 62) u126 126),(R Z7802 u64 64),(R u84 Z183 84)⟩,⟨Z1159,(R Z5733 u93 93),Z1159,Z1159⟩,⟨(R Z1991 u70 70),(R (R Z6916 u64 64) u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z7361 u16 16) u64 64) u80 80),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z402 u70 70),(R (R Z4749 u62 62) u126 126),(R Z402 u70 70),(R Z402 u70 70)⟩,⟨Z1386,(R (R Z5868 u62 62) u126 126),Z1386,Z1386⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6998 u70 70),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z3093 124),Z7456,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5002 u93 93),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1587,(R Z6448 u64 64),Z1587,Z1587⟩,⟨(R u45 Z2311 45),Z7149,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3462,Z7592,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7717 u64 64),(R u65 Z30 65)⟩,⟨(R Z1093 u93 93),(R Z5546 u87 87),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1862,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,Z4510,Z7833,Z251⟩,⟨Z1217,(R Z5757 u120 120),Z1217,Z1217⟩,⟨Z2032,(R Z6933 u70 70),Z2032,Z2032⟩,⟨(R (R Z2837 u87 87) u120 120),(R (R Z7381 u16 16) u80 80),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z496 78),(R Z4838 u93 93),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1410,(R Z6070 u70 70),Z1410,Z1410⟩,⟨Z2204,(R Z7022 u70 70),Z2204,Z2204⟩,⟨(R Z3232 u64 64),(R Z7482 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z5049 u62 62) u126 126),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1624 u87 87) u93 93),Z6528,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 Z2328 109),(R (R Z7180 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3521,(R Z7617 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3996 u87 87),(R Z7747 u64 64),(R u65 Z70 65)⟩,⟨Z1109,(R (R (R (R Z5582 u62 62) u87 87) u120 120) u126 126),Z1109,Z1109⟩,⟨Z1884,Z6849,Z1884,Z1884⟩,⟨Z2626,(R (R Z7327 u16 16) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z330,Z4592,Z330,Z330⟩,⟨(R (R Z1302 u90 90) u93 93),(R Z5785 u120 120),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨Z2056,(R (R Z6958 u64 64) u70 70),Z2056,Z2056⟩,⟨Z2893,(R (R (R Z7397 u16 16) u64 64) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4874 u62 62) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 (R u84 Z1459 84) 124),(R (R Z6242 u16 16) u80 80),(R u124 (R u84 Z1459 84) 124),(R u124 (R u84 Z1459 84) 124)⟩,⟨(R u107 Z2233 107),(R (R Z7060 u16 16) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3262,Z7527,Z3262,Z3262⟩⟩,⟨⟨(R Z957 u20 20),(R Z5260 u93 93),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1658,Z6638,Z1658,Z1658⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7201 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3609,Z7645,Z3609,Z3609⟩⟩⟩,⟨⟨⟨Z141,(R Z4108 u120 120),Z7772,Z141⟩,⟨Z1136,Z5701,Z1136,Z1136⟩,⟨Z1949,(R Z6889 u70 70),Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R (R Z7343 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z359,(R (R Z4688 u62 62) u126 126),Z359,Z359⟩,⟨(R u26 Z1321 26),(R (R Z5830 u62 62) u126 126),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2079,(R Z6976 u70 70),Z2079,Z2079⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7433 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4927,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z6308,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,⟨(R u107 Z2269 107),Z7104,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3359,Z7572,Z3359,Z3359⟩⟩,⟨⟨(R u84 Z1023 84),(R Z5294 u120 120),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1754,(R Z6725 u70 70),Z1754,Z1754⟩,⟨(R u49 Z2495 49),Z7242,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3683,(R Z7666 u64 64),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3793,Z7691,(R u1 Z18 1)⟩,⟨Z1044,(R (R Z5521 u87 87) u93 93),Z1044,Z1044⟩,⟨(R u107 Z1818 107),(R (R Z6766 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2525 49),Z7288,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4382 u87 87),Z7808,(R u84 Z187 84)⟩,⟨Z1165,(R Z5738 u93 93),Z1165,Z1165⟩,⟨(R Z1995 u70 70),(R (R (R Z6920 u16 16) u70 70) u80 80),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7365 u16 16) u80 80),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z429,Z4777,Z429,Z429⟩,⟨Z1390,(R Z6026 u64 64),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7002 u70 70),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3099 124),(R Z7460 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z724,(R (R Z5019 u62 62) u126 126),Z724,Z724⟩,⟨Z1591,Z6458,Z1591,Z1591⟩,⟨(R u109 Z2315 109),Z7159,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3467,Z7597,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3866,(R Z7722 u64 64),Z35⟩,⟨Z1097,(R (R (R Z5557 u62 62) u87 87) u126 126),Z1097,Z1097⟩,⟨Z1867,Z6809,Z1867,Z1867⟩,⟨(R u113 Z2558 113),(R (R Z7312 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z4546 u62 62) u93 93) u126 126),(R Z7839 u64 64),(R Z269 u14 14)⟩,⟨(R Z1224 u20 20),(R Z5764 u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2043,(R Z6937 u70 70),Z2043,Z2043⟩,⟨Z2843,(R (R Z7385 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z509 u90 90),(R (R (R Z4857 u62 62) u93 93) u126 126),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1414 26),(R (R Z6098 u64 64) u70 70),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u43 Z2214 43),(R Z7027 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3237,(R Z7488 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5223 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1630,Z6548,Z1630,Z1630⟩,⟨(R u45 Z2334 45),(R (R Z7184 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3528,Z7628,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4036 u120 120),(R Z7753 u64 64),(R u1 Z91 1)⟩,⟨Z1113,(R Z5658 u93 93),Z1113,Z1113⟩,⟨Z1888,Z6857,Z1888,Z1888⟩,⟨(R Z2651 u20 20),(R (R (R Z7331 u16 16) u64 64) u80 80),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z341,(R (R Z4616 u62 62) u126 126),Z341,Z341⟩,⟨(R u26 Z1309 26),(R Z5792 u120 120),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2060,(R Z6962 u70 70),Z2060,Z2060⟩,⟨(R u113 Z2934 113),Z7415,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z579,(R (R Z4881 u62 62) u126 126),Z579,Z579⟩,⟨Z1475,(R (R Z6250 u16 16) u80 80),Z1475,Z1475⟩,⟨(R u107 Z2237 107),(R (R Z7065 u16 16) u80 80),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3309 124),(R Z7538 u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u84 Z970 84),(R Z5267 u93 93),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1666,Z6694,Z1666,Z1666⟩,⟨(R Z2456 u64 64),Z7217,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3615,Z7650,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4196,Z7776,(R Z166 u20 20)⟩,⟨(R Z1144 u70 70),(R Z5709 u93 93),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1959,(R Z6895 u70 70),Z1959,Z1959⟩,⟨(R u113 Z2720 113),(R (R Z7347 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z366,(R (R Z4704 u62 62) u126 126),Z366,Z366⟩,⟨(R u26 Z1325 26),(R (R Z5841 u62 62) u126 126),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2086,(R Z6980 u70 70),Z2086,Z2086⟩,⟨(R u107 Z3042 107),Z7438,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z617 u80 80),Z4931,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1575,Z6326,Z1575,Z1575⟩,⟨(R u107 Z2273 107),Z7112,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3378,(R Z7577 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u84 Z1027 84),(R (R (R Z5308 u62 62) u120 120) u126 126),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1769,(R (R Z6730 u64 64) u70 70),Z1769,Z1769⟩,⟨(R u113 Z2508 113),Z7248,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3707,Z7673,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,Z7697,(R u65 Z22 65)⟩,⟨Z1064,(R (R Z5532 u87 87) u93 93),Z1064,Z1064⟩,⟨(R u107 Z1830 107),(R (R Z6770 u16 16) u80 80),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2529 49),(R (R Z7295 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4414 u62 62) u87 87) u126 126),(R Z7814 u64 64),(R u1 Z200 1)⟩,⟨Z1203,(R (R (R Z5745 u62 62) u93 93) u126 126),Z1203,Z1203⟩,⟨Z2020,(R (R (R Z6924 u16 16) u70 70) u80 80),Z2020,Z2020⟩,⟨Z2797,(R (R Z7371 u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨(R u65 Z446 65),Z4805,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1397,(R Z6052 u70 70),Z1397,Z1397⟩,⟨Z2178,(R Z7006 u70 70),Z2178,Z2178⟩,⟨(R u124 Z3103 124),(R Z7467 u64 64),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z5027 u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1605,Z6494,Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R Z7166 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3496,Z7601,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R Z7731 u64 64),(R u1 Z40 1)⟩,⟨Z1101,(R (R Z5568 u87 87) u120 120),Z1101,Z1101⟩,⟨Z1875,Z6820,Z1875,Z1875⟩,⟨(R u49 Z2588 49),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z273 u14 14),Z4560,(R Z7845 u64 64),(R Z273 u14 14)⟩,⟨Z1241,(R (R Z5772 u62 62) u126 126),Z1241,Z1241⟩,⟨Z2048,(R Z6942 u70 70),Z2048,Z2048⟩,⟨Z2850,(R (R Z7389 u16 16) u80 80),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z531 43),Z4863,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1445,(R Z6166 u64 64),Z1445,Z1445⟩,⟨(R u43 Z2224 43),(R (R Z7036 u64 64) u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3242,Z7504,Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5231 u87 87) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6558,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z7190,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3547,Z7635,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4056,Z7759,(R u65 Z117 65)⟩,⟨Z1122,(R (R Z5670 u62 62) u126 126),Z1122,Z1122⟩,⟨(R u109 Z1918 109),(R Z6868 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),(R (R Z7335 u16 16) u80 80),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4644 u62 62) u126 126),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u26 Z1313 26),(R Z5807 u120 120),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2064,(R Z6967 u70 70),Z2064,Z2064⟩,⟨(R u124 Z2975 124),Z7420,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z589,(R (R Z4892 u62 62) u126 126),Z589,Z589⟩,⟨Z1489,(R (R Z6260 u16 16) u80 80),Z1489,Z1489⟩,⟨(R u107 Z2241 107),Z7079,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3322,(R Z7560 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z5275 u62 62) u126 126),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1677 u80 80),(R Z6713 u70 70),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7227,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3619,Z7655,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z174,Z4214,Z7782,Z174⟩,⟨Z1149,(R (R Z5713 u93 93) u120 120),Z1149,Z1149⟩,⟨Z1970,(R (R (R Z6901 u16 16) u70 70) u80 80),Z1970,Z1970⟩,⟨Z2734,(R (R Z7353 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨(R Z378 u16 16),(R Z4720 u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,Z5846,Z1360,Z1360⟩,⟨(R Z2096 u120 120),(R Z6988 u70 70),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u124 Z3080 124),Z7444,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4972 u87 87),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1579,Z6342,Z1579,Z1579⟩,⟨(R u107 Z2277 107),Z7125,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3395,Z7583,Z3395,Z3395⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z5452 u62 62) u126 126),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1773,Z6735,Z1773,Z1773⟩,⟨(R u113 Z2512 113),Z7253,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3735,(R Z7677 u64 64),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,Z7706,(R u65 Z26 65)⟩,⟨Z1078,(R (R (R (R Z5540 u62 62) u87 87) u93 93) u126 126),Z1078,Z1078⟩,⟨Z1850,(R (R Z6774 u16 16) u80 80),Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4476,Z7820,(R u65 Z233 65)⟩,⟨Z1210,(R (R (R Z5752 u62 62) u93 93) u126 126),Z1210,Z1210⟩,⟨Z2025,(R (R (R Z6928 u16 16) u70 70) u80 80),Z2025,Z2025⟩,⟨Z2830,(R (R Z7375 u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z463,(R Z4816 u87 87),Z463,Z463⟩,⟨Z1404,(R Z6062 u70 70),Z1404,Z1404⟩,⟨Z2199,(R Z7013 u70 70),Z2199,Z2199⟩,⟨(R u109 Z3143 109),Z7475,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z767,(R Z5038 u120 120),Z767,Z767⟩,⟨(R (R Z1620 u87 87) u93 93),Z6510,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u109 Z2324 109),(R (R Z7175 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3505,Z7609,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3885,Z7737,(R u65 Z63 65)⟩,⟨Z1105,(R (R (R Z5575 u62 62) u87 87) u126 126),Z1105,Z1105⟩,⟨Z1879,(R Z6838 u64 64),Z1879,Z1879⟩,⟨(R u113 Z2605 113),(R (R Z7323 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z309,(R (R Z4582 u62 62) u126 126),(R Z7851 u64 64),Z309⟩,⟨(R u26 Z1257 26),(R (R Z5777 u62 62) u126 126),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨Z2052,(R Z6947 u70 70),Z2052,Z2052⟩,⟨Z2859,(R (R Z7393 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z548 107),Z4868,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1449 124),Z6218,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2228 107),(R (R Z7056 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3255,Z7513,Z3255,Z3255⟩⟩,⟨⟨(R u84 Z921 84),Z5248,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1652,Z6614,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7194,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3575,Z7641,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4084,(R Z7767 u64 64),(R u65 Z127 65)⟩,⟨Z1128,(R (R Z5691 u62 62) u126 126),Z1128,Z1128⟩,⟨(R u109 Z1931 109),(R Z6883 u64 64),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7339 u16 16) u80 80),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z353,(R (R Z4668 u62 62) u126 126),Z353,Z353⟩,⟨(R u26 Z1317 26),Z5818,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2068,(R Z6971 u70 70),Z2068,Z2068⟩,⟨(R u43 Z3015 43),Z7425,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z594,(R Z4900 u120 120),Z594,Z594⟩,⟨Z1521,(R (R (R Z6292 u16 16) u64 64) u80 80),Z1521,Z1521⟩,⟨(R u43 Z2246 43),Z7092,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3351,Z7568,Z3351,Z3351⟩⟩,⟨⟨(R u84 Z1019 84),(R Z5281 u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6719 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u80 80),(R Z7237 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3641,Z7662,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z178,(R (R Z4246 u62 62) u126 126),Z7788,Z178⟩,⟨Z1153,(R Z5720 u93 93),Z1153,Z1153⟩,⟨Z1981,(R Z6906 u70 70),Z1981,Z1981⟩,⟨(R Z2759 u62 62),(R (R Z7357 u16 16) u80 80),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z389,Z4741,Z389,Z389⟩,⟨Z1371,(R (R (R Z5858 u62 62) u120 120) u126 126),Z1371,Z1371⟩,⟨(R Z2100 u120 120),(R Z6994 u70 70),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u124 Z3089 124),Z7451,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z703 78),(R Z4991 u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1583,Z6370,Z1583,Z1583⟩,⟨(R u45 Z2301 45),Z7139,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3433,(R Z7587 u64 64),Z3433,Z3433⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z5486 u62 62) u126 126),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1779,Z6742,Z1779,Z1779⟩,⟨(R u113 Z2516 113),Z7263,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3760,Z7682,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3765,Z7688,(R u1 Z4 1)⟩,⟨(R u84 Z1040 84),(R (R (R Z5504 u62 62) u120 120) u126 126),(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨(R u43 Z1789 43),(R Z6763 u64 64),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2522,Z7281,Z2522,Z2522⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4364 u62 62) u126 126),Z7803,(R u84 Z184 84)⟩,⟨Z1160,(R (R Z5734 u93 93) u120 120),Z1160,Z1160⟩,⟨(R Z1992 u70 70),(R (R (R Z6917 u16 16) u70 70) u80 80),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R Z2783 u120 120),(R (R Z7362 u16 16) u80 80),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),(R Z4770 u87 87),(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1387,(R (R (R Z5871 u62 62) u120 120) u126 126),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6999 u70 70),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z3095 124),Z7457,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R (R Z5010 u62 62) u93 93) u126 126),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1588,Z6450,Z1588,Z1588⟩,⟨(R u45 Z2312 45),(R Z7151 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3463,Z7593,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3831,Z7718,(R u65 Z31 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R Z5547 u87 87) u120 120),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1863,(R Z6792 u64 64),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R (R Z7307 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z260,Z4512,Z7834,Z260⟩,⟨Z1221,(R (R Z5759 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2034,(R Z6934 u70 70),Z2034,Z2034⟩,⟨(R (R Z2838 u87 87) u120 120),(R (R (R Z7382 u16 16) u64 64) u80 80),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z498 78),Z4844,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1411,(R Z6072 u70 70),Z1411,Z1411⟩,⟨Z2206,(R Z7023 u70 70),Z2206,Z2206⟩,⟨(R Z3234 u64 64),Z7484,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,(R (R (R Z5052 u62 62) u120 120) u126 126),Z776,Z776⟩,⟨Z1625,(R Z6530 u64 64),Z1625,Z1625⟩,⟨Z2329,(R (R Z7181 u16 16) u80 80),Z2329,Z2329⟩,⟨Z3522,Z7618,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4004,Z7748,(R u65 Z71 65)⟩,⟨Z1110,(R (R Z5583 u87 87) u120 120),Z1110,Z1110⟩,⟨Z1885,Z6850,Z1885,Z1885⟩,⟨Z2628,(R (R Z7328 u16 16) u80 80),Z2628,Z2628⟩⟩,⟨⟨Z331,Z4600,Z331,Z331⟩,⟨(R Z1304 u90 90),(R (R Z5788 u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2057,(R Z6959 u70 70),Z2057,Z2057⟩,⟨(R u113 Z2921 113),Z7411,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z558 107),Z4876,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1467,(R (R Z6244 u16 16) u80 80),Z1467,Z1467⟩,⟨(R u107 Z2234 107),(R (R Z7062 u16 16) u80 80),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3263,(R Z7530 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R Z958 u20 20),(R Z5262 u93 93),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1660,Z6646,Z1660,Z1660⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7214 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3610,Z7646,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4114 u62 62) u126 126),Z7773,Z159⟩,⟨Z1139,(R (R (R Z5703 u62 62) u120 120) u126 126),Z1139,Z1139⟩,⟨Z1950,(R Z6891 u70 70),Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R (R Z7344 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z360,Z4692,Z360,Z360⟩,⟨(R u26 Z1322 26),(R (R (R Z5833 u62 62) u120 120) u126 126),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2080,(R Z6977 u70 70),Z2080,Z2080⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7434,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R Z614 u80 80),Z4928,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1572,Z6310,Z1572,Z1572⟩,⟨(R u107 Z2270 107),Z7109,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3372,Z7573,Z3372,Z3372⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z5296 u62 62) u126 126),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1755,(R Z6726 u70 70),Z1755,Z1755⟩,⟨(R u49 Z2505 49),Z7244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3684,Z7667,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,Z7693,(R u65 Z19 65)⟩,⟨Z1045,(R Z5522 u87 87),Z1045,Z1045⟩,⟨(R u107 Z1819 107),(R (R Z6767 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2526 49),(R Z7289 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z189,(R Z4384 u87 87),Z7809,Z189⟩,⟨Z1167,(R (R Z5739 u93 93) u120 120),Z1167,Z1167⟩,⟨Z1996,(R (R (R Z6921 u16 16) u70 70) u80 80),Z1996,Z1996⟩,⟨Z2787,(R (R Z7366 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z434 65),Z4779,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,(R Z6034 u70 70),Z1392,Z1392⟩,⟨Z2155,(R Z7003 u70 70),Z2155,Z2155⟩,⟨(R u124 Z3100 124),Z7462,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z746 u16 16),Z5020,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1592,Z6460,Z1592,Z1592⟩,⟨(R u109 Z2316 109),Z7160,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3488,Z7598,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,(R Z7726 u64 64),(R u1 Z36 1)⟩,⟨Z1098,(R (R (R Z5564 u62 62) u87 87) u126 126),Z1098,Z1098⟩,⟨Z1869,Z6811,Z1869,Z1869⟩,⟨Z2574,(R (R Z7314 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z270,(R (R (R Z4548 u62 62) u93 93) u126 126),(R Z7841 u64 64),Z270⟩,⟨(R Z1227 u20 20),(R (R Z5766 u62 62) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2044,(R Z6938 u70 70),Z2044,Z2044⟩,⟨Z2844,(R (R Z7386 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨Z512,Z4859,Z512,Z512⟩,⟨(R u26 Z1416 26),(R (R Z6100 u64 64) u70 70),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u43 Z2221 43),(R (R Z7030 u64 64) u70 70),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3238,Z7491,Z3238,Z3238⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5224 u87 87) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1636,Z6550,Z1636,Z1636⟩,⟨(R u109 Z2356 109),(R (R Z7185 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3540,(R Z7629 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4042 u62 62) u126 126),Z7754,(R u1 Z100 1)⟩,⟨Z1114,(R (R (R Z5661 u62 62) u93 93) u126 126),Z1114,Z1114⟩,⟨Z1889,Z6858,Z1889,Z1889⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z7332 u16 16) u80 80),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z344,Z4620,Z344,Z344⟩,⟨(R u26 Z1310 26),Z5797,(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2061,(R Z6963 u70 70),Z2061,Z2061⟩,⟨(R u113 Z2937 113),Z7417,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4884,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1477,(R (R Z6252 u16 16) u80 80),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R (R (R Z7067 u16 16) u64 64) u80 80),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3314 u120 120) u126 126),(R Z7545 u64 64),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨(R u84 Z971 84),Z5270,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1669,(R Z6708 u64 64),Z1669,Z1669⟩,⟨(R Z2457 u16 16),Z7223,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3616,(R Z7651 u64 64),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4200 u87 87),Z7777,(R Z167 u20 20)⟩,⟨(R Z1145 u70 70),(R Z5710 u93 93),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1960,(R Z6896 u70 70),Z1960,Z1960⟩,⟨(R u113 Z2725 113),(R (R Z7349 u16 16) u80 80),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z369,Z4708,Z369,Z369⟩,⟨(R u26 Z1326 26),Z5842,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2088,(R (R Z6981 u64 64) u70 70),Z2088,Z2088⟩,⟨(R u107 Z3044 107),Z7440,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z618,(R (R Z4935 u62 62) u126 126),Z618,Z618⟩,⟨Z1576,Z6328,Z1576,Z1576⟩,⟨(R u124 (R u107 Z2274 107) 124),Z7113,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3380,Z7578,Z3380,Z3380⟩⟩,⟨⟨(R u84 Z1028 84),(R Z5309 u120 120),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1770,(R (R Z6732 u16 16) u80 80),Z1770,Z1770⟩,⟨(R u113 Z2509 113),Z7249,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3708,Z7674,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,Z7701,(R u65 Z23 65)⟩,⟨Z1065,(R (R Z5534 u87 87) u93 93),Z1065,Z1065⟩,⟨Z1833,(R (R Z6771 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2530 49),(R (R Z7296 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4416 u62 62) u87 87) u126 126),(R Z7816 u64 64),(R u1 Z206 1)⟩,⟨Z1204,(R Z5746 u93 93),Z1204,Z1204⟩,⟨Z2021,(R (R (R Z6925 u16 16) u70 70) u80 80),Z2021,Z2021⟩,⟨Z2807,(R (R Z7372 u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4811 u62 62) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1398,(R Z6054 u70 70),Z1398,Z1398⟩,⟨Z2195,(R (R Z7008 u64 64) u70 70),Z2195,Z2195⟩,⟨(R u124 Z3104 124),Z7468,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z750,Z5031,Z750,Z750⟩,⟨Z1608,Z6496,Z1608,Z1608⟩,⟨(R u109 Z2321 109),Z7167,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3498,Z7602,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R Z7732 u64 64),(R u1 Z41 1)⟩,⟨Z1102,(R (R (R Z5570 u62 62) u87 87) u126 126),Z1102,Z1102⟩,⟨Z1876,Z6823,Z1876,Z1876⟩,⟨(R u113 Z2602 113),(R (R Z7320 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z300,Z4568,(R Z7847 u64 64),Z300⟩,⟨(R u84 Z1244 84),Z5773,(R u84 Z1244 84),(R u84 Z1244 84)⟩,⟨Z2049,(R Z6943 u70 70),Z2049,Z2049⟩,⟨Z2852,(R (R Z7390 u16 16) u80 80),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z542 107),(R Z4864 u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u124 Z1446 124),(R (R Z6170 u16 16) u80 80),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u43 Z2225 43),(R Z7052 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3246,Z7508,Z3246,Z3246⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5233 u62 62) u87 87) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6562,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7191,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3551,Z7637,Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4064,(R Z7762 u64 64),(R u65 Z118 65)⟩,⟨Z1123,Z5671,Z1123,Z1123⟩,⟨(R u109 Z1924 109),(R Z6873 u64 64),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R (R Z7336 u16 16) u80 80),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩⟩,⟨⟨(R Z350 u87 87),Z4648,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u26 Z1314 26),(R (R Z5809 u62 62) u126 126),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2065,(R Z6968 u70 70),Z2065,Z2065⟩,⟨(R u124 Z2986 124),(R Z7422 u64 64),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4894 u120 120),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1490,(R (R Z6264 u16 16) u80 80),Z1490,Z1490⟩,⟨Z2242,(R Z7081 u64 64),Z2242,Z2242⟩,⟨Z3325,(R Z7563 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z1016 84),Z5276,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z6715 u16 16) u70 70) u80 80),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2478,Z7228,Z2478,Z2478⟩,⟨Z3620,Z7656,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),Z4216,Z7783,(R u84 Z175 84)⟩,⟨Z1150,(R (R (R Z5715 u62 62) u93 93) u126 126),Z1150,Z1150⟩,⟨Z1972,(R Z6902 u70 70),Z1972,Z1972⟩,⟨Z2750,(R (R Z7354 u16 16) u80 80),Z2750,Z2750⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4730 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1361,(R (R (R Z5848 u62 62) u120 120) u126 126),Z1361,Z1361⟩,⟨Z2097,(R Z6990 u70 70),Z2097,Z2097⟩,⟨(R u124 Z3082 124),Z7445,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4974 u87 87),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1580,Z6344,Z1580,Z1580⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z7127 u64 64),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3399,Z7584,Z3399,Z3399⟩⟩,⟨⟨(R u84 Z1032 84),(R (R (R Z5462 u62 62) u93 93) u126 126),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1774,Z6736,Z1774,Z1774⟩,⟨(R u113 Z2513 113),Z7255,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3756,Z7678,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,Z7708,(R u65 Z27 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z5541 u87 87) u93 93),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1853,(R (R Z6775 u16 16) u80 80),Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4496,(R Z7822 u64 64),(R u65 Z237 65)⟩,⟨Z1211,Z5753,Z1211,Z1211⟩,⟨Z2026,(R (R (R Z6929 u16 16) u70 70) u80 80),Z2026,Z2026⟩,⟨(R Z2834 u120 120),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u26 Z475 26),(R (R Z4822 u87 87) u120 120),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1407,(R Z6064 u70 70),Z1407,Z1407⟩,⟨Z2201,(R (R Z7015 u64 64) u70 70),Z2201,Z2201⟩,⟨(R u109 Z3145 109),Z7476,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z5040 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R Z1621 u93 93),Z6512,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2325 109),(R (R Z7176 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3506,(R Z7611 u64 64),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,Z7739,(R u65 Z64 65)⟩,⟨Z1106,(R Z5576 u87 87),Z1106,Z1106⟩,⟨Z1880,Z6844,Z1880,Z1880⟩,⟨(R u113 Z2613 113),(R (R Z7324 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z310,(R (R Z4584 u62 62) u126 126),(R Z7852 u64 64),Z310⟩,⟨(R u26 Z1258 26),(R Z5779 u120 120),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2053,(R Z6949 u70 70),Z2053,Z2053⟩,⟨(R Z2864 u64 64),(R (R (R Z7394 u16 16) u64 64) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4869,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u84 Z1456 84),(R Z6232 u64 64),(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2229 107),(R (R Z7057 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3258,Z7519,Z3258,Z3258⟩⟩,⟨⟨(R u84 Z922 84),(R (R Z5256 u62 62) u126 126),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1653,Z6618,Z1653,Z1653⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7196,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3578,(R Z7642 u64 64),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R Z7768 u64 64),(R u65 Z128 65)⟩,⟨Z1130,Z5693,Z1130,Z1130⟩,⟨(R u109 Z1936 109),(R (R (R Z6885 u16 16) u70 70) u80 80),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u49 Z2694 49),(R (R Z7340 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z354,Z4676,Z354,Z354⟩,⟨(R u26 Z1318 26),(R Z5819 u120 120),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2069,(R Z6972 u70 70),Z2069,Z2069⟩,⟨(R u43 Z3018 43),Z7428,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z605,(R (R Z4903 u62 62) u126 126),Z605,Z605⟩,⟨(R u26 Z1524 26),Z6302,(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u43 Z2247 43),Z7098,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3352,Z7569,Z3352,Z3352⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z5283 u62 62) u126 126),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6721 u70 70),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u80 80),Z7238,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3649,Z7663,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4248 u62 62) u126 126),(R Z7793 u64 64),(R u84 Z179 84)⟩,⟨Z1154,(R (R Z5721 u93 93) u120 120),Z1154,Z1154⟩,⟨Z1983,(R Z6907 u70 70),Z1983,Z1983⟩,⟨Z2770,(R (R Z7358 u16 16) u80 80),Z2770,Z2770⟩⟩,⟨⟨Z398,Z4743,Z398,Z398⟩,⟨Z1381,(R Z5859 u120 120),Z1381,Z1381⟩,⟨(R Z2101 u120 120),(R Z6995 u70 70),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u124 Z3090 124),(R Z7452 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4992,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1584,Z6404,Z1584,Z1584⟩,⟨(R u45 Z2305 45),Z7140,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3434,Z7588,Z3434,Z3434⟩⟩,⟨⟨(R u84 Z1036 84),(R Z5490 u120 120),(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1780,Z6743,Z1780,Z1780⟩,⟨(R u113 Z2517 113),(R Z7264 u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3761,Z7683,Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3769,Z7689,(R u1 Z8 1)⟩,⟨(R u84 Z1041 84),(R Z5505 u120 120),(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1807,(R (R Z6764 u16 16) u80 80),Z1807,Z1807⟩,⟨(R u49 Z2523 49),(R Z7282 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z185,(R Z4376 u87 87),Z7806,Z185⟩,⟨Z1161,(R (R (R Z5736 u62 62) u93 93) u126 126),Z1161,Z1161⟩,⟨(R Z1993 u70 70),(R (R (R Z6918 u16 16) u70 70) u80 80),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z7363 u16 16) u80 80),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),(R Z4773 u93 93),(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1388,Z5982,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7000 u64 64) u70 70),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3096 124),Z7458,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z5011 u93 93),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1589,Z6454,Z1589,Z1589⟩,⟨(R u109 Z2313 109),Z7152,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3464,Z7595,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3854,Z7720,(R u65 Z32 65)⟩,⟨Z1095,(R (R (R Z5549 u62 62) u87 87) u126 126),Z1095,Z1095⟩,⟨Z1864,(R Z6805 u64 64),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R (R Z7308 u16 16) u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z263,(R Z4514 u93 93),(R Z7836 u64 64),Z263⟩,⟨(R Z1222 u20 20),Z5761,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z2035,(R Z6935 u70 70),Z2035,Z2035⟩,⟨(R Z2839 u87 87),(R (R Z7383 u16 16) u80 80),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z500,(R (R Z4847 u62 62) u126 126),Z500,Z500⟩,⟨Z1412,(R Z6078 u70 70),Z1412,Z1412⟩,⟨(R u43 Z2212 43),(R Z7024 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3235 u64 64),(R Z7485 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5056 u62 62) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1626,(R Z6532 u64 64),Z1626,Z1626⟩,⟨(R u45 Z2330 45),(R (R Z7182 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3524,(R Z7622 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z4012,Z7750,(R Z87 u70 70)⟩,⟨Z1111,(R (R (R Z5586 u62 62) u87 87) u126 126),Z1111,Z1111⟩,⟨Z1886,Z6851,Z1886,Z1886⟩,⟨Z2640,(R (R Z7329 u16 16) u80 80),Z2640,Z2640⟩⟩,⟨⟨Z333,Z4604,Z333,Z333⟩,⟨(R (R Z1305 u90 90) u93 93),Z5789,(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2058,(R Z6960 u70 70),Z2058,Z2058⟩,⟨(R u113 Z2924 113),Z7413,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z559,Z4878,Z559,Z559⟩,⟨Z1468,(R (R Z6246 u16 16) u80 80),Z1468,Z1468⟩,⟨(R u107 Z2235 107),(R (R Z7063 u16 16) u80 80),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z3296 124),Z7531,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z5264 u93 93) u120 120),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1662,Z6658,Z1662,Z1662⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7215,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3613,Z7648,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4116 u62 62) u126 126),Z7774,(R Z164 u20 20)⟩,⟨(R Z1142 u70 70),(R (R Z5707 u62 62) u126 126),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1955,(R Z6892 u70 70),Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R (R Z7345 u16 16) u80 80),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z363,(R Z4696 u120 120),Z363,Z363⟩,⟨(R u26 Z1323 26),(R (R Z5837 u62 62) u126 126),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2082,(R Z6978 u70 70),Z2082,Z2082⟩,⟨(R u107 Z3037 107),Z7435,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z615,Z4929,Z615,Z615⟩,⟨Z1573,Z6312,Z1573,Z1573⟩,⟨(R u124 (R u107 Z2271 107) 124),Z7110,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3373,Z7574,Z3373,Z3373⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z5301 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1756,(R Z6727 u70 70),Z1756,Z1756⟩,⟨(R u113 Z2506 113),Z7246,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3686,Z7669,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,Z7695,(R u65 Z20 65)⟩,⟨Z1046,(R Z5525 u87 87),Z1046,Z1046⟩,⟨(R u107 Z1827 107),(R (R Z6768 u16 16) u80 80),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2527 49),(R Z7292 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,(R Z4404 u87 87),(R Z7811 u64 64),Z194⟩,⟨Z1173,(R (R (R Z5741 u62 62) u93 93) u126 126),Z1173,Z1173⟩,⟨Z2017,(R (R (R Z6922 u16 16) u70 70) u80 80),Z2017,Z2017⟩,⟨Z2795,(R (R Z7368 u16 16) u80 80),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4782 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R Z6042 u70 70),Z1393,Z1393⟩,⟨Z2176,(R Z7004 u70 70),Z2176,Z2176⟩,⟨(R u124 Z3101 124),Z7464,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R Z747 u16 16),Z5022,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1594,Z6486,Z1594,Z1594⟩,⟨(R u109 Z2317 109),Z7163,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3491,Z7599,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,Z7728,(R u1 Z38 1)⟩,⟨Z1099,(R Z5566 u87 87),Z1099,Z1099⟩,⟨Z1870,Z6812,Z1870,Z1870⟩,⟨(R u49 Z2576 49),(R (R Z7316 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z271 u14 14),(R Z4550 u93 93),(R Z7842 u64 64),(R Z271 u14 14)⟩,⟨(R u84 Z1238 84),Z5769,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2046,(R Z6940 u70 70),Z2046,Z2046⟩,⟨Z2846,(R (R (R Z7387 u16 16) u64 64) u80 80),Z2846,Z2846⟩⟩,⟨⟨(R u43 Z519 43),Z4860,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1419,(R (R Z6108 u16 16) u80 80),Z1419,Z1419⟩,⟨(R u43 Z2222 43),(R Z7032 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3239,(R Z7500 u64 64),Z3239,Z3239⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5225 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1646 u16 16),Z6554,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u109 Z2357 109),(R (R Z7186 u16 16) u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3545,(R Z7632 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4044 u62 62) u126 126),Z7757,(R u65 Z115 65)⟩,⟨Z1115,(R Z5662 u93 93),Z1115,Z1115⟩,⟨Z1890,Z6860,Z1890,Z1890⟩,⟨(R u124 Z2662 124),(R (R Z7333 u16 16) u80 80),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z347 u87 87),Z4632,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u26 Z1311 26),(R Z5798 u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2062,(R Z6965 u70 70),Z2062,Z2062⟩,⟨Z2942,Z7418,Z2942,Z2942⟩⟩,⟨⟨(R Z587 u16 16),(R Z4885 u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1487,(R (R Z6254 u16 16) u80 80),Z1487,Z1487⟩,⟨(R u107 Z2239 107),Z7070,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3317,(R Z7551 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u84 Z972 84),Z5272,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R Z1672 u80 80),(R Z6710 u64 64),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7225,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3617,Z7653,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z172,Z4206,Z7779,Z172⟩,⟨(R Z1146 u70 70),(R Z5711 u93 93),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1961,(R Z6897 u70 70),Z1961,Z1961⟩,⟨(R u113 Z2726 113),(R (R Z7351 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z372,(R (R (R Z4714 u62 62) u120 120) u126 126),Z372,Z372⟩,⟨(R u26 Z1327 26),(R Z5843 u120 120),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2090,(R Z6982 u70 70),Z2090,Z2090⟩,⟨(R u107 Z3045 107),Z7442,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4964 u62 62) u126 126),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1577,Z6334,Z1577,Z1577⟩,⟨(R u107 Z2275 107),Z7114,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3392,Z7579,Z3392,Z3392⟩⟩,⟨⟨(R u84 Z1029 84),(R (R Z5312 u62 62) u126 126),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1771,Z6733,Z1771,Z1771⟩,⟨(R u113 Z2510 113),Z7250,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3713,Z7675,Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3816,Z7703,(R u65 Z24 65)⟩,⟨Z1067,(R (R Z5535 u87 87) u93 93),Z1067,Z1067⟩,⟨Z1837,(R (R Z6772 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u49 Z2532 49),(R (R Z7297 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z231 65),(R Z4420 u87 87),(R Z7817 u64 64),(R u65 Z231 65)⟩,⟨Z1205,(R (R (R (R Z5748 u62 62) u93 93) u120 120) u126 126),Z1205,Z1205⟩,⟨Z2022,(R (R (R Z6926 u16 16) u70 70) u80 80),Z2022,Z2022⟩,⟨Z2809,(R (R Z7373 u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z455,(R Z4814 u87 87),Z455,Z455⟩,⟨Z1401,(R Z6056 u70 70),Z1401,Z1401⟩,⟨Z2196,(R Z7010 u70 70),Z2196,Z2196⟩,⟨Z3105,(R Z7473 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z761,(R Z5032 u120 120),Z761,Z761⟩,⟨Z1617,Z6504,Z1617,Z1617⟩,⟨(R u109 Z2322 109),(R Z7169 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3500,(R Z7604 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3883,Z7733,(R u1 Z42 1)⟩,⟨Z1103,(R Z5572 u87 87),Z1103,Z1103⟩,⟨Z1877,Z6825,Z1877,Z1877⟩,⟨(R u113 Z2603 113),(R (R Z7321 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z304,Z4572,(R Z7848 u64 64),Z304⟩,⟨(R (R Z1251 u87 87) u120 120),Z5774,(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2050,(R Z6944 u70 70),Z2050,Z2050⟩,⟨Z2853,(R (R (R Z7391 u16 16) u64 64) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4866 u62 62) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u84 Z1447 84),Z6186,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2226 107),(R (R Z7053 u16 16) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3250,Z7509,Z3250,Z3250⟩⟩,⟨⟨Z883,(R Z5234 u87 87),Z883,Z883⟩,⟨(R (R Z1650 u16 16) u64 64),Z6564,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z7192,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3569,Z7639,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4068 u87 87),Z7764,(R u65 Z125 65)⟩,⟨Z1125,(R (R Z5678 u62 62) u126 126),Z1125,Z1125⟩,⟨(R u109 Z1925 109),(R Z6877 u64 64),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u84 Z2670 84),(R (R Z7337 u16 16) u80 80),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z351 u87 87),Z4656,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u26 Z1315 26),(R (R (R Z5812 u62 62) u120 120) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2066,(R Z6969 u70 70),Z2066,Z2066⟩,⟨(R (R Z2997 u90 90) u126 126),Z7423,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4896 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1519,(R (R Z6282 u16 16) u80 80),Z1519,Z1519⟩,⟨(R u43 Z2243 43),Z7086,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3328,(R Z7566 u64 64),Z3328,Z3328⟩⟩,⟨⟨(R u84 Z1017 84),Z5278,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6716 u70 70),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2482,Z7234,Z2482,Z2482⟩,⟨Z3633,Z7657,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z176,Z4236,Z7785,Z176⟩,⟨Z1151,(R Z5716 u93 93),Z1151,Z1151⟩,⟨Z1975,(R Z6904 u70 70),Z1975,Z1975⟩,⟨(R Z2756 u62 62),(R (R Z7355 u16 16) u80 80),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z385,(R (R Z4732 u62 62) u126 126),Z385,Z385⟩,⟨Z1362,(R (R Z5852 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2098 u120 120),(R (R Z6991 u64 64) u70 70),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R u124 Z3083 124),Z7447,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4975 u87 87) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1581,(R Z6346 u64 64),Z1581,Z1581⟩,⟨(R u45 Z2299 45),Z7134,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3401,Z7585,Z3401,Z3401⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z5471 u62 62) u126 126),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1775,Z6739,Z1775,Z1775⟩,⟨(R u113 Z2514 113),(R Z7256 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3758,Z7679,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,Z7709,(R u65 Z28 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R Z5544 u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1856,(R (R Z6776 u16 16) u80 80),Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4506 u62 62) u126 126),(R Z7826 u64 64),(R u65 Z239 65)⟩,⟨Z1215,Z5754,Z1215,Z1215⟩,⟨Z2028,(R (R (R Z6930 u16 16) u70 70) u80 80),Z2028,Z2028⟩,⟨(R (R Z2835 u87 87) u120 120),(R (R Z7377 u16 16) u80 80),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R Z4824 u62 62) u87 87) u126 126),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1408,(R Z6066 u70 70),Z1408,Z1408⟩,⟨Z2202,(R Z7016 u70 70),Z2202,Z2202⟩,⟨(R (R Z3153 u93 93) u126 126),Z7477,(R (R Z3153 u93 93) u126 126),(R (R Z3153 u93 93) u126 126)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z5045 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1622 u87 87) u93 93),Z6518,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 Z2326 109),(R (R Z7177 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3517,Z7612,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3976,(R Z7740 u64 64),(R u65 Z65 65)⟩,⟨Z1107,(R (R (R Z5579 u62 62) u87 87) u126 126),Z1107,Z1107⟩,⟨Z1881,(R Z6847 u64 64),Z1881,Z1881⟩,⟨(R u113 Z2614 113),(R (R Z7325 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z320,Z4586,Z320,Z320⟩,⟨Z1270,(R (R Z5781 u62 62) u126 126),Z1270,Z1270⟩,⟨Z2054,(R Z6950 u70 70),Z2054,Z2054⟩,⟨(R Z2865 u64 64),(R (R Z7395 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),Z4871,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 (R u84 Z1457 84) 124),(R (R Z6234 u16 16) u80 80),(R u124 (R u84 Z1457 84) 124),(R u124 (R u84 Z1457 84) 124)⟩,⟨(R u107 Z2230 107),(R (R Z7058 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3260,(R Z7521 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R Z934 u90 90),Z5257,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1655,(R Z6628 u64 64),Z1655,Z1655⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7198,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3589,Z7643,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,Z7769,(R u65 Z130 65)⟩,⟨Z1132,(R (R Z5696 u62 62) u126 126),Z1132,Z1132⟩,⟨Z1939,(R Z6886 u70 70),Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R (R Z7341 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z356,(R Z4680 u120 120),Z356,Z356⟩,⟨(R u26 Z1319 26),(R (R Z5826 u62 62) u126 126),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2076,(R Z6973 u70 70),Z2076,Z2076⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7430,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z606,(R Z4923 u87 87),Z606,Z606⟩,⟨(R u26 Z1530 26),Z6304,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u43 Z2249 43),Z7101,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3353,Z7570,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z5290 u62 62) u126 126),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1731,(R Z6722 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z7239,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3654,Z7664,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4250,Z7797,(R u84 Z181 84)⟩,⟨Z1155,(R (R (R Z5723 u62 62) u93 93) u126 126),Z1155,Z1155⟩,⟨Z1986,(R Z6913 u70 70),Z1986,Z1986⟩,⟨Z2779,(R (R Z7359 u16 16) u80 80),Z2779,Z2779⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z4746,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨Z1382,(R (R Z5862 u62 62) u126 126),Z1382,Z1382⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6996 u70 70),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3091 124),Z7453,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),Z4997,(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1585,Z6416,Z1585,Z1585⟩,⟨(R u45 Z2309 45),Z7142,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3437,Z7590,Z3437,Z3437⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z5492 u62 62) u126 126),(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1781,Z6744,Z1781,Z1781⟩,⟨(R u113 Z2518 113),Z7266,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3762,(R Z7684 u64 64),Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3773,Z7690,(R u1 Z11 1)⟩,⟨Z1042,(R (R Z5508 u62 62) u126 126),Z1042,Z1042⟩,⟨(R u107 Z1815 107),(R (R Z6765 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2524 49),(R Z7286 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u84 Z186 84),(R (R Z4378 u87 87) u93 93),(R Z7807 u64 64),(R u84 Z186 84)⟩,⟨Z1164,(R Z5737 u93 93),Z1164,Z1164⟩,⟨(R Z1994 u70 70),(R (R (R Z6919 u16 16) u70 70) u80 80),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2785 u126 126),(R (R Z7364 u16 16) u80 80),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4774,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1389,Z5984,Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7001 u70 70),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3097 124),Z7459,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z5017 u120 120),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1590,Z6456,Z1590,Z1590⟩,⟨(R u109 Z2314 109),Z7158,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3465,(R Z7596 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,Z7721,(R u65 Z34 65)⟩,⟨Z1096,(R Z5550 u87 87),Z1096,Z1096⟩,⟨Z1866,Z6808,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R (R Z7311 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4540 u93 93) u120 120),Z7837,(R Z268 u14 14)⟩,⟨(R Z1223 u20 20),Z5763,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z2038,(R Z6936 u70 70),Z2038,Z2038⟩,⟨Z2841,(R (R Z7384 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R u78 Z503 78),(R Z4854 u93 93),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1413,(R Z6094 u70 70),Z1413,Z1413⟩,⟨(R u43 Z2213 43),(R (R Z7026 u64 64) u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z3236 u64 64),(R Z7487 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5220 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1627,Z6538,Z1627,Z1627⟩,⟨(R u45 Z2331 45),(R (R Z7183 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3525,(R Z7626 u64 64),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4032,Z7752,(R u1 Z89 1)⟩,⟨Z1112,(R Z5653 u93 93),Z1112,Z1112⟩,⟨Z1887,Z6856,Z1887,Z1887⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7330 u16 16) u80 80),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z335,(R Z4608 u120 120),Z335,Z335⟩,⟨(R u26 Z1308 26),Z5791,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2059,(R Z6961 u70 70),Z2059,Z2059⟩,⟨(R u113 Z2928 113),Z7414,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z565,(R Z4879 u120 120),Z565,Z565⟩,⟨Z1471,(R (R Z6248 u16 16) u80 80),Z1471,Z1471⟩,⟨(R u107 Z2236 107),(R (R Z7064 u16 16) u80 80),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z3297 124),Z7532,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z960 u20 20),(R (R (R Z5266 u62 62) u93 93) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1664,Z6664,Z1664,Z1664⟩,⟨Z2435,Z7216,Z2435,Z2435⟩,⟨Z3614,Z7649,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4120,(R Z7775 u64 64),(R Z165 u20 20)⟩,⟨Z1143,(R Z5708 u93 93),Z1143,Z1143⟩,⟨Z1956,(R Z6893 u70 70),Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R (R Z7346 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z365,(R (R Z4702 u62 62) u126 126),Z365,Z365⟩,⟨(R u26 Z1324 26),(R Z5839 u120 120),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2084,(R Z6979 u70 70),Z2084,Z2084⟩,⟨(R u107 Z3041 107),Z7436,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z616 u80 80),Z4930,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1574,Z6318,Z1574,Z1574⟩,⟨(R u107 Z2272 107),Z7111,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3375,Z7576,Z3375,Z3375⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z5305 u62 62) u126 126),(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨Z1768,(R Z6728 u70 70),Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z7247 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3688,(R Z7672 u64 64),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7696 u64 64),(R u65 Z21 65)⟩,⟨Z1063,(R (R (R Z5530 u62 62) u87 87) u126 126),Z1063,Z1063⟩,⟨(R u107 Z1828 107),(R (R Z6769 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2528 49),(R (R Z7294 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4408 u87 87) u120 120),Z7812,(R u1 Z195 1)⟩,⟨Z1201,(R (R Z5743 u93 93) u120 120),Z1201,Z1201⟩,⟨Z2018,(R (R (R Z6923 u16 16) u70 70) u80 80),Z2018,Z2018⟩,⟨Z2796,(R (R (R Z7369 u16 16) u64 64) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R u65 Z440 65),Z4783,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,(R Z6044 u70 70),Z1394,Z1394⟩,⟨Z2177,(R Z7005 u70 70),Z2177,Z2177⟩,⟨(R u124 Z3102 124),Z7465,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z5025 u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1604,(R Z6492 u64 64),Z1604,Z1604⟩,⟨(R u109 Z2319 109),Z7164,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3495,Z7600,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3880,(R Z7729 u64 64),(R u1 Z39 1)⟩,⟨Z1100,(R Z5567 u87 87),Z1100,Z1100⟩,⟨Z1874,(R Z6817 u64 64),Z1874,Z1874⟩,⟨(R u49 Z2579 49),(R (R Z7317 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z272 u14 14),Z4556,Z7843,(R Z272 u14 14)⟩,⟨(R u84 Z1239 84),(R Z5770 u120 120),(R u84 Z1239 84),(R u84 Z1239 84)⟩,⟨Z2047,(R Z6941 u70 70),Z2047,Z2047⟩,⟨Z2847,(R (R Z7388 u16 16) u80 80),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z522 43),Z4861,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u26 Z1425 26),Z6148,(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),(R (R Z7033 u64 64) u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3241,Z7503,Z3241,Z3241⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5230 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1647 u64 64),Z6556,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7187 u16 16) u64 64) u80 80),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3546,Z7633,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4048,(R Z7758 u64 64),(R u65 Z116 65)⟩,⟨Z1121,Z5667,Z1121,Z1121⟩,⟨(R u45 Z1892 45),(R Z6862 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 (R u84 Z2663 84) 124),(R (R Z7334 u16 16) u80 80),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩⟩,⟨⟨Z348,(R Z4636 u120 120),Z348,Z348⟩,⟨(R u26 Z1312 26),(R (R Z5805 u62 62) u126 126),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2063,(R Z6966 u70 70),Z2063,Z2063⟩,⟨Z2946,Z7419,Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4887 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1488,(R (R Z6256 u16 16) u80 80),Z1488,Z1488⟩,⟨(R u107 Z2240 107),Z7077,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3319,(R Z7556 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z982,(R Z5273 u120 120),Z982,Z982⟩,⟨Z1673,(R Z6712 u64 64),Z1673,Z1673⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7226 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3618,Z7654,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z4208,(R Z7781 u64 64),(R u84 Z173 84)⟩,⟨(R Z1147 u70 70),(R Z5712 u93 93),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1962,(R Z6898 u70 70),Z1962,Z1962⟩,⟨Z2731,(R (R (R Z7352 u16 16) u64 64) u80 80),Z2731,Z2731⟩⟩,⟨⟨(R Z377 u16 16),(R (R (R Z4716 u62 62) u120 120) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u26 Z1330 26),(R (R Z5845 u62 62) u126 126),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨Z2093,(R Z6986 u70 70),Z2093,Z2093⟩,⟨(R u124 Z3079 124),(R Z7443 u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4969 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1578,Z6336,Z1578,Z1578⟩,⟨(R u124 (R u107 Z2276 107) 124),Z7115,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3394,Z7582,Z3394,Z3394⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z5429 u62 62) u87 87) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1772,Z6734,Z1772,Z1772⟩,⟨(R u113 Z2511 113),Z7251,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3721,Z7676,Z3721,Z3721⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3817,(R Z7704 u64 64),(R u65 Z25 65)⟩,⟨Z1068,(R (R Z5536 u87 87) u93 93),Z1068,Z1068⟩,⟨Z1849,(R (R Z6773 u16 16) u80 80),Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4470 u93 93),Z7819,(R u65 Z232 65)⟩,⟨Z1209,(R (R Z5749 u93 93) u120 120),Z1209,Z1209⟩,⟨Z2023,(R (R (R Z6927 u16 16) u70 70) u80 80),Z2023,Z2023⟩,⟨Z2827,(R (R Z7374 u16 16) u80 80),Z2827,Z2827⟩⟩,⟨⟨Z459,(R (R Z4815 u87 87) u93 93),Z459,Z459⟩,⟨Z1403,(R Z6058 u70 70),Z1403,Z1403⟩,⟨Z2197,(R Z7012 u70 70),Z2197,Z2197⟩,⟨(R u45 Z3121 45),Z7474,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z764,(R (R Z5034 u62 62) u126 126),Z764,Z764⟩,⟨(R (R Z1619 u87 87) u93 93),Z6506,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 Z2323 109),(R (R Z7173 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3501,Z7608,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3884,Z7735,(R u1 Z45 1)⟩,⟨Z1104,(R (R Z5573 u87 87) u120 120),Z1104,Z1104⟩,⟨Z1878,(R Z6828 u64 64),Z1878,Z1878⟩,⟨(R u113 Z2604 113),(R (R Z7322 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z308,(R Z4576 u120 120),(R Z7850 u64 64),Z308⟩,⟨(R u26 Z1255 26),(R Z5775 u120 120),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2051,(R (R Z6945 u64 64) u70 70),Z2051,Z2051⟩,⟨Z2856,(R (R Z7392 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨(R u107 Z547 107),Z4867,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u124 (R u84 Z1448 84) 124),Z6206,(R u124 (R u84 Z1448 84) 124),(R u124 (R u84 Z1448 84) 124)⟩,⟨(R u107 Z2227 107),(R (R Z7054 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3252,(R Z7511 u64 64),Z3252,Z3252⟩⟩,⟨⟨(R Z906 u20 20),(R Z5247 u93 93),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z6568 u64 64),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7193,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3572,Z7640,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4076,(R Z7765 u64 64),(R u65 Z126 65)⟩,⟨Z1126,(R (R Z5685 u62 62) u126 126),Z1126,Z1126⟩,⟨(R u109 Z1930 109),(R Z6880 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u124 (R u84 Z2674 84) 124),(R (R Z7338 u16 16) u80 80),(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4666 u62 62) u126 126),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u26 Z1316 26),(R (R Z5816 u62 62) u126 126),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2067,(R (R Z6970 u64 64) u70 70),Z2067,Z2067⟩,⟨Z2999,Z7424,Z2999,Z2999⟩⟩,⟨⟨Z593,(R (R (R Z4899 u62 62) u120 120) u126 126),Z593,Z593⟩,⟨(R u26 Z1520 26),(R (R (R Z6289 u16 16) u64 64) u80 80),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u43 Z2244 43),Z7090,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3337,Z7567,Z3337,Z3337⟩⟩,⟨⟨(R u84 Z1018 84),Z5280,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6718 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u80 80),Z7236,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3635,(R Z7659 u64 64),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4240 u120 120),(R Z7786 u64 64),(R u84 Z177 84)⟩,⟨Z1152,(R Z5718 u93 93),Z1152,Z1152⟩,⟨Z1980,(R Z6905 u70 70),Z1980,Z1980⟩,⟨Z2757,(R (R Z7356 u16 16) u80 80),Z2757,Z2757⟩⟩,⟨⟨Z386,(R Z4737 u87 87),Z386,Z386⟩,⟨Z1365,(R (R Z5855 u62 62) u126 126),Z1365,Z1365⟩,⟨(R Z2099 u120 120),(R Z6992 u70 70),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u124 Z3085 124),Z7449,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4977 u62 62) u87 87) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z6348 u64 64),Z1582,Z1582⟩,⟨(R u45 Z2300 45),Z7138,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3432,Z7586,Z3432,Z3432⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z5479 u62 62) u126 126),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1778,Z6740,Z1778,Z1778⟩,⟨(R u113 Z2515 113),Z7257,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3759,(R Z7681 u64 64),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,(R Z7711 u64 64),(R u65 Z29 65)⟩,⟨(R Z1091 u87 87),(R Z5545 u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1859,(R (R Z6777 u16 16) u80 80),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z244 u70 70),(R (R Z4508 u62 62) u126 126),(R Z7829 u64 64),(R Z244 u70 70)⟩,⟨Z1216,Z5756,Z1216,Z1216⟩,⟨Z2029,(R (R (R (R Z6931 u16 16) u64 64) u70 70) u80 80),Z2029,Z2029⟩,⟨(R (R Z2836 u87 87) u120 120),(R (R Z7379 u16 16) u80 80),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4825 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1409,(R Z6068 u70 70),Z1409,Z1409⟩,⟨Z2203,(R (R Z7021 u64 64) u70 70),Z2203,Z2203⟩,⟨Z3211,(R Z7478 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R Z774 u80 80),(R Z5047 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1623 u87 87),Z6526,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2327 109),(R (R Z7178 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3519,Z7614,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3984,Z7745,(R u65 Z69 65)⟩,⟨Z1108,(R Z5580 u87 87),Z1108,Z1108⟩,⟨Z1882,Z6848,Z1882,Z1882⟩,⟨(R u113 Z2617 113),(R (R Z7326 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z328,Z4588,Z328,Z328⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R (R Z5784 u62 62) u120 120) u126 126),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2055,(R Z6954 u70 70),Z2055,Z2055⟩,⟨(R Z2866 u64 64),(R (R (R Z7396 u16 16) u64 64) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4872 u120 120),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),(R (R Z6236 u16 16) u80 80),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u107 Z2232 107),(R (R Z7059 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3261,Z7522,Z3261,Z3261⟩⟩,⟨⟨Z936,(R Z5258 u93 93),Z936,Z936⟩,⟨Z1656,Z6630,Z1656,Z1656⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7200,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3591,Z7644,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z4104,Z7771,Z139⟩,⟨Z1134,(R (R Z5700 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1943,(R Z6888 u70 70),Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z357,(R (R Z4686 u62 62) u126 126),Z357,Z357⟩,⟨(R u26 Z1320 26),(R Z5828 u120 120),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2077,(R Z6975 u70 70),Z2077,Z2077⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7432,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4926 u93 93),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u78 Z1559 78),Z6306,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u43 Z2251 43),Z7102,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3357,Z7571,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z1022 84),Z5293,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1742,(R Z6723 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z7240,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3680,Z7665,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z182,Z4252,Z7798,Z182⟩,⟨Z1158,(R (R (R Z5730 u62 62) u93 93) u126 126),Z1158,Z1158⟩,⟨Z1990,(R Z6915 u70 70),Z1990,Z1990⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z7360 u16 16) u80 80),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4747 u120 120),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1383,(R (R (R Z5864 u62 62) u120 120) u126 126),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6997 u70 70),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z3092 124),Z7455,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R Z5000 u62 62) u126 126),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1586,Z6428,Z1586,Z1586⟩,⟨(R u45 Z2310 45),Z7146,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3460,Z7591,Z3460,Z3460⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z5497 u62 62) u126 126),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1782,Z6745,Z1782,Z1782⟩,⟨(R u113 Z2519 113),(R Z7271 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3763,(R Z7686 u64 64),Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30553 ok30553)
