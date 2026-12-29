import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s29215 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210303) (lf 3589) (lf 3589)) (node (lf 62750351) (lf 7894514719031326) (lf 62750351) (lf 62750351)) (node (lf 15187877449) (lf 15347297571854) (lf 15187877449) (lf 15187877449)) (node (lf 63299279) (lf 8600948797657102) (lf 63299279) (lf 63299279))) (node (node (lf 13904191757451) (lf 51182632) (lf 13904191757451) (lf 13904191757451)) (node (lf 8739122713) (lf 17069842143272) (lf 8739122713) (lf 8739122713)) (node (lf 126675) (lf 16795926849616) (lf 126675) (lf 126675)) (node (lf 127609) (lf 8315216164049956) (lf 127609) (lf 127609))) (node (node (lf 9857679021583380) (lf 27423210572) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8740172337) (lf 8738943413551162) (lf 8740172337) (lf 8740172337)) (node (lf 65119) (lf 12662653087752) (lf 65119) (lf 65119)) (node (lf 208149) (lf 8175442357940272) (lf 208149) (lf 208149))) (node (node (lf 15829951136902) (lf 14594320924696) (lf 15829951136902) (lf 15829951136902)) (node (lf 31325522569) (lf 14595405686856) (lf 31325522569) (lf 31325522569)) (node (lf 8671741968485542) (lf 16790399767564) (lf 8671741968485542) (lf 8671741968485542)) (lf 218445))) (node (node (node (lf 6836920372497540) (lf 25007256600) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 29655601) (lf 14177451678750) (lf 29655601) (lf 29655601)) (node (lf 32401366733) (lf 32002359406) (lf 32401366733) (lf 32401366733)) (node (lf 12955629020815408) (lf 13078754262052) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 21241357) (lf 26220231734) (lf 21241357) (lf 21241357)) (node (lf 65372857) (lf 6768205708162102) (lf 65372857) (lf 65372857)) (node (lf 31765065) (lf 11014210853896) (lf 31765065) (lf 31765065)) (node (lf 8777846451450040) (lf 16239836559396) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 49100435) (lf 17074693664880) (lf 49100435) (lf 49100435)) (node (lf 36419) (lf 8458430507424826) (lf 36419) (lf 36419)) (node (lf 52837) (lf 8599298724896776) (lf 52837) (lf 52837)) (node (lf 207141) (lf 8317004481071152) (lf 207141) (lf 207141))) (node (node (lf 14103628297) (lf 27413485592) (lf 14103628297) (lf 14103628297)) (node (lf 53843595) (lf 8459669873934412) (lf 53843595) (lf 53843595)) (node (lf 8742248285587656) (lf 16242520911884) (lf 8742248285587656) (lf 8742248285587656)) (lf 212315))) (node (node (node (lf 13491068014725) (lf 51182616) (lf 13491068014725) (lf 13491068014725)) (node (lf 48588437) (lf 14592978742312) (lf 48588437) (lf 48588437)) (node (lf 108227) (lf 15348110221354) (lf 108227) (lf 108227)) (node (lf 6669628066400871474) (lf 13080633310258) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 7400970914441363) (lf 25007291450) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17205419660442) (lf 13218600222774) (lf 17205419660442) (lf 17205419660442)) (node (lf 38427) (lf 14315161690120) (lf 38427) (lf 38427)) (node (lf 13449173917031518) (lf 8175441015762982) (lf 13449173917031518) (lf 13449173917031518))) (node (node (lf 21650812559) (lf 21239446552) (lf 21650812559) (lf 21650812559)) (node (lf 30791801541) (lf 7895069038252096) (lf 30791801541) (lf 30791801541)) (node (lf 124579) (lf 23664287756) (lf 124579) (lf 124579)) (node (lf 214327) (lf 13494536666172) (lf 214327) (lf 214327))) (node (node (lf 11291149) (lf 12803044298782) (lf 11291149) (lf 11291149)) (node (lf 31864494795) (lf 15421650026580) (lf 31864494795) (lf 31864494795)) (node (lf 62772907) (lf 16799258171404) (lf 62772907) (lf 62772907)) (lf 201065))) (node (node (node (lf 6558213) (lf 26213940254) (lf 6558213) (lf 6558213)) (node (lf 7664854567) (lf 14182002491432) (lf 7664854567) (lf 7664854567)) (node (lf 45639) (lf 14527773057072) (lf 45639) (lf 45639)) (node (lf 64342741) (lf 16245755795536) (lf 64342741) (lf 64342741))) (node (node (lf 8139287) (lf 14183106911304) (lf 8139287) (lf 8139287)) (node (lf 17062196767) (lf 7895892329801782) (lf 17062196767) (lf 17062196767)) (node (lf 8811378329097370) (lf 7329775102217224) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199939) (lf 8597104265027626) (lf 199939) (lf 199939))) (node (node (lf 87715) (lf 15417615608856) (lf 87715) (lf 87715)) (node (lf 60657287) (lf 8458843629594688) (lf 60657287) (lf 60657287)) (node (lf 61196965) (lf 16239836547084) (lf 61196965) (lf 61196965)) (node (lf 200005) (lf 8389849006002238) (lf 200005) (lf 200005))) (node (node (lf 46487207) (lf 8456777481874462) (lf 46487207) (lf 46487207)) (node (lf 6020121941324106766) (lf 58540044) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32274502860) (lf 11701385712654) (lf 32274502860) (lf 32274502860)) (lf 211321)))) (node (node (node (node (lf 71301) (lf 217471) (lf 71301) (lf 71301)) (node (lf 16380783056014) (lf 7191377027829790) (lf 16380783056014) (lf 16380783056014)) (node (lf 29663823) (lf 16385203297294) (lf 29663823) (lf 29663823)) (node (lf 123505) (lf 11702191019028) (lf 123505) (lf 123505))) (node (node (lf 8134151) (lf 14044993460278) (lf 8134151) (lf 8134151)) (node (lf 16255315481) (lf 17070110579752) (lf 16255315481) (lf 16255315481)) (node (lf 126663) (lf 16386966215788) (lf 126663) (lf 126663)) (node (lf 13237654830239800) (lf 8174890991509540) (lf 13237654830239800) (lf 13237654830239800))) (node (node (lf 79387) (lf 16520374444110) (lf 79387) (lf 79387)) (node (lf 21998972465200) (lf 7895068232945722) (lf 21998972465200) (lf 21998972465200)) (node (lf 114335) (lf 8316174478635016) (lf 114335) (lf 114335)) (node (lf 217369) (lf 14317294483504) (lf 217369) (lf 217369))) (node (node (lf 14103629349) (lf 25802866712) (lf 14103629349) (lf 14103629349)) (node (lf 7614145052117128) (lf 8742243827507272) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16270021161) (lf 13080339177484) (lf 16270021161) (lf 16270021161)) (lf 216399))) (node (node (node (lf 9703941) (lf 26222821400) (lf 9703941) (lf 9703941)) (node (lf 10770410849977362) (lf 14589768542238) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 30253882057) (lf 15348108648484) (lf 30253882057) (lf 30253882057)) (node (lf 63299281) (lf 16377289169956) (lf 63299281) (lf 63299281))) (node (node (lf 12851721) (lf 13770116599866) (lf 12851721) (lf 12851721)) (node (lf 8471737899) (lf 7471893155181622) (lf 8471737899) (lf 8471737899)) (node (lf 56994505) (lf 9776435043336) (lf 56994505) (lf 56994505)) (node (lf 63035) (lf 8177090014781476) (lf 63035) (lf 63035))) (node (node (lf 42022036) (lf 32263437424) (lf 42022036) (lf 42022036)) (node (lf 104131) (lf 8458842824288314) (lf 104131) (lf 104131)) (node (lf 118501) (lf 12113699413004) (lf 118501) (lf 118501)) (node (lf 204071) (lf 8319478382252080) (lf 204071) (lf 204071))) (node (node (lf 14107824649) (lf 27681922072) (lf 14107824649) (lf 14107824649)) (node (lf 105037) (lf 16520087920716) (lf 105037) (lf 105037)) (node (lf 17074703682760) (lf 27938289676) (lf 17074703682760) (lf 17074703682760)) (lf 211297))) (node (node (node (lf 18632199) (lf 12803741611038) (lf 18632199) (lf 18632199)) (node (lf 64317077) (lf 24460684328) (lf 64317077) (lf 64317077)) (node (lf 15726848581) (lf 29975148586) (lf 15726848581) (lf 15726848581)) (node (lf 8813030826419378) (lf 16242534570040) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 18969802318852) (lf 13770118172736) (lf 18969802318852) (lf 18969802318852)) (node (lf 17070651) (lf 8458017653690422) (lf 17070651) (lf 17070651)) (node (lf 113363) (lf 5851894024521736) (lf 113363) (lf 113363)) (node (lf 6885977045520137278) (lf 15965226039334) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 7824008685366414) (lf 26862440472) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036082504795268) (lf 7262025213843520) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 26348652556) (lf 28627557) (lf 28627557)) (node (lf 205113) (lf 16793084132412) (lf 205113) (lf 205113))) (node (node (lf 28595725) (lf 14177439076382) (lf 28595725) (lf 28595725)) (node (lf 31867640517) (lf 8742247048732768) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 13078212672526) (lf 121453) (lf 121453)) (lf 201071))) (node (node (node (lf 19149321) (lf 26220194856) (lf 19149321) (lf 19149321)) (node (lf 5588619561984085014) (lf 17068231524392) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 42519) (lf 16246163167282) (lf 42519) (lf 42519)) (node (lf 33354359) (lf 16799538145390) (lf 33354359) (lf 33354359))) (node (node (lf 8138247) (lf 16519560749128) (lf 8138247) (lf 8138247)) (node (lf 25954186911) (lf 8459666921144374) (lf 25954186911) (lf 25954186911)) (node (lf 49757) (lf 11700580406280) (lf 49757) (lf 49757)) (node (lf 207763) (lf 13079533877290) (lf 207763) (lf 207763))) (node (node (lf 60115589) (lf 13219120837656) (lf 60115589) (lf 60115589)) (node (lf 10890807817) (lf 8742242753765440) (lf 10890807817) (lf 10890807817)) (node (lf 64342725) (lf 12666678561804) (lf 64342725) (lf 64342725)) (node (lf 209221) (lf 8390126299830352) (lf 209221) (lf 209221))) (node (node (lf 50160295) (lf 7049677465744414) (lf 50160295) (lf 50160295)) (node (lf 32132931271) (lf 28364526604) (lf 32132931271) (lf 32132931271)) (node (lf 15195756111) (lf 8315625528123406) (lf 15195756111) (lf 15195756111)) (lf 217465)))) (node (node (node (node (lf 71303) (lf 27700010019) (lf 71303) (lf 71303)) (node (lf 17064489) (lf 8458014432464926) (lf 17064489) (lf 17064489)) (node (lf 25469517) (lf 28364587050) (lf 25469517) (lf 25469517)) (node (lf 15195755089) (lf 13076581087252) (lf 15195755089) (lf 15195755089))) (node (node (lf 54337163) (lf 16517131430947) (lf 54337163) (lf 54337163)) (node (lf 16255308313) (lf 17070915889192) (lf 16255308313) (lf 16255308313)) (node (lf 111193) (lf 11288257239048) (lf 111193) (lf 111193)) (node (lf 65400565) (lf 12666411184164) (lf 65400565) (lf 65400565))) (node (node (lf 15480331) (lf 16521179750484) (lf 15480331) (lf 15480331)) (node (lf 50691745) (lf 7262024408537146) (lf 50691745) (lf 50691745)) (node (lf 24202299619416) (lf 15961199507464) (lf 24202299619416) (lf 24202299619416)) (node (lf 213279) (lf 16791205083184) (lf 213279) (lf 213279))) (node (node (lf 7661178377) (lf 15420031537176) (lf 7661178377) (lf 7661178377)) (node (lf 8177645701662856) (lf 7895482965728332) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 6489413298765219880) (lf 16241447165964) (lf 6489413298765219880) (lf 6489413298765219880)) (lf 214357))) (node (node (node (lf 18098693) (lf 28505319448) (lf 18098693) (lf 18098693)) (node (lf 48064147) (lf 8742238190362654) (lf 48064147) (lf 48064147)) (node (lf 15421268400328) (lf 15972892200996) (lf 15421268400328) (lf 15421268400328)) (node (lf 63298257) (lf 16240118650918) (lf 63298257) (lf 63298257))) (node (node (lf 18702438766600) (lf 14182433463354) (lf 18702438766600) (lf 18702438766600)) (node (lf 25684698795) (lf 12806283359286) (lf 25684698795) (lf 25684698795)) (node (lf 65385161) (lf 7328538151626760) (lf 65385161) (lf 65385161)) (node (lf 33752208570) (lf 8601226628356132) (lf 33752208570) (lf 33752208570))) (node (node (lf 57753748) (lf 12803044293656) (lf 57753748) (lf 57753748)) (node (lf 5840188786643076100) (lf 8741142436823098) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117411) (lf 21513644044) (lf 117411) (lf 117411)) (node (lf 203051) (lf 8316180115779634) (lf 203051) (lf 203051))) (node (node (lf 61699755) (lf 28487231512) (lf 61699755) (lf 61699755)) (node (lf 10891856397) (lf 14596210993230) (lf 10891856397) (lf 10891856397)) (node (lf 29152843) (lf 32779565068) (lf 29152843) (lf 29152843)) (lf 218465))) (node (node (node (lf 52236935) (lf 13770109259806) (lf 52236935) (lf 52236935)) (node (lf 64309909) (lf 14181197181992) (lf 64309909) (lf 64309909)) (node (lf 6128983214411523092) (lf 15352405205034) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 31779429) (lf 27959271484) (lf 31779429) (lf 31779429))) (node (node (lf 76435) (lf 14594751899712) (lf 76435) (lf 76435)) (node (lf 8740697655) (lf 7895342573983798) (lf 8740697655) (lf 8740697655)) (node (lf 128735) (lf 11288263542792) (lf 128735) (lf 128735)) (node (lf 63292097) (lf 6274935689863210) (lf 63292097) (lf 63292097))) (node (node (lf 59081377) (lf 33317474328) (lf 59081377) (lf 59081377)) (node (lf 20746823) (lf 8739768852584512) (lf 20746823) (lf 20746823)) (node (lf 28625477) (lf 11429454825484) (lf 28625477) (lf 28625477)) (node (lf 211265) (lf 15970863194172) (lf 211265) (lf 211265))) (node (node (lf 16015885) (lf 17063668109342) (lf 16015885) (lf 16015885)) (node (lf 16247379040970) (lf 21510530568) (lf 16247379040970) (lf 16247379040970)) (node (lf 28625485) (lf 16789064443918) (lf 28625485) (lf 28625485)) (lf 211313))) (node (node (node (lf 26879528068) (lf 26894700584) (lf 26879528068) (lf 26879528068)) (node (lf 6697699689188502) (lf 14595394670632) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 60951) (lf 28374507580) (lf 60951) (lf 60951)) (node (lf 33353319) (lf 11429460593700) (lf 33353319) (lf 33353319))) (node (node (lf 41758343) (lf 26876612643) (lf 41758343) (lf 41758343)) (node (lf 50165431) (lf 16517135130678) (lf 50165431) (lf 50165431)) (node (lf 59095765) (lf 6697143594672136) (lf 59095765) (lf 59095765)) (node (lf 213265) (lf 16240641865770) (lf 213265) (lf 213265))) (node (node (lf 10351222039006754) (lf 14593515615256) (lf 10351222039006754) (lf 10351222039006754)) (node (lf 5911824443228325896) (lf 8739769926326344) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29151847) (lf 12254897001484) (lf 29151847) (lf 29151847)) (lf 214345)) (node (node (lf 62750385) (lf 7894102402167838) (lf 62750385) (lf 62750385)) (node (lf 8389164252630158) (lf 28366627852) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17074802255) (lf 13488094214158) (lf 17074802255) (lf 17074802255)) (lf 201607)))) (node (node (node (node (lf 75403) (lf 24470383640) (lf 75403) (lf 75403)) (node (lf 29655601) (lf 7473126884546590) (lf 29655601) (lf 29655601)) (node (lf 29663817) (lf 29978869816) (lf 29663817) (lf 29663817)) (node (lf 15195230769) (lf 11704364717092) (lf 15195230769) (lf 15195230769))) (node (node (lf 54345359) (lf 17066889341987) (lf 54345359) (lf 54345359)) (node (lf 10985779033821208) (lf 30097850408) (lf 10985779033821208) (lf 10985779033821208)) (node (lf 23374361) (lf 18269345800) (lf 23374361) (lf 23374361)) (node (lf 65399513) (lf 13078728570916) (lf 65399513) (lf 65399513))) (node (node (lf 95899) (lf 16522790363232) (lf 95899) (lf 95899)) (node (lf 50684577) (lf 8739768047278138) (lf 50684577) (lf 50684577)) (node (lf 59093713) (lf 7331836686534664) (lf 59093713) (lf 59093713)) (node (lf 220447) (lf 8386960908909616) (lf 220447) (lf 220447))) (node (node (lf 6587435529) (lf 14595931543576) (lf 6587435529) (lf 6587435529)) (node (lf 28089931) (lf 7895895282591820) (lf 28089931) (lf 28089931)) (node (lf 33481412297) (lf 24711819276) (lf 33481412297) (lf 33481412297)) (lf 210263))) (node (node (node (lf 51712645) (lf 33337176088) (lf 51712645) (lf 51712645)) (node (lf 25146779283) (lf 13218583964712) (lf 25146779283) (lf 25146779283)) (node (lf 16522794080456) (lf 28363487270) (lf 16522794080456) (lf 16522794080456)) (node (lf 63296177) (lf 23664293936) (lf 63296177) (lf 63296177))) (node (node (lf 13380115) (lf 16517681700922) (lf 13380115) (lf 13380115)) (node (lf 33737762475) (lf 7472305472045110) (lf 33737762475) (lf 33737762475)) (node (lf 42571) (lf 12665894236168) (lf 42571) (lf 42571)) (node (lf 26129806186556) (lf 8174891259944998) (lf 26129806186556) (lf 26129806186556))) (node (node (lf 10069198377858070) (lf 14589757504536) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 30789702341) (lf 17067427819578) (lf 30789702341) (lf 30789702341)) (node (lf 124651) (lf 16237689055244) (lf 124651) (lf 124651)) (node (lf 202035) (lf 15967641958456) (lf 202035) (lf 202035))) (node (node (lf 16015915) (lf 17074673999896) (lf 16015915) (lf 16015915)) (node (lf 5984585725245949964) (lf 16520356356174) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 15970863194124) (lf 62248651) (lf 62248651)) (lf 200035))) (node (node (node (lf 43855495) (lf 15419376713758) (lf 43855495) (lf 43855495)) (node (lf 32795871380) (lf 17067426214952) (lf 32795871380) (lf 32795871380)) (node (lf 7755433910044820) (lf 16385210637354) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 64349909) (lf 16243339876414) (lf 64349909) (lf 64349909))) (node (node (lf 109205) (lf 16518897262656) (lf 109205) (lf 109205)) (node (lf 17062723127) (lf 7473267544726582) (lf 17062723127) (lf 17062723127)) (node (lf 108187) (lf 8596275067897864) (lf 108187) (lf 108187)) (node (lf 63029440) (lf 6908254392180778) (lf 63029440) (lf 63029440))) (node (node (lf 22051) (lf 13768341875736) (lf 22051) (lf 22051)) (node (lf 60658375) (lf 8458431312731200) (lf 60658375) (lf 60658375)) (node (lf 26511909) (lf 22027454476) (lf 26511909) (lf 26511909)) (node (lf 219457) (lf 16248963387452) (lf 219457) (lf 219457))) (node (node (lf 28604965) (lf 7049402587835422) (lf 28604965) (lf 28604965)) (node (lf 14919441995) (lf 14522662278152) (lf 14919441995) (lf 14919441995)) (node (lf 32408718029) (lf 11289068849166) (lf 32408718029) (lf 32408718029)) (lf 219505))) (node (node (node (lf 19668491) (lf 30115938344) (lf 19668491) (lf 19668491)) (node (lf 8668436978551958) (lf 26876612648) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 111303) (lf 32002333756) (lf 111303) (lf 111303)) (node (lf 65400503) (lf 6204153822991396) (lf 65400503) (lf 65400503))) (node (node (lf 7656975881) (lf 14595960645708) (lf 7656975881) (lf 7656975881)) (node (lf 13219823971486) (lf 7261199774810170) (lf 13219823971486) (lf 13219823971486)) (node (lf 113365) (lf 8315624722817032) (lf 113365) (lf 113365)) (node (lf 198933) (lf 8319477576945706) (lf 198933) (lf 198933))) (node (node (lf 48057991) (lf 24997557272) (lf 48057991) (lf 48057991)) (node (lf 27030030985) (lf 8458432386473032) (lf 27030030985) (lf 27030030985)) (node (lf 29150759) (lf 13491852301324) (lf 29150759) (lf 29150759)) (lf 211277)) (node (node (lf 62740135) (lf 7050089782607902) (lf 62740135) (lf 62740135)) (node (lf 13040393805) (lf 31730751500) (lf 13040393805) (lf 13040393805)) (node (lf 32409245391) (lf 8317824551395342) (lf 32409245391) (lf 32409245391)) (lf 215421))))) (node (node (node (node (node (lf 5639) (lf 211867) (lf 5639) (lf 5639)) (node (lf 13080367549582) (lf 8457464676646942) (lf 13080367549582) (lf 13080367549582)) (node (lf 21274185) (lf 29967808526) (lf 21274185) (lf 21274185)) (node (lf 62772943) (lf 21513664532) (lf 62772943) (lf 62772943))) (node (node (lf 39437) (lf 13425310200886) (lf 39437) (lf 39437)) (node (lf 16257413687) (lf 27413485608) (lf 16257413687) (lf 16257413687)) (node (lf 108183) (lf 16248990390376) (lf 108183) (lf 108183)) (node (lf 16271594041) (lf 6486041118662692) (lf 16271594041) (lf 16271594041))) (node (node (lf 5047131659050690568) (lf 27431599180) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 21998972991544) (lf 13219137093690) (lf 21998972991544) (lf 21998972991544)) (node (lf 48671) (lf 6697693350490120) (lf 48671) (lf 48671)) (node (lf 211225) (lf 8316179847344176) (lf 211225) (lf 211225))) (node (node (lf 6587436581) (lf 15418957791256) (lf 6587436581) (lf 6587436581)) (node (lf 31329723081) (lf 8459669337063496) (lf 31329723081) (lf 31329723081)) (node (lf 119401) (lf 12255702310924) (lf 119401) (lf 119401)) (lf 210255))) (node (node (node (lf 68101) (lf 24982090776) (lf 68101) (lf 68101)) (node (lf 63275697) (lf 7895889108576286) (lf 63275697) (lf 63275697)) (node (lf 30253883081) (lf 15346766466084) (lf 30253883081) (lf 30253883081)) (node (lf 12955628752379952) (lf 14315704852516) (lf 12955628752379952) (lf 12955628752379952))) (node (node (lf 12852745) (lf 13426116558906) (lf 12852745) (lf 12852745)) (node (lf 33336423094) (lf 7049680686969910) (lf 33336423094) (lf 33336423094)) (node (lf 23368217) (lf 5780013451320328) (lf 23368217) (lf 23368217)) (node (lf 128635) (lf 16377276037156) (lf 128635) (lf 128635))) (node (node (lf 49100427) (lf 32245342243) (lf 49100427) (lf 49100427)) (node (lf 38467) (lf 8739905486232634) (lf 38467) (lf 38467)) (node (lf 54887) (lf 8319473013542920) (lf 54887) (lf 54887)) (node (lf 208165) (lf 8177091625394224) (lf 208165) (lf 208165))) (node (node (lf 7663276553) (lf 15420836846616) (lf 7663276553) (lf 7663276553)) (node (lf 61710027) (lf 8741144852742220) (lf 61710027) (lf 61710027)) (node (lf 17074703682788) (lf 16792278822924) (lf 17074703682788) (lf 17074703682788)) (lf 215387))) (node (node (node (lf 3936775) (lf 26213896222) (lf 3936775) (lf 3936775)) (node (lf 64320179) (lf 15417615608872) (lf 64320179) (lf 64320179)) (node (lf 124627) (lf 14523744937002) (lf 124627) (lf 124627)) (node (lf 65923827) (lf 16241729263666) (lf 65923827) (lf 65923827))) (node (node (lf 76309) (lf 24997561914) (lf 76309) (lf 76309)) (node (lf 17205014647962) (lf 7191380249055286) (lf 17205014647962) (lf 17205014647962)) (node (lf 63003) (lf 15964429144072) (lf 63003) (lf 63003)) (node (lf 13449173917023294) (lf 8316178505166886) (lf 13449173917023294) (lf 13449173917023294))) (node (node (lf 7821947101064334) (lf 24441802776) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 28642216581) (lf 8458018995867712) (lf 28642216581) (lf 28642216581)) (node (lf 100003) (lf 24738033676) (lf 100003) (lf 100003)) (node (lf 219447) (lf 14319173532732) (lf 219447) (lf 219447))) (node (node (lf 28595749) (lf 13215362732062) (lf 28595749) (lf 28595749)) (node (lf 31863445189) (lf 8742245438120020) (lf 31863445189) (lf 31863445189)) (node (lf 65918635) (lf 11291506264078) (lf 65918635) (lf 65918635)) (lf 207209))) (node (node (node (lf 19141125) (lf 24441802787) (lf 19141125) (lf 19141125)) (node (lf 8470687271) (lf 14594320924712) (lf 8470687271) (lf 8470687271)) (node (lf 61017) (lf 15352406777904) (lf 61017) (lf 61017)) (node (lf 17075377129684) (lf 16248977021032) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 6565383) (lf 14595423774792) (lf 6565383) (lf 6565383)) (node (lf 17062194719) (lf 8458842287417398) (lf 17062194719) (lf 17062194719)) (node (lf 113245) (lf 8174200038640648) (lf 113245) (lf 113245)) (node (lf 201987) (lf 12254899627050) (lf 201987) (lf 201987))) (node (node (lf 91811) (lf 16517131430936) (lf 91811) (lf 91811)) (node (lf 102985) (lf 14594331945024) (lf 102985) (lf 102985)) (node (lf 64346853) (lf 16377276024844) (lf 64346853) (lf 64346853)) (node (lf 202053) (lf 8390123883911230) (lf 202053) (lf 202053))) (node (node (lf 50160299) (lf 8738252460682270) (lf 50160299) (lf 50160299)) (node (lf 6020685853485732878) (lf 28362950668) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 31871060172) (lf 8315213211259918) (lf 31871060172) (lf 31871060172)) (lf 213369)))) (node (node (node (node (lf 75397) (lf 219519) (lf 75397) (lf 75397)) (node (lf 16380783053966) (lf 7261745772531742) (lf 16380783053966) (lf 16380783053966)) (node (lf 13040392777) (lf 14522665423892) (lf 13040392777) (lf 13040392777)) (node (lf 15195757161) (lf 12114507882516) (lf 15195757161) (lf 15195757161))) (node (node (lf 20725263) (lf 14182432414774) (lf 20725263) (lf 20725263)) (node (lf 8739115545) (lf 27681922088) (lf 8739115545) (lf 8739115545)) (node (lf 102039) (lf 16799283079276) (lf 102039) (lf 102039)) (node (lf 13237654830231608) (lf 8315628480913444) (lf 13237654830231608) (lf 13237654830231608))) (node (node (lf 8140307) (lf 17070130262094) (lf 8140307) (lf 8140307)) (node (lf 25954185889) (lf 8458018190561338) (lf 25954185889) (lf 25954185889)) (node (lf 115297) (lf 13074970474504) (lf 115297) (lf 115297)) (node (lf 218393) (lf 15966568216624) (lf 218393) (lf 218393))) (node (node (lf 7663276583) (lf 14045636759576) (lf 7663276583) (lf 7663276583)) (node (lf 8177095005538440) (lf 16519551049800) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 15194165801) (lf 13492657610764) (lf 15194165801) (lf 15194165801)) (lf 221519))) (node (node (node (lf 18092549) (lf 26894700568) (lf 18092549) (lf 18092549)) (node (lf 10774259678340642) (lf 8459663699918878) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 32401365705) (lf 14524548673572) (lf 32401365705) (lf 32401365705)) (node (lf 63299249) (lf 12666705834022) (lf 63299249) (lf 63299249))) (node (node (lf 21240329) (lf 14044994508858) (lf 21240329) (lf 21240329)) (node (lf 8202774059) (lf 7894105623393334) (lf 8202774059) (lf 8202774059)) (node (lf 65385173) (lf 8313288260590600) (lf 65385173) (lf 65385173)) (node (lf 33355323) (lf 8317827504185380) (lf 33355323) (lf 33355323))) (node (node (lf 29569922196) (lf 33337179256) (lf 29569922196) (lf 29569922196)) (node (lf 100933) (lf 8740317803096122) (lf 100933) (lf 100933)) (node (lf 120549) (lf 19074653196) (lf 120549) (lf 120549)) (node (lf 207143) (lf 8389847126954032) (lf 207143) (lf 207143))) (node (node (lf 87595) (lf 15421642156056) (lf 87595) (lf 87595)) (node (lf 14651005515) (lf 17069843738700) (lf 14651005515) (lf 14651005515)) (node (lf 17074703681736) (lf 31165806604) (lf 17074703681736) (lf 17074703681736)) (lf 213345))) (node (node (node (lf 37556871) (lf 13425303909406) (lf 37556871) (lf 37556871)) (node (lf 48581269) (lf 13219120837672) (lf 48581269) (lf 48581269)) (node (lf 15725791765) (lf 14525355555882) (lf 15725791765) (lf 15725791765)) (node (lf 125557) (lf 16792290388024) (lf 125557) (lf 125557))) (node (node (lf 18977856170514) (lf 14044996081728) (lf 18977856170514) (lf 18977856170514)) (node (lf 31291) (lf 8739492632498230) (lf 31291) (lf 31291)) (node (lf 113355) (lf 5992631513925640) (lf 113355) (lf 113355)) (node (lf 65397473) (lf 16240104994854) (lf 65397473) (lf 65397473))) (node (node (lf 50676383) (lf 27400359960) (lf 50676383) (lf 50676383)) (node (lf 8036632260609156) (lf 7473131447949376) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 27959271436) (lf 30724709) (lf 30724709)) (node (lf 207161) (lf 14319978842172) (lf 207161) (lf 207161))) (node (node (lf 16015909) (lf 14589757509662) (lf 16015909) (lf 16015909)) (node (lf 8318658068976836) (lf 16522772275296) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 29678157) (lf 14315163262990) (lf 29678157) (lf 29678157)) (lf 203119))) (node (node (node (lf 19157513) (lf 25007256616) (lf 19157513) (lf 19157513)) (node (lf 5588619561848556566) (lf 25802866728) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 48663) (lf 28368205880) (lf 48663) (lf 48663)) (node (lf 31780455) (lf 5992772710976548) (lf 31780455) (lf 31780455))) (node (node (lf 14433815) (lf 16519547359299) (lf 14433815) (lf 14433815)) (node (lf 50691767) (lf 8741141899952182) (lf 50691767) (lf 50691767)) (node (lf 24422989) (lf 7330049980126216) (lf 24422989) (lf 24422989)) (node (lf 208131) (lf 13491852310570) (lf 208131) (lf 208131))) (node (node (lf 30644978820) (lf 13768878748696) (lf 30644978820) (lf 30644978820)) (node (lf 14112033289) (lf 16518477307968) (lf 14112033289) (lf 14112033289)) (node (lf 64342693) (lf 22295890956) (lf 64342693) (lf 64342693)) (node (lf 206151) (lf 8390129521055848) (lf 206151) (lf 206151))) (node (node (lf 46485135) (lf 7190414955148318) (lf 46485135) (lf 46485135)) (node (lf 8389164252632262) (lf 29975139340) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195754063) (lf 12663458394126) (lf 15195754063) (lf 15195754063)) (lf 219513)))) (node (node (node (node (lf 75399) (lf 26213891096) (lf 75399) (lf 75399)) (node (lf 25129) (lf 8739489411272734) (lf 25129) (lf 25129)) (node (lf 29663821) (lf 29975199786) (lf 29663821) (lf 29663821)) (node (lf 15195755057) (lf 14313536387092) (lf 15195755057) (lf 15195755057))) (node (node (lf 41754247) (lf 16517144830006) (lf 41754247) (lf 41754247)) (node (lf 10981929802813464) (lf 28487231528) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 25473621) (lf 11700575672328) (lf 25473621) (lf 25473621)) (node (lf 65400553) (lf 7331015810904100) (lf 65400553) (lf 65400553))) (node (node (lf 81563) (lf 17070935568468) (lf 81563) (lf 81563)) (node (lf 25952608929) (lf 7473130642643002) (lf 25952608929) (lf 25952608929)) (node (lf 24202299619408) (lf 16236078462984) (lf 24202299619408) (lf 24202299619408)) (node (lf 215327) (lf 6909217270168624) (lf 215327) (lf 215327))) (node (node (lf 14107824679) (lf 17069305270296) (lf 14107824679) (lf 14107824679)) (node (lf 104011) (lf 8458432923343948) (lf 104011) (lf 104011)) (node (lf 6489131342348980264) (lf 16378886643724) (lf 6489131342348980264) (lf 6489131342348980264)) (lf 217429))) (node (node (node (lf 18106885) (lf 30115938328) (lf 18106885) (lf 18106885)) (node (lf 63794867) (lf 16513913905182) (lf 63794867) (lf 63794867)) (node (lf 16520780028104) (lf 16246159497252) (lf 16520780028104) (lf 16520780028104)) (node (lf 63298225) (lf 12117486886954) (lf 63298225) (lf 63298225))) (node (node (lf 18702447680524) (lf 14593515615267) (lf 18702447680524) (lf 18702447680524)) (node (lf 25684694683) (lf 7050093003833398) (lf 25684694683) (lf 25684694683)) (node (lf 47691) (lf 11291504691208) (lf 47691) (lf 47691)) (node (lf 30726717) (lf 6486041387098150) (lf 30726717) (lf 30726717))) (node (node (lf 81439) (lf 13215362726936) (lf 81439) (lf 81439)) (node (lf 5840189336398889988) (lf 15418160365626) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120551) (lf 11702186289164) (lf 120551) (lf 120551)) (node (lf 216365) (lf 13081412925496) (lf 216365) (lf 216365))) (node (node (lf 61691531) (lf 16522768597016) (lf 61691531) (lf 61691531)) (node (lf 14649952781) (lf 8459670142369870) (lf 14649952781) (lf 14649952781)) (node (lf 29152811) (lf 16243326221324) (lf 29152811) (lf 29152811)) (lf 220075))) (node (node (node (lf 39657095) (lf 14044987168798) (lf 39657095) (lf 39657095)) (node (lf 24742807700) (lf 14593515615272) (lf 24742807700) (lf 24742807700)) (node (lf 32941386389) (lf 15971283161130) (lf 32941386389) (lf 32941386389)) (node (lf 31779413) (lf 31717382204) (lf 31779413) (lf 31779413))) (node (node (lf 55913107) (lf 15418975371328) (lf 55913107) (lf 55913107)) (node (lf 8740697631) (lf 8458292531599414) (lf 8740697631) (lf 8740697631)) (node (lf 114331) (lf 7329637663262728) (lf 114331) (lf 114331)) (node (lf 65134816) (lf 6486041923969066) (lf 65134816) (lf 65134816))) (node (node (lf 30115185310) (lf 33050648) (lf 30115185310) (lf 30115185310)) (node (lf 20745735) (lf 14044576127040) (lf 20745735) (lf 20745735)) (node (lf 28625445) (lf 11704333781004) (lf 28625445) (lf 28625445)) (node (lf 213313) (lf 16245742149692) (lf 213313) (lf 213313))) (node (node (lf 28604977) (lf 21239451678) (lf 28604977) (lf 28604977)) (node (lf 16247378252996) (lf 29972566024) (lf 16247378252996) (lf 16247378252996)) (node (lf 55909) (lf 5851894829828110) (lf 55909) (lf 55909)) (lf 213361))) (node (node (node (lf 52499078) (lf 27431573544) (lf 52499078) (lf 52499078)) (node (lf 8668436978558118) (lf 15420031537192) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 6165082517612825622) (lf 29985120316) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 33353271) (lf 7329778860313636) (lf 33353271) (lf 33353271))) (node (node (lf 48053911) (lf 26894728264) (lf 48053911) (lf 48053911)) (node (lf 25684700831) (lf 17066890948662) (lf 25684700831) (lf 25684700831)) (node (lf 59095757) (lf 6908249828777992) (lf 59095757) (lf 59095757)) (node (lf 216337) (lf 16790399776810) (lf 216337) (lf 216337))) (node (node (lf 10351220159693830) (lf 15418152481816) (lf 10351220159693830) (lf 10351220159693830)) (node (lf 5912387942937561096) (lf 14045649868872) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 27577927) (lf 12667215434764) (lf 27577927) (lf 27577927)) (lf 216393)) (node (node (lf 62743183) (lf 8457052359783454) (lf 62743183) (lf 62743183)) (node (lf 8389164117101710) (lf 28368203788) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 12886153900119142) (lf 14312731080718) (lf 12886153900119142) (lf 12886153900119142)) (lf 211325)))) (node (node (node (node (lf 83595) (lf 24445217816) (lf 83595) (lf 83595)) (node (lf 57905) (lf 7895339352758302) (lf 57905) (lf 57905)) (node (lf 29672017) (lf 58540092) (lf 29672017) (lf 29672017)) (node (lf 15195218481) (lf 12116681580580) (lf 15195218481) (lf 15195218481))) (node (node (lf 14177456166022) (lf 17066889348662) (lf 14177456166022) (lf 14177456166022)) (node (lf 50688695) (lf 17074673999912) (lf 50688695) (lf 50688695)) (node (lf 25473609) (lf 14311925749768) (lf 25473609) (lf 25473609)) (node (lf 65399481) (lf 13491047004196) (lf 65399481) (lf 65399481))) (node (node (lf 41760403) (lf 17072546181216) (lf 41760403) (lf 41760403)) (node (lf 13288408703136) (lf 14043770820666) (lf 13288408703136) (lf 13288408703136)) (node (lf 59093665) (lf 8177086256685064) (lf 59093665) (lf 59093665)) (node (lf 198949) (lf 8598067143015472) (lf 198949) (lf 198949))) (node (node (lf 14105727525) (lf 15420568410136) (lf 14105727525) (lf 14105727525)) (node (lf 5948486421909898250) (lf 8458845240207436) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 33483510501) (lf 13493731356684) (lf 33483510501) (lf 33483510501)) (lf 214359))) (node (node (node (lf 43330181) (lf 33048088) (lf 43330181) (lf 43330181)) (node (lf 32664022707) (lf 13768341875752) (lf 32664022707) (lf 32664022707)) (node (lf 43603) (lf 15972892725286) (lf 43603) (lf 43603)) (node (lf 63283889) (lf 13080364874800) (lf 63283889) (lf 63283889))) (node (node (lf 39660179) (lf 16518895689786) (lf 39660179) (lf 39660179)) (node (lf 13081846043802) (lf 7894517940256822) (lf 13081846043802) (lf 13081846043802)) (node (lf 63059) (lf 21510518792) (lf 63059) (lf 63059)) (node (lf 26129806178364) (lf 8315628749348902) (lf 26129806178364) (lf 26129806178364))) (node (node (lf 10069198377858062) (lf 15414394371096) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 27567426181) (lf 7191381591232576) (lf 27567426181) (lf 27567426181)) (node (lf 120515) (lf 22053668876) (lf 120515) (lf 120515)) (node (lf 207155) (lf 16242520913976) (lf 207155) (lf 207155))) (node (node (lf 12867085) (lf 32245342232) (lf 12867085) (lf 12867085)) (node (lf 5984586550283113484) (lf 17070112174158) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248619) (lf 16245742149644) (lf 62248619) (lf 62248619)) (lf 204131))) (node (node (node (lf 52252295) (lf 16518888349726) (lf 52252295) (lf 52252295)) (node (lf 32797444244) (lf 24997557288) (lf 32797444244) (lf 32797444244)) (node (lf 8600134121530516) (lf 16795916888106) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 33484557013) (lf 16793095694398) (lf 33484557013) (lf 33484557013))) (node (node (lf 55913093) (lf 17068653080640) (lf 55913093) (lf 55913093)) (node (lf 17062723103) (lf 8458429970553910) (lf 17062723103) (lf 17062723103)) (node (lf 128715) (lf 6203875186985992) (lf 128715) (lf 128715)) (node (lf 33349025984) (lf 7330466860392490) (lf 33349025984) (lf 33349025984))) (node (node (lf 26147) (lf 14043220831256) (lf 26147) (lf 26147)) (node (lf 52792967) (lf 8739906291539008) (lf 52792967) (lf 52792967)) (node (lf 62247653) (lf 13078728558604) (lf 62247653) (lf 62247653)) (node (lf 220481) (lf 16386939738172) (lf 220481) (lf 220481))) (node (node (lf 28592653) (lf 7260508821941278) (lf 28592653) (lf 28592653)) (node (lf 14919441991) (lf 28355622920) (lf 14919441991) (lf 14919441991)) (node (lf 16524545476812) (lf 8174063404992526) (lf 16524545476812) (lf 16524545476812)) (lf 221553))) (node (node (node (lf 44899979) (lf 32263430184) (lf 44899979) (lf 44899979)) (node (lf 8668436843023510) (lf 14595931543592) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126681) (lf 32804497468) (lf 126681) (lf 126681)) (node (lf 64874167) (lf 11704338502692) (lf 64874167) (lf 64874167))) (node (node (lf 7656974857) (lf 15420594372684) (lf 7656974857) (lf 7656974857)) (node (lf 98881) (lf 7472306008916026) (lf 98881) (lf 98881)) (node (lf 113357) (lf 8385993467518984) (lf 113357) (lf 113357)) (node (lf 199957) (lf 12255704933424) (lf 199957) (lf 199957))) (node (node (lf 60649127) (lf 13769684058136) (lf 60649127) (lf 60649127)) (node (lf 31327621831) (lf 8739907365280840) (lf 31327621831) (lf 31327621831)) (node (lf 27037223) (lf 14316489167884) (lf 27037223) (lf 27037223)) (lf 212301)) (node (node (lf 50157199) (lf 7190827272011806) (lf 50157199) (lf 50157199)) (node (lf 15187877453) (lf 32804497420) (lf 15187877453) (lf 15187877453)) (node (lf 63299307) (lf 8388193296097294) (lf 63299307) (lf 63299307)) (lf 217469))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213375) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 16380783056038) (lf 8738939655454750) (lf 16380783056038) (lf 16380783056038)) (node (lf 15192072783) (lf 15352397864974) (lf 15192072783) (lf 15192072783)) (node (lf 62770895) (lf 16239310198804) (lf 62770895) (lf 62770895))) (node (node (lf 73231) (lf 13426115510326) (lf 73231) (lf 73231)) (node (lf 7664849433) (lf 15420836846632) (lf 7664849433) (lf 7664849433)) (node (lf 126687) (lf 16248993536104) (lf 126687) (lf 126687)) (node (lf 16271069753) (lf 12116655366180) (lf 16271069753) (lf 16271069753))) (node (node (lf 9857679021583368) (lf 14596229081166) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 21998972991536) (lf 7261749530628154) (lf 21998972991536) (lf 21998972991536)) (node (lf 115423) (lf 7331012052807688) (lf 115423) (lf 115423)) (node (lf 213273) (lf 13080339183664) (lf 213273) (lf 213273))) (node (node (lf 7661178405) (lf 16518473613336) (lf 7661178405) (lf 7661178405)) (node (lf 31327621769) (lf 8741144315871304) (lf 31327621769) (lf 31327621769)) (node (lf 16267921961) (lf 12668020744204) (lf 16267921961) (lf 16267921961)) (lf 213327))) (node (node (node (lf 3412485) (lf 26221245464) (lf 3412485) (lf 3412485)) (node (lf 63013041) (lf 8458839066191902) (lf 63013041) (lf 63013041)) (node (lf 32401366729) (lf 14522669618212) (lf 32401366729) (lf 32401366729)) (node (lf 63299309) (lf 15964972306468) (lf 63299309) (lf 63299309))) (node (node (lf 21241353) (lf 13768878748707) (lf 21241353) (lf 21241353)) (node (lf 95803) (lf 7190418176373814) (lf 95803) (lf 95803)) (node (lf 31765017) (lf 5991119685426184) (lf 31765017) (lf 31765017)) (node (lf 65147) (lf 16789594470436) (lf 65147) (lf 65147))) (node (node (lf 42284693) (lf 32255048816) (lf 42284693) (lf 42284693)) (node (lf 101059) (lf 14181209775162) (lf 101059) (lf 101059)) (node (lf 58983) (lf 21512068108) (lf 58983) (lf 58983)) (node (lf 197927) (lf 8317829114798128) (lf 197927) (lf 197927))) (node (node (lf 14107828777) (lf 16520352668696) (lf 14107828777) (lf 14107828777)) (node (lf 54367883) (lf 15420576284748) (lf 54367883) (lf 54367883)) (node (lf 16524007557320) (lf 25517651980) (lf 16524007557320) (lf 16524007557320)) (lf 218459))) (node (node (node (lf 10228231) (lf 12528863702046) (lf 10228231) (lf 10228231)) (node (lf 47008405) (lf 16517131430952) (lf 47008405) (lf 47008405)) (node (lf 108179) (lf 14524550246442) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 24738035768) (lf 64349875) (lf 64349875))) (node (node (lf 11415071251) (lf 26221280314) (lf 11415071251) (lf 11415071251)) (node (lf 8809174868251802) (lf 7472855227863094) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6237280849675981850) (lf 16239307053064) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 13449173914926142) (lf 13078997006374) (lf 13449173914926142) (lf 13449173914926142))) (node (node (lf 7824008820896918) (lf 24979722264) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 8036632798268098) (lf 8739493974675520) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8530729332999330) (lf 41973772) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 198969) (lf 15968447265852) (lf 198969) (lf 198969))) (node (node (lf 16012813) (lf 13765120643102) (lf 16012813) (lf 16012813)) (node (lf 31864494789) (lf 16521161662548) (lf 31864494789) (lf 31864494789)) (node (lf 61707947) (lf 12116139991054) (lf 61707947) (lf 61707947)) (lf 209257))) (node (node (node (lf 9804452357) (lf 24470383656) (lf 9804452357) (lf 9804452357)) (node (lf 8470160935) (lf 15418957791272) (lf 8470160935) (lf 8470160935)) (node (lf 45591) (lf 16246162642992) (lf 45591) (lf 45591)) (node (lf 126583) (lf 16386952846444) (lf 126583) (lf 126583))) (node (node (lf 14430743) (lf 15420057501768) (lf 14430743) (lf 14430743)) (node (lf 25954186935) (lf 8740317266225206) (lf 25954186935) (lf 25954186935)) (node (lf 25475669) (lf 8314937528044552) (lf 25475669) (lf 25475669)) (node (lf 204035) (lf 12667216490538) (lf 204035) (lf 204035))) (node (node (lf 84517) (lf 17066889341976) (lf 84517) (lf 84517)) (node (lf 14112034373) (lf 8741143242129472) (lf 14112034373) (lf 14112034373)) (node (lf 62245573) (lf 16789594458124) (lf 62245573) (lf 62245573)) (node (lf 204101) (lf 8319482677219408) (lf 204101) (lf 204101))) (node (node (lf 46487183) (lf 12528184224798) (lf 46487183) (lf 46487183)) (node (lf 6020685853485730830) (lf 29973563404) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 32274499788) (lf 12113702576142) (lf 32274499788) (lf 32274499788)) (lf 214393)))) (node (node (node (node (lf 83589) (lf 221567) (lf 83589) (lf 83589)) (node (lf 16380781481102) (lf 7472852006637598) (lf 16380781481102) (lf 16380781481102)) (node (lf 21273161) (lf 29973626916) (lf 21273161) (lf 21273161)) (node (lf 15195757137) (lf 6697145205284884) (lf 15195757137) (lf 15195757137))) (node (node (lf 41754251) (lf 14594749278262) (lf 41754251) (lf 41754251)) (node (lf 16257413673) (lf 15421642156072) (lf 16257413673) (lf 16257413673)) (node (lf 126615) (lf 9776422983688) (lf 126615) (lf 126615)) (node (lf 13237654827085880) (lf 8385997225615396) (lf 13237654827085880) (lf 13237654827085880))) (node (node (lf 8140299) (lf 27700034638) (lf 8140299) (lf 8140299)) (node (lf 50691769) (lf 8739493169369146) (lf 50691769) (lf 50691769)) (node (lf 12391577405141072) (lf 13487288907784) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 220441) (lf 16241447172144) (lf 220441) (lf 220441))) (node (node (lf 6587436553) (lf 14183076237336) (lf 6587436553) (lf 6587436553)) (node (lf 8177644761352328) (lf 17069306867784) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16267907625) (lf 14317294477324) (lf 16267907625) (lf 16267907625)) (lf 211285))) (node (node (node (lf 5511685) (lf 27431573528) (lf 5511685) (lf 5511685)) (node (lf 10774259677545490) (lf 8741138678726686) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32405562061) (lf 28362962980) (lf 32405562061) (lf 32405562061)) (node (lf 63298281) (lf 22322116646) (lf 63298281) (lf 63298281))) (node (node (lf 21258765) (lf 14181197181987) (lf 21258765) (lf 21258765)) (node (lf 8471209515) (lf 8457055581008950) (lf 8471209515) (lf 8471209515)) (node (lf 59093705) (lf 8594763239398408) (lf 59093705) (lf 59093705)) (node (lf 65922747) (lf 8319476771639332) (lf 65922747) (lf 65922747))) (node (node (lf 57753754) (lf 21216902168) (lf 57753754) (lf 57753754)) (node (lf 11428729413) (lf 14593526638650) (lf 11428729413) (lf 11428729413)) (node (lf 124645) (lf 14312731057164) (lf 124645) (lf 124645)) (node (lf 208167) (lf 8390122004863024) (lf 208167) (lf 208167))) (node (node (lf 10492234942923786) (lf 16521157978136) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 14649955909) (lf 7895895551027278) (lf 14649955909) (lf 14649955909)) (node (lf 29153899) (lf 31703726092) (lf 29153899) (lf 29153899)) (lf 215393))) (node (node (node (lf 39654023) (lf 13426109218846) (lf 39654023) (lf 39654023)) (node (lf 64320165) (lf 13768878748712) (lf 64320165) (lf 64320165)) (node (lf 6128983214411523140) (lf 14526160865322) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 16271074901) (lf 25543343164) (lf 16271074901) (lf 16271074901))) (node (node (lf 18977855382532) (lf 14182024780864) (lf 18977855382532) (lf 18977855382532)) (node (lf 33341) (lf 13768356040758) (lf 33341) (lf 33341)) (node (lf 128733) (lf 6203737748031496) (lf 128733) (lf 128733)) (node (lf 65397441) (lf 8177090283216934) (lf 65397441) (lf 65397441))) (node (node (lf 59064991) (lf 28476198936) (lf 59064991) (lf 59064991)) (node (lf 8036632797480068) (lf 7895343916161088) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 31717382156) (lf 27576901) (lf 27576901)) (node (lf 210235) (lf 15969252575292) (lf 210235) (lf 210235))) (node (node (lf 12864013) (lf 15414394376222) (lf 12864013) (lf 12864013)) (node (lf 15146256012484) (lf 17072528093280) (lf 15146256012484) (lf 15146256012484)) (node (lf 57965) (lf 16239308625934) (lf 57965) (lf 57965)) (lf 205711))) (node (node (node (lf 9808654857) (lf 26221245480) (lf 9808654857) (lf 9808654857)) (node (lf 24878337687) (lf 14045636759592) (lf 24878337687) (lf 24878337687)) (node (lf 60999) (lf 16246164740152) (lf 60999) (lf 60999)) (node (lf 31780407) (lf 6203878945082404) (lf 31780407) (lf 31780407))) (node (node (lf 41758355) (lf 16519569137736) (lf 41758355) (lf 41758355)) (node (lf 25954184863) (lf 15417623494710) (lf 25954184863) (lf 25954184863)) (node (lf 47701) (lf 6486037360566280) (lf 47701) (lf 47701)) (node (lf 222127) (lf 14316489177130) (lf 222127) (lf 222127))) (node (node (lf 85543) (lf 14043757704216) (lf 85543) (lf 85543)) (node (lf 14114132489) (lf 7895344989902920) (lf 14114132489) (lf 14114132489)) (node (lf 60132005) (lf 16240104983564) (lf 60132005) (lf 60132005)) (node (lf 211273) (lf 8601235755161704) (lf 211273) (lf 211273))) (node (node (lf 62743207) (lf 7260783699850270) (lf 62743207) (lf 62743207)) (node (lf 7825252091006094) (lf 28366102540) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17075330639) (lf 8316175283941390) (lf 17075330639) (lf 17075330639)) (lf 221561)))) (node (node (node (node (lf 83591) (lf 51138584) (lf 83591) (lf 83591)) (node (lf 29647401) (lf 13765134815262) (lf 29647401) (lf 29647401)) (node (lf 15192072777) (lf 29976772656) (lf 15192072777) (lf 15192072777)) (node (lf 15195742769) (lf 16237689075732) (lf 15195742769) (lf 15195742769))) (node (node (lf 27824823943) (lf 16517131437622) (lf 27824823943) (lf 27824823943)) (node (lf 10985779033828392) (lf 16522768597032) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 23374409) (lf 12112894105608) (lf 23374409) (lf 23374409)) (node (lf 65400505) (lf 8175440747327524) (lf 65400505) (lf 65400505))) (node (node (lf 79507) (lf 28505341012) (lf 79507) (lf 79507)) (node (lf 50688689) (lf 7895343110854714) (lf 50688689) (lf 50688689)) (node (lf 24202299617360) (lf 16785836374024) (lf 24202299617360) (lf 24202299617360)) (node (lf 217375) (lf 8175854674803760) (lf 217375) (lf 217375))) (node (node (lf 14103629321) (lf 26876612632) (lf 14103629321) (lf 14103629321)) (node (lf 20748875) (lf 8739907902151756) (lf 20748875) (lf 20748875)) (node (lf 6489412817325690920) (lf 16791205077004) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 218453))) (node (node (node (lf 39129733) (lf 32255041560) (lf 39129733) (lf 39129733)) (node (lf 49112723) (lf 17063669723166) (lf 49112723) (lf 49112723)) (node (lf 16522794081484) (lf 16795915315236) (lf 16522794081484) (lf 16522794081484)) (node (lf 32408707761) (lf 22858987562) (lf 32408707761) (lf 32408707761))) (node (node (lf 18702447680520) (lf 14594750326842) (lf 18702447680520) (lf 18702447680520)) (node (lf 33738815147) (lf 7190830493237302) (lf 33738815147) (lf 33738815147)) (node (lf 63069) (lf 11703821554696) (lf 63069) (lf 63069)) (node (lf 30718525) (lf 12116923801638) (lf 30718525) (lf 30718525))) (node (node (lf 8463857175) (lf 13765120637976) (lf 8463857175) (lf 8463857175)) (node (lf 5840189336935760900) (lf 8742241948459066) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124647) (lf 12114504722444) (lf 124647) (lf 124647)) (node (lf 197939) (lf 13493731358776) (lf 197939) (lf 197939))) (node (node (lf 16105366963338) (lf 17072526508056) (lf 16105366963338) (lf 16105366963338)) (node (lf 5984586550283113540) (lf 15420844720206) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 14319978842124) (lf 62773995) (lf 62773995)) (lf 221537))) (node (node (node (lf 43851399) (lf 14182426123294) (lf 43851399) (lf 43851399)) (node (lf 32797451428) (lf 15418152481832) (lf 32797451428) (lf 32797451428)) (node (lf 32939281045) (lf 16246161070122) (lf 32939281045) (lf 32939281045)) (node (lf 30722645) (lf 31985818684) (lf 30722645) (lf 30722645))) (node (node (lf 76421) (lf 15419385626688) (lf 76421) (lf 76421)) (node (lf 17062723131) (lf 8739767510407222) (lf 17062723131) (lf 17062723131)) (node (lf 108235) (lf 8174062599686152) (lf 108235) (lf 108235)) (node (lf 65134784) (lf 12117460672554) (lf 65134784) (lf 65134784))) (node (node (lf 18979) (lf 12806265531416) (lf 18979) (lf 18979)) (node (lf 5876288089845695494) (lf 7473268886903872) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 30722629) (lf 12116652214284) (lf 30722629) (lf 30722629)) (node (lf 215361) (lf 16383181627452) (lf 215361) (lf 215361))) (node (node (lf 28598797) (lf 6556821374921758) (lf 28598797) (lf 28598797)) (node (lf 16247379040964) (lf 15346490689544) (lf 16247379040964) (lf 16247379040964)) (node (lf 55885) (lf 5992632319232014) (lf 55885) (lf 55885)) (lf 216433))) (node (node (node (lf 52499076) (lf 27700010024) (lf 52499076) (lf 52499076)) (node (lf 8668436978558102) (lf 16519547359272) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 111315) (lf 31193878588) (lf 111315) (lf 111315)) (node (lf 65400563) (lf 8174203796737060) (lf 65400563) (lf 65400563))) (node (node (lf 48049799) (lf 14183643782220) (lf 48049799) (lf 48049799)) (node (lf 50165407) (lf 7050093540704314) (lf 50165407) (lf 50165407)) (node (lf 115421) (lf 7330462296989704) (lf 115421) (lf 115421)) (node (lf 218385) (lf 8316591358901290) (lf 218385) (lf 218385))) (node (node (lf 5299825683971458054) (lf 16517668303896) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 5912387943877872648) (lf 7473269960645704) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 27577895) (lf 22832763916) (lf 27577895) (lf 27577895)) (lf 203083)) (node (node (lf 50157223) (lf 8738527338591262) (lf 50157223) (lf 50157223)) (node (lf 107089) (lf 55343116) (lf 107089) (lf 107089)) (node (lf 12885191691914318) (lf 15962004813838) (lf 12885191691914318) (lf 12885191691914318)) (lf 212349)))) (node (node (node (node (lf 99979) (lf 26220194840) (lf 99979) (lf 99979)) (node (lf 17064489) (lf 8739764289181726) (lf 17064489) (lf 17064489)) (node (lf 28105874121) (lf 29980442686) (lf 28105874121) (lf 28105874121)) (node (lf 15194169905) (lf 12666437398564) (lf 15194169905) (lf 15194169905))) (node (node (lf 3938825) (lf 17068650459190) (lf 3938825) (lf 3938825)) (node (lf 65368759) (lf 32245342248) (lf 65368759) (lf 65368759)) (node (lf 31769177) (lf 16236078438408) (lf 31769177) (lf 31769177)) (node (lf 65393337) (lf 14315683870756) (lf 65393337) (lf 65393337))) (node (node (lf 41760395) (lf 30107565152) (lf 41760395) (lf 41760395)) (node (lf 99907) (lf 7473268081597498) (lf 99907) (lf 99907)) (node (lf 59089569) (lf 8317823746088968) (lf 59089569) (lf 59089569)) (node (lf 199973) (lf 7331842055243824) (lf 199973) (lf 199973))) (node (node (lf 7661177353) (lf 16520084232216) (lf 7661177353) (lf 7661177353)) (node (lf 54368971) (lf 8740320219015244) (lf 54368971) (lf 54368971)) (node (lf 33481411273) (lf 14318368223244) (lf 33481411273) (lf 33481411273)) (lf 218455))) (node (node (node (lf 51718789) (lf 42794008) (lf 51718789) (lf 51718789)) (node (lf 8527424342803602) (lf 14043220831272) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 58963) (lf 16246160021542) (lf 58963) (lf 58963)) (node (lf 8495820645179568) (lf 14317315465264) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 47000211) (lf 17068651507770) (lf 47000211) (lf 47000211)) (node (lf 17205419664554) (lf 8457467897872438) (lf 17205419664554) (lf 17205419664554)) (node (lf 42523) (lf 13078211099656) (lf 42523) (lf 42523)) (node (lf 26129804081212) (lf 12666679619622) (lf 26129804081212) (lf 26129804081212))) (node (node (lf 10069198377856014) (lf 16513910193176) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 30791799493) (lf 7261750335934528) (lf 30791799493) (lf 30791799493)) (node (lf 120483) (lf 22322105356) (lf 120483) (lf 120483)) (node (lf 208179) (lf 8316593237949496) (lf 208179) (lf 208179))) (node (node (lf 28598827) (lf 33319088152) (lf 28598827) (lf 28598827)) (node (lf 5984586549879670796) (lf 8459670947676244) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 65920747) (lf 16248963387404) (lf 65920747) (lf 65920747)) (lf 207203))) (node (node (node (lf 70153) (lf 17068644167710) (lf 70153) (lf 70153)) (node (lf 93751) (lf 13769684058152) (lf 93751) (lf 93751)) (node (lf 8599858840176788) (lf 28366108720) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 65399525) (lf 16244145182788) (lf 65399525) (lf 65399525))) (node (node (lf 77335) (lf 26222853184) (lf 77335) (lf 77335)) (node (lf 8471211551) (lf 8739904949361718) (lf 8471211551) (lf 8471211551)) (node (lf 104091) (lf 6485350165793800) (lf 104091) (lf 104091)) (node (lf 197891) (lf 8174891796815914) (lf 197891) (lf 197891))) (node (node (lf 84643) (lf 14180660309016) (lf 84643) (lf 84643)) (node (lf 60661447) (lf 14182015081536) (lf 60661447) (lf 60661447)) (node (lf 64344805) (lf 14315683858444) (lf 64344805) (lf 64344805)) (node (lf 222127) (lf 16799258171452) (lf 222127) (lf 222127))) (node (node (lf 28604941) (lf 7471615056047134) (lf 28604941) (lf 28604941)) (node (lf 14919441935) (lf 15972884860936) (lf 14919441935) (lf 14919441935)) (node (lf 32274502884) (lf 8314800894396430) (lf 32274502884) (lf 32274502884)) (lf 219507))) (node (node (node (lf 44906123) (lf 33337176104) (lf 44906123) (lf 44906123)) (node (lf 94777) (lf 15420568410152) (lf 94777) (lf 94777)) (node (lf 111255) (lf 16246166313022) (lf 111255) (lf 111255)) (node (lf 64868023) (lf 7330053738222628) (lf 64868023) (lf 64868023))) (node (node (lf 9855475836790792) (lf 16520106008652) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 8740698681) (lf 7894518477127738) (lf 8740698681) (lf 8740698681)) (node (lf 49759) (lf 8597099701624840) (lf 49759) (lf 49759)) (node (lf 205077) (lf 8315767530480688) (lf 205077) (lf 205077))) (node (node (lf 60640903) (lf 14044563013656) (lf 60640903) (lf 60640903)) (node (lf 31327621829) (lf 14183088823368) (lf 31327621829) (lf 31327621829)) (node (lf 64868007) (lf 15965762901004) (lf 64868007) (lf 64868007)) (lf 215373)) (node (node (lf 62740111) (lf 7261196016713758) (lf 62740111) (lf 62740111)) (node (lf 21274189) (lf 29972569102) (lf 21274189) (lf 21274189)) (node (lf 32409243343) (lf 8599299530203150) (lf 32409243343) (lf 32409243343)) (lf 219517))))) (node (node (node (node (node (lf 69253) (lf 215423) (lf 69253) (lf 69253)) (node (lf 16378902432910) (lf 13215378997278) (lf 16378902432910) (lf 16378902432910)) (node (lf 25469519) (lf 16246153730062) (lf 25469519) (lf 25469519)) (node (lf 16524813913294) (lf 6204151675507732) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 8134155) (lf 13770115551286) (lf 8134155) (lf 8134155)) (node (lf 16255315497) (lf 16520352668712) (lf 16255315497) (lf 16255315497)) (node (lf 114327) (lf 16798746208360) (lf 114327) (lf 114327)) (node (lf 13237654830239832) (lf 7330466055086116) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 9857679021582344) (lf 15420862808142) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 21998972989488) (lf 7472855764734010) (lf 21998972989488) (lf 21998972989488)) (node (lf 114383) (lf 8175436989231112) (lf 114383) (lf 114383)) (node (lf 214297) (lf 13492657616944) (lf 214297) (lf 214297))) (node (node (lf 5513169417) (lf 17068231524376) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701663940) (lf 15420039413832) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 16270021193) (lf 23638073356) (lf 16270021193) (lf 16270021193)) (lf 215375))) (node (node (node (lf 5509637) (lf 25812566040) (lf 5509637) (lf 5509637)) (node (lf 91699) (lf 8740314044999710) (lf 91699) (lf 91699)) (node (lf 32405562063) (lf 14523474927652) (lf 32405562063) (lf 32405562063)) (node (lf 63299305) (lf 16239850215460) (lf 63299305) (lf 63299305))) (node (node (lf 21258767) (lf 13768878753338) (lf 21258767) (lf 21258767)) (node (lf 8471737907) (lf 7260786921075766) (lf 8471737907) (lf 8471737907)) (node (lf 59093717) (lf 6202225919532040) (lf 59093717) (lf 59093717)) (node (lf 63083) (lf 8316590553594916) (lf 63083) (lf 63083))) (node (node (lf 58016405) (lf 32245342275) (lf 58016405) (lf 58016405)) (node (lf 102083) (lf 7895892866672698) (lf 102083) (lf 102083)) (node (lf 6381115388755739682) (lf 11289062546444) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 200999) (lf 8388197859500080) (lf 200999) (lf 200999))) (node (node (lf 14105727497) (lf 17070110579736) (lf 14105727497) (lf 14105727497)) (node (lf 8247326714725514) (lf 8742244364378188) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 17073763371208) (lf 26324531212) (lf 17073763371208) (lf 17073763371208)) (lf 207763))) (node (node (node (lf 10231303) (lf 13424767036446) (lf 10231303) (lf 10231303)) (node (lf 64317093) (lf 17066889341992) (lf 64317093) (lf 64317093)) (node (lf 109141) (lf 28364535850) (lf 109141) (lf 109141)) (node (lf 65922739) (lf 15967656661048) (lf 65922739) (lf 65922739))) (node (node (lf 11415071237) (lf 13769707917376) (lf 11415071237) (lf 11415071237)) (node (lf 17070651) (lf 7895067696074806) (lf 17070651) (lf 17070651)) (node (lf 114397) (lf 16376746007560) (lf 114397) (lf 114397)) (node (lf 13449173378055230) (lf 14315952306214) (lf 13449173378055230) (lf 13449173378055230))) (node (node (lf 7824008820896910) (lf 25786601496) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 7473132551373956) (lf 13769698218048) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 25543343116) (lf 117349) (lf 117349)) (node (lf 201017) (lf 16243326221372) (lf 201017) (lf 201017))) (node (node (lf 28604971) (lf 14039999598622) (lf 28604971) (lf 28604971)) (node (lf 31867642573) (lf 17070917480532) (lf 31867642573) (lf 31867642573)) (node (lf 8812479994762410) (lf 21512091662) (lf 8812479994762410) (lf 8812479994762410)) (lf 197999))) (node (node (node (lf 10760713) (lf 24445217832) (lf 10760713) (lf 10760713)) (node (lf 5588619561984091158) (lf 16518473613352) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 42567) (lf 28366633010) (lf 42567) (lf 42567)) (node (lf 31780467) (lf 16799269709932) (lf 31780467) (lf 31780467))) (node (node (lf 8138259) (lf 16519547359267) (lf 8138259) (lf 8138259)) (node (lf 50691771) (lf 14592989767734) (lf 50691771) (lf 50691771)) (node (lf 25475661) (lf 6204150064894984) (lf 25475661) (lf 25475661)) (node (lf 206083) (lf 8316179042037802) (lf 206083) (lf 206083))) (node (node (lf 10280713976038404) (lf 24460684312) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 14114132549) (lf 15418965672000) (lf 14114132549) (lf 14114132549)) (node (lf 62245541) (lf 12116920650764) (lf 62245541) (lf 62245541)) (node (lf 206149) (lf 8389851421921360) (lf 206149) (lf 206149))) (node (node (lf 62743211) (lf 6768202486936606) (lf 62743211) (lf 62743211)) (node (lf 6020685853350202382) (lf 28363475980) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 122479) (lf 7330463102296078) (lf 122479) (lf 122479)) (lf 215971)))) (node (node (node (node (lf 99973) (lf 26222821411) (lf 99973) (lf 99973)) (node (lf 90673) (lf 7895064474849310) (lf 90673) (lf 90673)) (node (lf 15192072781) (lf 29974151206) (lf 15192072781) (lf 15192072781)) (node (lf 15195757105) (lf 8315626333429780) (lf 15195757105) (lf 15195757105))) (node (node (lf 27824823947) (lf 15419383005238) (lf 27824823947) (lf 27824823947)) (node (lf 16257413657) (lf 16521157978152) (lf 16257413657) (lf 16257413657)) (node (lf 8670640303869078) (lf 21510494216) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 13237654558650424) (lf 8597103459721252) (lf 13237654558650424) (lf 13237654558650424))) (node (node (lf 15482395) (lf 15421668114516) (lf 15482395) (lf 15482395)) (node (lf 50691761) (lf 13768892911674) (lf 50691761) (lf 50691761)) (node (lf 12391577405141072) (lf 14311925774344) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 210207) (lf 16378886649904) (lf 210207) (lf 210207))) (node (node (lf 14105727527) (lf 14595394670616) (lf 14105727527) (lf 14105727527)) (node (lf 8177645701663880) (lf 7473270497516620) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6489413298765219912) (lf 15966568210444) (lf 6489413298765219912) (lf 6489413298765219912)) (lf 212309))) (node (node (node (lf 9705989) (lf 27700010008) (lf 9705989) (lf 9705989)) (node (lf 49114803) (lf 15414402269214) (lf 49114803) (lf 49114803)) (node (lf 32405562057) (lf 29973575716) (lf 32405562057) (lf 32405562057)) (node (lf 32408720049) (lf 15965240741926) (lf 32408720049) (lf 32408720049))) (node (node (lf 21258761) (lf 14181197186618) (lf 21258761) (lf 21258761)) (node (lf 5660817894048293914) (lf 8738530559816758) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 65389273) (lf 10188751906824) (lf 65389273) (lf 65389273)) (node (lf 65918651) (lf 8390120394250276) (lf 65918651) (lf 65918651))) (node (node (lf 57750676) (lf 12528165338136) (lf 57750676) (lf 57750676)) (node (lf 11427678725) (lf 8459667458015290) (lf 11427678725) (lf 11427678725)) (node (lf 117443) (lf 16236883745804) (lf 117443) (lf 117443)) (node (lf 197931) (lf 8601228238968880) (lf 197931) (lf 197931))) (node (node (lf 49108619) (lf 17070915889176) (lf 49108619) (lf 49108619)) (node (lf 14651005509) (lf 8740320487450702) (lf 14651005509) (lf 14651005509)) (node (lf 28628555) (lf 31972685836) (lf 28628555) (lf 28628555)) (lf 217441))) (node (node (node (lf 43848327) (lf 13765814292510) (lf 43848327) (lf 43848327)) (node (lf 64320149) (lf 14043757704232) (lf 64320149) (lf 64320149)) (node (lf 6128138514200037396) (lf 14527771484202) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 30729813) (lf 26348652604) (lf 30729813) (lf 30729813))) (node (node (lf 18977856170500) (lf 14182435036224) (lf 18977856170500) (lf 18977856170500)) (node (lf 97855) (lf 7473130105772086) (lf 97855) (lf 97855)) (node (lf 113307) (lf 6485212726839304) (lf 113307) (lf 113307)) (node (lf 65389249) (lf 8317827772620838) (lf 65389249) (lf 65389249))) (node (node (lf 30249665183) (lf 30089957400) (lf 30249665183) (lf 30249665183)) (node (lf 101959) (lf 8458293873776704) (lf 101959) (lf 101959)) (node (lf 27576869) (lf 32791128076) (lf 27576869) (lf 27576869)) (node (lf 209815) (lf 16244131530812) (lf 209815) (lf 209815))) (node (node (lf 28598821) (lf 16513910198302) (lf 28598821) (lf 28598821)) (node (lf 16245767640260) (lf 17074675576944) (lf 16245767640260) (lf 16245767640260)) (node (lf 29678157) (lf 16376747580430) (lf 29678157) (lf 29678157)) (lf 209263))) (node (node (node (lf 35982468) (lf 26222821416) (lf 35982468) (lf 35982468)) (node (lf 24608853655) (lf 14183076237352) (lf 24608853655) (lf 24608853655)) (node (lf 36375) (lf 28371355708) (lf 36375) (lf 36375)) (node (lf 33353331) (lf 6485353923890212) (lf 33353331) (lf 33353331))) (node (node (lf 48049811) (lf 17069324955720) (lf 48049811) (lf 48049811)) (node (lf 50691743) (lf 8742241411588150) (lf 50691743) (lf 50691743)) (node (lf 47693) (lf 12112897269768) (lf 47693) (lf 47693)) (node (lf 211217) (lf 15965762910250) (lf 211217) (lf 211217))) (node (node (lf 10347921624810502) (lf 14181197181976) (lf 10347921624810502) (lf 10347921624810502)) (node (lf 5912387943877872708) (lf 8458294947518536) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 8601235784829092) (lf 12117457523724) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 213321) (lf 8601373194116200) (lf 213321) (lf 213321))) (node (node (lf 50160271) (lf 7471889933956126) (lf 50160271) (lf 50160271)) (node (lf 8389164252632206) (lf 29976715276) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17074804303) (lf 8597650262749198) (lf 17074804303) (lf 17074804303)) (lf 199555)))) (node (node (node (node (lf 99975) (lf 24441800216) (lf 99975) (lf 99975)) (node (lf 33329) (lf 7262020650440734) (lf 33329) (lf 33329)) (node (lf 25469513) (lf 28368257080) (lf 25469513) (lf 25469513)) (node (lf 15195230801) (lf 11429486808100) (lf 15195230801) (lf 15195230801))) (node (node (lf 54337159) (lf 16518894641206) (lf 54337159) (lf 54337159)) (node (lf 10985778093510680) (lf 17072526508072) (lf 10985778093510680) (lf 10985778093510680)) (node (lf 31765077) (lf 12662652016648) (lf 31765077) (lf 31765077)) (node (lf 65399529) (lf 8316178236731428) (lf 65399529) (lf 65399529))) (node (node (lf 79499) (lf 16522781974624) (lf 79499) (lf 79499)) (node (lf 50688673) (lf 8458293068470330) (lf 50688673) (lf 50688673)) (node (lf 59095713) (lf 7331424369671176) (lf 59095713) (lf 59095713)) (node (lf 218399) (lf 8316592164207664) (lf 218399) (lf 218399))) (node (node (lf 7663276581) (lf 14183613110296) (lf 7663276581) (lf 7663276581)) (node (lf 28088907) (lf 14183625694284) (lf 28088907) (lf 28088907)) (node (lf 33483510503) (lf 23906509836) (lf 33483510503) (lf 33483510503)) (lf 221525))) (node (node (node (lf 43324037) (lf 32263430168) (lf 43324037) (lf 43324037)) (node (lf 63796915) (lf 12806265531432) (lf 63796915) (lf 63796915)) (node (lf 16522794081480) (lf 14522670142502) (lf 16522794081480) (lf 16522794081480)) (node (lf 63296209) (lf 16240655521834) (lf 63296209) (lf 63296209))) (node (node (lf 18702447679496) (lf 15419384053818) (lf 18702447679496) (lf 18702447679496)) (node (lf 25145726619) (lf 7261199237939254) (lf 25145726619) (lf 25145726619)) (node (lf 47643) (lf 12116138418184) (lf 47643) (lf 47643)) (node (lf 26129806186588) (lf 7330466323521574) (lf 26129806186588) (lf 26129806186588))) (node (node (lf 10069194215795726) (lf 14039999593496) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 28642218693) (lf 16517672001594) (lf 28642218693) (lf 28642218693)) (node (lf 118467) (lf 19879962636) (lf 118467) (lf 118467)) (node (lf 199987) (lf 14318368225336) (lf 199987) (lf 199987))) (node (node (lf 12867109) (lf 30097850392) (lf 12867109) (lf 12867109)) (node (lf 5984022775292528652) (lf 8742244632813646) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 16244131530764) (lf 65919723) (lf 65919723)) (lf 197987))) (node (node (node (lf 52240007) (lf 14594742986782) (lf 52240007) (lf 52240007)) (node (lf 32797451412) (lf 16517668303912) (lf 32797451412) (lf 32797451412)) (node (lf 8600134121530564) (lf 16383600024618) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 65399539) (lf 32791128124) (lf 65399539) (lf 65399539))) (node (node (lf 55913093) (lf 16518487007296) (lf 55913093) (lf 55913093)) (node (lf 8740695583) (lf 14043233949750) (lf 8740695583) (lf 8740695583)) (node (lf 128723) (lf 8314800089090056) (lf 128723) (lf 128723)) (node (lf 65126592) (lf 6697148158074922) (lf 65126592) (lf 65126592))) (node (node (lf 20003) (lf 13218583964696) (lf 20003) (lf 20003)) (node (lf 54366919) (lf 7895481355115584) (lf 54366919) (lf 54366919)) (node (lf 30722597) (lf 12666410125324) (lf 30722597) (lf 30722597)) (node (lf 217409) (lf 16795500060732) (lf 217409) (lf 217409))) (node (node (lf 16009741) (lf 6767927609027614) (lf 16009741) (lf 16009741)) (node (lf 106063) (lf 15346759126024) (lf 106063) (lf 106063)) (node (lf 32408721101) (lf 6203738553337870) (lf 32408721101) (lf 32408721101)) (lf 218023))) (node (node (node (lf 11279883) (lf 28505319464) (lf 11279883) (lf 11279883)) (node (lf 8668024526163094) (lf 17069305270312) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114393) (lf 31730751548) (lf 114393) (lf 114393)) (node (lf 65400551) (lf 8314941286140964) (lf 65400551) (lf 65400551))) (node (node (lf 12528190825606) (lf 14595952257100) (lf 12528190825606) (lf 12528190825606)) (node (lf 50163359) (lf 7190831030108218) (lf 50163359) (lf 50163359)) (node (lf 58043085) (lf 8174887233413128) (lf 58043085) (lf 58043085)) (node (lf 220433) (lf 8317828309491754) (lf 220433) (lf 220433))) (node (node (lf 10351222038742022) (lf 17067426214936) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 5912387943877871624) (lf 7895482428857416) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29150791) (lf 13079533868044) (lf 29150791) (lf 29150791)) (lf 209227)) (node (node (lf 44912271) (lf 12803062133790) (lf 44912271) (lf 44912271)) (node (lf 10892384841) (lf 58488844) (lf 10892384841) (lf 10892384841)) (node (lf 12886153764588622) (lf 16236883769358) (lf 12886153764588622) (lf 12886153764588622)) (lf 213919)))) (node (node (node (node (lf 99987) (lf 24979719704) (lf 99987) (lf 99987)) (node (lf 29647401) (lf 14040012724254) (lf 29647401) (lf 29647401)) (node (lf 30253883085) (lf 31197053032) (lf 30253883085) (lf 30253883085)) (node (lf 12955629021863984) (lf 22053681188) (lf 12955629021863984) (lf 12955629021863984))) (node (node (lf 12852749) (lf 24470420534) (lf 12852749) (lf 12852749)) (node (lf 33470902967) (lf 33319088168) (lf 33470902967) (lf 33470902967)) (node (lf 25473561) (lf 16785836349448) (lf 25473561) (lf 25473561)) (node (lf 65385145) (lf 15964957603876) (lf 65385145) (lf 65385145))) (node (node (lf 49102491) (lf 30115953760) (lf 49102491) (lf 49102491)) (node (lf 35395) (lf 7895480549809210) (lf 35395) (lf 35395)) (node (lf 7931769028452512) (lf 8388192490790920) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 204069) (lf 8176266991667248) (lf 204069) (lf 204069))) (node (node (lf 14107824677) (lf 17069842143256) (lf 14107824677) (lf 14107824677)) (node (lf 61709003) (lf 14595942557772) (lf 61709003) (lf 61709003)) (node (lf 33483510473) (lf 15967641956364) (lf 33483510473) (lf 33483510473)) (lf 210267))) (node (node (node (lf 51726981) (lf 33064472) (lf 51726981) (lf 51726981)) (node (lf 48588453) (lf 14180660309032) (lf 48588453) (lf 48588453)) (node (lf 109267) (lf 14523476500522) (lf 109267) (lf 109267)) (node (lf 30729779) (lf 16241460828208) (lf 30729779) (lf 30729779))) (node (node (lf 47003283) (lf 24997557283) (lf 47003283) (lf 47003283)) (node (lf 17205419664538) (lf 8738942876680246) (lf 17205419664538) (lf 17205419664538)) (node (lf 63051) (lf 13490527963144) (lf 63051) (lf 63051)) (node (lf 26128998774844) (lf 7331016079339558) (lf 26128998774844) (lf 26128998774844))) (node (node (lf 5155429569463331854) (lf 17063668104216) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 28641168005) (lf 7472856570040384) (lf 28641168005) (lf 28641168005)) (node (lf 124611) (lf 22858978316) (lf 124611) (lf 124611)) (node (lf 210231) (lf 8317830188539960) (lf 210231) (lf 210231))) (node (node (lf 16012837) (lf 12528165343262) (lf 16012837) (lf 16012837)) (node (lf 5984586550283110412) (lf 8741145926484052) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62772939) (lf 16386939738124) (lf 62772939) (lf 62772939)) (lf 199017))) (node (node (node (lf 6558215) (lf 21239449118) (lf 6558215) (lf 6558215)) (node (lf 8470687283) (lf 14044563013672) (lf 8470687283) (lf 8470687283)) (node (lf 8600133718083732) (lf 29976721456) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65399509) (lf 16381584137284) (lf 65399509) (lf 65399509))) (node (node (lf 6565395) (lf 14045667956808) (lf 6565395) (lf 6565395)) (node (lf 17062196791) (lf 14180672904246) (lf 17062196791) (lf 17062196791)) (node (lf 128667) (lf 11425702497288) (lf 128667) (lf 128667)) (node (lf 199555) (lf 8315629286219818) (lf 199555) (lf 199555))) (node (node (lf 85667) (lf 14592978742296) (lf 85667) (lf 85667)) (node (lf 54365831) (lf 7895893671979072) (lf 54365831) (lf 54365831)) (node (lf 61196997) (lf 15964957591564) (lf 61196997) (lf 61196997)) (node (lf 198981) (lf 8319480261300286) (lf 198981) (lf 198981))) (node (node (lf 10562741395805196) (lf 7893827524258846) (lf 10562741395805196) (lf 10562741395805196)) (node (lf 6020685853485732934) (lf 29967784972) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 16524545476812) (lf 11426507803662) (lf 16524545476812) (lf 16524545476812)) (lf 203659))) (node (node (node (lf 53302923) (lf 33050659) (lf 53302923) (lf 53302923)) (node (lf 8739122729) (lf 16520084232232) (lf 8739122729) (lf 8739122729)) (node (lf 108231) (lf 16246171031632) (lf 108231) (lf 108231)) (node (lf 17075645566134) (lf 8174478674646052) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 9857674860046344) (lf 17069861826636) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740696625) (lf 8457468434743354) (lf 8740696625) (lf 8740696625)) (node (lf 48719) (lf 7330599735944200) (lf 48719) (lf 48719)) (node (lf 206101) (lf 12668021796912) (lf 206101) (lf 206101))) (node (node (lf 31052353159) (lf 14182002491416) (lf 31052353159) (lf 31052353159)) (node (lf 28104297097) (lf 8458844703336520) (lf 28104297097) (lf 28104297097)) (node (lf 60657319) (lf 16240641856524) (lf 60657319) (lf 60657319)) (lf 216397)) (node (node (lf 62738063) (lf 7472302250819614) (lf 62738063) (lf 62738063)) (node (lf 13040393801) (lf 14522663851022) (lf 13040393801) (lf 13040393801)) (node (lf 63299303) (lf 8389842563551246) (lf 63299303) (lf 63299303)) (lf 221565))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1394f1f3528cd221d892e3298f1d843e0a23435f077c18271842c99a267857d841c87632988a17ffca127ff6103164860583fc23209560fb33485aa7fc60f709c9fa618360f37e886093c7c8a23c78f2a3fb8f663f1900a3fe8d0e3608c1635b60ef7ce8fc583accd27f55fbf27e893a2749fbd7dbc87e7db60e721d865a2264e7f4018e7d838cfc634560df8078fc13ccd0063cc88e5836e02e1835f6b21f9f69835c9868016053352a0528034eb73ae8eb5803ce068038201834d0123c4cfae3c460cf034820915eca061718579832cd868088a2182bca0a0a6a0ad800c72280060c711784ad830c5ca18d60bf089a035286c93620a8a1982ec8862706003178857e160847680060b720ba0b30349f8d82bc1e617b9ef182ac11a01060a722581fd828c8da1ba609f352a005826c8de07f609703481fd7bfca127bf457b352857a7bb5eff1749efd814d006400a011387cea23ac90063d98e1e3d8a05209c60937fd81c23da827238cceba38c4e833f38e81823c202822cf5a821cfce383608333b8cea2a2607f27aa06915ec57a801607b06980417eadfaa09c60773fb8fea35e60733a88eb24018f663878f6209c896e2885fef16c9fee8045fa37e8900180ee03a387602b2ad8b49658c87e6584e2f38ba02a182606f21f89ee22d606b21f88b5819c66e22b60632ad8bb9817c87e22b605b3d98f61815df0e08040eb0709fe1039c0e600380e9814c8ca288604f03486e1812ccae32e8a89811c45e15d6043354859235d603f117857d7f0ca027f0603b4018f5180dca1217681e60a25fc32888f524018e1e4009fc17f2c93221d9fc980cdef6181a02f3d8a02b3d98eb17f3dfce3c760273529ef6801a0233d4a01f4019001806ccf2079a017117853a13a60132808ce616c8d85803c186095600b3d49ef5801ca0233985c636160030d88a897ffc5e60799efd7fec96e35d5ff724f8a217fccd867fbd0024018ea21815feb1ab871d7f9cfee3fa5fe328185a608782717f7cf2a3d98ffa35d4edf3fb8edd3c8cfce3c85fdb21d89262289f3e7bd5fd72808d4a7e78d867f4cfea7f3cfee4025fcb22882027f1cf1e3fb8e097f0c2722388d857efcd762889f337cc8fe97eec45e13a5fb73d98e2d7ecc0ba05a5faf3d88f663f55fab1819fa73879fa34018ea17e7cd4a35d4bcb2828bc97e6c95227c88b17e5c9ee19b88b12bfc51e25282092becafe2be891d02dc2be2bf80b5392cfd60b3cf6638542ab0aa82cd38fc0fa27042e30aa8e8a3a48fde3e68e4a38f82e20b78a4200082cd3b3cf4e3b35f936758e357e3cebe6699a1e0eb99357e2c6b601040b702d83012dfc07a2df42472da8bb9090c246090804136ecdba0025f87090857d7dfc2ae1308455370cdc20025a432b38bb968ecb722f147931e487862704ebf3af99ea64d83a26874e6b3f78e69386c20a376cdda3865a2f26d87a102bc0ae247469b1928699675cfde3924b732db8b7227042ff2a280420bf8a8a0108cfa07a84f136fce6a36f8df20664ebf3af9936687838a0f099d53afcebe68759c305c84513afd9c26758ebe6908ad664d83ba68e8b763198bb967fc23215f59c30e299353afd9c267f9a0a3af84c668b9a1e64d83c67e15f7b192807e2b686917ddca722ee5a33192807e2b686953afcebe670596325588b93afdf7665899fe6829f6668c863e2aa80622259f7a68d8d0a2ba83267df8e4a36f8ebe3df866a2c887523048b962f09a397dfda0a0c98aea37fc2ae0b84dd33748dfd7deda1e7df9f7a64d5f7f2b099366879f7e7e09f870e299d5397cfde3975f832dd8bb97dfda1e64d8c5e7dec3ba68e5f770ae80767dd9a3a2b382d539bcfe239b5f7764d83ba68747ab23e84f11e7c7aa265879d7dcdf420975f6f2549f6b27c88b53b1cfbe3b159ff7d99a327db804601d996211f849a67f9a4268782b605c8c7e225819a7da8df17dbc2ba0b5849a2b39a426878d6668e5f6b36f8e6a116855615399d60f19a2d7d9c2ba01f8ada0b55f632e280fe0da4bcb278894e28f4bc32f08a562f25f5f4018e1d7d6c51a141851e4a152af14385224ab5f570228aea0b9553754d8ca65475f4f7d3938a5098b125085f533eb8ee57d3df4e4e88b0e4e75f4f2c58b1a5184b5731b8b532d58a522d45f4b0c7830666a5f47282883e1ce87d90a1c2260a15f232839f212decb7a30347233578d5a2a2423b7c0829208e80411c5c72223c87152dfc64a22a8ad21a64b7b2df8b7a2705f4308a822e0105f3f3d59f3b3fb8f1d7cdc23a0405f333fb8f551dbc72a1db5f2f1d287e5235c8e22358d857caca0e1ab873a20e87d97c9ca0a2119f231ab87e17c7c6ae28288461f65f1b1ce87957c5d9b6676832667b5f130829f0f38790063815f0b281821e35582767c1cd8615ece2e3d9901515dc57a26f85757c0c1da08d82917bfc23e0a25efb25285123455ef727e89262728a217bcc2260a25eef07582717bac9fa20d893e28a5ee727389fa2089ee324f8a19) (ReplayFast.packedGroup 6 0x3348d8586acc9686a6187144a1858a3c6ae1f6628b1d087998a1c1ca14482098a0ccd2832627f1a887c189ecb223ce8f8189dc0721a362732c3a10d89bcac62ee626b1cf89c13eec1ea3ee62674059fb609e626330087dd897c9ca3299ef67cfdf3e226625b7d7826d895e02228862537ce8f56288624f3bf8f25892c89e7ce8f56287624706c8cc5890c1da010623f167a23b334a2373528d8588ccb9630f622f24f8a2988ac8fa0a159c36708719889c46206060ef83b8899838c73a1f55fcb24c8ca627688a27f29f3a238a0e1888c95e887c9ea28f621b35585ba7c162171ca87c1884c9821f0620f2728ca6877ca1e7cf88a1876c1da060618b22f9f7a12d61433738f3d7f1dfc607f4df336e8df181ccb820da5fdb3299ef97d5c20a8218f5a28a5f4b1ca87bd7c2c45e13859c32448d414abcb921e850071e089c13fbc6ae1c34fe3142a1d93f7cc9635b4fcf01a807222c4fcb028891d3efc6828174fbb07780413ebc9fe8774f9f27ea071387c9fa387423b28482393e6c21e8504f8f087a1893e2c9ca7f64f7b1709f093ddc51a4ab4f730c69f493dbc2b66704f670ca9f5509dca0609d42df0ab82dd28ac9fa28a44570ad8455116c2b611644530ad84510b9c2ae0b942ef0ab82ed0d6c2b20d6466318f8661199c63e199466b18f86691f0c9fe1f048a321d88a1226c8762264a2727e8a25361ca02361427f281827d09bca0609b427b2818279362ca023624d832808d81364ca0236447cf27f87cd1f2c9fe1f247bf27f87bd1f1c9fe1f14f373d98f353b5cf663b54deb3d98de9371cfbe3714f3b3f88f39370cfe23704ec33f88ec137dcfe237d4e3b3f88e393bfcfae3bf4e673eb8e65379cfae37948e73f388e53bdcfce3f24eeb3fb8ee93bbcfee3bd4e9f4018eed3a6d0063a64dd73a78dd53d3ce9e3e74f4b3a78f893b4ce9e3b446ab3d386a93a4cf9a3a44dfb3e68df93d0cfde3d04dbb3f78db93d1cfde3e34c833ee8c81293cf762934f433db8a4d3cfcf7a2934f3b3dc8a4d262cf462624f373d289893bbcf3e2624eeb3d08989239cf362394ed73ce88e51cdceea1cd4dd73bb87351aaced61aa400b3758009372cdca0024dc73718009882ccd284ecd56087a139881caea0bac2ae0ba4a1b27e8a19880c1d609cca0609c61ff24f8a1f27e8a1d819c95227ba065363ca023635efb3369ef97e6c87e7e6428728482857cbca0e7cb468b19286891a5c64a1a54c932218c91060c88a06042d70ae82d50c0c2be0c04a3f2828a3d22fc87e22f48b321f88b122ec87e22e474f194874d1a3c64a1a3469319286911f6ca0e1f6436b0b083691f7ca0e1f747d728387d51f8ca0e1f847e728387e5669cebe669447b0b184797bcca127bc428b28482890a3ca120a34f632568f6184ac5e684a60bf0a5a0bd7d8c2c27d85f032849f0187ec6761e66117334a11587dc0721e661f301c80dd87bc9622cf8d4187ac226879c1e617b829328482911b9cb061b948b725589f221f81b222d61e31ac891d877c26e26087c122dccbe22d61db0729ee324f89fa082a08a7b861d724f8e1a7bd61d31ce87a1386ce1a3da61cf8378d152aecaba3318a6a2d148af2c688ad872ca0e1ab891d7fdc32a7384fd317981e613a4f6328289e62148a3d3c0cffa3b9cf663c04edf3ae8ff9385c6a21db86e23b78ef5383c9fa7fd8f623d68f663f38fd6383a17d22bc87e036894a1488fd223888da0828e123858fae3d98ee63f586e6347865632588ad85fc94a14880da2c6a17d288c9fa28861c71438cda34561c33fa8d75850c1c28504fd321f894a1488b1a86f8d1a2378fd23f58fae3d98ee638586e607e865606188b186fc94a14880da2c6a1bb0828e4a34661b7279883e1e561b328181c209c61af82182097e8dfa218361ab061a069869cb1a34661a33a886093b8cfce3b8619f82281f9866c946082617f85f820983eca02355a0f9400d00628090023614e733ef8e71865dfae34661933558a0216f8ce63615fc37f088ca2319f05863c88a247618b24e8d561709fc1861ccda34661830838ed9227c87622760f7281a0f585fc8e2346617b3e88c4185dc6a21ba61730ae84a985bc65a1b74f0712a8f0612b4dcf0028f4e3736093281a09185ac1c2080616703382097bbca061719eed3cac87606188a13c1c0760b54ebb3d98f2937bceba37b420f4018f0507ec20e23281f9858e01e3e8615f8218ea9819c87e8195f9721f9f95856cb1a25080d61a888061ba61573daa1533ad86113eacfae3ea614f3a8860d7c5dd720d49f15852c0ba1c761472129f21850cd52334a1397eaca067ea61133458feb8448fe97e9c5a607086067e99fe184fdfe63a9613b1709f072809f05846c94a846613783b8d157fcca027fc61330fc84e184bc1aa010607b06da07984aca12079823e0a46127245891213a61231ce89c1847c9ba1e960cb27e89d2352a0c93c7c9da3c7611b080a1173928d15844cfee3f144e711785760f084e3138891a)) (q (ReplayFast.packedGroup 6 0x6ca65639589d3e6d5839a78565639589b1e0e59abd958c3ae0e89d11957c4b605e847994de55e94d9aea0e19ab194dc39294d655f6d69d420e09de1956e55a0e283ae740655b6bf837e6b065570e49ea577ae5569569dea0e29b65956c38e0ee9aed955de8e77483926d2655348d8b0e472654f01ba54b2b382d5951d232472880248361df249a1dd950cdee3da653f69f837e69d653b74e9b520e69e1194dc3b673d65330ca9cd9865c93a2c4a196288652f20888364ce652b08f85760f2828d92ec29692e65272598a1d947c91607681e294787d9948c9ce287412b04aa51f0478041946c0ba9334f8724f882e0348a2a822a2851aac6422b986aa3e18b25945c07622f651301d807e22c646727ca05d909c1d6336893a171a46637ce426288419b08c825d021c04e86c827a25e821a0858086239819a1908df182acef6821a0a9943cfaa30f647f91f8f55942c9f283f650738a8f123898a0604586a223989721f06503252820193fc23209660ab252a0aa7be61ab25f87bd82ae1aa080426392f82627bc82260a381ae078a0a993ec99a267858193ddf0293d829208e89ba1af87d993dc91607887da93cc74a01064ef1f887de24589ba0a45f972549f9592ec226096426327ca4b9094c252267826193acd5235d6437209a435939cd6e041a3a5938c93e28864df089a4db27d8255935cd5691264d308f828d933c8fa2458719932c8364ba6253339a0c9876c9ca894423708da1d9931c5d20a364c33458fea35f64bf0769ef192ec22609564b71ca87c5846cc968466243078a24192cc92e250931d84dcca684d64af2e58d7992acb963548d79929c1320a3613784d8899893e42e09f6203275865a8936057075a05688063331a8a331928cbaa35e6497925a4a69289daa0eb9add929c36e0e683966ba64a30df83826c364979259d0a6aa838a73c64979259aa60e89cf5927c36e0e78396778649b0df838678664970dd83726ac5dc37889b2a0e29dc11c1c93a1c16333034a331924c96a28860238088a1d1c1c92e25293551bdc7061bd891d923c9ca228648b921a48224e894a2509321921c92624c892a4c864834d7893e5df647f3bb877591ecce6912e44a287608f8239ee591dc1ca0806473196889d873cd4a8738d857ebcd167eb8a1d91bccd233692cd91accd233695d98d1cca68d1646725b896a7c1646324ba45f32989da8d1645b69299420549b89915c836289645316b81d63e786058fce3f2288467f19f81ae7e6641f907870d913c5ca117a109912d0023d464473298d15910c9622cf870d3a3cec23a3643f03d804190ec1321f945db176853684a845e13883ee15d64372e58775690cb76690643333c853e7ee845e35084ae12a80762b082d590be2e61f2642b352a2b5859c52285964278358f51908c8421f7641f01c8699906c65227064172b58cc5904dfda7eb9ef5903c0d605a640b3da8dee05a64072728a1d900cca68a863ff0d782f20105fbb23e88f61729fb93a1ce863a09fb68fed00e7bb63f708785c23559fc18fcdfae7be63ef03385227b863eb3cf8ece19863e7004a3e327d9f718d5c1168d587c5889e22608263df09b821209763db0d885818f5c11605863d3045826d8cfc21e8cf63cf1cf89f61e64fe30338fe1886c1d688663cb045a27d893c89a893877d8f1cd523a763c3075a3bf8278ce6239900d8d9e36609b63bb1af812e7d15d7f0b79d7d8edc7421e963b38168a218ebc1166e563ab1ab87d58e9c97e1dd63a38168a258e7c72a3a7639b26e87a18e5cad21a563930458275892c9ca2498816196a249894e252228638f1a58aca1e8638b0a4a387046812601063833429c918dfc10a8dec8421cea2618bbc6a28bb5f1b2109f1937dcdf63a3610f0358b1a84363771f28146310637311d8c918dbcada1a6636b3c48f5d8d9c8de1f0636316e821e880635f2f6a35b1f287c6237a357260826d8d4c6ae21a634f807820e8d2cd4a2f68d8223687c92f9cf7e3d18be58d1e13622863432f38d818cfc5c286c633b226a3373b78d6d3b5ca020728ce63b590163606333070811607fa32f821a2a58cac9ea0966327212a28d8c8c85e8c7c9ea2568a3d8c6c22607985ee0a263171a881168c5a2a57f1dfc622863173b886e98c4cee21b8609b1bb86ea225a0998c3c1f6228629f2518c9622f86561bba29e1b8630b23782098c1c9b61e9630301c80e18bfc95232d867a81762fb0428291886c21e88662f702580e18b6cd4a334a2d98bcc1c28bbc1163eb62eb40381ca23962e73c48e293cacc963ca62e33528d818b7c8e234562db2f68d818b5cb061c662d301c879d119ccf61198c918b3c97e36062cb2618d858b1ce06835df5e8079eef8359eed8b0c7462fc87d58afcd4a8aeccd236062b7801a0de7be62b38a18e4a86162af08f82918aac06a0386227376901929aca6a33141df077a2258a9ce263c38fad8a8e2863929ef9899c5c6899a0058a7c8de34282098a6cb9230f6297355a293) (ReplayFast.packedGroup 6 0x1f786be93c482b286882a3d7a5cb3ea8c45971df5e2818d527f8821e2348e9d844ccd28449f9d96fc64a27ca5ab06c88b18dacd568da659f164a4a9954de766cc876679a644377b9e4a0dc9ea58e4c93e24c921d8cdc91a3506233255a465883cbaa2e691f97b6cb4260a9ed986dd00a865dfe635b5ecf192865286d49e325389e28175bff1968baa6db59b735889c163cc92a2509225228cca622858e77b29e463079ecd62cc9be09558a32f681166ff582b95492313dcd9b660a8f7273a833267158771709863361985f2388271611c0ce7b858430b2a5360eca559159c566270583f206a20160ec5c28e4583760d87f220591c160dd1ea1ff91bd60cc01e00b80dd60ad9b667b9d120c39d71609c64a193a441607c956606c9f222c581325588b1602d19619691a1601d206479865a48a5803147a501228c9da8cd88a15fec82688c57cb2128fed5f0c9e222c57bf22a869535fc43630f4d7335c896a35f4c3f2e68c3d5eec93a88357ab25a898682457a738c901a3624f67121985123bc48623b8f654edc81a5a04f672828a120a98f652fdcbfe2fd8a89263c7ba55b48ef26388ee12589a609748ef4ed88ee0b553b72b58ac297548ef01da59d121c48618784860f1a5e660997c260d448723b848697448ef60e848798793b628384865ae8a1250397ba97997f9121d3b65ee859e9878a0e26989a228484860f683d60f0858260098b25ef980617093fa31d87ba62844874ed859e98789a62688a1212188ee97b93ae15f97a62848a0a0a998115e9c48299048ef4ed859e2428a0a2438a1213c84f6120a635121d3b6167a61e2428a0a243898e23b85c25e9a60213c84f657e84fa96f853a11f848212196024b4a06a33481c257d89ca875a19602e97aa57f57a7171859e28389a62688a0a97b956e55d85820f383ca5e9957a045880e31d98095e9c5c628397ca55b53b75ee859e5e9981a60ca5aa4ed85c260aa5c54edc59e60ca5aa1118a0e284981e0f393b5606d7a65ee981a60cc3c2607c632609581b167a5aa606981e60ac6325fed7fa0f29825607ca0e9729649606c59e96a8a1260757a716789a62688a1298085820f097a6606981f60a93c9606d81a26989a216785820f286325fe581b5e989a6268859e16083c29808a0e60a95bd5e9c9a6268859e16083c20f283ce98084462839842171862a18c97fa51f983260783220c283265e9981a988983d610ca0e28493b7610982a4ed5843284982a61093c160ac62a18c981360c84c660757cb2f6811660457bb5ee86325f297c30e297c15f2e6065eec9a6268859e0d58582242890e97b97ba13c84f611f97ca61783825fb57cb0df838a5f257bb98789a6268859e0d585822838a120f683d65ee97be15498f2112982a17093fa1ee8c76639582b2838a1250381165ae58072838a1217093fa2f694055efca0e28493ce04595f15eed8060e297bd5ebc48a15f4f6760a98360e598190abc2ae3d957ab31c97ae61198620ca97a95ebd8765eb83125ee58770c3834261d66432828a1298dc2a698d663f02780dd98ec2c20da8a760106637269898e095663329582d531fe1567bd445b31f8459614d8525f797ee0e597c9614e63261483a261766330e683ae62f662f087a1b1988cac298a661f988a61d975c90a28288ee975662b01b82d5989c5b616a93d5988c5f6979661f269898e096661b31c8d41985c72a352a369984ca6e0be8041103c09e025840d5fec1165fe65ef284a5ee984a5de976e5da503661397b8a124eb9582983c5c2550660b027830186ec1c286e660718c983596ac90a243a5a960ec63260e58432f68632610660326989a280f65ff675a5b1886cce68865f937e4a5b197ec93659f65f7274a3f597bca1297ba5f316d85b216a93a997bca1297b956216993c997bca1216885ae4fb65e72828a120a965bf284a5be284a5e64e1a5eb17094d5979ca12169a5e316a93a5977c5c616f93cd976c5ba58165d73508dad974ca0a28482a660e65cf3098ae22c965b3023a5b1972ca0e284a5ca51085be4ed65cb28385c216e95bd971ca0e59285c655365c316f85c24df65bf525938296ec5b652d65b702382e596ccaf20b965af0238aea0b965ab14d84f1969c80e20d950d968c496097659f269898e097659b8fd9289965ca2628a896623087c1901c92690165930b9a58f2c9a58b3d28e59961c09604d65832b38bc595fc13284a4bfb2fe86ba1f55f3727b873a2108bb21a08795047c11e7cd657b1a78bce1f947031c08abe01c8695670c96267063d71fea3d5880c92a880657724d87fe287657324d8a2980ec8c22378a1e80e82718dac80a2f6a57236088c62368a1e8da87bd95cd0124058f1281687be2308a1d95bdb0e74283b67865f7f31f9f7d2efcb762b38bbd66ae56e74a9cea0c899a995be56e0c2833a671656f683830e760656b24ea50e28a65333ea8f5d943e50e3d759b766d83360c7834e66459b794c83420c499b594ce532666656774783ae))) (q (q (ReplayFast.packedGroup 6 0x521a1663768fda91a8d15869cd4a851cd1648ee71e3f1467b383a736869a50a2549f6e7e6867a96f8cb214881c252a821e3e6923a9c58fe67d7826e04281165da8bf68516717277a70d942c5220708a0652a821e3e68d525e0a67a388826e042811682697698fcc0f610563ef1489485869c522383a762521508f42387e2862c12e01060ab27ca0a9383ce0e8fba3f224ea50a49a89ce2058a1e336926a3d68ef68698f561d4a4e63258ca649c89f286261a713ea1a5942dee63d6a08621e8f8603393897f4dfd29c363f3942893a27387522088a1e3d4a01e9caa7228278c96329a3f24d8665f27c88bd942dee63d68ef67be8f527d7a362273893a37ca50a3e1961d942cc963298752997a3f327ca18a18ba5098fbce0e9c5a3ee24e89ce2088a1e3d5a4e63258ca67db92718fbc93a273a3f207289ce3258ca67db88228fb93959cadf5e37ca7278d892f19c5e71624e89ce9c98c963299f6e37c93619c5c93a2739ee637c8f5a3bd9efa3259f6e329a65f0758f5a821a765869e1a649664d7273a7463e392e1826c84a9975f3f3ae8899383e7363839f3e826925e1d489f214da729826e7367cfa4d6383a71627c893a27393b220880d22878f563d68ee2821a099935ce0e7db8c96208a74e7b95f3f9cd8e0e7cfa4d69c5c93a27388222878f561d489f214da73286247ab23d87a9935c9f224e89ce2088a1e3d58f5a3b8a0869db8cd28fda776935a716551677727c81999dbc93a27388222878f5a8218ee23d589f256692ce9c5c0d282667130d2835205a670f354a775077c22a0775f3f383a7167db4e0f9c38e0e7cf941a4ee893a27388162878f567f9a7629de5f3f9c38e0e9d1942a7cf9281383e70e9c4a76e9e289ce8fd92e25838e0e529678b273a7629e2676f24e89ce2888f5a821a76d9e2d58a4af8e0e52064d727392aa93592b19dcdfe69cb5f3f0349f3d9c3e7729c3678788e8d4a9e0dfd29dd677f3298d521659fbd8a5c5c28a567739c4a762273893a2888f567f9a7729ded4524f78d569ddc5969286773273893a2888f5a821a76e8fd92e2070a166529676f4d8a76b070a76785995259d8c5ca9d6675f033816d9d6c232117a10a097672f329a72d9d1cca69d1675785994819c3c822273893a2888f563bba70e56cd5b29d4cbaa041877556cc7261caa67656c674f9398f5599dc84a99d609b8a7a4e57cfc93a27388162878f5a8218ee27cf865a82686e234288de7b8674b33495e19cbcd4a9cb5127449912e01063531c6a3521c56747352893a2738a223d5a71f7f9a72d82ac95282a667b7f99f3a277892e329889a9c7a6797cfc8161969f3e28767431f787e61ab88719cfcbaa35c673b1659ca59cdcd023696733325a4e59cbcbaa35b672b81aa717325a72581ae71681a6727277893a288a7239c68f559c7c75a35b671b208a4e59c5c9528626713208a70f277893a288a70b3d5a707329a4e77f98eee2778baa93967037de88bd9bfc82294866fb0ae84a59bdc1c2061a3dd935c816170a4d59bce16a822a4e19bbc43218366eb070a139984c5ae169956197ce5f298493ed9b9e13e35c659f2778592967a13e1825feb25688467fa66e37268a3a7a166df3ce8f919b6c72a045826e8b987c19b5cc96329a64652966a39a89c899b4c59292aa13e184605716b81c2147a2a27be8fc23f69f5e3ada0559b3c1c214785b69afa23a40390168219fb62bf814609e605709e8146183600707282028158e06261a01e80166cb1639fa59b1c21e169a0f59b0dc7e28e9e499abe6ae72466b39ac9ca58e9c96a8e966bf33485b6183a0f63a8898640066bb8a4898686c66b771c8a3a78466b328e9ea57c3c5a6070a62e7c38afd9abca3a79f66ab1789f099a9c9ea253a5a986ec94a86e66a328e9e6d93cc21e169858e93c669f343a69b3fa8d6d9a5dd168a19dbd6f1dbee6ee837e6f16693193888224760ef24ba0ed9a3db2a2259a699a2ca562998b4d9a1c2c60af84ed9a0de0e7888896705667f7089e822259e91984c5a6984667b21d89d63ba4d1334488c63476677300a3a999ccbda363a0d292d60ef83b8d1d8f1c21e8f148a324b88a199bc4b61298c8a11e508f0489f2d422d08a423804199ac5ea934665b16a85929965fd733485b67f5666727c8232998c1b2095665f3009f21996ccd22758ca67f56657256884628f6653277865a84d664f325a64727aa6453b7cede226664b23c8a3d991c94e06ca069990c1e205d804198dcb122c39291984c5a216a93c9981c65627864ab277a4a9859c94a85962a3252a2a18acc94a8ac6267075a265980c2be98465df16ca5dd926c06a03761df272a1dd920cb7696062870dba499897c7069206187249a25d320c94a861487b252a2851cdc87a32046471918735375c64637557bf2b497bd97bcd4a804411f1d2811d92cc94a92c5fbb14d9fb9979c9f68a24f1f2808f1d5f0c94e5f065d735585aa8a465d32f6a1aa3625fc335285b67f064f338b8275286c7e2) (ReplayFast.packedGroup 6 0x135c4d617085ba57644d759985c6555420791a84d63828b7e27a82a293f8205143c50e1488512520420708181863908aba13e85363844abb2e595363298aba0a8964e14392e2175a509593c5229cea6d554dc2a27244e133298b96384929a4d892be209843e2c4a09e8588c45384cca654d8e1217085c65545537329952657380ce2c4a2b1384e23a403a086252a1692dfce0a1358ca691a82062e593565468b12070a74e384882610fa5c9135e46a382a00613582a20818b9654d4abb54985224d844d727a82a20818c121d48d022df964e2ae84a293f8b960619cba7139cc62c38b12135a69a22855373909ccd4d1cc122f04ecf24ba1053a0c5125734e430818c121d48bc1382c1b291a44d70198ab21998ece39082a9081c1862778d0206c84d613e93469d19a0a329953614d935a5718cda070978a82785c64038e0a3bd8e820815a0b13581b24d184fa061853690a523b03480ce53844d7061826613581b24d1a7460a89a0a48ea0c232984e65e295c69e08755830c18606c934648e826613582a268284e69e0a42948ed3763529239139c5ca139a0c1682c9de8808ca65949a0a5e2450f4a6850e4af678314495c649d95e190ae72a918935a5e2a42a571677b23d88fa13a62032778baa88088a25e29652170a0a148ed23a4d64e0b3818e0a8079f3a88ea1065e267773218d619dbc1161f0676702580dd828cd4a82867632e59ccd9d2ca5629c8cc59d1c92e25293599caccda9d2669b3548d4a52d650b16585c27a3650329583697f1dfc64b964d70bc84f1593d64e9c3646b8f1a0058ffc1c28f463c70a882518d1c9de1df8f0235b62033548d4a59b61b717094a9828e1b688e600734093463695fc714894a9593ca5a29c8bb556cc5964b953470998da2135498b281a3c5135c4d619e898a4d1818620897ba06c92714d1d346352818606c95b25ee88a21d7a18556cdee63d6a08656c85224e555b307e80ce4e5534706181b256c9451262c1865178d4a06c923a511467b135867a4d18989570c7f29485347061934606ca4264d895b320897b94d1c1d67b98512822a501262c67a26284d5081cc82081832a134498b06189de262936e827900a7ce81b2383c7068419355262c1d63368186144a46206ca502821a3fa5e04757171a00519ec4d69cd867a1d58e0e06188225ee81b24af47579cd84d619e8e0e1d585362624fdf9a68d15262c98a17281b206881aa117857613882c29d18f23418a3fd262c18620897ba06c93611d5ce0e06181b2935893a2738a064bc93620878d5221d97ba84188a21d58f222624e0f38381c224e81867b98f5a82181fe3d59f3a3bb89ce8418fde06c882203495b25624fdf7b98f567ce893a27381868418f5a821a16a14884fa17281b206881aa11785761388e7f0b090ee8ff4e0f7b98f567ce893a273818684181c23d6a08685a8522383a20a06c94a5383dee63d59f3a24e89ce061a1063d6a08685a852206c952519ec4d619e92c24db818638392e608c85ca06c845e4d5857e3519239383ca0608785c2355a29240281b2828467b135a73606a81a206c867a25281862778e0e39f9276570845e17285763f784e149dcd4a48ecbaa2284fdf0b0921e8ff4e7f8808e7d19ec1b227781c2252818619e964e3299fca7f1a50a034961119ec67a27781c22528fde170a50a5e0970e32980d27f1467b277894a19e8f9a354821e281978299e8e2298b4fdf3e68e7f7f29781383c4fa14da46a8d195c119ed666593a23a7f3a105135ce0e19e84d649d945e35281ca3368e7e3258ca65119f6e4e6a1be5074e7f277923a7be44d719e8e0e9cd8e7e9ca936e0758cda171a09e4038e8217384d613e84ce113a10a18ba0fd135c446173a09e4038e824029fe635285c627781d6899810a045934630084160b684d61138baa3f784ad9cac5120758cda1d4a72a171a09e352900e8ada0863a08c9632984ce11384b29d3a70327c9f6e9c0674f85995199cac1d654c894a33680ce86fa2a2900970e3259f6e5e0670f2b18cc58fece268fe621b1448cda3bd8e827be84ce325844e12b4e7f39f92e6886936d828e67a4d54e7f39f96668278d4a8ad900e3258ca63bd964e3209f6e8284e7f88685ba075851225289de33687522ea85969c3a4c23f98c963298e7e5e084ce27c9f6e22f844e7de84b119ece0e19e93be9d8927614d93e216581069ca9b319ccc9f2270672b148939919ece0e19e92c29d8a7234b9936e354a3ef27785c29e0a239845c72699d60a35848b1a52a5a0b170a78519ece0e19ea0a214d8d028fba1163e6970e54c881a0348b1a0399a0e2d59a09845e7620709612599a1169c7ccd286f63ef148a1163e6a2031489531845e76252a60a356381c2252881a034a3ee0828e127d494862c6a0a286f5fd3329a2013f6c9de7f4467b383867a3f68c963299f6e570a7625938f9a5e04fdb3f689de070a71e845a1663829fe69c361172529666845a1659c7d4aa3e695313f6c1c2252a762)) (q (ReplayFast.packedGroup 6 0x81f851a3de92a581ec4429675fb32e2874d7c9c7fa1db57cb1c889c13decbaa3de55373bba7513e9c5b688e4f373b886dd233c1161ca89de281821e1698d5209d88ce38888d23ba4deb06b808637aa64e3cd4f7b16da0a13cdc9de1669fd654d92f137acbaa354859216989de35e8ffe378ceb61dec42e18241af37a808606b930a209808604184363de877a3788fa62c18d7e2f38f364bf904f04581653cddf267fa810a7ec4deb02181ae4c292f62c3877b2e5882610d8f7a3e98c4506bc0863cd895a217931206b9302329892e3528cd227781062eaa72e9a78ffa2c18dea3ae889a19587165f280ba8f592fd06bcf360219312352904e41481062ea81ae4bf81161fe8f7a3788166109928d06bc95a277a67606b87267da97c2325865635b8f021de5fd31fe87c13cdc0863cd9fd24b441af06981ae2138c02286812e048a0797f4c0864bd881a0418baa54d9fd24c06117206872a8f24f7b3bb81062eaa4e69c18772325a6064c04f3702189de281821e354a1464c48cd2170a23a8828f7a40588d20458f3684592fd851c0864bd881a02181062eaa7163fe8ee61dc8656196a6a64c060c32f0859a9ac607f10ba0c1600c94e81f4edf25686ae2118711021cede021851e07089ea10b819a06198028218eaa83bc59a18460c31668baa9b986117e2c64e7e25bf77f98d715b1c2328155573166a73d49ddbf628e9b9d3b7cede30491673408da93b7c0863b789ea1489536531916608c918249d516714894d53cbc2324594edf3cb80868308ede08c89ea4609fc93b7c95a08c81c25b096c62178cd2352a0ee55ca3fa8998ede04596a983bc9de070894a281845e178857e26da6760418baa5aa872a1fe88ce1dd897a3bc8efa3cc8ef6821869e346820a2c1a149830c08654dc23254d605706c825d3cbc08608c89ea54da0561488f2e460c1860974f2f070894a46094c6275a4723cb8dda8256057021823254d894a277a056329a0c25a38cd286960c332989de252865a994889a2368f267d4881a8136057070967e5b18cd286f94c554dc1b245951835a3927659f516727a825d423c6a28bc4fc321186ae256a41e7fa4edf2528ef68218d1a0828b0602e9fe9021c0863b74e4b3aa860d330c0d204586a28cb8afd021ccc2021851e9b28d025968daa329851e9b28fc21479fca0618ca69b2918a46089de070894a2139166587895a1aba0565588c02077908e54d97ca1c48b0602e8d1f3478e4a2bf5537195807283b8b067fa516732989de070894a196889a3cb8dda0348afd021c51e9b2808654d8ca64595537147894a33485b654d4cc33408daa27a851e9b2a6469a9894e9b38c968159562830867e06c81de460864a32c8cc22178bf64238fc359287fa2ea8fc1423c6ae42360c358788ae52d5f3f3008c793b7e25a3b79faa0709f3e5818cd257d8ca621d895a277894a2818baa86ea1469cb81063f7a69e19581f63f98ffa2c18f3237a869e8f5870e21195f17cfc9de0708d02087a20a23396c65aea0c2388826e36a810a3009f253b7c9de2529f3e57d960657a8ca69cb865a3b75f3f27781c2252a20a9c596c65a38ffa329865a7cf625b991a25a9a948cf28188cd896c656325a1bb2ea89de0708d027ea8d6e0418fe63fea3467d78ee620687fa1de89821c98daa86c826e042a1ba17095ea8c995f186ed68e8c996b9233c72a04587fa9b6826e233a1973ba8e21851dfaa2ea88a25b1a3ee57d4fc327781c2252811685188da3f78d16261a25a3f06147045872a277a6da1f089868658f097eacd4a3549605372cdca37e8191383c9de86e820685193061668baa38392c214185ae0759fa9383c45e4db8cd216d8d4a8289ff23838c9613e84ad7f7ccda1418d15383c18606c93563838ca67f761bb9c8a147851851e86ea5ca16d85ae576646b06ca46986ee1ba851851e972c1c27ea61bb86ea14585ac99a85a61bb27785b6167851e081a1ba08c845e15f859a3518baa35e8ffe54c8eb6957c422184642b3298d757eac9de1669fa981dcea6261a0757eac60690a9fa9851c2068518522532650b26e825d851c1c20818752851957633696ce35284ce8ad844e942646b3309f69851c206277894a1d4a46a11796ce3348d4a851a50b3258ca65af81b29c084b191ac20657e8f9a5b3642b3a989862eaa075395cdce395408714781c22528a0633485b63528d868ac900e4058fc23819fb63458afe0808ca6021636f1b08b018acdf5e807a6b9880c22e27061bb86e95fa16d966586ec5a617096cd62cc99a62c616b26f825d2becafa0c04b472978a6e2d159b729f8a7619499b5858ca5e29b8b4184ec7e631487d9830ca060878d5299e609f035929981acb1286e600701fa36d682c1c284e94a5593ca562998b45133ce8617184cd54dcd163f09f5e807a2ca86c4e431c28b51384e55e12a4e0b2958a5a3584b7f27c8abb06ca0691a4c6fe3f386911dfcb9e10d81066c844732dd83690bfc2c611c82fd1dcc772259877d) (ReplayFast.packedGroup 6 0x3dec9f6070a20a9098cd22858266304867a24e8a063dea3ee2b98f525549f5e08381b27e5954620ba2ee8f7a37e5534f7b0708cd22858266304867a24e8a068fb8ae63d6a0863de8cd2352893a8fb8f528078d822f381c23d6a0868598ef63d59fe60839f5e832859e274a20a41e55bf1cea42141ec1b27e5853627d844641e88be12d82ba192868541ecc9635b8d0e2e48b0631e87ea210949a8bb94a11a1c9f681b88be23d88fa1a184f20bca3e13dec1c28598cd26824ae724ea3ee3d68ef63d59f3a3d48ca63438d161488ae53a0ce82285826619e93423a08a16099a7be304867a24e8a0627d908241ea3ee3d48f5a7d7820e3bd95ce91b92ce075a72608c95be9f097ca4d4880e045a2ee3eb932a1a78856819866e2548f7a1c357cb21f8a0e1ce88422fe97c956fc93a8fb8f5a3bd8f567ce8f5232995bd573c93a3a0a3ee3d59f3a274a7be87195cd848ca0e848497f20381160839f5e261897e8d961c782a818606ca1064d860ab27d8199573c93a8fb8f5a3b88f52807907a42089f64bc81de9dfa29606c9f964ca95ce1ce8842300a262838812e04888f29d155cf4d4a15a4a955bf8718ae6343513f1cea6753a0c1c2285826619e893a9138e8256b8f86144a4128fb96e682a973d3a0e44e24ea3ee3d59f3a3a081c23d6a0868598f520839f5e9efa7ca44f9f9656f8f8653c55bf27d81c2566882e8bba3de8df95bd44fc93a8fb8f567ce8e8244fa4129da513f08c893a8fb8f527d789f6070913e45095ce86186569f395be7c6ca0e1ce88422fe9f1a2ec8bae82e67cf045a3dd3a0c9d224e818606ca4468418e81913c1de14d81c2175a7ce913845e9aa85760af82f20d7893a8fb8f5a821a166440804206a81999f3c1c2285826619e893a9f2a3ee3d6a08685995059f2e7be070893a8fb8f523d69f5e821a1669f2826e08794b59f2c10a045a37a54560ab82a8f599f1e08685994799e2c73a20ea7897d5c82e0349f558d7c1168d7611b7e5a066061a1199f0d2be90993619dacf5a821a769862c12286267bf340a7bb2858da59c9e4269c962974b8a2964d8659b96692a5847c9f684767b7529a33e5494ae7274893a21da1068618f320188a9a2b986ca9eccb26198a7af3b08f819eacdd23cf67a73ea8d7d8d6c80e8d5629b045a3595b1c9f25b162733ee84f1077c1a207761f7034a2713a3c73a20ea79e1e88bce8a646df9bd81fd19acb9a35b452787d825d031c8de23886ea1b78d0e34680d60318aaa32985263a386699e8c1b222f679f1ce883a8ea679b0348169949ce2a7d78f123d4a5261f067972838bfa82e57bf26d87a221589be26d97be09757cb7cd97c982eca8a1c8a0b99e4c72a045a3659e3c10a898678b27d866e1e6650b94287999e1c52214494798c4c7fe8c4a57568dda36754830e76667832b286999d3c38671a674722c868601057bf1e9807a5ef673f1638ecd3d3cf4e39665bb169a5b99cec1ae53e63b38ec8eb1984c5b6984672316985b6587531706b93159c1c10a7ca66f30b182c215d66e71a887ee1b866db0d78419817caca2b1a05d9b5cf1638c826d9aecaca2ee669f3528cd29a7664b2998bb97f3e23a7f3a64987dc9f626ea1f67d066b326e825984dca7a2ee5f130709f1209b52af1658d79228d7ba22887ea4ab4cb32a28cb21196093274a0913f7ccd2352a1367eb875e3f76447274a6f18e3c92e9114f6f8e3879939dcca681041973db817239d8dd20658192018a1859a6c8228e9666327ca66199ec93a8fba5c7147a1538548f6993cc59a92cc42e1845fd7166a55d6fdc43a65b40f303c85f63408dad3e9dbf63d54ecf1108609372c9e62168a3d347c9da3299fd5330c21e60e40f303c865f3e9901a3ad85b6074c59a1de40f33308f6293c885a2f2a4b299e80f214781c29b2965a5878ca634794b503ce4b241f90764d8932a4bc89da329821e169a0423f98ffa7d7a5c63ae9fe209d80f23b3889a07381d21978dc999eccc2279a4fd854c59a10ba151347c51e0368b1a34764f317d91658d1c442045a4f13f3c1b209440831a18fce0204cc317d8d028d19342147a6ca58d8daa330973e7f28186944c9ea83f4cc32f287ea213885e3304e2f061a461020e512020427338b8271907cf529079f05994c93a8fb664b2768ecd330d6e6330972d991c8fe270660f276a041981c51e7e965cb279883e992a0e180be02e8fb659f20f8a3d1a0c68227864a320ba5718c4e3123d664732a28bae1cf83622e3641f25b8a218fbc9d228863d72749faf24e9fad330c1c233062df232a2dd8f2c43230f63a72ea81068e98e0d8d1ca1606b632724e8506914625b31c871586ec5c698361a71ca9fd1852ccfa878614704582797f5c59a7f5500b402a0fb7f98e0f277859a9284207277a04106bc20606b8e0d828c72a0459fd181fc4363114f7b2c18c963434deb10b860d146c58e83e41af06b808637a851a329936216d8fa64068eb63de859a1824f7b10e9299146c1ae2778086)))) (q (q (q (ReplayFast.packedGroup 6 0x4d4873a030866a4ca404b2498f6a37b8f567ce8f520839f5e045a35a3eb8bd62f4826a05a826e1a9804a08682160668dce0618f3e9234aef27d9eee4b192be8d789264ae873a4a1843e03092b219ac0d62c5816a31086ea042a579030c43e3a340bf0998a160a989f644ca7ba1508f5a8218f528079f5e173a6f208c81c224f866a02f883620b8686578953a030897f14282091a1c82e20d9eee1a1912e5648a0e1ce8d4a258a79e2f38c0a3018d8282ea04a3328b3a35040bf19a893e07089f60998a160a991329ee85423d6a0863d4a01e7d785ce9bc80be7bb8aee034897d2bbc1c23d6a08608c89f6030820a1b7850a04295167ca94f1030c0ba033951644094f2283873a258a79e1ab883a3028c061c78b3a82e40bf24fa12e03080d202f40c30708f5a82189f625f40bf27d81c224f80c202fa7062bb40c33d6a086030947d2bbcf5a8219476030c0ce25f40bf24f81c23d49f5e27d826e1b7a356086821603080be4339476431947e36e8dc27caa79e20e8e8a39383fe14a9d7d25fc1fe061819919ac93e07089f644ca7ba22d8f567f98f520839f5e203811625f95468d6a2f209b86422bb86a625b821a08586de030a36654990fe54e8dce2f4866a3cfcc9e32a8f3d8d9d34e0839f5e171a35e52246df0708f5a8218f527d786dd551c1168d5513355191318d5c93e0708f5a8218f527d780ce1b755470998a160a985ca08c845e15f8d5a15d853613881de9bc82f20d78d9a82a954606a80422978cc63c16213352811689951330998a160a9a12e44c534f0839f5e045827a09d88de8845137070827944cc9f608c8446173a6f244d8d9a44c95ba203934d44dcc028d991354d3d34e682c93e8fb55bb2748a2544ccd9a3d49f5e083a01e44c8bce30095ba0759eee8d6977544cc4461738d9a9bc89f68d5a36668291318d9c9b6210a0e22fe864e1c88bb21e58abe31e513317391318d5cd9a08c89f644d9a0a173823227d913644ccf52807820e7d78d9a9bca36644c95ba0759eee8d5977556ec20e7d792ca56e81c28d663678d9a01e7d781d67bb937a274984654f63674b289d20709846523513344c9a0b203934e5dd95ba37cc9d224f8df144ccf522859a0a44c892689751333d4a01e7d789f644c9eee4de850a54f5137283873a210a64683851333d6a0863d4820e7d795e64b295ba44c91365728bde070a2f22f881161a9a6f609b81fe877821a08580c23278caa8505a0b807820e7d7823227d81b27e59a0a8d981d67bb97768bb97198d9c20e7d795964b2908e56e62b35ea81c224e8cd28aca41d8a5c1aa09762833da8eb619e61c73878679861c4fa13a612f0998a1603182a5843ceee7f9a699841cbaa1dd41031d0810181bc88290657cb1668d75573c1c2147a6c54adcf6a41eceb6074504f24ea281411e416129503f203967940dc7a61e7873a21b50332749f9d40bc2c69be4f7b3d59fe63c8c9d21b24e831ce87dd39fc9d28fb8ae77cc8d79228c9ca226477b222888611e47373d59fe61b2cd522e692ad1a1c83620395b519ec58e1de426b203904d073c73a21087a1065c59a7ef40c73a08ae60318a16099867a90992b6334893a274a3ee832a3f63d5859e4b69f3a573a75a4cc818684140c72b98e829ef8736228868603181ce234a426334893a28189d28fb8d4a832a3f63d48f563d6a05a09a903e41192e28079f3a7f98ef63a7a1068618ca63608b6206540c71a181b27e5a42628585f6099867a24e89d28fba3f63d692d63bd8ee220b80c62c6a5991a1ccd224e8a0688289d28fb8d4a1118f523d58f5a8079fe63bd8d822f386864b888768618ca63cc8d6e34386ca2e48b0639f92d51a1c93a8fb8f5a3b88ef63d59fe63d4820e7d785d6274904a410853606c907a7e586864b58c9620ba10d228e7be3a08ae6228873539fc85631e48a3172a6f208c89f614d81de117954615f85761388d4626da0aa06181aa2288f211cde426334893a274a3ee352a3f63d492aa8078d821118bce39f8cd2352893a8fb8f528078d8228189d2234a0ca09a8e9e2d881ce3d68ef63d59fe67cea05a8fda42640b90363dea7c2841a1863298197065806235b8d0e1cd81922a48ae29ea4f7b55192a939fc93a8fb8f520839f5e2818f7a39fa7c13dec93a8fb8f5a3bd8f567f98f5227488768618ca63cc8d6e3438b922c186ca31e88564ac4e7f08c903240e89f65f281b24ae9f96203a2ee4ac4ae73a0a7be39f81c28828a16099867a24e8ae68fb8f5a821a1665274ae72858266304867a3de8cd281b85ca0708a16099867a24e8a069d681862b985229114ae72b994f581bcf7a573c5ca06ca7593dec1c2909893a8fba7c63d64e7f3a08a16099a7be19e8f7a39f95465735a0b21097ca193a0e1573c1c2334893a9098c12281a3ee2b98f5a821a75539fe7be3a08f7a5518e82334893a8fb81c23d6a0868598a069ef8c12285826619e8ae63de85ca14d81de1178576138a0aa06a8e7d553c35e84b554706ca0a9) (ReplayFast.packedGroup 6 0x435c5a2840508f2f69cc9411c442855a4553efd04612b4fbb837a5ed235c21e1698275100c5b623543ff7caa79e0ff840213c4f93274a1c53dedfe23a7df5e3a88679235e01e7d788d5385ce1617085a65ae4e1757c85b65924dd70839f5e8a64dc310ea40d232ca2628a89662324cf72038cb74d38f527c14cb332d89563ef4bef984a5f1228c9262284b6333da3712d7c8128dd498b2749fc11cdc80694146ef24ba4011b7ca028f042171fb8e15048e6ba1e6410f170821e045880e60ea03a94940c32368d91002ccb259180c297d800a4dd88b64d881227bd400b32c9646030800a97d821e07088b60439eea3d49f5e09b81160429f2a5d881232728735043d78a7bd8f527d7826e04281167ca9771002c00a32c9646030a5f64dd932a9288f567f988b64d889ca1b2400b32c9646030a5f604888b6002893e3de8a2902fcd6667e400b08781c224fa5f60488a2a3d49f5e09b81120438f5a8218f567f987525e29716491924e27280d202f81fe062800a07088760879f5e09b810e0458d522628dd62d792ad048c83620b9715030d64632c804a27d86ee03092f259b9eea048964a7ca810a8d594b5048d54652d40c301289f62d881224b892ea7bd88363d48f5e7d7820e3eaa35e4b780c24a241232d8826628582a601289f637c82161fa88362fb917645c955a594873a7caa79e14f8cf27bd8bce3d492ba16781220ff84f287e8fb9085cdf224f81c22d8826628582a60128a2a3d49f5e80782167caa79e0428bce09b89863608cca3d49f5e0709f2a042827a167883a1aba79e24f896227d86de8d580ba1c4864a19d946e435853e04883fe89c4217012893e28a8f520839f5e27d8dc28d7963a456915e3a78d4a0854e9f03394a1370d64255194ad2d8c04a9e29f960618bee2d892ea4b78116274a34e44b4bef20d880e5904b6324f81c228a8f523d69f5e083a08607f80ce52ba35e52846ef591804a27d8a067cd95963d48f5a3d7a0863ea961a1bb92f2461917e596966e587908e070893e21d89ca03487ae02f81fe061818a1b7810e0448dc23e484362e68c3e81f8ae22fb8d4e2d8825e0848e9d1bbc04a1bb96467cd95963d4820e7d792ea8d792de58692e22498f6a37b8f5a3b8a01e352873a4b58dc64a2843e2c5816a1ba810a3ba4dc74b58c4703592891bbc04a5919f36565961a3d481c261d960a37189f624f804a7cd80d21b7810a3d4873a7d78f5e3ea8f6a37b8f5a8218ee23d59fe68078d4a3ba86e2070893e03481fe0129f3628586ee2258c453bac69e236a3421f94c4735289d240c8d6e0ee83a605b46ef03489f6594a7b610f8b161bba35a3114dc73d49f360709876585914a453960e3528216191c0ce526421721d89d224f81c23d78faa3d6a0863d589f61d48a0607f86de062818e043811237182160848eea35f8b62191560b7cd8a1621b960a03480e67e35f3720d882e58558770839f5e8d7a2ee58556470998a160a98d9a32c561b22d8cb1579c7161c380a292655979288a2a24f92d5423c20e7d792f2587908e592555f087a01e7d78d5661d4cb39ee804a27da12e591873a2108cb299d89d2285a48a2888f527d795e64bb961a9e386dd32ce12e01296469e2955e0998a160a9959632c55e79e3821e09d826e170a2e5565c9f626fa05532cdf3621f873a2108bfa27da122092879a1e8864a2eb853640b8cb1557d55e08795e67d78f52928959615e9719579e3624b2a33e579564701289f684b964620395ba3d49f5e8d992ee55194b18d9c116087983a09ba2e70709379586d61a03492ed591d64697d9775557d2ee5578df259c468707586857c1c1162039f0628a896e25988c209da2e69db48cb232a3658dfc96e2896367045a6d61f1635b1958b9240d62f3835912d822c5b64adcd4a4ada3ee2318d8641e9019235c27609e898623552b716d92b57c1c80e289934e3d45eef31b8c5a1e74f9f3e781d175fe0d64b3cea207452bf16d880e074934e3a850034008ea14aedf5e8078d8a3638986617518316d8ea23ac8f9e807a05a92488d520acb1620a51330ea9ab144bcf5228950ff82281fd41fc62e18c9d0511dc65219287a50bfc4760bf50773528d793ebda5a0549bcd3cfc0d253b4ecf1668ecd3a3c4322e6880a9434bd736388da974404b2f58049373e05a8fb4dbb24f85029144bd70998a1617d82a52f4cd4a3624b3b7ca83e69e7497f033897d2bbc8363f846a78169fb6938896e86c46873399f0519acb3e1c5426b24fa445085c9f646081fd032e3a2405404b44c826628582a601285ca08c845e15f8d5e26d857614d84e29bc81de27d82f20d7a0aa06a8da6010a432192a26e1e940bf032818e07f404b44ca12e0129ef668280be22d95ba20d935902fd5ba20d9371012c26628582a6173a6f244c823227d8f527d7a01e9ee854202f804a20d86864dd404b02f89f644ca7ba22d8f5e3ea8f6a37b8f5a3b88f52807820e7d78aee4b3936241f90764dd81d624992a610f804a)) (q (ReplayFast.packedGroup 6 0x50f82a603c520327c895221f8f567f98f5208392064808a1208981e617ba14a87282925cb810a20387c22598726270872281096357b9d7567b9a41256b5ee75d596a67bd851e7b981867f25ee73d59fe65d596a6329a60e58d85e69d65847070851e541a4f2857a165578cd9236a52bb16d92b9577ce324068e2a3c481168d255d32318209571c07e94555b7890891d569c5b68a4559316d955e164a1a11dcc1062ea877155ec72a9d4555b840a405522c59280b8609435c50643553c324b92c73298cd28735167329a1d944ac0e27e3512310e816907ce29e06181fa07f8d0a07c4f432069a95392c65a9b942877bc83de0a14de3070851e9af4d7706c9f692dfcef68e34a4f147a4f109bc26e522453f8438f5509bc26e55e859a14f46eb8218e4914fc26e55e843a14f955a1ba95d24b1851603386123aaa08607e818629395c624c820a94481c20a693c1293c26e55e843a4b1851611288b61519dfd1bac26e55e843a1ba8f6a3ad861214592c51bae3ee24f92c514fc26e55e859214f86ea16993c20a692c657489d224f8a223da8eb65228973145a55d1bac53e09b957a16486ea0a695d24b189d224f872f2888de23da46eb4f092c6087826e55e8592070842e09c453f09b957a14f95de1cb95d227a95e22578a3e1fa88b657192c624c85aa2768592354912a44881d23a88ea63aaa01e3bb9fe63b8a08688d8d8a8e98d7635e88e22368cde3388b5a5698caa3d08f623df959203486ea59485162c8472f14f95de22d95c6276826e55e89262888f6a3ad92c61cb8516522472f09ba4f255e453f459826f8f793c24b1826e16795e214f8e32406872e5748d9e88e95dd14fe33e14f472f4b1826e167a3de4f0a092087853f173955909bd5e28f793c24b1a3b20a895d200295a67b988223da8dee6118d4a4b1a3de4f0a3b20a895d200295a62739ee63d6a0863d58eee3d4a01e0839f5e17d81c284b95de208853e24f8a0644a91228faa79209b95b60428bc22ea8106841a4e61dc872625c872e3258aaa3ba8f322df8cde33895c68f08a4e2258e928239c1e07f834614a63eb4b1a3de4f0a3b20a895d200295a67b989ce3d58eee20889829d463b38f793c24b181c28ec95d236795de06ba72a5698f62564a1be52263b38f793c24b181c224f89d28fba3f63d68f6a556a08637ba3ea56989f68eca0fd8faca168f793c24b181c217da73620895de14f8636611c41e52281069d7453f13e984614f63e306a82518f7c5de0a59ef206ea3124b1a4ba09489f68f0d5d25699ee63d6a08624fa3b306181fe033948914fd48a14f94cd8e8c9621c7639f27da6b21e9637f0b182be138514b2a691498dde376739832a68d63770b2834268d42e70b9a58a2c860eb2768ca683a6293352859a83ca291867e19e28863737d88b7638f8369819c86a819886d8d9c2c60b085898d8d69e50181ae5b4635b6a0813a65b5e33277a75178ade2a78c8c1678b6357294a6498a1e74a89b601b179a01973ddcf6927a28676a5cf77429d420de9cf5005c01611e63530ce83227384bf32fca3a9893c6a220181168934dd72048dd50a7c29e93163432f6881235297fa3e8820e8079f4a2368d818c8c53e33c84e98c4c9ea92e62ef24fa0c98b9c9e6967428b08f828a46181aa990825a03da4f98b3cdce3fe62cb177829618d629b8ec86097f5c5163da8eb67f561fb89a8a893a0c83e3a061870a69ffd805ccf28056157274893e8ec9761840c7c63d460df84b80f1460d01a3ad8ecd387cea24608e1e80788c68b260d3079914d833c5ea15f564717b9645080c1ca14482017fbc5027fb609f334851e7fc607f2ec8a8980ec9361a8a311457c7f2948915e3d4463f18fa3e97f8c5ce0da523b48ea09e4c746fb1d786d2198468b1be8689136c8fa13680b17f0dca60df9c6d7e5c39271a40b302d830202c891d7e4c3b271f42ab7e482a97cdd68220196ad7cac1426a05f0700880120375d2b94da55a0ee838e6a959fb00482d561dca9e0aa583b0c282a95d8c50243556bb140a475594c946833564b177a4a5591c1e604c96430898291133cce613347f71fda671064c172064561b586963b8d48871586c9622578871583c72a1fc8b9691f8a25059e542059560b2a682ae1988ec2393517f20395b944cd17e44c55978fc836907cc94623781f21ba5547089a6613a6cb860da455f284822681b444f3d48f6a3a68eb61578606113a185528c8e2400536324e8a291f1c20e80787c54d3c94a1478d154abcb762db8581493dd0674a831e7375187089828d45fd17e46183960e69b59461d17e6c883ae95b517f0ec83b60e79b0d44cd17e44c9aaa0eea56d44cc3a644c517f7459ac20e89d41134cce6134517327388222894fb33e88fb2083a05a2898a2a25988c21ef515f27f89ce8e7515b20ba7991f1c7ca1f188da8b34d930a6a321232c80e3758f528df88c91f3c27a09d88de238898226187ce8348d91453c29a7bc514b1b5866144bc5b283ca5ed) (ReplayFast.packedGroup 6 0x7b8f7a1818516373821e82490f1373c6061459085181c5aa1648d529b286067fc90b23ac88c63734f7b139844e3de8f3907bc01e00f803a00b81ee4228cca9ba4f7b29381ba3658f7a42d8bda110a3813dec5aa3de4f3b430a6ca1459101113ca7e1528a763588592139855e27189ea27c89f68e4844e48f922a481a1568fb87f24508f6a9058dee2588f3a479980680ca24a07da039113c4e629f854a29d8d6215789f227a89f61648d5219285aa113921e47d9fee447a41625891ca19685ee7a0444f16a8a7e1528a76358855e27c89ea8e489f61648d528fba1568328f5633288da7f9844e9c59111113cf6a3ad860614581e63d4820e08985ee113829243989827f447c31f081e68be4f3b089859e1689142079a4160a4896204291e6370910137acd562f68d89207d23e45081e629341ef007803e00e802e07b881e37a908a85590b137ac592169821e7e9a092140911d32ac64a19489f61e544e71399219327ca0a27a823281b4a4f33c881d139ca4e41784e64678c9e32a920a3ce8fe63fc8ffe8078ef63ada5ee90791164858cf2257a40e42a85b637a4f3b139919e1668caa48289da7e7907632992162938b9a365921132ac64a9a98a4d327d05e139919e14590e9293d05e139919e408863a29d8a7e483893e48689d28fb8d4a3d48f563d68f6a8079fe63bd8ee23ada5ee4458a4e482a2b242aa41e4858cf2806a40e4588d6225885aa164a042470a0ca3628606182907632a8c9e2368ce21458b5a3078f3a1578f8227d8b2247a983685b641f1478cd28e362b348684e6467905e483893e8fb8f52807a5ee44585b6557a2b24589216117853a178a6aa15d90ea900c3c216685161089dfd293d21a41784e6467920e29390aa16da2b222d9215293c4e6467a61e486905e483893e8fb8f52807a5ee4458f6a3ad81e69008a4e48564032558cf29a4609f163a09d877cd661da5c6b08c85f1551ca1208fa06d3f7cca6274893a3f744e771a920e139921690095469999c6a48384e6485a402877a41b0618251877c4e6485920a71a920e459c93a4595c6b55184e6485864a29f8a5e0a889ea83f921a061a246278920a3c78da24845547139921671a9116336905e144a1de42a8296551920a38b84e629f8a5e3319c6a00f847a007a20b0b584b1877dc6a44581d645884e6485a20a4865c6b45884e6485905e82f90aa3e69219207ca0a257a691139c8b64828d9e483854220791624869c6a42aa02644585ca139804a47aa75a20881868778c9690c5c6b2079162150801e29d8a5e1748296461863636683ca0b58bba70cdc6a70c481f22d920a367920e2728926220854a354a41a42a8a1282f8226445921a66d8ce616f89f691291ea1fa98362079826484641b367921a97d920d905ccf2903ca12079a691900c0c60a590a9059c16628763f3169966d872c1c287263eb27d825985dc0760b54b5f2d7a175647c13e64761831a8865a1caa6e686087c18f0e3ee231a2353c1e1723c1555b2028bda55646eb1ba8209853c44216c8bd68534e87070a0d61408e8586ac6a22008bda86aa2b9802c30a78052bb4aea0093a1ce0659444d30758e86134604f196a04d8ecc5b2835850285355df20495dd600ccbe6004bd7807820e2f688122f563a72559f69577c5b61f3cbda57781161f36053072a0518e0cd4a16485aa83ce0f2362634b14d84e58cbc6a22f6811690ba3d11cdc736239897a8f4629f25e88e5825c9468255fd30429fd18a4c11620186a2070a32e59461cf201a315872c946034a315868c99a2e35c5f717833e70b458b0d88589452c056452619b00b803e07ba691857dd820cd9d65852e35266f610f036a199085c65a085610701e868d840c93e823c1ca25f42630a585de098602f2088fe17f0c0ce0879f115aec1865ae4b1f2a686ce30886629eb8b1d0b9caea0c982e52e7c32a2ba86d60158aa258282ae2e7a58d7e5cb925415f6f02680dd69fc3122ba808e96442e702382e5116c17211655075419a8a69f838e6a65c3370c9c4e0e39c3d71adfc20eca74d0e0c38270c83ae71a43830e2838270f5ee707d87662259331719c1b29c05847733a38273155075419c6e0e29ca5541c3ba7e5520348095060e8837671a55076a2837269f52037199a820e29c713f5ca722f14ebb8e182392b4d34234085f6147894a2b4973e32989da611943e3f596369839ee63fe8ff25d282ce3ae8ef6578889a8b78d125b986d62bf4ad317d8ad2480829a611943d480cd0217d80f250f920257896e6034a64e8a8a31a56b520317d8ad13f5d6a64d08fd60a68ad35d28ad29944fd74d0894a147a6667ff973e56b8ca63369efa9178fd6061a05a944a6525d248bb7d988b92b4cf5a8218ad206192012b4cf5a8218ee23bd96a614795065cf8ad227c96e6034882e594a29e8b755073d6a0865a98ef61479506859934f238a38d480d6a614781fa03395052b4c1b23d68ef65a98a167db9f9a3258ad27be934e56b8cca2369202))) (q (q (ReplayFast.packedGroup 6 0x331863a2348cd29ba88d73299061234cca648a463b03a82a21659cad06fc63a06f80ea16588d236890b1234cd521929fbe3258ca623448cf06181b25ee90ad18ec1be03a84e607b84460a5a0be0898a12152888266d8d5227189f227d8706177863613e863a233911e48785be4b148cf23385be4468fde44448cf33492c691287f247c463b450923e420920648a8cda14487f2329a3d5088ddda76d839673e41ef36880e906fc54a22081be28289ea41780c203a81be1fd84e629d8a7e29b8a5e42d90ae3318ca607b90a28588b0e30390c22f69edd07bc2a223541bf0308da503acd7a2c280ea07b81be1398222346864a193895a18ea34641b9f0e02e871328e871118ecf6206b91fa11095ce41642230888b0a03a81ee030863a233a31a235cf6242990b629d8a7e29787f63318bb642b8ca69d848cf07b863a2568b0a030864a1938a3a2d1870d088cb0a03a81be139822204588d67d78ea28d190d609b422335e8b0a03a81ee06f801e00f803a00b822209b908a447829a3d8903a1109112147a6d1088cd7a2c280ea07b81be1928cda141822242d92320a68f6247ea6a627788ce488422303081be07b80ea35e85a21418cda9bb8eaa3bda0862f895e2345a38e24882212f8c64a19390b225690263208be221e4d93163861135ec0ea06f8b0a07b8592354864a9949fbe3d58c963299fe63308f224884d1b06f906603a851e146923d233c8ce39d4d17336864a4358eaa3bd9fde8e38c964878cc3254a465326c64a007864e00b895a21781c52f8c0ba8b548cf3faa38d19ec5aa19e40eb03081be03a923607b907227892267bd8f6a3ad859292c851643e40eb030907206f80c207b84e6278922627688ce3f98ffe7d78eb603a90ba0a6a31a5d89139233c9ea1648d52192865235e8b922f888ce21487952f8c29a3648f62490a4aa47f4bdf35585aa2f6a0f1262d0b21f2c1ae47d41ef18e8a0a152888227a905e2c281be03084e607b90b6490925297590167ed8cc107bc1be03084e607b91de49590ba1a888022628bda4048f1204587c907bc1be1398bde42890c29758bda40390123b88f123ea81ed2f7c1be29d8b0a29b8c0e030a1621398be22508bde2c384e600e802e04d98a24204be3479a5d64059fb68cf90552f7c0ea38a8de6070821e169880603481168939f0e8c5816a30992412c2c1be18e89ea13980c21528a7629f87f6358855e2f788ce2f885922c248cf47f88ce42e4be327a8a7e1528a76358855e2f890a6430a65a42b4be328581ae4164bdf27a864a194885a1e64b5f10b95912c2e60643090ae16aa0e9234c27e42b463b0308dad09fc1b2997422396f921d071c0de1c441bf03091b61398b5e46a91ba09f8cd2355893a20390de407864a18e801e193802e41480de14880ce4d88f523d6a01e3bd8ee28218d823458d1a856a16607e8be22f78b062c2919223481c606f9f8e1c688562549196468915e326818e088a1412d7cb5e43780c246d84e64268116414894a1489fc12d7c54a42149e3254a5bd237d7c212889e11fdc94e96f427f13991b220480c246d91ba3558bda8ae9016816827e4d891a909fd1b213980c246d91ba2f68d568ae900e3b890123c48faa07b91924059fb620487f62378b5e08785c2045827d2d7c4e603091b646e8bda355a2ba4038ee24048f123ea81ee46495e242647f77d287ca46581163d8829a42641ef20489422c386a22d7410f03480ce43840c303084e642a87f6274a3f607b810e2038e32429a0be032911138cc1ee03084e642a87f6274a3f629f854a29d8d6220389f6157902687f8f567f98d9a3c890b507bc10e13987f607b80c242a854a29d8a7e4658d62274a3f63a79099043c7f6139880e27381ee38c905287f8f5280780c242a893e043909a1d4801e00ba192442a41625880de43788620339f8d38cc7f613980c242a89ce1caa36a2038d9a41b893e87f810e3d490b6807a19237ae0be8f747f703090ea29f854a29d8d6207b91aa13990aa37a855e089a0be0a589f644791f633985be177828e0428d9a1fd923137ac0c207b91aa13990b23308e324068de943ac9da22d921d42ad08248f880e1528a7629f88b648aa4063d49f5e35890aa48189f615790c2439c21e8ff50ab20390239018f563bb89ca55e4deb1708d9a8fd8dea48c4e9f27d855d1f0d84274a40cb032a191030c1ee0308d9e152908642640c308781ee13981163658d9e41491b20708812354a3d246e8e324068e2a3c48bda17080c21f24277365925107bc1ee408821e16984e60458e9e09d41ef1f081ee1529066421ca1222089ea417c22666d502307b9025262c5aa37a47c31f081ee409821e26290813cee5763ce8a253dec9f61e94f3b41587ea202982641b47c307b854a1398a7629f8d522748d6242085aa089855e27c89f6418905a24987f21ca95c291ea44a3d4903a23685ee08387c1373c64a19389622cf98321c646077d4a6e5113c85e60941ef1138f3a16a85923549fee) (ReplayFast.packedGroup 6 0x117853a41985e29aa857690090f1207d0b2884911d1f1c0ca20790661f180ca20780c245b80ea48f8d4a806911e259c59a7fb481f0a687c603280ea03089662f8918a207908214081ca27a9546351859a11086123a98eaa7f9a08659491e63d89206277a4ad2f8c276259d086257a4161398a7629b823e2598c123038442007802e8d08cb63d880e22f68442204864a72f998e2f8903a41585b21b58bd685e4be30348be24434cb741691122f8c502853496717d8d4a27a8d9609b906e3468502072a01e80388b624c92211f1c0ea1f18d9e365895e90580c2139914644291b22048c9e35191ba2f88bda9e990111f1c0ca46a829603280c245b80ea48f84e61f188cb2f688c91f1c5d208f828e042923e1f188cb36692311f1c8121f1855d043c34a0cf9999032c10e03a84e600e802e25981362328cb648189d220380ca56e4cb72748d162038d7a56e8f563bb957a2038cb616d8d9a4654d7b29d8a5e4298bc62ea81066974d17203811642989ce4308d4a55e8efe3fd8d9a3839099232ca1621a802e00e81361398d1604590a642d88ca4304d172978a762ed880e8839bf125fca5e29d8bb6455909645d81162e59bf1259c0ea0438a5e29d89662ed8a1621a84e6203897e8839cc125fc29625f896627484e646591b2041960d25fc96628585f636c496736684e6274880e2898f563bb896655e9195259c4e60308d9a25989d22038a263d4a01a3d58eee807957a25f4b47258871925fd20697b9111259d156451917e3d48f5a8078ee2821896645a892625f9106905896241291520348e4925fe5ee4624967192895627ca4164129812441893e5ae48cb273a615157cfa235f429f178a015043c0ea04384e6203908215790629018f520839f5e0a79026045a35e100897e41b429f1398966157906227288ca8068b460a7897f3669051232c04a4098296806829e414455f192855d043c0ea19288ca043855f06c855d043c10e25984e625fa01a13986a227f8d7a345a4a135ec10e35e8b45345cf6a3ad893e3668d16442a4f214590d1345cf5a8218f520729652345850221d91a1345c1ca1408f3233991b925fc93e20391c69018f5a821a01a44381ca25f90e1232c0ea04388ca3458d7b285829636c4d1b09b925280491b1345c10e2328b472598b462598a5e29d8bba34485421748636934a52a0f2848a70c4d132858db12d1c9f683f410f00b803a04d84e62038a160078d120388d16043886e8eb8b45043c80e34681160439941346d0a203499823668c76426842e65b4d17007802e0388966139880e285804a0a990a20348d9a43084e629d8a6e303886e42d8bda68f4d1325984e620388ca344804a43090b62f68fb201290c22f6880e35f4d1329d88ca00b803a04d84e60078a5e2d181162ee9b9a6e383b20b59b852d1c80e43090b62f68fb235f496703084e6203896645d8b4645495ba3d48f5a7d7820e821904a34490968d79189344c962905910684090d92f8cbda3398d812d1ca1603084e61b1886e41286c6203801e00b80d244a4967030801e220802e232915227d904a03880d22598a12417496703084e600e802e04d9096045800a65048cb2159825157c9ee604429f3ce903a4208f52807a5ed03ac0ea030917a139823215788ca04281160a790b9232c0c245e855e17380ea32792560a887f608c89ea8d2913a3399072489893221d8d46139803a00b88ca04d9ef223e8a3e36887ea4908bda8b88ed640486a23c491de92d8f6247f48cb0a790ba1719b91157c0ea030917a41c84e646d92561fd922624c89ea08c855e42e829a82b913a140a051157c11607085b607bc27a7d792cd03ad072030917a139923620380ea42e81ee042a12a44ea66a274a1fe3d4a01e0a591b697b925507bc0ea42e84e6030917a41c923620389d287f8f6a37b81ee46d823e0a5a03644e8fe243e41ef43e81bf033912103ac4e600e802e099813648d8dae23292560458bda490844641c801e00b90fa03780ce109994d032cf561ca9535030c1be03a80c213981ee48d89d215790ba82f913a20380ca495455f06f80c207b9236274a3f649541ef06f80c241c84e603081be07b924203a82a22598f62477880227a8a0a1528a7629f88824958d6266d855e08490ba070a32d259c0c206f924203a82a21398a7629b8a5e47f8bb62e59256303908d18ecca648741bf03a863a368896641981be3e6923d259c1be13989d29948f8e3d48b46420463b06f84e618e896648c906e2f8a651259c4e6259880a06f93623d4955e420880a4d88be33d48b477d790e5259c63a2598b1243c496718e81be41984e6439863a419894a06f80c21928a7e2978e263bd8ee22598c96331a2467e691ca951a1f5259ce2a3c48e263b88ef63889f3a06b91f627d894a09984e600e802e2c68d0e34488da04d8116204a1f66fe9c029db91ca1c2a066259995a8c3921d2c6c64a329a7a24874b0b2c28b0e2c690f52c2d1da2c490e118ec1be03087f629f8a5e)) (q (ReplayFast.packedGroup 6 0x9dde621329e79084c21209d9f160d28346671427708499ba759834e760421308482760c6831e683427708499da0ca9e01084c3160c9832267b4197084819649383160c99d11084c212857832e0cf9d71084dcde736834a73a41970c1831280240f324189c103ac7fa55e40cb34986f5031d3fe3299409030c0f203080ea09980ca34084e629f803a297802e065821227d8136031906648f81c2334811609d827a8a491ca8468cc62c6862e6f7427b14890f109dcd0229f8a5e83fa2462c69ba1084c0ca03a80c606580ea1f280c9065c0ea0328a1606b80ea09980ca34080c229f8a6e0a889ea8d28cfe282a19a256892283f8186139819641691be071c8068cc41970998d0229f8a6e29782a227aa34a33f8a0a866864a1948a763688bba28c879503cc0ea09980ca34084e629f803a297802e03c819646a87f633191a232981ae04d91960458daa2169bfa3268806464419703c80ea0328196197923d065c0f203a80ca06b80ea03284e6065865e4204197147864a007864e00ba2929b39206479895a21481c503cc0ca3408a1636b40c303280f20848d0203082a236940c303080f203280ea3688195084c0c203280ea03c8212441918a09d8da245b904e167844614d863509dca76030918a0328d021398a6e45d8da63038bda1fd8d0229f8a5e45a8cc63299cd1084d18a1948a7629f8882909916e2828d6215e821227a89c1065c0c645b40f3030914603a826603284e600e802e04d80f2837916d03cd146099904a147a2924548c9a45d881203c8a3a28b827a25f40eb03a80c20658276421916d09dc19603a80ca09d906613d829682f9efe44788fa336851296f921e38b819609d80ca03a84f60a59efe23ea5be487a0be447906693791f648f85122768cda8e3a7723f144f709d8196032906625291aa14784f64478cda179881e48787fe8e3481f19289f222f8c967f787ff3ee923d179d0664478cda46a851e061a4621ff44f7032819609d906646a851e03a81e6179a12a13d81867f287ff06c921d13dc7fe96f88f611785760fb84f51ffcd020078a7e2978cc6117a20909dc0ea0a6823e8ca41f33c3900e86a419703a819603280c207c8276412915282f8f8644142770a58275176c48a12388bd09ddefe23ea5be174a4d27ff81f200b801e0388a160328d021398a6e29785da11183d62d382762c2886e20382d668d45db007802e0388d0229b8a5e0c08b4e09d82d63dc427743b90d2904902907cc7fe325864a33084e6203827617681f21ff85d2032893a1928a2a3d68ef6821881e4468c8221e82967bc8b06946481f32980c907cc7fe03281f223547ff27880ca13982961ff9062207905a1fca41a5ee481f937818620397b91ffe0be03284e61ff911a3368512274880e7eb47ff0a580ca24ea41a876427703280c241289e245aa0be904910507ccc961928cc1065c0ea03280c21398196451904a07c80ca0308276274851e24e864a288a19e3d681863bda0867e68afe4d3916907cd146412851e45487fe95c8f5a8218ee23bd86a224e80d27d586e207ea2de225916a27c81f1065d6c6207819623480ca24e89d223390629718a21233d54635188cd234c0ca0658cd229f8d022978cc613991a22728ca6414880e5ee9fae904818613ea0c644248cf0328ca62748cd224e8a224139fbe3d685fa2df419720780ca46e88d25518d4606580c9207c9f620784e6032893a23395c23d59fe62718d4a9cb8e0e46848cf03289f646591f2232cd4a3298195207d1ba48184e6032893a5708f567f988d255c47c7179a03d07bcca647140eb03280ea0309096139803e007802e00e90b240981ee422880e340881e23288ce1f148cb29f8a5e331a5be9999fba0a9481f274893a2878f52807845e842a23e43047c7340864a29f88be117a0fe3ef85360a941ef274893a2038a1e3d68ef61929fda7be90ae325827d03ac7f603a909a03280c242590ae32989da3278d464308cd207ba38e3f19fe65f241ef147902503ac0c242580ca1fd89ea0a890ae83f81864308f1e36890b5032c0ea0328d9e07b87c603284e603a8a763658a6e30390c242d909a2f6859a42d8a762978bba2e69eb507bc1ee232881e46e48cb07b80ca1f180ea1398a7600e8a6e00b881e36591b23038bda04d81162049275207c0ea36780c909dc0ce43641ef07b80ea03287c61398a7600e8a5e00b82763048136045881220792062ed8b966fc8a3a6e6481f420801e00b89e609e885247980e20348a3a650427b192865229d8a5e2ee879507bc5b603280ea09e8a4e06e84e604581ed1f3cd4a36290123eaa3c909ec0ea03284e6007803e00e802e09e8d9644995de450444f20487cd09ec0ea03284e6207908214085ae07581168a4827a4799f5e1138ea29bb9251207e5ee4059fb616b81d685184e5032c0ca48f80ca1f190b213988ca20792322048dd6157481f03a80ca2078d9a46a48cb032881e46a80ea23284e5207c0ca1f180c245b80ea139881e) (ReplayFast.packedGroup 2 0x1becaa21be403700e80351ffc7462fc40ff03f9fb11f2c9ee32c46f77b380c1179c1ca88644f726697bd139c9de9cb44cf07584cd00dc0368f944cb16da1b90cbc2f613c43173568b61020c9ee020430774383aa6ae427b09e8306743831e75443070c48306791427b7669d6e0cd9ce5))))) (ReplayFast.packedGroup 0 0x87b0159609080c94a08040eb27780e9071c946071481f273a02d))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,27556889119),(5,16655125669509),(13,27553502854),(18,14112633700895),(32,14872049166469),(33,7929694120066585),(43,4439367835568381575),(44,4439649723683007655),(45,52260007),(47,4401715046295822344),(48,105667),(49,4475043132611002398),(50,4493798471522161302),(57,102537),(58,87072333),(60,8811378326975639),(63,27702433451),(64,14110350187659),(67,3176313734648058376),(71,27827715723),(72,4331810448400816842),(74,3735817413582200452),(89,1750639675715886092),(96,12252775786643),(100,18973426985476),(101,8175442374248489),(102,57767572),(107,16265550367),(111,9575655501214222),(113,5438644695572),(115,16593127055053),(116,83919422),(119,93843),(123,7472856982415944),(124,14786179920862793),(126,19248976242696),(128,19257708261908),(129,26128990634555),(131,211791),(132,8175442374234153),(133,850138490570293909512),(136,7330466882428970),(141,23932512403),(142,1792762621681473227908),(144,6838640511356036),(145,32275028708),(148,82068),(152,14663337460895),(154,6673313575444),(155,32260022326),(156,1173121463805031446),(157,2180145022585570094631),(158,4186670920545378345),(159,64072388),(161,23798562454),(162,3501491213863829141),(163,13078217176206),(164,13078081645710),(167,33469329046),(170,2003119425784651268),(171,39487557129),(179,219929),(181,59853444),(183,20210784423430),(184,21516454481445),(185,2165675699793579535),(186,10351222039006726),(187,20217230544390),(191,566855775901243746072466564),(192,30917873286),(193,7330466062704676),(197,32812922551),(203,8671255282675350),(214,20492646372874),(218,31455794826),(224,22860087309),(255,4438839312873778838),(256,28398206598670),(259,16378902418055),(275,8742560889887),(276,21035958691346),(277,21043475934259),(278,21043878585877),(281,33618519735),(284,31858448010),(285,31733160643),(286,16655125669522),(289,114353),(306,6768205724679711),(307,8734904181791),(308,4472683393469471),(309,7894105623395871),(310,4439649722871139991),(312,13081444705446),(313,26130478574157),(317,17281535301837),(323,14592988457017),(326,8743630960184),(329,2032896069147661767302),(335,47404325441),(343,55327382608),(345,2309849960702910756523),(349,25550480554),(350,17060085274),(354,8812267649721498),(374,15146924730021),(377,7590545883695443481),(385,7659221030466258952),(398,7895894081202784),(399,539329297475363698656260),(401,7049665919332873),(407,17077404191),(408,11406618723912196),(409,11406619797654020),(410,8777498014091400),(414,42982998587),(415,55939717),(416,16798347274957),(417,4476807367376410),(418,8213655246444741),(419,14595962014340),(420,2106899606564699736713),(421,15696547383940),(422,15696548432516),(425,29493690908185),(426,1034912703778240876550),(434,51032406075),(439,4474473593466399),(441,5916926726937020424),(442,812829860432145820680),(443,8326479622664),(445,31734471363),(446,11407237869474308),(448,31328406153),(449,30120407641),(452,4060853328246030984),(453,15970888681608),(456,8847113526539938),(459,3419218112707644),(461,1989206343643592788557334),(467,16108059989642),(469,2290928691128840724),(475,5984022775561750540),(476,44581296708),(478,28368792755),(479,31721579085),(484,4511953607518947994),(487,31730014916),(490,14937676148390),(495,11759150178276422),(496,61953188),(497,17205015953050),(498,33480354509),(499,4476195341107774),(501,16383207118022),(502,14321487285390),(503,16383207117966),(504,16383207115918),(505,16383071587470),(509,59091651),(511,16592989691593),(519,6676138447385),(522,2039433621913493545),(542,3699591431343625),(550,11970670340647492),(551,11969020535539732),(552,23380216818244),(555,3970782149965271577),(556,15147331848340),(557,127701),(558,16796599274132),(559,16797136160916),(562,8743639362113),(567,30254925989),(569,7588219999861902358),(571,114368),(601,8743765175833),(604,21998972457497),(610,7895344335090272),(611,1903479815300374883343),(646,2198916836179791387780),(647,24202299093072),(648,47270115416),(649,47270115408),(650,47270113360),(655,15491466895520),(666,17075374246100),(686,16797136165048),(692,14035716446273),(697,24274378209340),(699,3982512197751321),(702,4006810749037784198),(703,9859947972275208),(711,1108807944036473145860),(718,27836912305),(721,8776878598490248),(724,33349030600),(725,33347183304),(727,17062721055),(732,8354875116201114),(734,2217922837779799710874),(743,7504533933577),(751,16524537583269),(752,63036108),(754,30254932128),(756,51304520766),(757,28398219206206),(759,2291809882328823344),(761,12710232039674982),(763,12806291751487),(765,8531211577296034),(766,16592452820682),(783,25303962918960),(785,12791635783689),(799,3418733988048944),(800,25854790888985),(804,17212950832818),(810,31730014915),(829,13039860767),(836,63012961),(839,8743636206111),(860,51033200700),(861,64073941),(863,49421802576),(865,26267917806654),(866,26267917802558),(867,26267916753982),(868,21998972203056),(878,3417358926102041),(879,21108159161348),(880,9575656581255694),(881,13768875061257),(882,16591649610400),(883,33483494083),(884,207637),(885,28396339371551),(886,221977),(888,4476739048717849),(889,217873),(890,16518620176438),(891,221969),(892,8740407098905),(893,160533),(894,204565),(895,20217230544935),(898,65915578),(899,51034757697),(900,8601641915870372),(901,7261199774809631),(902,12426138184068104),(903,5787097014953344031),(910,201509),(911,4511425704497862283),(912,17074703671945),(917,5316572067735800836),(919,199467),(921,217901),(922,199475),(923,201523),(924,203571),(927,8398297149500),(928,16385488820878),(929,4473440515669529),(931,12427863437647425),(932,204601),(934,33737496202),(941,222017),(942,1792762621681474276484),(943,14315832778760),(944,201541),(945,203589),(947,42979328574),(948,208709),(951,15489718126728),(952,215881),(953,219981),(954,6888797296071078983),(955,213837),(957,215929),(959,217933),(960,195405),(961,32808988850),(964,217935),(970,11979542804607061),(971,59078292),(972,7444104811786046486),(973,7587727005259697220),(975,8739484290003465),(976,14315146220044),(977,199535),(978,208745),(979,188199),(984,30252831392),(985,114340),(987,3970641080187719812),(988,8174891275718697),(989,13218598908457),(990,31729226948),(994,15594727956),(996,3417359195586074),(998,8743629372953),(999,3418940146990614),(1001,47409322044),(1002,217969),(1003,7330463102278665),(1004,25372276334671),(1008,4187377981426866377),(1010,4439367835568378503),(1011,109216),(1012,8668230820127903),(1013,32677152972),(1014,100440635),(1019,8177645703238340),(1024,22076029725758),(1025,2310120247737570400922),(1026,51437410881),(1032,6677218762317),(1035,48318100),(1036,26130477269564),(1037,4331774576833171652),(1039,3718016174550978624),(1041,3982512200382520),(1043,17077420606),(1053,26130475169852),(1054,113541694),(1055,6801875431088164),(1058,1681505132091699915806),(1059,4295741369261283407),(1087,12426134022531080),(1099,8736113454640),(1100,61956260),(1101,19662099984910),(1103,32400841417),(1106,22279223282185),(1107,30248877718),(1110,9576824807895566),(1113,16265816596),(1116,92324429),(1119,92324431),(1120,51435045438),(1121,25543392910),(1152,46224544),(1166,28506630153),(1195,16318107055770),(1197,8740409736223),(1198,4475987439157791),(1199,8740413407775),(1221,3681982498312568344),(1233,62232689),(1261,4042275347587439168),(1264,8743636204600),(1314,3418940147004976),(1320,22076029697047),(1345,61953184),(1363,3501384561233044614),(1366,4476193597595150),(1367,55465244191),(1372,51033184833),(1380,8736113188895),(1381,4295673070036801190),(1385,8743630954527),(1388,15418152483352),(1389,595841864647958121852769412),(1390,92324432),(1391,16593392081550),(1393,16797136145029),(1396,9859809325362184),(1399,8742560891423),(1401,8177645701662869),(1414,2300951271014707333256),(1422,2217796525470205970568),(1424,25543126158),(1425,54357663),(1426,14250877730458),(1427,33349031657),(1428,19251266073110),(1457,109243),(1513,19739567512638),(1514,8465531026969),(1515,8809174864835733),(1534,25303962917424),(1536,33479305876),(1538,3826243522003241536),(1542,29046966420),(1543,33476151444),(1546,4476030499710358112),(1550,10280716258265604),(1551,4088820294521356),(1552,61953061),(1553,4403832715783238252),(1556,58548388),(1559,19669758524954),(1560,6891571704803900954),(1565,20080190573060),(1580,65880212),(1593,2199422119911302156368),(1596,17070935552585),(1607,11013382741512),(1624,17143954770068),(1641,14311925762056),(1642,4185825808144715817),(1648,4494186185598529672),(1653,199463),(1662,59853451),(1663,33604335282),(1666,92324377),(1675,17280321822925),(1676,28506688165),(1678,4277449768890374298),(1680,32274470565),(1695,2021313873752902159),(1777,8315216172996622),(1789,6203462874583560),(1791,8316992259133964),(1804,31720032416),(1815,4185192351450550822),(1817,32805066917),(1818,13219822910619),(1853,16241463478332),(1887,8736113978911),(1904,16791219267632),(1914,31725278270),(1930,2199422118674351553584),(1932,44581296714),(1974,157491313198883474298312919668832),(1976,1750639122732821512),(1977,1003025373788354626460169),(1978,47274312217),(1979,32407657156),(1980,25543392918),(1981,92324437),(1982,25854794034713),(1984,25543124622),(1985,71305),(1986,13081847623334),(1988,1587239527471389704),(1990,1140123200426475392943258),(1991,15489718391438),(1992,16383207117454),(1993,11687544348772364),(1994,12116124000271),(1995,16383070510219),(1996,195425),(1997,4042487016464622144),(1998,213845),(1999,8495682663063216),(2000,13353362459780),(2001,15489719176334),(2003,8742243837465118),(2006,24459379257),(2007,211743),(2008,53310635),(2009,101029),(2010,32805857940),(2011,39654020),(2012,7753915220167812),(2013,32677944036),(2014,27432946341),(2015,10774465837557287),(2016,32274499755),(2017,17205419664531),(2018,7085755747341444),(2019,27952979976),(2020,8315627931721765),(2021,44646509),(2023,26130477267004),(2024,26328300023856),(2026,25818625600),(2029,219935),(2030,29175936695),(2033,7894097436111929),(2034,8326479884820),(2035,8743636204564),(2037,47395918361),(2040,16106311734922),(2041,213885),(2042,15973171958408),(2044,2292129221737740344),(2045,2996167613205465097),(2046,26129806161947),(2048,4151347050742367386),(2049,28507736741),(2052,26267917779511),(2054,33469329055),(2055,211839),(2056,26332602871888),(2057,8740414975519),(2058,16524545215688),(2065,25550483114),(2066,8777776389260450),(2067,3026854291336740506649),(2069,57780890),(2070,220001),(2071,16317309628629),(2072,32274502889),(2074,1118157695171394548232),(2076,32126883466),(2077,22073471694875),(2078,7775652707387),(2079,2236405857767107429538),(2080,8777913827689634),(2081,215833),(2082,17071112735),(2083,19253279085081),(2085,19251257945108),(2086,32400839310),(2087,2292129427896170009),(2088,22962928651295),(2089,2584654957020113546248),(2090,53835412),(2091,59076255),(2092,14311925781017),(2093,14311930237465),(2094,566865534806481813436712090),(2095,50687647),(2096,8459738592354369),(2099,17205014642330),(2100,30248890015),(2101,55465242143),(2102,24266715721776),(2103,16265806367),(2104,16383207119558),(2105,6128983214411520585),(2107,42966741040),(2109,1173121188927124502),(2110,56000813633),(2111,29577003156),(2112,19254487044633),(2113,14595962014357),(2114,29712021170),(2115,9856648233628182),(2116,2292093903557392440),(2117,22962928652831),(2119,31729223835),(2120,8811239547181722),(2121,13700725567154),(2123,21640823327),(2124,8422146373936299),(2125,32274499747),(2126,16589230017678),(2127,195393),(2130,2996169743513440806),(2132,92570168),(2133,6674528890393),(2137,19257704591894),(2138,128660),(2140,32797451427),(2141,59853461),(2143,13248581618389529),(2144,813190783305485917192),(2145,30248103583),(2146,7296518382493316),(2147,8670640300698771),(2148,51304494647),(2149,5174431337616544794),(2152,8390129952855210),(2153,22962928651278),(2155,14818675486108680),(2156,19662099985433),(2157,4041778299607470111),(2159,4265427729658390),(2160,25923647748156),(2161,1750638092754894362),(2162,3664682877730329),(2163,1876599108374637576),(2164,16247379041997),(2165,3418732770896904),(2167,3064270443331539470397),(2168,4439684908055106198),(2169,24603604110),(2170,48053902),(2171,8777846453801656),(2172,51712646),(2174,310071218169265385156247110810),(2176,8811378329097355),(2177,10351428197436934),(2179,32265832045),(2181,11757088459230222),(2183,30255718560),(2184,33479303328),(2185,13481669346733064),(2186,29167271566),(2187,47270109209),(2188,33484286660),(2189,51304524862),(2190,51304526398),(2192,6836922120737924),(2193,17075377129621),(2196,8740415765559),(2197,51430864984),(2198,8493754353803912),(2199,17072550621780),(2200,16589365548174),(2201,8743762542094),(2202,4511883240118262426),(2203,32946379498),(2204,1163494918183321801921668),(2205,14595962014345),(2206,290681581417453893118873634),(2207,11757088458445326),(2208,47395929147),(2209,17075376610004),(2210,15146256009355),(2211,14321487286926),(2212,5438651252249),(2213,57750661),(2214,1750639673706313776),(2215,7588219999858734614),(2216,8330640372232),(2217,7568867561991580686),(2218,26882675334),(2219,13081841052814),(2221,2292129434739424793),(2223,51304526446),(2224,16592989691590),(2225,37748502047),(2226,25952346271),(2227,99926616),(2228,16245767606917),(2230,26267917541967),(2231,25854794035223),(2232,51304524910),(2233,15490927663776),(2234,3534680502528812543513),(2235,8743236697113),(2236,4475093413555743),(2237,26881102468),(2239,17141943347913),(2240,26895258246),(2241,17280321821380),(2242,9857681042977288),(2244,59081375),(2246,48054431),(2247,30253617824),(2248,8774197058561174),(2249,4263983551901215),(2250,59064474),(2253,8777707397673111),(2254,2201845439393737284),(2255,19670831480345),(2256,8742560897584),(2258,25953136288),(2259,14539888233848334),(2260,5851883828957705),(2261,63036135),(2262,12116138418191),(2264,2291726911609541541952),(2265,17205419656858),(2267,8671741968469127),(2268,4511953608862430379),(2269,2143575159334315774473),(2270,32400841358),(2271,25549696675),(2273,6836922119429764),(2274,1792762621682012202116),(2275,25854794574392),(2277,16864778488452),(2278,16247379040923),(2279,31729223840),(2280,8776879538801800),(2281,33484286612),(2282,16383207118025),(2284,4472889415843353),(2285,16247378249867),(2286,30253357703),(2287,1173064704009598418454),(2288,26298118095422),(2289,59081364),(2291,31595797188),(2294,17211460253338),(2296,82053),(2298,53821594),(2299,92324440),(2300,4330008609187724831),(2301,8740416812575),(2302,56404766239),(2305,47270111824),(2306,24268725296136),(2314,13378461434423868),(2316,17143949522615),(2317,11688989202617356),(2318,16383071587487),(2319,3500820990655270020),(2320,8317829131065424),(2326,12116140036110),(2328,8330916687892),(2330,60141781),(2332,605607949624364869939197602),(2336,31863166629),(2337,30117245525),(2340,47276933720),(2341,46224548),(2342,39129734),(2343,31719973413),(2350,57770655),(2351,25543392915),(2352,1118157804304783669304),(2354,8457044164375576),(2355,15969947823752),(2357,8668436978543751),(2358,27556656276),(2359,27556658836),(2360,47270115353),(2361,55999242317),(2362,26128994564155),(2363,8388202041261710),(2364,83919416),(2365,1922197203003926977668),(2367,57767584),(2368,30784706186),(2370,15146256009364),(2375,1922197484753781599876),(2379,16520080302616),(2380,189281),(2382,14317316513852),(2383,11704364726796),(2386,62212740),(2387,62212745),(2388,8317005546682424),(2389,8317816217294349),(2392,31184734312),(2393,8597103459727920),(2394,2183725627356782640),(2396,47270109257),(2399,27832184479),(2400,31871047845),(2401,14177456166025),(2405,12407864320630286),(2408,29576481434),(2409,16520348738088),(2410,29584632516),(2411,20217629527567),(2412,20218434833935),(2413,20217226874383),(2414,12790563360799),(2415,56732355),(2416,6414430459688488),(2418,16385488820896),(2419,6489096157701104168),(2422,3465319681634631223),(2423,6768202503454263),(2424,5563606027227166),(2425,27971127435),(2426,6759805958770719),(2427,51304497719),(2429,17071109663),(2430,3826102565609973824),(2431,26746785123855),(2432,15896651830404),(2434,30917873289),(2438,4494257384350380209),(2440,61164169),(2441,3681492463885779519),(2442,59853449),(2443,19662107328025),(2444,61688452),(2445,13760165368344),(2446,6556063871077508),(2447,43848324),(2451,59091573),(2452,92336737),(2453,15491464532640),(2456,55918746),(2457,55932576),(2459,6556962062936210),(2461,32400839881),(2462,16265806361),(2463,4402422449830132796),(2464,4402421487757457456),(2465,16929735394966),(2466,33347719880),(2467,4401715867710414860),(2469,8315629300930608),(2471,2292093905709086808),(2472,15486599329848),(2474,25147043494),(2475,8318998419644472),(2476,57775776),(2477,15485525588016),(2478,32274502853),(2480,8318997345902640),(2486,8386962400025739),(2487,6615302569379005474),(2488,15487404637244),(2490,8743226719769),(2492,49903267),(2495,47270113357),(2498,24274237956173),(2499,17075377134292),(2500,9577375505601038),(2501,99654203),(2502,55999251021),(2503,4476740120621590),(2504,7049665921187359),(2508,8811377389573274),(2509,63029369),(2510,7895334386683935),(2511,22005416229947),(2512,4331844943832257678),(2514,33350342356),(2518,25550483092),(2521,37556868),(2525,33752995002),(2526,14937676148402),(2528,16315023723140),(2529,7190135111184921),(2533,298910405483810527054027113626),(2535,31998188233),(2539,185157),(2540,529875341137587553456132)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29215,get4 s29215 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29215 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xed9b553cedb7a75683ae7ac4f2306b939d3c7c9e68484f0f7fd99a13b8c31275e4e9f69b9c2a0e49c11161c99e161436f0db8e9e0e5839a6d84e9f9599e210dbdd4a74783a26b242230888e9e0df836d3a7ce9e74e4ed769a992a07d9b093b1de0e6c5838a76c4e9f0888372743436f776836e7844e9319386521f580c139ddcf639d8e920dc83a67404e93745838e73c4e7773da49e0eca69539cce7239d9b0a0e99b4139dc3ba0e89e0539cddfe6cc83aa79d4e6b11a9f85135c4d64ef93e216f945d398db4a6c483966ad4b632758b61394c1c28754e4b30080c22fd4cdb7708cda6d883767794cdb0e883726c04c9f32798be5f7838a6204c9f32798920e897d5327c3760dc97ed0decc9e0de8e4a0dd8cd9392c37a77883a26bf437b0e983aa0de9ae9391df9671b4e3b33c84f138de1261f94e33107815e0518fad29aca5229a4e2f1309c81389c2321604e233889c5e7154e233889c8e0c29c49388c3120c99c39387c0d24e24e1720da40a7ba4d8320d882253f4d7b11782f21384c9311b8c91343ca3e2578da924dd00a97b48a33d68ef63d59f3a24d88a21b58d0d349c9da352851e3348ca6870a38d346c60a179cea23aca01e816a3c1080e08617981860804d1732d9f5a14584fe4b24cff07985ee8e246e32518ee2821a30a1b84cb732d928e7d692a132dccb651c85125344cb71409f5a5234707897870624989324da4c9b32699bd2f9ca922d68be62c84c9b3269d9132ccc761c541230488bc1326c3427384c5f20fa1d12afd85e88d4aaf17aa3891a2cabe1a246ff1bfa2752a9cb762f14a4b51f95161719391290d9066458d0a636488b0ea98ed21ecd66643431f0c7a5ad1bec52a3a48e511a3d8fe3599901116ce6239c84590f6c06e0374003000987e62383a25f4405301d825d000c00261289b22648052128825d014c3da0178002612807662d97b223f890223a9f6612582d6626988a2b098a6350871a342835201443db000984a26a887e240899223a86fa62297d20f6981698aa6227d98ace2b598a6350989a1e998aa62d8d0a22587665ce43db0f6809692643db000984a0f684a21a343db60597fe1be988a000984a26c89aa21f88fe240890623aa62a9889f662b598a662698b6350889634295220c9986e0f687e60f4975e0a4811651346fb000984a126868f62da62a2b398aa359988d115c0729e042db2a783122ba8b250aac6c6039400300082aa11282aa31982d90bac6d621e40030aa8002622862660842db1be988d017c9b2264825d000d88e017800218c9821000d88e000986e0f4989617e89b226b858224183d60a497fe23f89aa0f687e662b82da4e193fa503833e2f698a631c94050b6c11638540531b594ed000c00221f80522ac8a9e62698a61c082da5f4405300080520f782ab017988d014d88e014805f0e5987d014c30a014805e62680665ff82aa62b83e2000408b124825d017d7d20ba8e463d280020c2887e017808a5ec87021bfa276629a3961e28aea62d98aa3428b223058c3262b83e261f408b02280010bac00201c82db5ec808b04e81525ff83de61f405f5f4830a627808a01c805d022d89e5f48e463d289aa21f899202298a62ba82da1b18f6e1a342db2c98b2a3048c2e3088d0a62a98ae62d8ac6091408b21f8702017c1565ec4053014887e017400321f8002017caa62ab8a9e62a98b662997d20e6987e3178d2e8a140030008e4e38e805360e805e5f4400362584c60c2887e0b68e6a38d800288182ea6298a4260e8066014989a1c097b1000c30a21f8002022983a61d97b22ac98a61c098990b6d88e62584c624084fa24182da13c830a26c89ae221888a160847a6218dfe1538a4a11546fb0ec837e62a430731b8c5a31c8c9a0c186fa6c89e4a0509bd1313c9f61e846fb0c18c723168c6e32686fa6f39b1a0ed9d0e988813a3af46fb0c18c723168c6e32686fa69483b66eba622055994d1bec30631c8c4e3168c121be81426c946fb1be81426b383ea6b783866aaa62205299291bec7ba2d68af22fa8f963b1814244c8ac29889f660b5992a6c580461be430731c8c5a31b8c9a32d8cb20e78cfe0c1814e6934cff31ba62233f9a5a0518ebd33fe622053815e6464cc32bca5b23d38be932dcc723168c6e326839a0ea8cb66ee81427554cb731ba62231681527e3814e6554cb36dd814e6974c9b0fd8c9e326a62232c8cb63304cdb0dc9b59330d9260de993932dccb60de815e6bd4cb70579b7532ccc9e0ea83760569ded327cc9e32c9ade0e39b0d32cc3ba0e49da9327db2276f838a7864c9b326839a0ea83767404c9b3269ac20db9afd326c37a0e79aa52fccaa25a94be320b88365b74b7f21fa7312d8c92a8394b1b1008f512c2d6825a2a12e4fc4b0727d8f6d2bfc82620d96d92a8cad25d54a4f3bda08685f4873206968515ad03621c456715a8565278e68e6c5497f28a89d22b948d78b78afd234c9d224ea0228af48cf0429641220c5b638744db24684d9) (ReplayFast.packedGroup 6 0x5c7cf7632d517745d9265453c9ea0a6914e23e8a3d5b6c9da90a56bb27a829a88a8a3d3cfcf3e4a8510f44394f15a5c9da329892e84455b749595b5205ca522054b078a58b051fbc7ee5a648172998bc51fbc7ee20587f259e56271fe88225ab560f40ba049582ddd6704889677955b77a89a1e1b59e95567dad66d599320ba9b4d55ed59e55e95b5578c0a21c355db0dd9b51573c9f694255c30899c69437c64e19490dd567d59e69555b76f28142784559f6c3814e6d4557b056813e6f9452727d8525553d85a62e839a5fa545f5178251551da6e6d388966d851c347099de54ddb0e0559e11548c29609447ef5a087ee5ab54eb969882e2ce94e9545c3826a254f720894bd517c25e08982a50cdc3367859dfe0d499dd0ccc33274299de0d09e15330ccc23db5433776a5566d453eb7a181566d24fcb0268fc94efc1426f553932669a2d4d8c99a8c1534f267a3994ccc7a640a5317842a4fd2bfc8322bf52cf4b3a14a75e52cf4b3830e8d49d214b3d9a20c29a014b1d4da034929549dc14264c52574959e9a1b69a19495c6ce1b49a2148ad22a7ac43876689a260e199d1484d2127a9521b12586260944c9b4868c99493dbee69583b66ec52430ed9b4948add3e0e19ddd486d21a0c4832a668521f6ec83866f0521b74f9a220c39d91485dea674e83b66d45213776838674e520f2ea8289482caea2c84f6f3db9b0d470d1ea47051fb0a9912947cca1256d51ef890829147ac15e0549b51476c572323847902bc07e1e940a703d813602980ad470d9320568ebd330ccc264c813e6544cc305181526954ab32d68cc1029c0a604d434f446928d0d2c2f247043370cd9a220d19e710cdc34e0d29a010ccc332668834e74f43330cd833268842db1b18865019cab201986629eb82d93a6c2c21c88e99064c1f6064470b1c280e5471c06e98f4be32088be1470c1de010519f467926946dc6c621851b301ba765468d69a5af865a5a0517f2259239421c0ce45f45a3421966616895d9467d3164c95197387926a0359259387c0ce387518b9ce952d45fc0d25394317087831545dd2fa06b930d41dc9de41d516b45d916a8fc96d5458d1625a985a658d5177501946616a93e545ac5b617095fd458c5b617095ed457c21e86551576989a922259a9d451ca5a7dd51432e18d6144ed55e3f9512b7e59ca5449c73e7d89fe240751230e69c3d41cdca641c9c3d42edb3274883b679d4fdf2e68baa5d04fd781790b933eca5a3f5432f33e832d3cdcb9a2ea9339186cf361868fdd3cddc8a1889e651a1c5c61a141f307c8b0e3cd511b03480ce52e511777f839a7484f6f677813a6f24aaf08f8aad38ac0121d08f6d2f5c59e2f5446b11a8e29443c0d203592a5311c0d231144d317184d135ecfbe7264a1b3a48a19345c5f634544db24184d9356c64e35e4c933568c9100dc02200d47ff21287fd2a7ca9e69f510b201a1c943ee45a8d681466474507141851e4974f137e2871d2fdc7222fda471330c7ba330446b3c48e4906dc46a08d408306d80813f4e3767e34f871178fd1392c72a43e4d7b2978a7e392458b19386523e143171698271090c5e28df8316178a6aa35e82f609085893c7e3ba0908f1d441c0ce65c458b117a6aa17882be162510302d8f7143ec7ee89f4f4f16c8f4d43dc83282c50f3033851608250ef08f85ea8d9a38943ac72287e50e733ba0821c8a269438ccf214e8d41437c7da030427709d9d85435c2be0b08405434c53a11850bb2dc8bb942bc92a1fba1813cacf2a12a50ab16a85b64fa508716c85aa5554e4b392865290e80c141cc3b66a244eb14084fe4a9446317b84ea13c84620bc8eb941bc5aa9cf4f2b3ca84a5418c83e838505f1a887ee083a215317c9e6317505b7019c9e2259cad2c7cae22c750571b2a13e9cf503b034880605a4b8f1d18b8d162c7221628a8940ae74221a4ed318b9b31199ced2199501f26d89ba15f501b7ee826d402d00a7264fbf1888fbd402c61e71c4feb122a7793f8c99a26d87993f7c62e7264fbf18c9e093eecbae81f4f972b08ad63504f871f980c1174c7e6245a2ad16fc62e71c428b3f793325cf828a58985d250ca0be56785be3398fba8bb9731174c28a589973e3eea5f65cc428b3f78f8647c91ee3e59432174828a0944f973ee97323e1973e4cc8df23ef4f873ee973247c91ee3f88f865a5829650ca12e3e54fe35cf959e3398fba5cc8f865a5829650c9332171a2ed3f7cf865a54fbb3ee94323e1a3125a5455f8d38bda1574fbb3ee93313efe34a5674fbb53d80ce3ee97363e19696367973e5ce8cd2148a0693eecf8636896953e1d73e4cc8f8610e94f53e1cfba16785aa16c85b63e1962656794325c781e68ab810a82b9732203917e3da8dee05a80ce53d4fbb35294f6238c59a074851603388e13e5d73a3e3c5e214e81de35ea75a553a0453e1c5aa16c85b6589959e95f94313d3e0121409fa1238dff23aa88e2231a1ad3cecf3a3d39d3e0ee9abd3d3c3b2)) (q (ReplayFast.packedGroup 6 0x194847648d863a29f8a5e3318a7647d8bc60419b81194cb9a2ea923246191f507bc1ee11d8da5193cd0a79741ef030865299d918607b8a762978bc61938476192922628a91fd193c01e11d98f22748a7e2978cc600b882e2878f567f9864e0a292063298d4a33490322288d6e0ee80e264f464f3bb8a5e29d8bc600780c2194864e0418baa2a1877284e8c6e6dea2f61b5993907bca7e11d8a5e3318a7647781ee4618bc646f81064174a8739580c128ac1066ff498b2138e55169c21e16989ca871484314d84791d6c2260a6a3291a9c2262a180c1162c476262923511dd112461858a1a991f648f86a6277905216284764448dce472801e00b80e246a80d22069f8e352864a3188d5a42c82a616d8e8665f97a265e998a44785e21d6915e45b46a73659111162d11235691123738476162919220b905203489d2285801e00b80e2030864a0a9909a65f998243f8842061981e602458b414893e1a9a3ee1628f6a37b9112373847635680c2194864e84e810a285801e00b80e219282a642880d220b918682d816265f90a6318876666246a711d89d24448dce41480c2194864e47991ba034882e95c8f523da9f5e37ba13a042915a35690c25ff85fe44d458b24f85b61a997aa4058d8a2f38e9216287ea0428b1a28a5053627902611d90524448d96419a08a420589f35691115e9cd4a5e958633528f4d494c2d6618522359182a5444c01e29782d629d8a5e2ee98612a1c29659244772a1847542dc63270c4a87192801e1948a7629782d66188bc62ee89f631a879911dcd9e0078a7600f8a8600e802e62784760de9fe298e96c61508d9a0bda2ca883911242d877e429511348884361df9e2e44485c6481522348c9252488a02609b447762789f611d589f29d8a5e2f191862ee58631f0986244c512f166912d289c9ce28951870308842395cc023a44af732e8f9612d4757178a045098c296089964a0308261090c53a11784aa17882429de8f95086c5e20cba001063e4be5f29185062c4b698890e1024cd4a24c887614084d2335875615ea2660248af6062818e0868e5696d507b16490791f9c3ee1f9589b811845e14ea131625cea23ac820e816a595624c41e6248c29482c326482512720488065a14c3730d9e467948c1a7954c3730d8c2e3089e5930dd1267924c2b6398c2a30d9ed5624cc2630e9ed11fbd03e1fb588f0e39ba9622d88a69383ba6ee588b0ec83ae697588762183b20eb9a99621da760ee9c4d620c37269988966bc587f0e8838a703889676c587761d83967e4587770d83a6713586f0e29dad545da826a2839669d43830e0a53e54558630f383ca162482b2e68829617e7364dc4be3265a6b125ac96a1a14aff2f88afd612e37e612570734b85cd2bfcafe5c1881a5d0500b3ef9009612c34a89c583b1cd970d60dc73658458338fd9279609d3767f39359080c5c6080a3f9457ca06457a62d608c4b605e84a908ed82224586be08e58237cb87e626e91ed33bc96233b49cf27389ca0a258174bba12e498537b8b1a08d186d6624f881ae58a45bb16e86194a0d2824de518b4629399604d3a684b953d32fc0ce05848bb32f84b622e84ad601e78654057ff24f81c2386a4e143fc93e07090fe93848bb12288b95fbc3aa78457df18c9b095f5c6326c645cf01b806a12d42f717385427c2a0460bd83f290c83ee0d8858a8124f2b0b182ba3ca503f20b903d5f4c2c685c51273059e4d33bccee8784e17033843e38550df7d985d916fc62a16f4be71d091251bfcae22f946931a486fd3ddd0de93d490f1458f75136c90e1364d5b2a18d59439c90243944639a184612f9cc162f957cb04c80c28e14d5f357a3d95f0e49611c913135edc8a35e84c67164eeb04c8ee9182c5b618257bf7e59cb15eee25686457b37d89142270576320381bd5d7c80e5a44fab06aa4d9220cfaa8b6460b1828ea22209f5e807896e25a98615d5c8b64bb573f7079e422259e5d5ccc92697e4ae72728b9a2b99ef555cc9d255c4c3f901a53230f56db32b846555ce2ce93a41672738106059511b24f8502854a3ed14fc53e45c510b20b882259d505f2ea9b810d3c34e44697313c0d05e3bc41933c08775013c04e064421724a821535fcd4a341d57293c4bef3e88d7d10ccbee10c47371a8880627f894a07081168a4910a8a98d061cd55838c0879955fc0a27d14ba72768ba555ce0fa3a950134c28d964c34fab4048faa35f53af209883259d52834a081ae4d04f773dd850a55f4fd771d9a8e05499793b3d38697a949510cc4329769581132c87e3f54433132a5de4eb42732e684323b3827225ba075441c51644146cb27686c935fcbda2048d7d44ec442564507b07083153ffd13a9c54d4f9c58f0203a42172758215335ca02339a2ea97b4ccf383907a3ff4ba7277828918fc51e93c8eaa8218ef63a99fe67ce894a32989da7f2a38e5b6a2de35c9572226818e3358cce35396522e9863d5cec14e05699195cdc156694573303592f5) (ReplayFast.packedGroup 6 0x8ab810a04c934a203989605989f6456826e098930a16c81d1059c2f64ba85ea8ab81324d2810a4ce82624c291723d4820e86988c2203842e05942f70bd86271d6849d0bdc2624c285aa0bd935a22d904e4dc42f7098930a16aa2827bd426309882f649e8262189823227d83e60128259189c2620f989d24ba98320bdc9f692e42630f9826209b8dea49e8a1661789d241aa3f60bd92e9098d33a0988a764ba42630f989d294b86260f9a52e22e933a08c906a098964a4d690224d248bb0f989d20a586278bc9279177def60a245cb25588b9007c53a33c845e12b84aa01d801d134cd5645740930708d4a24c850283584d23d3809238191790f9c49e0f985ca1d69279172c5ca1d6946617785224e745df33482a227a85de512a4625a58186165a0fe4f945df0a88fcd172cd9e8c494610f9ce6212782a227a85de28f895a36783e62c6849e1778e620f982a236786265d381063d043e70a889ea28f895a23c8d9e2a1979e5c485ca034966a0f9a0fe5db81860714a8725688f22f28a865bf97163298d4a3e6a2b640696152a1c1c203487362a183e79729f460fe83e6039996e65d837265a4e631278d9e3f79371177c49e1778e623f7d3760a882520a881863f3982617185c209ba34a4ba4e6312785de06b82a227a8e623f797523e6a4fe58b4fdf0a8885220f97165bc8d4a3e68116585a2668d2826d398c49e1778736070862620f8a875dc8cd286f950d189c1c206b82665d48cd286f8a85177c2a227a8d9e5e785de93f9669177c2a2172c5c2087859615e919272645bb172a045127cdb21278dea515979636985ba5978db2127826e48b82f516ecdb216585c2402842654a449f54a85de4d9945636c84261428e6227d85ba597849e93f45bb16585b9127cdb210993661428e6227d8fde127863239c9dfe0eb838a41f9a42769449f36c862616f8596597854206696c65e48496127977a329836d3f7cdb218b93661428db210997dd398cdb25d08bc23f781066d09a9a1899b21177cdb248b8296177818e06a95212efdb4a6c48e620e98bbe6d951ab123848a4265193175826d461d596102517b0c6820945bc1c20c5515b08981de33f81aa51751531129e090c5c42e1638315447c5e29354d9310b8d91444cf2235050ef7629a167a09e8a2e79e8d273c596598484346293a2273953e8fd94b108ac23208a884143ad8064a550e711784a9436d29e521851254b50d36a083a66a650c342c9b060dc9ae142cc3a20e29da1429d8164b950a342889e327883a20dc9925428d0a60e8838a42850a73b583726b981f669950a376981f670349e364a838a673439f0e789e20e883a66db9b822259a71426ccda426a6825518376704889677549e35cf83ba278509b61f988227850979cd97850e7e68255183aa70a9e9e2259eb9090d8767299c3e0e79c71007c01e090421b0078219422c01e6125083007a18908ec01e08e412b007812941cc01e4345067007960d149c01e149434b00783493a6c01e3a6505f00791f1414c01e47b504b00790e92fdc01e2fd4f1f0078f1d3aec01e3ae502700790ed118c01e1184fdb00790e53eec01e3ee4f8f0078f8d3c8c01e8204cff0078cfd3b8c01e8e24aaf0078aad3a4c01e8904e870079f19395c01e82e4dcf007a7950bfc01e0bf4d8b007a51d356c01e8124cab007a0012edc01e7dc4b430079f411c8c01e1c84a8b0078a89010c01e0104b1b5c481ae5b74a873c894fd29fd2566874a773f6a191193de521939e0529bca6284d433b0ee9d2e73b832266b430f0ec830e684830a672430f0ce830e7614a5f3e5a175293ca4e0ec993a0ce9b41293d9226a883226ab4a2b28a9d5a0df9df128ac3b20e39cfd287ca1e0cf8ee1287dce20c99d21192c64a485498b7b29d9e0c99e7d192c64a0ec83ba6ae49237818922794493b7949e160ee9b1d248c32675d48f751181ae5df43032948a560da80220c048a30ec83ba6ab47f71f083ce44c46f798281951a9c01e8909ef1194c0fa8fa464b75583ae6dd463b01d858b621907111dcb9a09b40e311d80e21fe880e5d04477204882620d9721038d7662089725030c8f6244871a1e2871d00fddba6be83a2777403b0b082ba925402f00782c290f40173848f0600582d5007c0c211d87f636b803a03084760078a7629b8a5e00ba5be1fd86a61949066254858a47291860388bba2d0982a0349a4500ec63a030864a1a9803a409a12e24e827e9998c9607b904900ec0c296f86a61bd8f5a3bd863a24e864a007803e00e802e09f8c967be81ee228908a7ee9095228c63a24e80c21a986f6192827e32581ee3d688a2293a12e99990d9228c0c296f895218e893a19290a284b827e9998c9607b91511bde65218ec64a030827e32581b211d87f648da5be24889f207b819a45e41ef1659571030c1ee030898a297801e29d863a07b8a762978bba1bd463b2ed925107bc1ee194847648d863a29f8a5e33180c229d8a6e22891862ee8caa20e9ed9228c1ee))) (q (q (ReplayFast.packedGroup 6 0x6b85861d6865e1d585061af925d1aac5861d58d961d285b60198785161c75a14486aa1448d9616d85aa42a92621478d7d146c99a16145131d68066144828a365851a50e926e197c59a349451b01985120a28d1e0198d964cf85b635288e254045133658066144851a4cf943a07096c60c59631146c512019865e49b851e14696c64f54787352842e333912e56a474b1d68d96019943a49f8d4a4e8851634146ab3528ccd19ccd4a16d8ccd144c2260a6a6610fad71e3458cb6243930d0edcf1e7d8433392582ff31987c1044cd4a8998116044421b8218eaa93c4113171a23a4059fb6403a0863bd8ce635281d6281894a144a2b68998c828238a1e5948ca204486a9071d9520e39949030dd223199e760ed9b31019c85a2798de201980c22798a3693f40c3019895a25389e62168e2a5f08c66029c7a27d887c1026c32a6e94067372829a2168da22798d963048de237a81860928066029a1d21e8879e1f091321d09f6201e82c231c83ca0f083c63ce901e05e8b6601080c2039809a1b18672086874a2289bda7618a9e74b40c33c488c2166928e52e938607194c1029c066372885a2798de237a824a0a68da23658c1231980a603981b238a8b065f08b8a151874a32a8dcd029cc66925803a3168c4a2eb8bb2279885a282a79e57987860299f0692686f2027a5865f0841639585662408b01029cc4a9e78c669258c5a2168a0a1c780c223f80a60574067372885a2798de237a824a0a68da23658c1201982fe2ec8bae3128c66316a79e00ea49655395e61e183325f080f655e43332828e561ac871e926809e1599f0696184150bfc9e61e8879e1f091321d0873e7d8867619c83c64078b660bf874a42e406721689e63788da23658c1203980661e887c244c9f620f283c20f1901e2d983ea9aa8749019c85a0398dca2798de20a68da21d48c122ec8c66316a4960cc957a03d83ee0fd97c201481360038e3201993ea0d3910e16d919538cd6c61a54deb00d825e08c934e31997c1378df661e7879a95289ba8a54b8b1178b8932ac59a0d34c2b15c91412e2c5e240740676869a2266f8a7e01999a12d3c59a16595f258093ce57a87364b4474b32d8d165c7874921ec9ae26a8fde21e98e92bed86a6198d66616474b2439011053cc2a0539a4a0569b89053c14e7ca412f04b8ebe38c87492a1cd5a3244a1f070894a8a7a1b11d2cdea65346bf16c93c1057c12e7e38dea3eb994d04bca8605740530148c02213812e5ae8da236595be8268a160398f3e7e3902210b8de22068bf24e395a654046bb06a81a201043eb680a6a20529bd5014c12e826884e30080e63688d961f78b8a26e89961f886ba1af88fe24588f256f8a0a0b09f620fa8b4e32a8bc62be854623080520b543eb2138c0204b87de7d8a09a0398da2365874a26d87e21af82c20fa8c7231983c20f1901e2d98e6a01082d2230d9aa28788c20c3832a0d49cdd2d9c45e15148c30c399aa667832666443eb2138c0204b87de7d8a09a03987e21af88fe24588f228288c22d98f720fa8afa3c7c45e4074dcf66783966764b672138c022308fed04bc3ca2d98fee40689ea2138c020f28d962d981320fb812e03d8a160b08c7a09e8b7611c82323c78dce7fa9f8e3cfd1964b181ae3cf501b27a884e30083ca3658b6604c83ee04b80f60b0901a31e8b7611c8da208c8f1e3dc9fea3738bc62b2902210b8de21669255378d4f24e294ee3789291408d4ba20694bd373c73a2ec8dcd406c3ca2d98fef31691313c7cb763c7a3022b2a79e2f14f1f08c89ea213825e8caa2aa28d8fed3b7cede54583a24484edf5459c720eb9c3500bc1a206a802d2d9c84e0f28c0203d8b6611c8d9631e88c20fb83f64618a661ff8b4d2d9c84e30083ca23080f60d88b662f183622138c020f288c20fd82c23b789968428bfa11b8a893b7cc020f2884e31ea62236880f604b8b660d888c20fd82c23c789b6407848e3b78e6a00b4edf01d807e571839e3b7828a4708106402881a166967d402db760e99b193c7c84e08c8dcd230cace2304b670b0a0e22798c5e1ce88fe1ae8ace1e68e9a01f8f1d03bcb6603b835938ccfae38c8ebd401c2ae3968f4a2ba8a9a1b582ea1df8b253f7d90a64189c13ebce325ce4f9b16689713d0c9e61b1873a20f90f6560809655f4b1f1d88b1d398c28a20887fa5d64deb053814264a4a870528a85057cfae057973530dc6be2d0478f1e3900530adc7a6a5813e6e54b5f20893b52afcea23a99f5e8079fe67fe8abd23dc8f60a2455f204855d2c6c9da7e7418306080412a1ce323eb813a6c642472b3824529dcc366248c3230a48c32b08c7922ede0a6d283767744237125847e08d46272a686ce2b8a7b10bdc2268fa41670599375098c32275a416705982f64ba4167098930a059927a16d862675f826d189c2624c2859a059927a098930a16d85e210b91510bdc16649e82622d79309059c626098930a05981e609b842e44b41670bd92ea17a8262285906a) (ReplayFast.packedGroup 6 0x297ca7a2f14a4f5f683965f14a470dba562342862e28cca3244583ae0e89d0528cdb0a6cc83966ab490f2438a320e88c3a3099ea928cca023089e1e0eb9d19280de120eb9d0d243c90e3098c225f5456312a8562384498b1d8862524bddda5769e11216c3a20dc9aed1eac2fa2c0410f0d4810d1c2c006925411351b928a52d94b2044938118cd38e49b852250e462b7539b660eb9e8d187cafe8a380e10e0cc2e3088a050cecad698a430f79d83926cc42e36de8d0a6e0424372c83ba6a3400711180061fa82e20c383ce0f282420e0833a7d9879d0e0c7ea0389f222bf433b090863216242430c3844600182e2090833a297863218a8b7681887090c3c44600182e2090833a297863218a9f960e0830d0cec49e53a86f9090cb9a0b88006297844618c862a0ce881220d883209094e62ce9509090c62a18c844629780061fa830e090861e8188b760e0c38218c8a4d090ca5e18c862a090870b2938e21187ce227d9a54e1c5433b1be8bc20c3dc92718833a0c3830a9889c4d0b8c4460b88b9a28c84460b88d9e0018a5e187863218a898a20c88261fa8bca2d4870a21694f253894ee536a2e61ea892e35289da3298a029a7485b0ce885a2f0470b20c88121fa8bca5ba96f653796fa276870928cc0061fa861e453498b00187ea18ca31d1c2cb1224b8ca69a746fb360849e20994f918ec7aa438400718c8006293800611186320e08bc2161c9f68faa4fe08b8471154c2760b542df6889a020c999bd090c4468d5a029001c2420018a5e187863218a82dd14acfca03743e7636832661e42e328583e50b7c4467d982528e7863a12282d61388ac20b882de3cd850a11d42e30b89c910d6c36a2958a72005433b0b79c910b8c2e2722430f7249c620c899890b7dc620c99cc509dc0760944007090863200184a2094400718a863209080062978446187841e0c3863a12282d61388ac20d68d7a0b782763599c950b7c33a0b7435b523826e2e698450cec4c638b430f7d984ae0c39c9272c9ca672e9c627339c0a13188967d9859609f94828d294a50c3df662e68baa53f830e547905a0ee91550c3c9ee43740073408242297861e18c862a10785f6001912a1619c5a35e83ce0f2852a72a9b8e97f8e89001c00672482e30ee9a85001c0060b784c61309c8272c848e3599cb5001cd0217d852a3a299d639780060b7dc620ee9a79001c2de37f80060238a462bc82e2391835a15497bd0b8c3ce0f29b9d090ca5e187863218a85f642d83ce0f2824234088820c382e20ce9c427149b8670b84c61bea5b10cec5f60ec9cb228c9c610b8ca5e187863218a841e17d9c5a35e82e270f430f18a86322208a5e0c3862a2978632388870a262430f4b3830e0ce498b7119cc20ec9ca1090c2421118da5220dc3a72483b2722433b70b8322659424342d8a5e111861e18c862a17d8a160f9833a26288820908b9a7139c629ab9cb228cc4c60b8c2e214a488328c844628583e636783ce18c8f628b98b562e6888254f908e54448831118a160f98f3a2c394f222094dd262ca160f98b9a730433b1118a160f98d9e297863218a833a262a31e2d4498b2e689890cecd9e297844618c862a3888e420ce92cd2d9dbc648783b22c1437f484837e0e383b273e437f77b837e7554b63665838e66b4b076239bc5297c63229783c25414a9f7ac9a260d49e752a1c2528fa806a2d04a831118bc1297c3c218c8382293c25228acace85d4a033409f4e2c3a63651da2b653c42433688a02090862a2f088a322890b9090cda20904a033688a02090c2a22f08241287dac20c29ad9280cda228583e62f08a021f083ce2e68a05280cda218c8bc228583e627a8d0293f87c2096825208b836a2958a72593a2463ce8d0a3058a01281db7e7ad83ae7574a037589b820eb9eb9261ca2a48a497733ea70d243db5e6b183966c9490b6b99b0a0dc9b31238c3726c748a32289b420eb9d2d230cd9e112485b2798c5e972873a30181211e1cb767f8476f622924d1d2c38e735433b293830e0ce46bf16c860e3a88eb2807a05a924a0111aacb962d68ba29b78be91a1c1c216d860e83d8ea23aa8986807a0865748d85197ca822a145070758505189cc2218946435f49111181c496297458716f9c8907ac1ea44745131789899133cc8e30a44630b18c8a2a2427316682710d2c90a3f642bf0af83490efc1e611842171968ef23c6a1de2d841471fe865a08581520518f021db42b73c986063c98efe3c6820e19689d67c9813a392409324c83be14084ce19082b6024446b11a9135085d0ae04f8215141c50625e89761a14507280a3bd108c1c216d8516108860e83d8ea23aa8986807a08636188c643c43bf15e897a335435714485060d58d4a383859a2ea8ff6399810610b83bd141ca1614486aa06b85861d6850619796c649c465f35286aa334851e197859a7fc465f1aa851e252850614489de3348a1606b85861d685b2197859a2eaa64e930465f1d593b9141c5121aa8a16)) (q (ReplayFast.packedGroup 6 0x98a82d6154807623a862623f849a31d866a2429932255d54648e490b7d989021d8c7620559a191d8c1561d89a2a65788960a249033af9e96709917e7ab48ff6cc9a0231d815679b462723f88ea7d98446166862631d81065a6967644280d63af48ff23aa16a7d988b6111859a16588fe11f82a6089a0ce4b4954257e881e57b48ff11186266cd8c76468910a6ce48eb7d989f60978de231aa11d222cc6622846430f287c118acc7674e44f711194ca203882e1bd94c244f94b913adad66d78ab26d6401736584fa13a848631984460a9801608983621f083ca7c09642241891624681e213d9f6299b824e5ec89c232b8c8e3c144f70f083ce0b08d5e0d786ba31c88ea12d43630f187c1005c01613aa62a0b580767d9862611184f60f18d9631d88b60f283ce00482a6517a4ee59088fa2468362842848e986436311187ee0f083c6319841e0d68c961668c7243b85a20b7923a130a48607b42df7e382de0d844f72228d9631c801698a82d601d888a7d9862631d80463198446315857e23f945e26584f619088f21f5862923fc446517899613d90662fe862b16687ed189cb3e32c457f15f9b4e64c9b5e6d49b5a6d5875e0d4862515fc57e0e49eb27ad8a9e7a7898a7a9457f776815667444f7265a1a113ac55213a42430909c9913acc6616240f318a80f20ee83b26ad40f34909d31005cc6603c80150d8c362521880e51f436344b84e903cc4860d887c20f283c6019844613d89f65178492162824a0a9857e5909f6203c4363019844612889f651740172228c765f48c661e7934e7d984b61f0807a31c80161a5895627b8d420d280a5005c96287b864233a836200548eb2c08d59222c4460fa48830a988811fbc7ee21e487f208816e3798f5e45c487b039834e7e3476740f9f351bdd4f653246673c383420c499bd191dcee756832a66b430f191830e0e483ba772430f6b9838e0c346477739b420e29e75156cf823b08106452454f7639e962e79ea114cc50a05944c31308dc5098d9de0989dfd05cc17255383a20eb984d130cc4619143e700186350bbc1c209c40030178a2a000848a017408f0d88a89000c3e6634899226c98ee199800209783c261e881663684a21bd84c20f383ca644980e2bc808e0bb8e4e39b9f7e0f1854e63e43e70f983c219980010f9c5320178902241881613b89aa264887e0f99a321e989b223a88fe24284a2130855a0ee98de5ed876656186d6222887914cc05e20589aa264887e0f99a321e984a2988853235986f5242d7e60ee98d523fd8ce0ee97e123ad8720ee97cd205c9b2264a5a10f9df660f9466719998ee0e497e91bdd7f60ee991514cc90223a8d4263798f663598ea5fa98721d98d0a0c995010f9c05e12284a212588fe23a888a1c6a54e1bd88ea0178496128848a2228902350853220583e60ee839263798f663598ea000876634283c2540832661c43e70178496128848a1bd888a63b83e619983c2000488b2b08f050f9c05e12598da12298d261e84c2240890613b84a223a8d4229099060f9948d205c05e12897f65fa8d665fc46f70178a2a1bd97ea5fc83a65f646f71bd888a62e46f70e883ba63246670e3838a5fc45f717d843a10f96c117dd4c6110951d16fc47e350455b5fa8d665fd453326c899209789aa2648a2a1e9445300184490dbc0020db97ea0dc97d90dbc38a0dd98b90d1d52e00293a1043cbc2111810d05cca4e553410f0d181722dd8cfa2f08bc62b38ab62b18a32614a5620db84b6342853218d82a20a5824e366855a11c84527c1810e210455b2dd8bc62b38a322b1836e2ada56234288164398559158cb1e74d455b15586f604345574a8953e46293a237c948d14cc5d6158445321f91428dc43470d1862e3b7434792081732a0a496199849a2a0a49619984a2123855a430855605c9a666b782520a895222b385f6242a62a27890a201383464a7925a374a12e3a5853105ccbc21568a82199a496128848e0e8849a2c490c21559c0e05c805a09486223669dae25d854e12f888e114455b1558a826ba9daa2f08c62056892d155ca829258666128a16a12382520a895222b385be1558b0e0dc9a6e3b486222f08a7a3898d9a15690a607d8aab98a9931155c5be2a0a496199848e6c18bc22a0a49619984a216f9b0e09482a25488d9a925849a15584a20948ace00e8bc625d8b6a27c96c642990a201b840e2ed45bf2a0a49619984a2094838a0dd9c1616f8fbe0169dfe2f08d9a12389762aa888e05c84be156845336f8451199ca829258a2a1994aab42c9df60dd9dc500fc03e0e283767854667094862e2a0a4962b386660b5497f4d5927284b935d199ca829259c66801909a094828a0418cda0a88b92011806e25f8ed63b19a6a64a819e4a68aaa0358666380497f109929a546893e42888225498d4a25f4b573b183760e89dd52d4c54e430485b216986d2ced1aa9254b130e8838a7694b0f4309b2d2bfcec60dc9af1238dafa2389b5529ec8ba2169b11) (ReplayFast.packedGroup 6 0xd3858e1d584c1046c066285811a45d80ce4e194be02194d1046c06628583562a8928203393a6021953d03cc0f236580f20cc80521d68066111811a0d58aa209287fa5dd94420219351046c24a03c833201483ca1d68066285844631991761db811a1fe93fa02196b5046d69204593f503cc25a08983320f2a1e600c40ef1f782a62f8403300c875a03b40b330081321f840a701b80e6037885e25695e100cc0ee005844600080323158c763198c7236b82fe0f183ca158a4ee24581e232e8ade87ca3a2030864900cc00203b80161118c6631c8dae32e8ade029803217a86428ab403303b80162968a5600c847a02c807a12c403300c836a1f040b3089801629883623b840a71118dae0058a5a29880ee0008c7232e8c662b780b234a8d3e31d8a12241891607680f211e84b201e852a8e8a46a84189f602940f30058a522968a6203b800231c844636b8cba3198ade02c84da0768c763158c1203c80721f0864a0f2876e05082e903cc23e17a97ca9b6905102cce1212d982201e8aae23ea335000cc767d980162b080020f780ee0468132111818e0f283d60a082d29d9871629881261ae8eba06d8ad636ba2322b3879e77a87ee03c890a1688902208959d000c0162b5844603b8dae7d9a2322b08a6200083ce0f1964223e891624681e218183da31da4ce1f882d23a4835e97980f2071400300580ee0008a12294814a59088fa24680b23158419052cc760f8801611180ee36b85ea09082d22b59f6688c8ac22b380022848a621e7814a1258d2a34f823614a8a1a1c581c70b28901052c0162b39f661e7844603b8dae0f483e206385ea38282420b482263408ac22b580022848a8e2988a5a295841e30483ae0b982860c2847a28684ae09389c21d39f0607182de04e814a6d4430b7d9a23200981a20378bb66708996240a2620b2c2ca39842870058ace7d9879e11182d22b5a2322b08a62296828600981a203799c224283110a1c47a28684ae1fb8962579424300582d211180162b08ace7d98a122988286090802606880de2ed8c761c5899689880f10a1df6631d879d090cc760058ac20009f66298844628680f2258866a1c3891214a40f303980c203c87ed063c44600580ee36b8ac22b39f66298828623e891624681da1818c5631d870e0b480e606397ca28683c617aa4de1fb912a03080f316384c23af40ef111801603b830a2b380f20a98242094843212293150d0e16a67f430b03c825b1118c660a9858903cc3420bf83420968c7603b844630483ce0f283c20148c66228864a03c876e0e181426b59ab20c284e90e1c14217e83860ec8a0628787ba29243876a89ac6131898d0d0c25a31d80161118ace2b58d960d083ca0e183ae1169b463599b41116c3ba6f6814279f43af79b93be6cc43871118d960fa437f7ae9b620e49de5096c446365854503bc3c603b8c66096844636583430fa830d096c4460f1825a0d042e77659bee0b99eb1096c5f257082a6094825a12285190d0c3c60bf40ef111854636580ed071dbea6ef81c62e79be103bc016111854632e85f215283e20f783c60a99f963199c323919cca6e69cce125847e03b9c0a1169c850c4db5a2ea959d0bacc9a13a42cb1d89545030c59a1d9401700584460fa8546319804731c830e0f283c22289f6698a80c20119d7a79ca55268082ea79a40c36d09bda04e9a11011c3ba64b9ad26cf8b9e6cd401731d80c20058d9601182ca13d824b31d8c6619240173658016092859a22d841e1848eb2816831254c9ef6549431344b94867bd9481092cc76030c04603083ae0ec82ca3198c720df8f3a0c49ad9030c0460b280160308c6631c83427c18c6636580460b284460cc858a1de82c20f183ca0a981aa09290510dfc3c2610434332683c20e1834226140473658045026c1062ea9b59011cc721118046005809a166947222d844653184f6532a4063d489ca249887627e94d6339928e0729ee23cc80ba0d3869e31da3a1026c37e18a809a13d437f22d9f6698a82d601d88ea23f849a31d8716240890a4959546538409b3408c12748862a74f8d363158c667529d467508a962b88b5a1bf8b223df99d63d18bea1ee9bb20f583de7389d3216c8dfd011c37e06a8016189848601180e603789622228c6634d8d2a2be8fc9011cc6602680450dfc01618980461998c66026cc7202683ca0f58b6226186460ca8749026cc72319837e6518b066ed83c2026437f31d8c6631c837e66799ae34d8d6666c437f052837e0f08fd1199c016189888661589761fa902e12d80e62589f061118c661998d2222086f201c905d25dc886189801631d9d25221c62631d877b0398b3e25888b61218c5634d8d2a12c82c619986f201c9f6e1a680de247809e221877a2c08bf5199c0e62cf8962111870e094833224582a6158c3c60f29641011c4863409d2218a985a3158c6631c8d2a34f9d4674f86663f280de6ac804601c8561199dd3e66886660f083d60528b65189c8b60059f66)))) (q (q (q (ReplayFast.packedGroup 6 0x40430b331a24660642fb04982fa7ad830a0fe83790c2c1260c642fb0be9a260499e1a0549b590bec1260c2a6227ac806e78682fa0b58a8e9d99bee0c89d960c78e5a3d280e61b1a5cd0c8d1c60c242fb04982fa0c6dbee786813e6d642fb0c69a260c89e1a0be83790c8c31a68983d6765832279d830a48680c10c6d1b20c2c12644c42fb0c682f90c1c06e9828a520b542fb0fb9d950b7c2de7ae42639208066690405b016a539065cac6128803a925985205c8b7689b8bc606582fa09884922f983061598d9a29a872267f4307065826200c824a188a109098c4a29258b762b18bc605c985227d82610bec4a29258b7689b8ac62f1819622a88a631880322f98799098cb760c24197128a4962dd8ac62f189f689b8172614803a0988d220c2835e32b8fba06586b9098cb762b18bc689b806636b405b01683960e89ab9065c2fa065414318b8249023cd9a2cd81420b5808e01d84ad050cc7244c408f2cd97d22cb82d601d8142015846e02341430308379015c056049c00603040571729f660de839e7d880562cf80f33de80db0a2920e041877e03c9b21015cac20b580120de835a0da8a662d28d963668cf212ea0727d89f660e78e72172a6223408c6e7bb830604b83ee13c89161f580560d1967e4c094c60368ebd015c14204985fe098805667741db0769b790d1d6be5aa87f20a2433b64a9b166c790066b343135b68a890c3c6ea528860d0c2c36a9dd9f6238f42ff3248a890bacc5236c42e710a89210b7de220ea9b610b2d01e7d842c70e899390acc3a60ee99290a1ddb60e39e11096ddb60e29b1900fc03e238424b00192020018242161810d090c2427299c7e0e89a99090c2420ee90d1090dc720ea9a8908acb428fa41973168c4a8db8fb905fc8ba2168a7900cc08a7d9808a122810e1238ace001819627d825200da3c60669522573825e1888472318817e2ce8246451847a3698cf2122803611f841210280aa13791c604d83fe48e89e267499de0dd8031065c9ee176408b001819692591322dd824a0438ac689b84623668a6a27b8089065c70a1338242092810e27d825e05e8f66090824a2dd810e27d800605c825e1e4878e8dc81aa8a2845e11b825a0018242092810e8fa862e28c89f692e822a0b18a460ac804a065849e0a1952e4da850a575419704380063668fba54ba60206542b3090810e27d822a0ac8d9a0a1939e14c826d0acc34649f850a4f142870908d9a8d58b7609284ce818810e0018172614a5628488b7a1e3890d096deee818424b26f89a626c899e15ba37108ac242368914604389e60a8824a12d822a095424b090810e0a8800612086361c286521e142430019131071de2a0718c323079ec1071c1c67af40ef2a680ed069c1a68e94237589969907ac99627d9029076dada6db900664e41c73099ec506de5e24e0419f8bc896e25a418f08c89f6412414b27d8569015de0e0159c169a081f60678df614b414318085fa78d9b127899e2e7069ee667841277089a167a49e8e7a09ee66d2411b33c81e903cc42654740ef1b58aea1568b29027c096027840681c8415030c00211240a72db8d61018c2ba0b08e75016ca026c6404f27d825d011cb562bf4003319800100cdf662558aa9000c0020f080f201680320118f2e125a6a9011c0020f083c601184e214e805a834806203c8002016804e0f083ca7d9844631d8c72046814249d9951011c05a00080f20f1848e122847e8348d960118063000805a01480f20139f661118b4e217a259011c00203c805a01989ea097822e0da8a567d988de0f1844601180620268289018d54699f81064588631016c0020f083c603c844600c805a0a98062138848a09440631258251016c1e615840033158001013df6698880a5005c53a38e400331c8c7603c9f6611180020058a1601988de365875a029811a1c59a263af99d229f9a1a0ac919e1d7828a59d863e5b8401703c800231c8c760ae844600c81de00581aa03b91f9005df66005981e36b40173a794327d9879e005805a013837e01881060a24063225960a0e49e9d013df662b5849a0c3a62a15f40173a79f666d69b4e6d58a921d786ce018828a19895463b28ad6126848e37e8aaa0c3804e6cb400331c8c7603c9f66000871602984460308dad000c44603c8c76030814a0ae801606881aa04980022d3414b1d58031000c0f20ae875a03b8001049d08228640ef0898cfd005c44603080160fa85460c3401785a80c211180f231d80160ae8756077846636b875a27a8b4e0978b8e26e87de2fe90820b48a89005cc7603c84462b584a2123849a005875636b875a27a8b4e09789ba1f787d60f7a125030c0c203c9f6600c8cf214e818e31d80e60499f8d030c0f27d9803233c853a06384463658c7605280c20f583d203b418f31c8c7687b833a1c540ef93b80ed052c44600c853a33c8d9631c8c7603c814a438863a87b88f20f787e2030414b2b5848e15484ee07982a5050dea61539f8d049c446) (ReplayFast.packedGroup 6 0x12b99de34c8d2201b8529027c0060278d36151409f00184b215188b6520808b7d9a681015ca6229740330018dad002cdb2001c00a022814200184a612a819644c400b001800a2b082d603885423678d2e052400b01580e20278d9a7d99a420c78d9e00c800a0b2a10a1e9409f0368056038854236680ee08483f204483ee043805603885420c78d9e00c83b638d809d044c05603680e2150810e36680ee08483f27d983ee02d8d9e027961a1f840ef04380da0389f66367961a1be80f1036c05603885427d982ba01ba62a2948ace2b58e720c78d9e366803200282ca842a4321e9a60a08ca7667c180e6414a2fe03b80da044849e09b939e8099539044c4362e6877e77e9e2e12f947903bc0ee1428f36109892103bc26e11d82e5015c0e20c78d9e002805615d40e309282a23698142044800a0c7817e05280ee00080e103bc5ba7c2835e0af40e30c78112002817e05282d62b3824a0719f6609f829603887067d9819a39c81ce43a90da155a6fe208a70a14340e30c78112002817e05282d62b08ace294824a07182961528c1203b821202e8032066818610980e103be60a0cd8e7210980ed073c2324d897ad071c00a09380320d0861612b417f044800a12384a20c7834103bc0ee24e414b01d803212b41130a8824903ec7827d88379038ce7224e80fa04483ba03841132a4832275a82de7df8d0a39e8f4a48240fb0be864e77e9e5e78b84be35a92ca57590fe4f140e36ca9b223599b0d00cc056123847e122800a11780060c780320de8e7215b80e25b1825e54889f6801839e23d828a208810603c836231b8baa0b8944e57285c65e340ef0d4807d038c056369409f21a80e1015c48e122800a0018032366837a15b9f66658839e09789f603640371948471002c006015809e2b3810e27d8b9228a9f66154a62a92e803657384721fa81420c78032318817e3c18c963698d2e03b83360028fa688b953286d9399002d29e002925903bc9f692e90a22d495b20029261027c70a0018056043847200d8196050803212a4057050805501fc2b267c405701f80ee0019132092831e0a59f6602780fa3668112052918629582d601d8056084939e52ba5f654e414b44c9f660de9f622e083fa81c81c600482d62948ac230387d205241130de9f620fc83ee07381c503ec00644c831e092837a0279f660a5834e7d88e7203b807e36980fa07687a6080811208483f20c080b61f98c7a0b58862004867e0daa74a0d6409f01b80de7c1809d044d8129708111076c24a0a589c627d89f209381ea1c18c962889f3207640fb36991327d980fa27189f627c824e1c18a223d48f6a37b82d2138848e0e7828a25f810620880f231484160428cbe604939655794a50b4cda608091320de9f6639c83ee47183669d28ad667e836903ecda644c9f660de9f6201887a608082d231e80fa12284e29dea12647187e61c6886103ecda60de9f6244c9f661e9820209780fa0da8a5629c833a0fb837e3c1a77a0c2437f44c837a09780fa0da8a5698a9f627d987a639c848e43783670e7828a25f81063308ed610983a60b888410ced1320de825e03e836a295a62a7d89f661e984e2084848e43788420e7a12e4e542d30fca0721388022004848a2ed420344c9f660de8ac231b82d603c801201d836a9a287fe19f8e629d2839d07ac9c627c87062888f5627d81ee9c6828a552963680993d5076c39e0a29096208810603c8c6e2eaa7160b8965503bc00603b8022003837a44ca6320da40e303880f103bcc1201f80060de91327d89f660c780ee98a82d600480760daa0720158a76369961a27d80ad052cb460529619015d64e34b805503bd1327d9837a7d88c122958ac20b4836a03780f607187ea07383f203b82fa3db8c320d141cf07a933103bc4160848bce03b83a20e981d903bc93a0ce83ba67ca56a75d80ee79041c703c8c4e18740f303c81c65fb9b51071c3ba40240f30be9e4a0e89b7501fc24a00191320df81ce12782020c781c60a580060e1854222d838a7d8834e135836633c908a01d807e0e780f10dfc1ce12782020c781c60a580060e1854222d838a7d8836a0d380121358cf27d982d603c8f963fa839d0d3c31e0d3837e0d841c700181ce12782020e185420e28cba12384a20a5849e0e1831e34b8d320e381c629d84d6138a32298a9f660fba4ce58e81ea40d438f0a583f281c84e200d84d62ef837e0d3438b00183790e1c9ce2e682f9080cd0236981cf0738142092831e3668296135834e56c8596599966255582024f8437f0ee83a278b43636d29b120e99b65073c5d600091320de853636683e682f81ce598979a5168596170834f0d382f9073df62366a0be0d8859656c93e218689f607387a258f885660d436314d83e682f82fa2ea834e39c9fc67d8836250d89f67d987a50d8c5c25d2936e27d81ce1e8976a21598390d3cfbe0ea9b490d1db560ea89390c8db2e0ea9df50c7c622092431b1d0a20106dcece96e81b5040c22e)) (q (ReplayFast.packedGroup 6 0x12808a020859a71c408b10b8049020c04a10b808a043808204fc5e29bc8f8d043c08a22d804a043823604f819e24f81c6562822b352859a2b9410f067804a0a6810e61893b1043c19e012810e04f41db14580ce1a1419f012912e4ac413f012813e0d5829a04e9422067a3b209b419f012813e0d591d20208f8e022413f020808a012823622d801e5bf816647489320718f8e09b408301280820a6823604f819e16a8d19067c13e01280820a682364b59a0a3da8eb61848516526413f1668049020c04a020835608d813e01280820d5823649a93d224f85aa522413f1668609020c04a02096164f4810e4b540830129592001804a16385aa02282a625789ea282909e508906e2f78ea60739fe6415a7162e689da50482fa50680828ee8b42132408b001804a04f81da022413f01280320d5829a5c49426043932504ec356059404b001968e04e823604f89f227d967e59d9ef63d59fe601284e65a2404b001813a08d968e04f89f227d96765cc89d2012819e57a97ba5598b5e00196462188879067c00601292f604e82365a3813e27c967e7bd8f563bb8f528078f5a21d89f659d97322658d4a27ea01a5598ce607288e603a8eea073413f001813a08d92f624fa3ee3d6a08604fa10252e413f001804a089918e55981de04f81aa33f413f001813a517411b04f97f9012c0065a3824a08c93f204e823606789f60128256061827e001824a08c93f204e823601289f609581863ea918e22d822a59f92f6809826a55984fa046427f001813a08d968a459a66659f419f001968e04e824a4fc823659d910a45c819e3d595667f9827e5a28b0a99984e659f427f00182a2092c0064fc813a08d95ea97d968d04ec00609296761d693f24bd827e001968e352824a59d89de4bd875a4fc81c236596862e5829e57a93ae0af956615ea3fa835a266260a0863bc8fe622d87761da8d6e59f813a224a0a50afc0060a8d18e3e3429f001824a59d968e1d68ffe4fc427f0219689092c0065a38d4a019824a1d693f209f8e82418810a2458daa89995660a795ea5578fe622d800601996861b2967d09fc006019968e092873a1d693f24bd89ea282918e2f38c06302829657a8232395827e7d1869e36a87ca59f887624c86de14495650a5e33e17097a509fc0065a38d4a1d693f2042a26655983fa1d5424b001968e001875a4fc80665a181ce2f68dd62fb41f716582f9022c236232820207d401f08d88b6022a01a092801e49a85b64ad8235007c27e325801d09fda0a3d59fe61669031092d7024ca94f227489267f58a21022c236022932a4469599022c23622d808a092a08a4ec424b33985b209fa251022c236092808909fe2ee249931d092c5b217981d1022c2364ac9a0a3da8eb6000859a3e6808908dc00636b80065a093225c38d4a08d89665634237001824a584968208da01a507424b5c38006355968216a9322092a09e5c2424b00196824c885aa09f941e0a5824a56342970019682355896509fc00645b9681092c0064c8968217b80e642194e6145853a681423700193225c382660a981c210b85b6166827271c800212742130018db200189ea0a68d0d083c1ce083941e50a8356508859a1108812114a6b5083c0063448006285926a0a980024e280e63879bf5080c00627c81b251741f799e931d07ac00636d41db0d58da9073c1ce5bb81da1d69415076c00659e81ce5bb931a5be835604396f1073c00659e931a6828f6a3ad8f9a53741c714086bd02fc0be677419b01b9131060de1677f83360c9833e75a8306742417f12c8d36129417b3238c8612c414b166863d050c6c21ea41132d08181038c00608d88225d740cb8218eaa3e6409f027948603280e2050937e2308111050c0064a19472032826e524810f07085b609c40ef2e5882683040e30018daa032c006027948651c8356524409f0019472032937e027928624f81c23e740cb001947203880ca51b85ea524810e050826e03b8bda51f8132174873a14f9479050c002044c00651c859a022c42e022410f00180e2032946e51c92866828f5280785ea089949235790ca0838d0243190ce2f3a2e233288da3388cde03b826e0008bfe300865e2a2947e2a38b3620387be1cca27a166842e78540ef001947203888b6520844220d8c3d038c00651c8d16001948e9948f6a3ada4f251c40cb0019472032948e9948f6a3ad83ea36440cb001947222d94827bd8f6a3ad867a524409f001947216d9491022dc720a694860019472432928624f80ca02788b652089ca7bda29a3d5859e7f980e20228c961238d722e49131022c08a12d40e362e8226284848a093817a06aa49644c9b0e03691da2dd99de33089c2055812a03d874e1e09e11032c00651c84fa34d8d3e31f8d76520409f0018a1202781864a1893e62e947206c81aa5208f8a2729ef6325a29a3d584aa1679f3a227865603699de4708cc2034828251d80ca67040db926a7660789641027d28662e9c160279dfe07d84a6) (ReplayFast.packedGroup 6 0x5d816608482de05c89320ed937a09b832a07688da3b6a04d029c2de002816608481c205c8176029801e0a5a71e05f429705989324de826e00781c20338d4a276895e0ca81da2368eda3778e063f9a10e82582960cd8c5e2e48d6e32588961b990e10a5c01e04583b29c4a1cd029c00a05d816608481c20b780ce27681720e1893221d8a0a2568852092937a09b8cf20768e0607f81860d183363e380a60e7829613487b27e3805e3f285250d1e79e2f3829682a80a5076c38655781d90cac3869ba81db3e380a505dc1da0ca8175076c1660d1832a5e2951e0f181d90d1d44a0cac8b609240ff26d89ba03f85810c4c9b61d183110bfc85e00742fb214801d021ca160e392824fb808659c425b24b825a0e883726bd41531c5801e0be82fe05499e90bfc6ce1b699e50bec7160079e4667b86d278f407f01f80410b1d5de49842b3163804101fc07e0ac82c50b5db6a64d9b721c583e10a1c28691042af211801d09dc116845a29211a8f1617f8dee40e42530118d965dd41833568f220bf408f7bd8f6a3ad8f567f9843a2498d4a93c859a13e8e7e2c681822e48c9602342431ae8bb5054de3a1b59e45010c126010414f1c6801d010c276010814e318800a1fa8a3a9ad81526a24043053824228e800a0de8cc20fb82520be82760538c6e010832a0d1427705399de64c82760e683760be99a26748c62690415b215801d010c15a3188c760be82ae007827631d8c620be83461b582d605480426d342d70109e0d0abc2fa0d18a9230486c60948aea2c98f7e67582ae09dd9de0ea9931094d9be75a81526b5415b000814f05391ea54d414f6779a1e056993102ac25202a806a9d9827605380f609040ab02a82521258edd03dcc6200240ab02a90fa0fd920102ac25202a837a28aa49502ac25206a90fa00e80f600b86a602a848a3b740ab43e80aa4c584e20eb8fd509de32a08c822e09497c209d8a2a0b5a5020de43eb28d87110f9c71656d801d0f8c6d600743df16a9e090f6e0da88b43d71ab801d067cb9a06743d3256801d0bac0027cf400700182e90f1c00617d43c300186f50edc0068d843b300191250ebc00610c41b700181b50e9c00645d439f0019169031c006031439300188710e3c0062fc408700180850e2c0067ea438700191ad0dfc006466436b00194c90d9c00646942a700182a50d8c0065a9435f00194bd0d6c0065a4435300193f50d3c0065a8434b00195690d0c0065a7433f00196990cec0065ad433700196b10c9c0064bf432300194c10c7c00657c430b00193f90c1c00655b430300196ad0bbc00657d42e700193010b8c0065af42df00194cd0b4c0064e142cb00192f90afc0064c142a300193110a7c006580427f001949509cc006550426b00195ed098c0064b4425700195f9092c00636a42370019409087c00650042130019405083c0064ff41d700193cd073c00650341a70019265065c00617c417f00196d105ec0065b2417700196c105cc0065b5414300196cd030c00658140a700195fd014c00655d404701180020148379011cc5a31980a6019884e0309fea319a5820078b76925803e7de95b627886d601140c30308c6628b81420148331050c03a21380662828ace01b82622f1836e8b08c362dc40c331980c22b380a5030c84e0198bc68b088f288740a7014a495008c02226789b226989be00080a67d9a49608ca371029c002010df6644c40230019f66008878a0309131008df660088002614913205c8791008c0027d981ce925803a4e48aca26889ae266806600897c23a6857200c834a2ff814205f807a065804205d8cee0698695008e4964e480220d780f6029817a926815d073cc5a4e441c700188ed067c59a0be410f1c5801d022c23e1f140831ce804b8ea801f001808a02097160078236019932a5b9804a04380865c6410f020808a5c5801e3658235012c01e0438235007c082007961e067821e012a7223e4419f020942a01280824ca893e089801e587a1568fb959a3da8dee879964604281ce5d894f1007c1c6012819e007409b2f0859a02641c702280825c5419f02280825c58d96001806602096e64ca971a021810f020875a50a40ef16b82ed022c08203b959a012859a022942a1d6823627490461409329022c04a02080ee022959903bc0063048db20128082043961e08c91e2304a1864ca942a07080ee09c859a2e6859e0be92ae89b8bba1a09702052813e5c640ef304808201280ee5b9410f020810e50a8006304a0ae8c6922221b8211043c04a020844241e9329022c1d616b8271020c10e020808a08ca329007c01e00c408b001808a36a8006022808204389ea343804a067820e09288661eb81c647391d658594225b7955e16482969ba8fe63388cde1aa9075071c20e092804a07193d250485aa81e41c70718049092c04a04e92d644e9269083c95e020804a8b981ce083824a5778139092c04a08381c716d81c2012842e09c907a585419f1d6810f0018db2022c002))) (q (q (ReplayFast.packedGroup 6 0xf68f5a3da859e8218dee43c81be06e88cd056ca1602188b602680c214582a6056853a04691060aa8165056c0ee026955239493a9046c1c61458cf214e910660b8119030c15a09a809a030825609f80ce065815a0418269065c42621f411b3f2a3e2037405f0aa81960f5806a017891d030c15a09a809a09f80ce02180ee09c8cf2282895e030811a3658092209843e8d0831e7e382aa0f5819601c833634e9705065c2aa0f5a76603787da26a8fc9046c09a09f80ce06580460ab80920aa8b1604680d6661411b021815a04688b61a2411b06582ae021815a09a82161968119085c09a09f80ce06582ae0aa8a3a65f4197030815a09a827e0c781960bf809210fa341065c0860568d960b6415b0568256019809227d809a065831e3d0873a20f83d61f5883e1ce80660ed8c5d056c09a09f80ce049842605682aa0e7882e075d9ea05bc092318807d056ca1600281d60428086059809a24fa3ee3da8dee09f842604980ce09b815a008a37a0cd810e0c7817620380de05b806e28041d70218166026893e8fb8f6a37b827e10980ce385816a024880e09b80220e4831d065c0c215781161d681d5015c2ba0b080561f040ef03b875a0958196026893e085a3ed03bc196075809a03080ee37c825503bc0ee092cd96021419703b8086365839903bc19603b8092026844261893ee1d68399065c0ee02481d6065875a09541970658099085cf5a821a10209f40ef024809a03b82560e681972748aee09f411b22d82ed03bc092026826612e83ae03b80c2835844e3bc8fa20c781960ab83d60e2857a899896e260810a7d187e209a8bce046a435065c09a03b826612e80860eb80c2113831e8358e0606581ca251883282585069b881861a798020e282ee15ea266260810a0859f4609a408700c824a08a80921d680660d58085092c22a024829e00c8a161d6806607581ae09a422b304824907cc1fe35d41e7276a339039c06602440d7035883228e9f8d004c0e6000801201b97c104ac09209b8391026c09a4bb812a095826207c92da837822a49881df089804d026d2f204a825622d92e209881de7bd8f52498809a02481f24b692ba1008bce04295be4af92dd077c12a09588b64b882627bd8f567f9839a4aa92f2079822624989d214e81de410817e166872e2c6859e32585ce3b8422b04a825606181b245992e107cc12a095853e098412b026826204e92f1026c262304812a02692d904ac1f2098812a09592f222d822a4b841f3098812a0e692aa09581f24bb9646837926104acc1209288b604a81f220f873a27d82621e6a1d22b2834201c817d04ac1f209892f230483d60caa0e22f3812a0fa91822f4412b0ca873a4bc89f609882560e692aa0b1816633c879a0ca83d68388bce1ce87da283904209882de0a592e24ae9262362a18e04a42c7095832a0f5a0e22f392f24bba4ca23441f34bc89f64b781f20fb82c60fd92e207fa5a90fbd2f24b78bda09888020fb82561108fb23108b164a243ef4b788024bc8bda0fc826107cd2de4bc81f24b883f60fb82c730482c609243f72f68262095839a202955a4aea4064aa810a4988f520798bd659042c74bc82620bea2220a682c50fbd2f22f6826220083ee09583f30fa87cd0fbc8024bc8bda0988e8e95c41f319592de4bc82de5d586a2200894207c43eb09885b61d692610f8e62658d43c722d94a50edcb6a04843b30f587e20eacc02024439f27488290e6c59a0e7839a27c8226815439f095839e44692610e7c39e0958dba8c992ed0e7c8b60e6c39a14084fe4a2439b095839a44692e10e6c25610b8c7d0e1c0020244257095966652a843a35283865558f4e4b943875998d4a09594aa10e92e6033851610893e208981e60c3859e590810a0e783860e6963d0e7d4aa0958f9a4b9439b3aa8eae8218de607e816a06187fa01396290c3c30e18388c640043930c583d60cd417305c83350e1c5b659193e10ddc1660f5801d024c0920dcc75a002421727782150adc92a0ad40e733c80e5026c752026431b27d8319051c9d605143472b483610d0c6c61a5401f1c7801d0cdc70e007432b20e801d0c5c84a00742df19b801d0a5c676007426f2cf801d084cb3200741ff254801d05dc6b600741731ac801d059c96200740e70799071029da0a24f81ca1408e19024c092029816609280e609b853a166842e4e784521459dfd039c09208480a6059817624c850205c80ce4e7409308480a6002816605d8932024826e039895a092818b14e8d4a16d81c2166817e07480ba3aa8abe8218c9607f818606240e702980e605f4213029816605d946608481c249289320c5842e05f966e02e8f8e09b850216b86e9084d246052979d076c0ba05fc59a010417397b81ca88940a7002816605d89322238a1627a8386084817207082de03380a60d0817e25683b64de826e33c853a0768e063bc81fe0618af603a833699586ae3f08d2e2cc84b60c4a0067c791b20fa417f02983420028a160e4801e) (ReplayFast.packedGroup 6 0xce403f06f875a001805a84581a625189ea08d803e25388ae0b4405b3c28eee03a404f000894e27a80be22ca46a1a482b100fc0020d4820e275865a0ad80c622640230878002008833d00ec16604a402306b8179006c002096805a92080f1005c2aa03781760cd4003049800200e802201f801600682aa054401b006800200e802297980e6013803e03d81c60858032021818100fc04e006800200e802201f801605480e6035a2d22e0803e00c806244c404f000803a008807e005815200689f6039804e1e5a2d239d873e00f8032018c07e000818a97981660cd891202886ba35685be044403f039800200f404f00e802201f80020058152953803a091403f0218031006c00200e802201f8016054802a00680dd005c03a039800210b80160ae82c2018836608880fa20b880e020837d005c42e27d803a00880e601f8002005810e0f983a216580ae07e803e20b88060c0403f000807e0b5401700f800200e802297980160258136089804e9d98017000803a008a5e627d80e61e695ce55e8be201a859600582a5024c06e016404f01a804d00fc00200e802227d873a1e6403b10d807e00080da024803a925803e08f8ace3089b2698a815667d403b00089f6036809220c807e0958b762b2811e048a5e63f895ce062806a2f881ea00e8026028822e05382a500ec9f600e8241036c07e00080d901fc12604b807e057821a000a4967d9a3cd01fc07e000837a07a8c4d01fc07e04bc022084407f09b818e0578832000879e0b787020498436000913201f812e05583fa6c88c1a6c9418f07482722ad823208e81260db8c9e0634273049837909bc00210d812663198c209b82220a182ba2b0823208e818d09bc12600080f2057cab6095414f0f48335047cc120574093304814d005c11e0054013152801202441bb06e8091077c1de02441d330481d103fc0fe005426b3e18015019c06602441830608015099cf8e005408f0238091094c25202442630ba8091097c54a56c418f063801504fc13e00540230088091022c08a00542573049f8102cc0b2024424f67f8015092c35602442470cc809108fcc12091423b304a35506dc54a06d4233304914508bd026005421b304a061048cc1204842171528471084deee024420b806801507ec0923a1801507de66600541eb1529f61071cbae02441bf365809106acc660244103318809103ecc4a02440f72ec809102bc232005400b304800900dc5e2005400304989f600d80ae03da3ea097810200887a603e82a617a8001040c0ae00240f7049803644c9f6684740af049803644c89f60be80f626ea11e02b8ada0d08a3a3f340f728ea3e900dcc6227d812600e80f628ea32a93f810208b80362a197c2091840d040c10201041a32e681f5057e0629ae810d053c05a6908259047c5ea08f90d641440db1e79f6606f4087059808502fcf2e005407b0c5809101dc0be67c402f31d8091001c2fe02440030008132000807a00b875a001807631d837101dc3ce93b40070b0913201d8f76001823901ec002068891604c83723128c621f8402f1d681a206a80020478e920ae8332002400300b80020dc402f00ba4960de8ace01e81a2241822628480aa0939a3900bc1a2078802e049875a01e81a224588fa053806a036414f05791b621a8c6231b91327d9814d040c596005407b068891a245890623e822628481c60a3829a049803a07e807a417831a0408b8600881ea9ae860644c41fb08981c60a3829a27d81fa8ed80f697941fb049803a06881e21ae41d30ae8a6e1f041c706882820bd41a359081aa06881d206881aa59081c659083ca07e96421f08a6e5f241fb0ae97c9077c26e0c58375074c002071c03a5f241bf1928f3a1fd8381007c10e007a00644040470118091064c19235b41bb1d6835651081ae0944067019835a0d5972d062c8fa245833505cc81a20b833d056c09200080a9046c9ea0f48a3d03bc45e00540d729d8c7a02440c303c8aa6096409b09b8091021c21205c401700581da030401703b801602780d682b80c2035801602194b625780ee027809a4e083c624c8189035c01602680c2095893e8fb8f6a3ad80d64e0a5ba07440d7005808603b809e14e8cf2035949e07781aa0ef40d7095853e0304017030843a026851603b808622d815a095895e005955206f829a04640170568256021895e030809a14580ee24c8016558811a0a693ee0708209005c15a095875a030809a1458016061821a07e401702680c2145815a095824a024843a1a1808603b93aa352830e071895e0468fb606e80160aa80d506ec09a24c80c206e820b0868209005c08603b93aa14e895e33c8af61679092030832e00582f208597fa0f882fa149817d085d09203b93aa0218bce2f693da0ab83d60c487d5071c0c210e809a1458eb683b41bf026965a1a193dd056c1be0568f6906fda0a026415b02680c20568196208880e089851603b8dda07e818609789f65529646588419724f843a145a22e)) (q (ReplayFast.packedGroup 6 0x9c68289008c002003801e24f801200189d22888f5600883c20058c96939835d008c002003801e24f80122748a223d58f5a821a10200a80220d2402b000800e033801e24f80122748a223d59fe60058c96009836240c8d4a35b8002004800e007893e00189d22888f6a37b964600b80e20ee8161009c00e007893e2748a223d580230058c969c6401f0008012001833e0058c9600381062778baa007817a008802a00980e20c0a4e61ca8d4e3f181927be8d46022805100ac00200480060cf8baa0418016325983e08082e1009c012001801e008807a018401f004800622d82e2007800200480060cf8baa0058c96041983e00389322778d6e0798ffa1958ee600e80ea0c0401f3528141005c00600c80160128025005c00600a8012014800e0da80ce01082e200586ee05e4017000804a049800600a80120da8042059809a00587ea038801e00e84560984017000802a00480060da8426049833e0418baa010804601380920059e49013c1260409b21011c02a00480060da8426049800e0338045012c00200a8012001836a109812600380ce05c82aa011d9ea0408075010c00e011804203481f1011c00227c84fa2ae404306c800227c8012001802a0cf800e22f9f6a19581fe05c86e23be877100ac02a00fc2aa0e1800200380d2001801205c81d60008006004817200380d2010839605b99a500bc386001810a87a82a602a402b003893e2748a223d4802a00b80020048006038882200683620d28132835835100bc00200a800e24f80122748a223d6a08600b80370d2a1020d7402f00a800e24f80122748a223d58eee78c80ea1dc8726195802e0c183aa01e804900bc00e207801200d803a0c8402b00d8027059809a438401b01e83b1004c0060808012003911a0008012006800e1408006009802a0a28d7e5e0402b10b800e24c81ca14081da1ba402700185b254c401b00381ca00180ce10e80a6618978224c80ca43c40130008ba6006800e00180120278516033802a57595aa5ff80264f1402b00080120278006049859a00b95ae0a2808e56840131668002006800e004802a6828f6a3ad804600b950100ac002001802e5d140130008ba6003802a00f9a0a3da8eb6004804725c800d004c002003893214e9a0a3d59f3a3ca813e35485a600481b6333938d004c13e004817d00fc53a003803e145843a0e19dfd00fc00200194fa00bc42e04981066c3402b00080060a2802a00b978219c944500bc00214f828900ac0020a2853e000853a33c826a354828a001803e5e0402700380a62088196027401b3408035003c00e00d40179e08015003c04e011807e0aa8166026800e037807201b806a00e806600680260cd802e00a8ce6016853a0e180b609e809d016c0022bd81aa030402f01f800e0378386066402b011807e0aa800e037807200e806622d80ba02680260628059009c07e00380de0e18102066401b011807e00380de22d82aa01c803a01980ba2468cca016400f00088b601f82aa059804e011801a284800e009802a0788096590859e00b807a286805e2f38cca36390168169172177402f000801a078807e025964216788b601380460198a263d4a01e00b8cca88d402f0008046019807e028801a078800e22d82aa0268166284891e00b801663884561a68cba1a3402f00681e201f82aa05980a2284891e00b8386205810244c402f01f82aa059809a3508cba040802e98a913101fc17e00080460b291723d58eee01f81de03a832501fc00201182ca45c8f563bb882222d82e61968771019c002208880e4cb40630f580b1016c002011801a089805a16782920428a263da8dee05a816210b81060b2405b013804656e8f52807a235013c2a2000934214f8047001936e000800601392c24cd80460af404f0018036006936e0af804e0e1929e10e820a0af825e0f7404f17b8019011cd4a24d403f16a8ccd00dc00600c401b00182a605640070008a161d681be00183a604e9281001c04e00687fa001401b00081be00d804e0e3824a0d38006006835e334894a070811627f85228599f12381897a8078f321eda2bd006c00206f838e09280ce0d740070e18006006403700081be1d680360d4803e50e40371d680360738036011804e1fe8d4a277872a2ea8106064404706f875a99380c500dc1da092875a06f946a42f8036052945100dc24a1d681be51a851e993a2a24f280360818ffa3fc82ce3bd88d500dc00202b8046282803603f8b7e3518d05013c0021d68046285804e0c281ba50b404f00081be0118a16013833a06e9729013c04628581ae019403f0928345001c00600f824a1d68046510803e0928006285805a06b8251001c00200f824a1d6806250f803e013803e018824a00187ea1d6802e51481469ad859a00f404f06c804d018c0061a8803e09287ea045805a82882763c58dee37092a5016c00200f824a06f838d00fc002001875a011803e0d4835a0b2873606f834d00fc75a0118a1600f830a06b81be) (ReplayFast.packedGroup 3 0x4d18005005c43600140132e68005002c00a001400f003800200188260159346068822a00482660d24013001800220988360cf82ca20c87ea08a88b60a28932046829a0d483624de835d003c002001934606740070038016325801e24f81ee004800600882a607d4013000801e003893e8fb8f5600880163258012006a71a0d4401b007800e24f801632581ee000801e003893e8fb8f527d7801200a859e33d913604280260d6803e006402b000801e003893e8fb8f560058c9600a8002007800e24fa3ee3d6a08600180220a9801632580123e2818662c824e03b802600d402b))))) (ReplayFast.packedGroup 1 0xe00280020058012049a6c1000c002))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z482:=zl 9 0 [8,11,13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z736:=zu 14 0 [12,10,30] (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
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
  have Z1042:=m.sepC 20 (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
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
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1452:=zu 27 1 [25,31,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1648:=zl 31 0 [30,29,27,15,63] (by decide)
  have Z1649:=zl 31 0 [30,29,23,15,63] (by decide)
  have Z1650:=zl 31 0 [30,27,23,15,63] (by decide)
  have Z1651:=zl 31 0 [29,27,23,15,63] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1661:=zu 31 1 [30,15,63] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1670:=zu 31 1 [27,15,63] (by decide)
  have Z1671:=zu 31 1 [23,15,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z1999:=zu 38 0 [39,36,54] (by decide)
  have Z2002:=zu 38 0 [39,34,54] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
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
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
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
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2458:=zl 47 0 [46,45,43,63,15] (by decide)
  have Z2459:=zl 47 0 [46,45,39,63,15] (by decide)
  have Z2460:=zl 47 0 [46,43,39,63,15] (by decide)
  have Z2477:=zu 47 1 [45,63,15] (by decide)
  have Z2478:=zu 47 1 [43,39,63] (by decide)
  have Z2480:=zu 47 1 [43,63,15] (by decide)
  have Z2481:=zu 47 1 [39,63,15] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2643:=zu 51 0 [49,59,19] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2751:=zu 53 0 [49,61,37] (by decide)
  have Z2752:=zu 53 0 [49,61,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2804:=zu 54 0 [50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3061:=zu 59 0 [58,51,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3085:=zu 59 1 [58,63,27] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3091:=zu 59 1 [57,63,27] (by decide)
  have Z3096:=zu 59 1 [63,51,27] (by decide)
  have Z3097:=zu 59 1 [63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3307:=zu 63 1 [59,55,47] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3309:=zu 63 1 [59,47,31] (by decide)
  have Z3310:=zu 63 1 [55,47,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3323:=zb 0 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3560:=zb 24 4 (by decide)
  have Z3561:=zb 24 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3613:=m.conC 5 (by decide)
  have Z3614:=zb 31 0 (by decide)
  have Z3615:=zb 31 1 (by decide)
  have Z3616:=zb 31 2 (by decide)
  have Z3617:=zb 31 3 (by decide)
  have Z3618:=zb 31 4 (by decide)
  have Z3619:=zb 31 5 (by decide)
  have Z3620:=m.conC 11 (by decide)
  have Z3632:=zb 33 0 (by decide)
  have Z3633:=zb 33 1 (by decide)
  have Z3635:=zb 33 2 (by decide)
  have Z3637:=zb 33 3 (by decide)
  have Z3639:=zb 33 4 (by decide)
  have Z3641:=zb 33 5 (by decide)
  have Z3649:=zb 34 4 (by decide)
  have Z3652:=zb 35 0 (by decide)
  have Z3653:=zb 35 1 (by decide)
  intro h8 h16 h22 h62 h64 h70 h76 h78 h84 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u72 := (R u8 (m.sepC 7 (by decide)) 8)
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u23 := (R u87 (m.sepC 22 (by decide)) 87)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29215 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 62 0 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u87 Z1194 87),(zp true [14,31,47] [] 0 0 (by decide)),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2055,(zp false [6,20] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨(R u87 Z2823 87),(zp false [6,51,57] [] 0 0 (by decide)),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z244 u70 70),(R (R (zp true [19,62] [32] 0 1 (by decide)) u84 84) u127 127),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1419,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk107.1.2.2.1.2.2,(zp false [39,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3052,(zp false [17,20,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [37,62] [16] 1 0 (by decide)) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1636,(zp true [28,31,59] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3420,(zp false [23,27,51] [] 0 0 (by decide)),Z3420,Z3420⟩⟩,⟨⟨(R Z986 u84 84),(R (zp true [11,31,41] [] 0 0 (by decide)) u76 76),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R (zp true [35,41,62] [] 0 0 (by decide)) u127 127),Z1879,Z1879⟩,⟨Z2626,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z2626,Z2626⟩,(zb 37 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (zp true [11,28] [16] 1 0 (by decide)) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u8 Z1221 8),(R (zp true [14,38,62] [] 0 0 (by decide)) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2078,(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),Z2078,Z2078⟩,⟨(R Z2865 u64 64),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u8 Z357 8),(R (zp true [26,62] [32] 0 1 (by decide)) u127 127),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u90 Z1452 90),(zp true [26,28,31] [] 0 0 (by decide)),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3102,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3102,Z3102⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [55,59] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(zp true [28,38,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3495,(zp false [23,33,53] [] 0 0 (by decide)),Z3495,Z3495⟩⟩,⟨⟨Z1005,(R (R (zp true [11,37,62] [] 0 0 (by decide)) u76 76) u127 127),Z1005,Z1005⟩,⟨bk109.1.1.2.1.2,(zp true [37,47,55] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2675,(R (zp false [5,27,53] [] 0 0 (by decide)) u70 70),Z2675,Z2675⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R (zp true [11,62] [32] 0 1 (by decide)) u76 76) u127 127),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1336 90),(R (zp true [19,26,41] [] 0 0 (by decide)) u84 84),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2916,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2916,Z2916⟩⟩,⟨⟨Z455,(R (zp true [28,62] [16] 1 0 (by decide)) u127 127),Z455,Z455⟩,⟨(R Z1516 u94 94),(R (zp true [26,31,62] [] 0 0 (by decide)) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk45.1.2.1.2.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R Z3232 u64 64),(zp false [18,27,51] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z755,(R (R (zp true [11,14,62] [] 0 0 (by decide)) u76 76) u127 127),Z755,Z755⟩,⟨Z1774,(zp true [31,35,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.2.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3575,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3575,Z3575⟩⟩,⟨⟨(R u22 Z1101 22),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1972,(R (zp true [41,47,62] [] 0 0 (by decide)) u127 127),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [5,53,57] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 51 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z152 8),(R (zp true [14,62] [32] 0 1 (by decide)) u127 127),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1362,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R u90 Z2992 90),(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [35,38] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1588,(zp true [26,41,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u109 Z2328 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3319,(zp false [20,23,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,26,47] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk107.1.2.1.1.1,(zp true [31,41,55] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3633,(zp false [30,51,54] [] 0 0 (by decide)),Z3633,Z3633⟩⟩,⟨⟨(R u87 Z1175 87),(zp true [14,26,55] [] 0 0 (by decide)),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2018,(R (R (zp false [5,15] [46] 0 1 (by decide)) u16 16) u70 70),Z2018,Z2018⟩,⟨(R (R Z2784 u86 86) u126 126),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩,(zb 59 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 62 3 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u87 Z1198 87),(zp true [14,35,37] [] 0 0 (by decide)),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u8 Z2059 8),(zp false [6,54] [46] 0 1 (by decide)),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2840,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u8 Z305 8),(zp true [26,37] [32] 0 1 (by decide)),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1423,(R (zp true [19,38,59] [] 0 0 (by decide)) u84 84),Z1423,Z1423⟩,⟨bk107.1.2.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R Z3074 u64 64),(zp false [17,23,51] [] 0 0 (by decide)),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z618,(zp true [38,55] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R (R Z1651 u16 16) u64 64),(zp true [28,35,47] [] 0 0 (by decide)),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,27,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3436,(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),Z3436,Z3436⟩⟩,⟨⟨Z993,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u76 76) u127 127),Z993,Z993⟩,⟨Z1885,(zp true [35,55,59] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨Z2646,(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),Z2646,Z2646⟩,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (zp true [11,31] [32] 0 1 (by decide)) u76 76),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R Z1275 u26 26),(R (zp true [14,41,62] [] 0 0 (by decide)) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2086,(zp false [17,23] [46] 0 1 (by decide)),Z2086,Z2086⟩,⟨(R u128 Z2874 128),(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u8 Z365 8),(zp true [28,35] [32] 0 1 (by decide)),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1468,(zp true [26,28,41] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u62 bk45.2.2.2.1.1 62),(zp false [17,39,51] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.1 62),(R u62 bk45.2.2.2.1.1 62)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R (zp true [55,62] [32] 0 1 (by decide)) u127 127),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [28,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3503,(zp false [23,51,53] [] 0 0 (by decide)),Z3503,Z3503⟩⟩,⟨⟨Z1009,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u76 76) u127 127),Z1009,Z1009⟩,⟨Z1943,(R (zp true [37,55,62] [] 0 0 (by decide)) u127 127),Z1943,Z1943⟩,⟨(R Z2679 u84 84),(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),(R Z2679 u84 84),(R Z2679 u84 84)⟩,(zb 47 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zp true [14,28] [16] 1 0 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨(R u90 Z1343 90),(R (R (zp true [19,26,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2169,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2169,Z2169⟩,⟨Z2942,(R (zp false [15,27,53] [] 0 0 (by decide)) u16 16),Z2942,Z2942⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zp true [31,35] [32] 0 1 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u62 Z1523 62),(zp true [26,35,55] [] 0 0 (by decide)),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3237,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨Z776,(R (R (zp true [11,19,35] [] 0 0 (by decide)) u76 76) u84 84),Z776,Z776⟩,⟨Z1780,(zp true [31,37,38] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3585,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3585,Z3585⟩⟩,⟨⟨(R u22 Z1105 22),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1986,(zp true [47,55,59] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨Z2734,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2734,Z2734⟩,(zb 54 1 (by decide))⟩⟩,⟨⟨⟨(R u8 Z159 8),(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1385,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨bk43.1.2.2.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk43.1.1.1.2.1.2,(zp true [35,55] [16] 1 0 (by decide)),bk43.1.1.1.2.1.2,bk43.1.1.1.2.1.2⟩,⟨Z1601,(zp true [26,47,55] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u62 bk45.2.2.1.1.2.2 62),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.1.1.2.2 62),(R u62 bk45.2.2.1.1.2.2 62)⟩,⟨Z3326,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z929 90),(R (zp true [11,28,31] [] 0 0 (by decide)) u76 76),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1850,(zp true [31,55,59] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3641,(zp false [39,53,54] [] 0 0 (by decide)),Z3641,Z3641⟩⟩,⟨⟨(R u87 Z1179 87),(zp true [14,28,35] [] 0 0 (by decide)),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2028,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2028,Z2028⟩,⟨Z2790,(zp false [6,23,53] [] 0 0 (by decide)),Z2790,Z2790⟩,(zb 59 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [38] [16,32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨(R u22 Z1212 22),(zp true [14,35,55] [] 0 0 (by decide)),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u8 Z2064 8),(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2846,(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u87 Z342 87),(zp true [26,55] [16] 0 0 (by decide)),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1433,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1433,Z1433⟩,⟨Z2242,(R (zp false [3,5,17] [] 0 0 (by decide)) u70 70),Z2242,Z2242⟩,⟨(R u128 Z3079 128),(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨bk45.1.1.2.1.2.1,(zp true [41,55] [32] 0 1 (by decide)),bk45.1.1.2.1.2.1,bk45.1.1.2.1.2.1⟩,⟨(R u128 Z1661 128),(zp true [28,37,38] [] 0 0 (by decide)),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩,⟨⟨Z997,(R (zp true [11,35,47] [] 0 0 (by decide)) u76 76),Z997,Z997⟩,⟨Z1889,(zp true [37,38,47] [] 0 0 (by decide)),Z1889,Z1889⟩,⟨Z2650,(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),Z2650,Z2650⟩,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R (zp true [11,41] [32] 0 1 (by decide)) u76 76),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R u90 Z1283 90),(zp true [14,55,59] [] 0 0 (by decide)),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R Z2097 u72 72),(zp false [17,51] [46] 0 1 (by decide)),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u128 Z2880 128),(R (zp false [15,18,53] [] 0 0 (by decide)) u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(zp true [28,38] [32] 0 1 (by decide)),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1503,(R (zp true [26,28,62] [] 0 0 (by decide)) u127 127),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R (R Z3153 u126 126) u127 127),(zp false [17,53,57] [] 0 0 (by decide)),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1754,(zp true [28,47,59] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.1,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3521,(zp false [24,27,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩,⟨⟨(R u87 Z1083 87),(R (R (zp true [11,41,62] [] 0 0 (by decide)) u76 76) u127 127),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1956,(R (zp true [38,41,62] [] 0 0 (by decide)) u127 127),Z1956,Z1956⟩,⟨bk49.2.2.1.2.2.1,(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 47 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u90 Z1353 90),(R (zp true [19,28,38] [] 0 0 (by decide)) u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2178,(zp false [20,39] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨(R u62 Z2957 62),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(zp true [31,41] [32] 0 1 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1573,(zp true [26,37,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u128 Z3310 128),(zp false [20,23,24] [] 0 0 (by decide)),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u78 Z819 78),(R (R (zp true [11,19,59] [] 0 0 (by decide)) u76 76) u84 84),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨bk43.1.1.2.1.2.2,(zp true [31,37,59] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,17,18] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3614,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3614,Z3614⟩⟩,⟨⟨(R u22 Z1109 22),(R (zp true [14,19,59] [] 0 0 (by decide)) u84 84),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R Z1993 u70 70),(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u62 Z2751 62),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩,(zb 55 0 (by decide))⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1407,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.2.2,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.2.2,bk43.2.2.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [35,62] [16] 0 0 (by decide)) u127 127),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u87 Z1609 87),(R (zp true [26,55,62] [] 0 0 (by decide)) u127 127),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨bk109.2.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3393,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩,⟨⟨(R Z958 u23 23),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1859,(zp true [35,37,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,24] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 2 (by decide))⟩,⟨⟨(R u87 Z1183 87),(zp true [14,28,47] [] 0 0 (by decide)),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2047,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),Z2047,Z2047⟩,⟨Z2804,(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),Z2804,Z2804⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R (zp true [11,26] [16] 1 0 (by decide)) u76 76),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u22 Z1216 22),(zp true [14,37,41] [] 0 0 (by decide)),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u8 Z2068 8),(R (zp false [15,27] [46] 0 1 (by decide)) u16 16),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2853,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u87 Z346 87),(zp true [26,59] [16] 0 0 (by decide)),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1439 u26 26),(R (R (zp true [19,47,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨bk43.2.1.2.1.1,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u128 Z3090 128),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [47,55] [32] 0 1 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u128 Z1671 128),(zp true [28,37,59] [] 0 0 (by decide)),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u128 Z2478 128),(zp false [3,33,39] [] 0 0 (by decide)),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3467,(zp false [23,30,54] [] 0 0 (by decide)),Z3467,Z3467⟩⟩,⟨⟨Z1001,(R (zp true [11,37,41] [] 0 0 (by decide)) u76 76),Z1001,Z1001⟩,⟨bk45.1.2.1.1.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2662,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z2662,Z2662⟩,(zb 42 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(R (zp true [11,59] [32] 0 1 (by decide)) u76 76),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1292,(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),Z1292,Z1292⟩,⟨(R Z2101 u72 72),(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u128 Z2884 128),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u94 94),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [28,55] [16] 1 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1510,(zp true [26,31,41] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk45.1.2.2.1.1,(R (zp false [3,15,27] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨(R (R u62 Z3180 62) u64 64),(zp false [18,23,51] [] 0 0 (by decide)),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1769,(R (zp true [28,59,62] [] 0 0 (by decide)) u127 127),Z1769,Z1769⟩,⟨bk113.1.2.1.1.1,(R (zp false [5,9,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3557,(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u22 Z1097 22),(R (zp true [11,55,59] [] 0 0 (by decide)) u76 76),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1966,(R (zp true [38,55,62] [] 0 0 (by decide)) u127 127),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,39,51] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [14,47] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2203,(zp false [20,54] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u90 Z2982 90),(R (zp false [15,30,53] [] 0 0 (by decide)) u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(zp true [31,55] [32] 0 1 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1579,(zp true [26,38,41] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R u128 (R (R Z3314 u126 126) u127 127) 128),(zp false [20,23,33] [] 0 0 (by decide)),(R u128 (R (R Z3314 u126 126) u127 127) 128),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,26,35] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.1.2,(zp true [31,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3618,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3618,Z3618⟩⟩,⟨⟨(R u22 Z1113 22),(zp true [14,26,35] [] 0 0 (by decide)),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1999,(zp false [3,20] [40] 1 0 (by decide)),Z1999,Z1999⟩,⟨Z2772,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2772,Z2772⟩,(zb 55 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.2.1.1,(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1411,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u84 84) u127 127),Z1411,Z1411⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,20,23] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z573,(zp true [37,41] [32] 0 1 (by decide)),Z573,Z573⟩,⟨(R Z1621 u127 127),(zp true [28,31,38] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,23,53] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3412,(zp false [20,51,53] [] 0 0 (by decide)),Z3412,Z3412⟩⟩,⟨⟨(R u87 Z979 87),(R (R (zp true [11,28,62] [] 0 0 (by decide)) u76 76) u127 127),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1867,(zp true [35,38,55] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 0 (by decide))⟩,⟨⟨(R u87 Z1187 87),(zp true [14,31,35] [] 0 0 (by decide)),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),Z2051,Z2051⟩,⟨Z2816,(zp false [6,39,53] [] 0 0 (by decide)),Z2816,Z2816⟩,(zb 61 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(m.conC 6 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u87 Z1195 87),(zp true [14,31,55] [] 0 0 (by decide)),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u8 Z2056 8),(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u87 Z2829 87),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),(zp true [26,28] [32] 0 1 (by decide)),(R u22 (R u8 Z263 8) 22),(R u22 (R u8 Z263 8) 22)⟩,⟨Z1420,(R (R (zp true [19,37,62] [] 0 0 (by decide)) u84 84) u127 127),Z1420,Z1420⟩,⟨bk107.1.2.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3061,(zp false [17,23,27] [] 0 0 (by decide)),Z3061,Z3061⟩⟩,⟨⟨Z589,(R (zp true [37,62] [32] 0 1 (by decide)) u127 127),Z589,Z589⟩,⟨(R (R Z1648 u16 16) u64 64),(R (zp true [28,31,62] [] 0 0 (by decide)) u127 127),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,27,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3432,(zp false [23,27,53] [] 0 0 (by decide)),Z3432,Z3432⟩⟩,⟨⟨Z990,(R (zp true [11,31,47] [] 0 0 (by decide)) u76 76),Z990,Z990⟩,⟨Z1880,(zp true [35,47,55] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨Z2628,(R (zp false [5,23,24] [] 0 0 (by decide)) u70 70),Z2628,Z2628⟩,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨Z35,(R (zp true [11,28] [32] 0 0 (by decide)) u76 76),Z35,Z35⟩,⟨(R u87 Z1236 87),(zp true [14,41,47] [] 0 0 (by decide)),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2080,(zp false [17,18] [46] 0 1 (by decide)),Z2080,Z2080⟩,⟨(R Z2866 u64 64),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u8 Z359 8),(zp true [28,31] [32] 0 1 (by decide)),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R Z1464 u76 76) u84 84),(zp true [26,28,35] [] 0 0 (by decide)),(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,6,17] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3105,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [55,62] [16] 0 0 (by decide)) u127 127),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [28,38,59] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3496,(zp false [23,39,51] [] 0 0 (by decide)),Z3496,Z3496⟩⟩,⟨⟨Z1006,(R (zp true [11,38,47] [] 0 0 (by decide)) u76 76),Z1006,Z1006⟩,⟨bk109.1.1.2.2.2.2,(zp true [37,47,59] [] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R Z2676 u84 84),(R (zp false [5,27,57] [] 0 0 (by decide)) u70 70),(R Z2676 u84 84),(R Z2676 u84 84)⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u90 Z1337 90),(R (zp true [19,26,47] [] 0 0 (by decide)) u84 84),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z459,(R (zp true [28,62] [32] 0 0 (by decide)) u127 127),Z459,Z459⟩,⟨(R Z1517 u94 94),(zp true [26,35,37] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3234 u64 64),(zp false [18,27,53] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z772,(R (R (zp true [11,19,26] [] 0 0 (by decide)) u76 76) u84 84),Z772,Z772⟩,⟨Z1775,(zp true [31,35,55] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨bk113.1.1.1.1.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3578,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3578,Z3578⟩⟩,⟨⟨(R u22 Z1102 22),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1975,(zp true [41,55,59] [] 0 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨(R u8 Z154 8),(R (zp true [19,26] [16] 0 0 (by decide)) u84 84),(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1365,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨bk43.2.1.1.1.1,(zp false [23,39] [46] 0 1 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨(R Z2993 u126 126),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zp true [35,41] [32] 0 1 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1591,(zp true [26,41,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2329,(zp false [3,18,51] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3321,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3321,Z3321⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [11,26,55] [] 0 0 (by decide)) u76 76),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1837,(R (zp true [31,41,62] [] 0 0 (by decide)) u127 127),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [5,17,54] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3635,(zp false [30,53,54] [] 0 0 (by decide)),Z3635,Z3635⟩⟩,⟨⟨(R u87 Z1176 87),(zp true [14,26,59] [] 0 0 (by decide)),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2020,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),Z2020,Z2020⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [6,20,53] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩,(zb 59 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 62 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u87 Z1199 87),(zp true [14,35,38] [] 0 0 (by decide)),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2060,(zp false [9,20] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨Z2841,(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u8 Z309 8),(zp true [26,38] [32] 0 1 (by decide)),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1430,(R (R (zp true [19,38,62] [] 0 0 (by decide)) u84 84) u127 127),Z1430,Z1430⟩,⟨bk107.1.2.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R Z3075 u64 64),(zp false [17,23,53] [] 0 0 (by decide)),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [38,59] [32] 0 1 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1657,(zp true [28,35,55] [] 0 0 (by decide)),Z1657,Z1657⟩,⟨Z2435,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),Z2435,Z2435⟩,⟨Z3437,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3437,Z3437⟩⟩,⟨⟨Z994,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z994,Z994⟩,⟨Z1886,(R (zp true [35,55,62] [] 0 0 (by decide)) u127 127),Z1886,Z1886⟩,⟨Z2647,(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),Z2647,Z2647⟩,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [11,35] [32] 0 1 (by decide)) u76 76),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R Z1276 u26 26),(zp true [14,47,55] [] 0 0 (by decide)),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2087,(zp false [17,27] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨(R u128 Z2875 128),(R (zp false [15,18,27] [] 0 0 (by decide)) u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u8 Z366 8),(zp true [28,37] [32] 0 1 (by decide)),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1471,(zp true [26,28,47] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,6,53] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [17,39,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),(R (zp true [59,62] [32] 0 1 (by decide)) u127 127),(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1731,(zp true [28,41,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.1,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3505,(zp false [23,51,54] [] 0 0 (by decide)),Z3505,Z3505⟩⟩,⟨⟨Z1042,(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),Z1042,Z1042⟩,⟨Z1946,(R (zp true [37,59,62] [] 0 0 (by decide)) u127 127),Z1946,Z1946⟩,⟨(R Z2680 u84 84),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩,(zb 47 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u90 Z1347 90),(R (zp true [19,28,31] [] 0 0 (by decide)) u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2175,(zp false [20,30] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2946,(R (zp false [15,27,57] [] 0 0 (by decide)) u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(zp true [31,37] [32] 0 1 (by decide)),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u62 (R u22 Z1528 22) 62),(zp true [26,35,59] [] 0 0 (by decide)),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨bk109.1.2.2.2.1,(zp false [3,17,20] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u128 Z3307 128),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨(R u78 Z806 78),(R (R (zp true [11,19,37] [] 0 0 (by decide)) u76 76) u84 84),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1781,(zp true [31,37,41] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3586,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3586,Z3586⟩⟩,⟨⟨(R u22 Z1106 22),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1990,(R (zp true [47,55,62] [] 0 0 (by decide)) u127 127),Z1990,Z1990⟩,⟨(R u62 Z2748 62),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R u62 Z2748 62),(R u62 Z2748 62)⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1386,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u127 127),Z1386,Z1386⟩,⟨bk43.2.1.1.1.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨bk43.2.2.2.1.2.2,(zp false [17,18,20] [] 0 0 (by decide)),bk43.2.2.2.1.2.2,bk43.2.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [35,55] [32] 0 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u87 Z1603 87),(zp true [26,47,59] [] 0 0 (by decide)),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨bk45.2.1.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3327,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1853,(R (zp true [31,55,62] [] 0 0 (by decide)) u127 127),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3649,(zp false [51,53,54] [] 0 0 (by decide)),Z3649,Z3649⟩⟩,⟨⟨(R u87 Z1180 87),(zp true [14,28,37] [] 0 0 (by decide)),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2043,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),Z2043,Z2043⟩,⟨Z2793,(R (zp false [6,27,29] [] 0 0 (by decide)) u94 94),Z2793,Z2793⟩,(zb 59 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R u22 (R u8 Z1213 8) 22),(zp true [14,35,59] [] 0 0 (by decide)),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨(R u8 Z2065 8),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2847,(R (zp false [9,29,39] [] 0 0 (by decide)) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u87 Z343 87),(zp true [26,55] [16] 1 0 (by decide)),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1434 u26 26),(R (R (zp true [19,41,62] [] 0 0 (by decide)) u84 84) u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨bk43.2.1.2.1.2.2,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u128 Z3083 128),(zp false [17,27,39] [] 0 0 (by decide)),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [41,59] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1668,(zp true [28,37,41] [] 0 0 (by decide)),Z1668,Z1668⟩,⟨(R (R Z2459 u16 16) u64 64),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3463,(zp false [23,30,33] [] 0 0 (by decide)),Z3463,Z3463⟩⟩,⟨⟨Z998,(R (zp true [11,35,59] [] 0 0 (by decide)) u76 76),Z998,Z998⟩,⟨Z1890,(zp true [37,38,55] [] 0 0 (by decide)),Z1890,Z1890⟩,⟨Z2651,(R (zp false [5,23,54] [] 0 0 (by decide)) u70 70),Z2651,Z2651⟩,(zb 41 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R u90 Z1284 90),(R (zp true [14,55,62] [] 0 0 (by decide)) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2098 u72 72),(zp false [17,53] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u128 Z2881 128),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(zp true [28,41] [16] 0 0 (by decide)),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨Z1506,(zp true [26,31,35] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk45.1.2.2.2.1,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u62 Z3176 62),(zp false [18,23,27] [] 0 0 (by decide)),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨Z724,(R (zp true [11,14,31] [] 0 0 (by decide)) u76 76),Z724,Z724⟩,⟨Z1755,(R (zp true [28,47,62] [] 0 0 (by decide)) u127 127),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3531,(R (zp false [27,29,30] [] 0 0 (by decide)) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u87 Z1084 87),(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1962,(zp true [38,47,55] [] 0 0 (by decide)),Z1962,Z1962⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2200,(zp false [20,51] [40] 1 0 (by decide)),Z2200,Z2200⟩,⟨(R u62 Z2958 62),(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u94 94),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [31,47] [16] 1 0 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1575,(zp true [26,37,55] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.1.2,(zp false [3,17,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),(zp false [20,23,27] [] 0 0 (by decide)),(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R (R (R (zp true [11,19,62] [] 0 0 (by decide)) u76 76) u84 84) u127 127),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [31,37,62] [] 0 0 (by decide)) u127 127),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3615,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3615,Z3615⟩⟩,⟨⟨(R u22 Z1110 22),(R (R (zp true [14,19,62] [] 0 0 (by decide)) u84 84) u127 127),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1994 u70 70),(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u62 (R u22 Z2752 22) 62),(zp false [6,17,18] [] 0 0 (by decide)),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩,(zb 55 1 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1408,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1408,Z1408⟩,⟨(R u43 Z2225 43),(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,18,39] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [35,62] [32] 0 1 (by decide)) u127 127),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1610,(R (zp true [26,59,62] [] 0 0 (by decide)) u127 127),Z1610,Z1610⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,23,33] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3395,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R Z959 u23 23),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1861,(R (zp true [35,37,62] [] 0 0 (by decide)) u127 127),Z1861,Z1861⟩,⟨bk49.2.1.2.1.1,(R (zp false [5,20,27] [] 0 0 (by decide)) u70 70),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,(zb 35 3 (by decide))⟩,⟨⟨(R u87 Z1184 87),(zp true [14,28,55] [] 0 0 (by decide)),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2048,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),Z2048,Z2048⟩,⟨(R Z2809 u23 23),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2809 u23 23),(R Z2809 u23 23)⟩,(zb 61 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(R (zp true [11,26] [32] 0 0 (by decide)) u76 76),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u22 (R u8 Z1217 8) 22),(zp true [14,37,47] [] 0 0 (by decide)),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2069 8),(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u94 94),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2856,(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),Z2856,Z2856⟩⟩,⟨⟨(R Z348 u72 72),(zp true [26,59] [32] 0 0 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1440 90),(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u128 Z3091 128),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [47,59] [32] 0 1 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1672 u94 94),(R (zp true [28,37,62] [] 0 0 (by decide)) u127 127),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u128 Z2480 128),(zp false [3,39,51] [] 0 0 (by decide)),(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3488,(zp false [23,30,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩,⟨⟨Z1002,(R (zp true [11,37,47] [] 0 0 (by decide)) u76 76),Z1002,Z1002⟩,⟨Z1913,(zp true [37,41,55] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨Z2665,(R (zp false [5,27,33] [] 0 0 (by decide)) u70 70),Z2665,Z2665⟩,(zb 42 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R (R (zp true [11,62] [16] 0 0 (by decide)) u76 76) u127 127),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1293,(R (zp true [19,26,35] [] 0 0 (by decide)) u84 84),Z1293,Z1293⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,51] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u128 Z2886 128),(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [28,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1513 u94 94),(zp true [26,31,47] [] 0 0 (by decide)),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨(R (R u62 Z3181 62) u64 64),(zp false [18,23,53] [] 0 0 (by decide)),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1770,(zp true [31,35,37] [] 0 0 (by decide)),Z1770,Z1770⟩,⟨bk113.1.1.2.2.2.2,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3560,(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z3560,Z3560⟩⟩,⟨⟨(R u22 Z1098 22),(R (R (zp true [11,55,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1967,(R (zp true [38,59,62] [] 0 0 (by decide)) u127 127),Z1967,Z1967⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,39,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 48 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zp true [14,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2204,(zp false [20,57] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2986,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u90 Z505 90),(zp true [31,59] [32] 0 1 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1582,(zp true [26,38,55] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u128 (R Z3316 u126 126) 128),(zp false [20,23,39] [] 0 0 (by decide)),(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [11,26,37] [] 0 0 (by decide)) u76 76),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.1.1,(zp true [31,38,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,30] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3619,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3619,Z3619⟩⟩,⟨⟨(R u22 Z1114 22),(zp true [14,26,38] [] 0 0 (by decide)),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2002,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z2002,Z2002⟩,⟨(R Z2781 u126 126),(zp false [6,17,51] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩,(zb 55 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.2.2.2,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1412,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk107.2.1.1.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z579,(zp true [37,47] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1625,(zp true [28,31,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,23,54] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3413,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u87 Z980 87),(R (zp true [11,31,35] [] 0 0 (by decide)) u76 76),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1869,(zp true [35,38,59] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,20,39] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,(zb 37 1 (by decide))⟩,⟨⟨(R u87 Z1188 87),(zp true [14,31,37] [] 0 0 (by decide)),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2052,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),Z2052,Z2052⟩,⟨(R u87 Z2817 87),(zp false [6,39,54] [] 0 0 (by decide)),(R u87 Z2817 87),(R u87 Z2817 87)⟩,(zb 61 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 62 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1196 87),(zp true [14,31,59] [] 0 0 (by decide)),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2057,(zp false [6,39] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨(R u87 Z2832 87),(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z300,(zp true [26,31] [32] 0 1 (by decide)),Z300,Z300⟩,⟨Z1421,(R (zp true [19,38,47] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨bk107.2.1.1.2.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3067,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z590 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(zp true [28,35,38] [] 0 0 (by decide)),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,27,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3433,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z991,(R (zp true [11,31,55] [] 0 0 (by decide)) u76 76),Z991,Z991⟩,⟨Z1882,(zp true [35,47,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2643,(R (zp false [5,23,27] [] 0 0 (by decide)) u70 70),Z2643,Z2643⟩,(zb 38 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(zp true [14,41,55] [] 0 0 (by decide)),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨Z2081,(zp false [17,20] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨(R u128 Z2868 128),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u8 Z360 8),(zp true [28,35] [16] 0 0 (by decide)),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1466,(zp true [26,28,37] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk43.2.2.1.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R u62 bk45.2.2.2.2.1.1 62),(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.2.2.2.1.1 62),(R u62 bk45.2.2.2.2.1.1 62)⟩⟩,⟨⟨(R u78 Z698 78),(R (zp true [55,62] [16] 1 0 (by decide)) u127 127),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [28,38,62] [] 0 0 (by decide)) u127 127),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3498,(zp false [23,39,53] [] 0 0 (by decide)),Z3498,Z3498⟩⟩,⟨⟨Z1007,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1007,Z1007⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [37,47,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R Z2677 u84 84),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R Z2677 u84 84),(R Z2677 u84 84)⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [14,26] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u90 Z1341 90),(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,27] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z463,(R (zp true [28,62] [32] 0 1 (by decide)) u127 127),Z463,Z463⟩,⟨Z1518,(zp true [26,35,41] [] 0 0 (by decide)),Z1518,Z1518⟩,⟨(R u45 Z2312 45),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z773,(R (R (zp true [11,19,28] [] 0 0 (by decide)) u76 76) u84 84),Z773,Z773⟩,⟨Z1778,(zp true [31,35,59] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u70 70) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3581,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3581,Z3581⟩⟩,⟨⟨(R u22 Z1103 22),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1981,(R (zp true [41,55,62] [] 0 0 (by decide)) u127 127),Z1981,Z1981⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨Z156,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),Z156,Z156⟩,⟨Z1371,(R (zp true [19,31,47] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2999,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,47] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1599,(zp true [26,41,59] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨bk45.2.2.1.1.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3323,(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),Z3323,Z3323⟩⟩,⟨⟨Z883,(R (zp true [11,26,59] [] 0 0 (by decide)) u76 76),Z883,Z883⟩,⟨Z1840,(zp true [31,47,59] [] 0 0 (by decide)),Z1840,Z1840⟩,⟨bk113.1.2.2.2.1,(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3637,(zp false [39,51,53] [] 0 0 (by decide)),Z3637,Z3637⟩⟩,⟨⟨(R u87 Z1177 87),(R (zp true [14,26,62] [] 0 0 (by decide)) u127 127),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2021,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),Z2021,Z2021⟩,⟨(R (R Z2786 u86 86) u126 126),(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩,(zb 59 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 62 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R u87 Z1200 87),(zp true [14,35,41] [] 0 0 (by decide)),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u8 Z2062 8),(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2843,(zp false [9,23,30] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u87 Z340 87),(zp true [26,41] [32] 0 1 (by decide)),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1431,(R (zp true [19,41,47] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,5,6] [] 0 0 (by decide)) u70 70),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3077 u64 64),(zp false [17,23,54] [] 0 0 (by decide)),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (zp true [38,62] [32] 0 1 (by decide)) u127 127),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u128 Z1658 128),(zp true [28,35,59] [] 0 0 (by decide)),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R Z2456 u64 64),(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3439,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z995,(R (zp true [11,35,38] [] 0 0 (by decide)) u76 76),Z995,Z995⟩,⟨Z1887,(R (zp true [35,59,62] [] 0 0 (by decide)) u127 127),Z1887,Z1887⟩,⟨Z2648,(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),Z2648,Z2648⟩,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [11,37] [32] 0 1 (by decide)) u76 76),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R Z1279 u26 26),(zp true [14,47,59] [] 0 0 (by decide)),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2089,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z2089,Z2089⟩,⟨(R u128 Z2877 128),(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u8 Z369 8),(zp true [28,38] [16] 0 0 (by decide)),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1477,(zp true [26,28,55] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,6,57] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R (zp true [11,14,19] [] 0 0 (by decide)) u76 76) u84 84),(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1742,(R (zp true [28,41,62] [] 0 0 (by decide)) u127 127),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,6,39] [] 0 0 (by decide)) u70 70),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3506,(zp false [23,53,54] [] 0 0 (by decide)),Z3506,Z3506⟩⟩,⟨⟨(R Z1068 u23 23),(R (zp true [11,41,55] [] 0 0 (by decide)) u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1949,(zp true [38,41,47] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨bk49.2.2.1.1.2.2,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 47 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u90 Z1348 90),(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2176,(zp false [20,33] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2949,(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zp true [31,38] [16] 1 0 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R (zp true [26,35,62] [] 0 0 (by decide)) u127 127),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,23] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u128 Z3308 128),(zp false [18,39,51] [] 0 0 (by decide)),(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨(R u78 Z807 78),(R (R (zp true [11,19,41] [] 0 0 (by decide)) u76 76) u84 84),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1782,(zp true [31,37,47] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3589,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u22 Z1107 22),(R (zp true [14,19,47] [] 0 0 (by decide)) u84 84),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R Z1991 u70 70),(R (zp true [47,59,62] [] 0 0 (by decide)) u127 127),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u62 (R u22 Z2749 22) 62),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨Z161,(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),Z161,Z161⟩,⟨Z1394,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1394,Z1394⟩,⟨bk43.1.2.1.2.2.2,(zp false [27,53] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,18,23] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [35,55] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1604,(R (zp true [26,47,62] [] 0 0 (by decide)) u127 127),Z1604,Z1604⟩,⟨(R u62 bk45.2.1.2.2.2.1 62),(zp false [3,23,27] [] 0 0 (by decide)),(R u62 bk45.2.1.2.2.2.1 62),(R u62 bk45.2.1.2.2.2.1 62)⟩,⟨Z3339,(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩,⟨⟨Z936,(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),Z936,Z936⟩,⟨Z1856,(zp true [35,37,47] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,18,53] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3652,(zp false [51,53,57] [] 0 0 (by decide)),Z3652,Z3652⟩⟩,⟨⟨(R u87 Z1181 87),(zp true [14,28,38] [] 0 0 (by decide)),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2044,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),Z2044,Z2044⟩,⟨Z2795,(zp false [6,27,53] [] 0 0 (by decide)),Z2795,Z2795⟩,(zb 59 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (R (zp true [11,19] [32] 0 1 (by decide)) u76 76) u84 84),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R u22 Z1214 22),(R (zp true [14,35,62] [] 0 0 (by decide)) u127 127),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2066,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2066,Z2066⟩,⟨Z2850,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),Z2850,Z2850⟩⟩,⟨⟨Z344,(zp true [26,55] [32] 0 0 (by decide)),Z344,Z344⟩,⟨(R Z1435 u26 26),(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk43.2.1.2.1.2.1,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u128 Z3085 128),(zp false [17,27,51] [] 0 0 (by decide)),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [41,62] [32] 0 1 (by decide)) u127 127),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u128 Z1669 128),(zp true [28,37,47] [] 0 0 (by decide)),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3464,(zp false [23,30,51] [] 0 0 (by decide)),Z3464,Z3464⟩⟩,⟨⟨Z999,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u76 76) u127 127),Z999,Z999⟩,⟨bk45.1.1.2.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2652,(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),Z2652,Z2652⟩,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zp true [11,55] [16] 1 0 (by decide)) u76 76),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u90 Z1286 90),(R (zp true [14,59,62] [] 0 0 (by decide)) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2099 u72 72),(zp false [17,57] [40] 1 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2882,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(zp true [28,41] [32] 0 1 (by decide)),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1507,(zp true [26,31,37] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk45.2.1.1.1.1,(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u62 Z3177 62),(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),(R u62 Z3177 62),(R u62 Z3177 62)⟩⟩,⟨⟨Z736,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z736,Z736⟩,⟨Z1756,(zp true [28,55,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3553,(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R Z1093 u86 86),(R (zp true [11,47,59] [] 0 0 (by decide)) u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1964,(R (zp true [38,47,62] [] 0 0 (by decide)) u127 127),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,33,39] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 47 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [14,38] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [19,28,47] [] 0 0 (by decide)) u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2201,(zp false [20,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨(R u62 Z2963 62),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u94 94),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zp true [31,47] [32] 0 1 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1576,(zp true [26,37,59] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u128 (R (R Z3312 u126 126) u127 127) 128),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),(R u128 (R (R Z3312 u126 126) u127 127) 128),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,26,28] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1807,(zp true [31,38,41] [] 0 0 (by decide)),Z1807,Z1807⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3616,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3616,Z3616⟩⟩,⟨⟨(R u22 Z1111 22),(zp true [14,26,28] [] 0 0 (by decide)),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1995 u70 70),(zp false [3,17] [46] 0 1 (by decide)),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u62 (R u22 Z2754 22) 62),(zp false [6,17,20] [] 0 0 (by decide)),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩,(zb 55 3 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1409,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,18,51] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u87 Z1612 87),(zp true [28,31,35] [] 0 0 (by decide)),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,23,39] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3397,(zp false [20,30,53] [] 0 0 (by decide)),Z3397,Z3397⟩⟩,⟨⟨Z960,(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),Z960,Z960⟩,⟨Z1862,(zp true [35,38,41] [] 0 0 (by decide)),Z1862,Z1862⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 36 2 (by decide))⟩,⟨⟨(R u87 Z1185 87),(zp true [14,28,59] [] 0 0 (by decide)),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),Z2049,Z2049⟩,⟨(R Z2810 u23 23),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩,(zb 61 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(R (zp true [11,26] [32] 0 1 (by decide)) u76 76),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u8 Z1218 8),(zp true [14,37,59] [] 0 0 (by decide)),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2076,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z2076,Z2076⟩,⟨Z2859,(R (zp false [15,17,27] [] 0 0 (by decide)) u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u8 Z354 8),(zp true [26,59] [32] 0 1 (by decide)),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u90 Z1443 90),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u127 127),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [3,5,53] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨(R u128 Z3096 128),(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [47,62] [16] 1 0 (by decide)) u127 127),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1678,(zp true [28,38,41] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨(R u128 Z2481 128),(zp false [3,39,53] [] 0 0 (by decide)),(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3489,(zp false [23,33,39] [] 0 0 (by decide)),Z3489,Z3489⟩⟩,⟨⟨Z1003,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1003,Z1003⟩,⟨bk109.1.1.2.1.1,(zp true [37,41,59] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2668,(R (zp false [5,27,39] [] 0 0 (by decide)) u70 70),Z2668,Z2668⟩,(zb 42 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (R (zp true [11,62] [16] 1 0 (by decide)) u76 76) u127 127),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1306,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1306,Z1306⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [18,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z2889,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z2889,Z2889⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [28,59] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1514 u94 94),(zp true [26,31,55] [] 0 0 (by decide)),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨(R (R u62 Z3182 62) u64 64),(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1771,(zp true [31,35,38] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.1.2.2.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3561,(zp false [27,30,53] [] 0 0 (by decide)),Z3561,Z3561⟩⟩,⟨⟨(R u22 Z1099 22),(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1968,(zp true [41,47,55] [] 0 0 (by decide)),Z1968,Z1968⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,51,53] [] 0 0 (by decide)) u70 70),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨Z141,(zp true [14,59] [32] 0 1 (by decide)),Z141,Z141⟩,⟨Z1360,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨Z2205,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2205,Z2205⟩,⟨(R u90 Z2987 90),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z512,(R (zp true [31,62] [32] 0 1 (by decide)) u127 127),Z512,Z512⟩,⟨Z1584,(zp true [26,38,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,27] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3317,(zp false [20,23,51] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,26,38] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [31,38,62] [] 0 0 (by decide)) u127 127),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3620,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3620,Z3620⟩⟩,⟨⟨(R u22 Z1115 22),(zp true [14,26,41] [] 0 0 (by decide)),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2006,(zp false [3,51] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [6,17,53] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩,(zb 56 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.2.2.2,(R (zp true [19,59] [32] 0 1 (by decide)) u84 84),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1413,(R (zp true [19,37,47] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨bk107.1.2.2.2.1.1,(zp false [30,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,20,39] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z586 u16 16),(zp true [37,55] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1626,(zp true [28,31,47] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,23,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3417,(zp false [23,24,53] [] 0 0 (by decide)),Z3417,Z3417⟩⟩,⟨⟨(R u87 Z981 87),(R (zp true [11,31,37] [] 0 0 (by decide)) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1875,(R (zp true [35,38,62] [] 0 0 (by decide)) u127 127),Z1875,Z1875⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 37 2 (by decide))⟩,⟨⟨(R u87 Z1190 87),(zp true [14,31,38] [] 0 0 (by decide)),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u8 Z2053 8),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2819,(zp false [6,39,57] [] 0 0 (by decide)),Z2819,Z2819⟩,(zb 61 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 62 2 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u87 Z1197 87),(R (zp true [14,31,62] [] 0 0 (by decide)) u127 127),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u8 Z2058 8),(zp false [6,53] [40] 1 0 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R Z2834 u127 127),(zp false [9,20,23] [] 0 0 (by decide)),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u8 Z302 8),(zp true [26,35] [32] 0 1 (by decide)),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1422,(R (zp true [19,38,55] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk107.2.1.1.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R Z3073 u64 64),(zp false [17,23,39] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [38,47] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(zp true [28,35,41] [] 0 0 (by decide)),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,27,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3434,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3434,Z3434⟩⟩,⟨⟨Z992,(R (zp true [11,31,59] [] 0 0 (by decide)) u76 76),Z992,Z992⟩,⟨Z1884,(R (zp true [35,47,62] [] 0 0 (by decide)) u127 127),Z1884,Z1884⟩,⟨Z2645,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z2645,Z2645⟩,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(R (zp true [11,31] [16] 1 0 (by decide)) u76 76),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1254,(zp true [14,41,59] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2083,(zp false [17,23] [40] 1 0 (by decide)),Z2083,Z2083⟩,⟨(R u128 Z2871 128),(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u8 Z363 8),(zp true [28,35] [32] 0 0 (by decide)),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1467,(zp true [26,28,38] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,6,23] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u62 bk45.2.2.2.1.2.1 62),(zp false [17,30,53] [] 0 0 (by decide)),(R u62 bk45.2.2.2.1.2.1 62),(R u62 bk45.2.2.2.1.2.1 62)⟩⟩,⟨⟨(R u78 Z710 78),(R (zp true [55,62] [32] 0 0 (by decide)) u127 127),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [28,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u49 Z2505 49),(R (zp false [5,6,17] [] 0 0 (by decide)) u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3500,(zp false [23,39,54] [] 0 0 (by decide)),Z3500,Z3500⟩⟩,⟨⟨Z1008,(R (zp true [11,38,59] [] 0 0 (by decide)) u76 76),Z1008,Z1008⟩,⟨Z1939,(zp true [37,55,59] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨(R Z2678 u84 84),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),(R Z2678 u84 84),(R Z2678 u84 84)⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u90 Z1342 90),(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2155,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [15,27,51] [] 0 0 (by decide)) u16 16),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z474,(zp true [31,35] [16] 1 0 (by decide)),Z474,Z474⟩,⟨(R u22 Z1521 22),(zp true [26,35,47] [] 0 0 (by decide)),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z774,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u76 76) u84 84),Z774,Z774⟩,⟨Z1779,(R (zp true [31,35,62] [] 0 0 (by decide)) u127 127),Z1779,Z1779⟩,⟨Z2522,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u70 70),Z2522,Z2522⟩,⟨Z3582,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3582,Z3582⟩⟩,⟨⟨(R u22 Z1104 22),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1983,(R (zp true [41,59,62] [] 0 0 (by decide)) u127 127),Z1983,Z1983⟩,⟨Z2731,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u94 94),Z2731,Z2731⟩,(zb 54 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z158 8),(R (zp true [19,26] [32] 0 0 (by decide)) u84 84),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1383,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1383,Z1383⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk43.1.1.2.1.1,(zp true [35,55] [16] 0 0 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨(R u87 Z1600 87),(R (zp true [26,41,62] [] 0 0 (by decide)) u127 127),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨bk45.2.2.1.1.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3325,(zp false [20,27,53] [] 0 0 (by decide)),Z3325,Z3325⟩⟩,⟨⟨(R Z907 u26 26),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1849,(R (zp true [31,47,62] [] 0 0 (by decide)) u127 127),Z1849,Z1849⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,18,23] [] 0 0 (by decide)) u70 70),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3639,(zp false [39,51,54] [] 0 0 (by decide)),Z3639,Z3639⟩⟩,⟨⟨(R u87 Z1178 87),(zp true [14,28,31] [] 0 0 (by decide)),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2022,(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),Z2022,Z2022⟩,⟨Z2787,(zp false [6,23,39] [] 0 0 (by decide)),Z2787,Z2787⟩,(m.conC 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zp true [31] [16,32] 0 1 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1201,(zp true [14,35,47] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨Z2063,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2063,Z2063⟩,⟨Z2844,(zp false [9,23,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z341,(zp true [26,47] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1432,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨(R u107 Z2241 107),(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u70 70),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3078 u64 64),(zp false [17,23,57] [] 0 0 (by decide)),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [41,47] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u128 Z1660 128),(R (zp true [28,35,62] [] 0 0 (by decide)) u127 127),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R Z2457 u16 16),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),Z3460,Z3460⟩⟩,⟨⟨Z996,(R (zp true [11,35,41] [] 0 0 (by decide)) u76 76),Z996,Z996⟩,⟨Z1888,(zp true [37,38,41] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨Z2649,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z2649,Z2649⟩,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u76 76),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u90 Z1281 90),(R (zp true [14,47,62] [] 0 0 (by decide)) u127 127),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2092,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z2092,Z2092⟩,⟨Z2879,(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u8 Z372 8),(zp true [28,38] [32] 0 0 (by decide)),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1489,(zp true [26,28,59] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨bk109.2.2.1.2.1,(zp false [17,53,54] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(R (zp true [11,14,26] [] 0 0 (by decide)) u76 76),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1746,(zp true [28,47,55] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [5,6,53] [] 0 0 (by decide)) u70 70),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3517,(zp false [23,53,57] [] 0 0 (by decide)),Z3517,Z3517⟩⟩,⟨⟨(R u87 Z1082 87),(R (zp true [11,41,59] [] 0 0 (by decide)) u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1955,(zp true [38,41,59] [] 0 0 (by decide)),Z1955,Z1955⟩,⟨bk49.2.2.1.1.1,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 47 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zp true [14,35] [16] 1 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u90 Z1349 90),(R (zp true [19,28,37] [] 0 0 (by decide)) u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2177,(zp false [20,39] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R u62 Z2952 62),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u94 94),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(zp true [31,38] [32] 0 1 (by decide)),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1572,(zp true [26,37,41] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.2.1.2,(zp false [3,17,27] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u128 Z3309 128),(zp false [18,39,53] [] 0 0 (by decide)),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z813,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u76 76) u84 84),Z813,Z813⟩,⟨Z1784,(zp true [31,37,55] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3613,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u22 Z1108 22),(R (zp true [14,19,55] [] 0 0 (by decide)) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1992 u70 70),(R (zp true [55,59,62] [] 0 0 (by decide)) u127 127),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u22 Z2750 22),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (zp true [19,31] [32] 0 1 (by decide)) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1400,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1400,Z1400⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.1.1,(zp false [17,18,27] [] 0 0 (by decide)),bk43.2.2.2.1.1,bk43.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u87 Z1606 87),(zp true [26,55,59] [] 0 0 (by decide)),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u62 bk45.2.1.2.1.2.1 62),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u62 bk45.2.1.2.1.2.1 62),(R u62 bk45.2.1.2.1.2.1 62)⟩,⟨Z3392,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z957 u23 23),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1858,(zp true [35,37,55] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨Z2574,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z2574,Z2574⟩,⟨Z3653,(zp false [51,54,57] [] 0 0 (by decide)),Z3653,Z3653⟩⟩,⟨⟨(R u87 Z1182 87),(zp true [14,28,41] [] 0 0 (by decide)),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2046,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),Z2046,Z2046⟩,⟨Z2801,(zp false [6,27,57] [] 0 0 (by decide)),Z2801,Z2801⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [11,26] [16] 0 0 (by decide)) u76 76),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R u22 (R u8 Z1215 8) 22),(zp true [14,37,38] [] 0 0 (by decide)),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨(R u8 Z2067 8),(R (zp false [15,27] [40] 1 0 (by decide)) u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2852,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u87 Z345 87),(zp true [26,55] [32] 0 1 (by decide)),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1437 u26 26),(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,5,27] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u128 Z3089 128),(zp false [17,27,53] [] 0 0 (by decide)),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [47,55] [16] 1 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1670 128),(zp true [28,37,55] [] 0 0 (by decide)),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u128 Z2477 128),(zp false [3,30,39] [] 0 0 (by decide)),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3465,(zp false [23,30,53] [] 0 0 (by decide)),Z3465,Z3465⟩⟩,⟨⟨Z1000,(R (zp true [11,37,38] [] 0 0 (by decide)) u76 76),Z1000,Z1000⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [37,38,62] [] 0 0 (by decide)) u127 127),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2659,(R (R (zp false [5,24,29] [] 0 0 (by decide)) u70 70) u94 94),Z2659,Z2659⟩,(zb 41 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(R (zp true [11,55] [32] 0 1 (by decide)) u76 76),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u90 Z1287 90),(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2100 u72 72),(zp false [18,20] [40] 1 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u128 Z2883 128),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [28,47] [32] 0 1 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1509,(zp true [26,31,38] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk45.1.2.2.1.2.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R (R u62 Z3179 62) u64 64),(zp false [18,23,39] [] 0 0 (by decide)),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1768,(R (zp true [28,55,62] [] 0 0 (by decide)) u127 127),Z1768,Z1768⟩,⟨bk113.1.1.2.1.2.1,(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3555,(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),Z3555,Z3555⟩⟩,⟨⟨(R u22 Z1096 22),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u76 76) u127 127),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1965,(zp true [38,55,59] [] 0 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,33,53] [] 0 0 (by decide)) u70 70),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,(zb 48 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [19,28,55] [] 0 0 (by decide)) u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2202,(zp false [20,54] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u90 Z2976 90),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [31,55] [16] 1 0 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1578,(R (zp true [26,37,62] [] 0 0 (by decide)) u127 127),Z1578,Z1578⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R u128 (R (R Z3313 u126 126) u127 127) 128),(zp false [20,23,30] [] 0 0 (by decide)),(R u128 (R (R Z3313 u126 126) u127 127) 128),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,26,31] [] 0 0 (by decide)) u76 76),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.1.2.2,(zp true [31,38,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,17,27] [] 0 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3617,(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u22 Z1112 22),(zp true [14,26,31] [] 0 0 (by decide)),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1996,(zp false [3,18] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨Z2763,(zp false [6,17,23] [] 0 0 (by decide)),Z2763,Z2763⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk1.2.2.1.2.2.2,(R (zp true [19,41] [32] 0 1 (by decide)) u84 84),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1410,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,18,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R Z559 u76 76),(zp true [37,41] [16] 1 0 (by decide)),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u87 Z1615 87),(zp true [28,31,37] [] 0 0 (by decide)),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨bk109.2.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3399,(zp false [20,39,53] [] 0 0 (by decide)),Z3399,Z3399⟩⟩,⟨⟨(R Z962 u23 23),(R (zp true [11,28,59] [] 0 0 (by decide)) u76 76),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1863,(zp true [35,38,47] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk49.2.1.1.1.2.2,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),bk49.2.1.1.1.2.2,bk49.2.1.1.1.2.2⟩,(zb 36 5 (by decide))⟩,⟨⟨(R u87 Z1186 87),(R (zp true [14,28,62] [] 0 0 (by decide)) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),Z2050,Z2050⟩,⟨(R Z2813 u23 23),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R Z2813 u23 23),(R Z2813 u23 23)⟩,(m.conC 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(R (zp true [11,28] [16] 0 0 (by decide)) u76 76),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u8 Z1220 8),(R (zp true [14,37,62] [] 0 0 (by decide)) u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2077,(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),Z2077,Z2077⟩,⟨(R Z2864 u64 64),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u8 Z356 8),(R (zp true [26,62] [16] 1 0 (by decide)) u127 127),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1446,(R (R (zp true [19,59,62] [] 0 0 (by decide)) u84 84) u127 127),Z1446,Z1446⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [3,5,57] [] 0 0 (by decide)) u70 70),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R u128 Z3097 128),(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [47,62] [32] 0 1 (by decide)) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [28,38,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2483,(zp false [3,39,54] [] 0 0 (by decide)),Z2483,Z2483⟩,⟨Z3493,(zp false [23,33,51] [] 0 0 (by decide)),Z3493,Z3493⟩⟩,⟨⟨Z1004,(R (zp true [11,37,59] [] 0 0 (by decide)) u76 76),Z1004,Z1004⟩,⟨bk109.1.1.2.2.1,(R (zp true [37,41,62] [] 0 0 (by decide)) u127 127),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2671,(R (zp false [5,27,51] [] 0 0 (by decide)) u70 70),Z2671,Z2671⟩,(zb 44 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(R (R (zp true [11,62] [32] 0 0 (by decide)) u76 76) u127 127),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u90 Z1335 90),(R (zp true [19,26,38] [] 0 0 (by decide)) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [28,62] [16] 0 0 (by decide)) u127 127),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R Z1515 u94 94),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R u62 Z3184 62) u64 64),(zp false [18,27,39] [] 0 0 (by decide)),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨Z750,(R (zp true [11,14,59] [] 0 0 (by decide)) u76 76),Z750,Z750⟩,⟨Z1772,(zp true [31,35,41] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3572,(zp false [27,39,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1969,(zp true [41,47,59] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,53,54] [] 0 0 (by decide)) u70 70),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 51 0 (by decide))⟩⟩,⟨⟨⟨(R u8 Z146 8),(R (zp true [14,62] [16] 0 0 (by decide)) u127 127),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1361,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1361,Z1361⟩,⟨Z2206,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2206,Z2206⟩,⟨(R u90 Z2988 90),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1585,(R (zp true [26,38,62] [] 0 0 (by decide)) u127 127),Z1585,Z1585⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3318,(zp false [20,23,53] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,26,41] [] 0 0 (by decide)) u76 76),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,41,47] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3632,(zp false [30,51,53] [] 0 0 (by decide)),Z3632,Z3632⟩⟩,⟨⟨(R u22 Z1119 22),(zp true [14,26,47] [] 0 0 (by decide)),(R u22 Z1119 22),(R u22 Z1119 22)⟩,⟨Z2017,(R (zp false [5,6] [46] 0 1 (by decide)) u70 70),Z2017,Z2017⟩,⟨(R Z2783 u86 86),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R Z2783 u86 86),(R Z2783 u86 86)⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.2.1.1.1,(R (R (zp true [19,62] [16] 0 0 (by decide)) u84 84) u127 127),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1418,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk107.1.2.2.1.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3047 u127 127),(zp false [17,20,51] [] 0 0 (by decide)),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [37,59] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1630,(zp true [28,31,55] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,24,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3418,(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩,⟨⟨Z982,(R (zp true [11,31,38] [] 0 0 (by decide)) u76 76),Z982,Z982⟩,⟨Z1876,(zp true [35,41,55] [] 0 0 (by decide)),Z1876,Z1876⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨(R u87 Z1193 87),(zp true [14,31,41] [] 0 0 (by decide)),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2054,(zp false [6,20] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨(R u87 Z2820 87),(zp false [6,51,54] [] 0 0 (by decide)),(R u87 Z2820 87),(R u87 Z2820 87)⟩,(zb 61 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
