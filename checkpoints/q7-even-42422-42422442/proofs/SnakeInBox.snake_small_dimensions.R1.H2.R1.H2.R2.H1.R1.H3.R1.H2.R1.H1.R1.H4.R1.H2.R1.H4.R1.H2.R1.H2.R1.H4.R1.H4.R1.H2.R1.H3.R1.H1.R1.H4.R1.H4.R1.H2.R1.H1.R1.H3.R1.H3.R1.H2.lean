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
private def s34752 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359063) (lf 8781587024572645507120) (lf 57349)) (node (lf 16040583339) (lf 927843783054671896) (lf 16040583339) (lf 16040583339)) (node (lf 100949364644900102929465414) (lf 8265060189303468556360) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726091) (lf 7674701293364533772296) (lf 15906726091) (lf 15906726091))) (node (node (lf 109960357789828) (lf 89620801110040) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 7527109338470707314718) (lf 101717107859607) (lf 101717107859607)) (node (lf 9003002017000365523092) (lf 122606285078542) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175145137) (lf 765702107344224292) (lf 16175145137) (lf 16175145137))) (node (node (lf 10671546515) (lf 8456044579) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 1080969471201902632) (lf 106115691405471) (lf 106115691405471)) (node (lf 1728667) (lf 950360687853895722) (lf 1728667) (lf 1728667)) (node (lf 16846315707) (lf 936856485370658884) (lf 16846315707) (lf 16846315707))) (node (node (lf 10773348921001831055364) (lf 954875284275494988) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 8855446061760190873654) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 6493893499862860808200) (lf 7315693605) (lf 7315693605)) (node (lf 3326245) (lf 9002803832771928522790) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3228003) (lf 8707718987882426777656) (lf 1597579)) (node (lf 7583834161) (lf 954873077803057176) (lf 7583834161) (lf 7583834161)) (node (lf 62127843434573) (lf 1080973870188331080) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823949) (lf 1062937482520002574) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1171471) (lf 109964249595928) (lf 1171471) (lf 1171471)) (node (lf 66524279136281) (lf 7600959365160463040542) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728711) (lf 116009483894820) (lf 1728711) (lf 1728711)) (node (lf 7852564565) (lf 936839992696242214) (lf 7852564565) (lf 7852564565))) (node (node (lf 1269787) (lf 1116992771199516707) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 1080977167783411752) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1810645) (lf 116010288382000) (lf 1810645) (lf 1810645)) (node (lf 16712081601) (lf 6789149506826970382372) (lf 16712081601) (lf 16712081601))) (node (node (lf 57727112241189) (lf 116561319805012) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 8265042167208377647162) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 1044923083607834632) (lf 7449944167) (lf 7449944167)) (node (lf 3309875) (lf 6789194546121779052586) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1613957) (lf 3482023) (lf 1062963868517138492) (lf 1613957)) (node (lf 16308986035) (lf 1080980466318344216) (lf 16308986035) (lf 16308986035)) (node (lf 7584096337) (lf 1117004866230616140) (lf 7584096337) (lf 7584096337)) (node (lf 132507192058063) (lf 882783596854083598) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 149536802717704) (lf 819744752982736926) (lf 149536802717704) (lf 149536802717704)) (node (lf 34638576115755) (lf 9150539910550412492830) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120967257) (lf 129757338665068) (lf 8120967257) (lf 8120967257)) (node (lf 8523800631) (lf 96767761154096) (lf 8523800631) (lf 8523800631))) (node (node (lf 1319061) (lf 1116999922454822970) (lf 1319061) (lf 1319061)) (node (lf 1630403) (lf 7822257256844736544822) (lf 1630403) (lf 1630403)) (node (lf 15101304993) (lf 116010825252920) (lf 15101304993) (lf 15101304993)) (node (lf 3326211) (lf 7231916400593078714404) (lf 3326211) (lf 3326211))) (node (node (lf 57728185999369) (lf 864777994168942616) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302214667) (lf 1008908579568877626) (lf 5302214667) (lf 5302214667)) (node (lf 66527500738601) (lf 7674593206973476683784) (lf 66527500738601) (lf 66527500738601)) (node (lf 3522881) (lf 1044928579018129450) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 3375485) (lf 9003074085033454960744) (lf 11208417415)) (node (lf 134152768077972) (lf 1008893184392364062) (lf 134152768077972) (lf 134152768077972)) (node (lf 1080987069898653896) (lf 1117024657439916144) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129454063665) (lf 6494019607249497178132) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1243039678052057092) (lf 100066497314856) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 4362575931) (lf 1116992771199516712) (lf 4362575931) (lf 4362575931)) (node (lf 1007699) (lf 1062965521542905892) (lf 1007699) (lf 1007699)) (node (lf 16712130793) (lf 882806692772347960) (lf 16712130793) (lf 16712130793))) (node (node (lf 8191210140627843104910) (lf 918844288233209928) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8412670172896167502018) (lf 8855337975369133785142) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990887) (lf 129756532932668) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 1098968476816998436) (lf 3375385) (lf 3375385))) (node (node (lf 7315365925) (lf 131948911853592) (lf 7315365925) (lf 7315365925)) (node (lf 12249124504285601153092) (lf 918839885556187200) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 136904835899593) (lf 9002803816279254106120) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440973) (lf 8560118009296671146032) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391835) (lf 8781713125362212110384) (lf 77978150488493595035746308)) (node (lf 16040386703) (lf 1116994970222805016) (lf 16040386703) (lf 16040386703)) (node (lf 100949364644899552838074382) (lf 7822347338732888768584) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040943787) (lf 8560226073697495678984) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 100059182293016) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 8855274911780210950174) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680007) (lf 116008006680590) (lf 680007) (lf 680007)) (node (lf 111830139851395719213236274) (lf 855774099891798052) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 878307492667850806) (lf 12282159239) (lf 12282159239)) (node (lf 12819325111) (lf 927851479636181032) (lf 12819325111) (lf 12819325111)) (node (lf 9224371956932425629850) (lf 950363986388828202) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7852630077) (lf 1044949473497514064) (lf 7852630077) (lf 7852630077))) (node (node (lf 10846928731713944436742) (lf 112161125810252) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535120437257) (lf 1080963974583681078) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709733) (lf 9002650693891923230728) (lf 15906709733) (lf 15906709733)) (node (lf 3260711) (lf 8707691956389057855526) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1409359877) (lf 3178857) (lf 8781713129760258621496) (lf 1409359877)) (node (lf 7583834161) (lf 109959619084312) (lf 7583834161) (lf 7583834161)) (node (lf 5436465225) (lf 8855365009061525962828) (lf 5436465225) (lf 5436465225)) (node (lf 131957302051020) (lf 6272631653468280750094) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 10671480971) (lf 116561319460888) (lf 10671480971) (lf 10671480971)) (node (lf 66524279021593) (lf 9150485867354883948574) (lf 66524279021593) (lf 66524279021593)) (node (lf 2023647) (lf 122606956314666) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 1098969579281874982) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3959644171) (lf 107214598553654) (lf 3959644171) (lf 3959644171)) (node (lf 12953575601) (lf 1080980466318344232) (lf 12953575601) (lf 12953575601)) (node (lf 1040479) (lf 1004410480854859824) (lf 1040479) (lf 1040479)) (node (lf 16644964544) (lf 8707610890496253411364) (lf 16644964544) (lf 16644964544))) (node (node (lf 31338833174537) (lf 123156242088032) (lf 31338833174537) (lf 31338833174537)) (node (lf 119311039013001) (lf 7822338323837052616762) (lf 119311039013001) (lf 119311039013001)) (node (lf 7449927719) (lf 6125057697579801018376) (lf 7449927719) (lf 7449927719)) (node (lf 3178809) (lf 7674638261661448142890) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1105927) (lf 3506547) (lf 1071984262045827132) (lf 1105927)) (node (lf 12416606373) (lf 1117015860944044056) (lf 12416606373) (lf 12416606373)) (node (lf 132505178595533) (lf 1008919574685155406) (lf 132505178595533) (lf 132505178595533)) (node (lf 16040911055) (lf 8707718964792682594318) (lf 16040911055) (lf 16040911055))) (node (node (lf 149538950479880) (lf 878307491057238046) (lf 149538950479880) (lf 149538950479880)) (node (lf 138001528610995) (lf 1008893186406088734) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 1004396186398179364) (lf 8120901657) (lf 8120901657)) (node (lf 16577880247) (lf 1044931881311469616) (lf 16577880247) (lf 16577880247))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 46734143692805) (lf 837769594705231926) (lf 46734143692805) (lf 46734143692805)) (node (lf 8302034753247350751392) (lf 1044957721445335096) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3211529) (lf 8781442902787499622436) (lf 3211529) (lf 3211529))) (node (node (lf 12550758539) (lf 954849988058529816) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 7527172407557188288576) (lf 13758980235) (lf 13758980235)) (node (lf 66527500509225) (lf 6789167505832317108232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3260741) (lf 8707718980185845383210) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1677795335) (lf 3473789) (lf 1677795335) (lf 1677795335)) (node (lf 34638441930803) (lf 6863008537417445982238) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728707) (lf 1004393985495842824) (lf 1728707) (lf 1728707)) (node (lf 132507192107241) (lf 8707628896098669903892) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1220741) (lf 107214866432040) (lf 1220741) (lf 1220741)) (node (lf 35738356244535) (lf 918836583665713192) (lf 35738356244535) (lf 35738356244535)) (node (lf 1007643) (lf 950352991003951142) (lf 1007643) (lf 1007643)) (node (lf 16712114393) (lf 1098979474886524984) (lf 16712114393) (lf 16712114393))) (node (node (lf 123708011454623) (lf 954873085252239432) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925315) (lf 134155384815676) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 8707800041680603316260) (lf 3490073) (lf 3490073))) (node (node (lf 11879669903) (lf 864791188308672536) (lf 11879669903) (lf 11879669903)) (node (lf 15906480331) (lf 9150512907644345892928) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110461640) (lf 7010591485112017682440) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3359055) (lf 882802288551755824) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1044932977064640562) (lf 1335429)) (node (lf 1071953479747289230) (lf 927847081589604376) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297862) (lf 927851482857455688) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1941613) (lf 8707908112678497615880) (lf 1941613) (lf 1941613))) (node (node (lf 1400971) (lf 102258473984024) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651826838) (lf 7527136360068471586846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 581655) (lf 1062965520066510862) (lf 581655) (lf 581655)) (node (lf 16846315699) (lf 1062939682751217700) (lf 16846315699) (lf 16846315699))) (node (node (lf 31337759285257) (lf 918841538581725238) (lf 31337759285257) (lf 31337759285257)) (node (lf 864796144299327646) (lf 1117002666804314152) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 794717) (lf 1004417077522071594) (lf 794717) (lf 794717)) (node (lf 1711434935858593852) (lf 1062977066146562152) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 10847144912192639614982) (lf 1080977173353726030) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135164195684672269221896) (lf 7600923351756606799930) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 738678308946083848) (lf 16443613413) (lf 16443613413)) (node (lf 3244331) (lf 1044926379994873894) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630683653) (lf 3162479) (lf 1062953972912341052) (lf 4630683653)) (node (lf 11289668611578869858322) (lf 1117004865827602456) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 53331750395977) (lf 8855392030659290234956) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856929871) (lf 765690006005432334) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 113810124955783) (lf 131948912074776) (lf 113810124955783) (lf 113810124955783)) (node (lf 16711622839) (lf 8855355976573503766558) (lf 16711622839) (lf 16711622839)) (node (lf 2023575) (lf 122607895838776) (lf 2023575) (lf 2023575)) (node (lf 1117027414004498644) (lf 855777398426681386) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1532059) (lf 900827140340645946) (lf 1532059) (lf 1532059)) (node (lf 12953526433) (lf 1117015860944044072) (lf 12953526433) (lf 12953526433)) (node (lf 1826975) (lf 1044957720908464176) (lf 1826975) (lf 1826975)) (node (lf 136355549806784) (lf 7010528450110397169700) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 26940786647049) (lf 131949851967523) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560226109437932765320) (lf 8855364999165921312826) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257863) (lf 738665109706276872) (lf 15638257863) (lf 15638257863)) (node (lf 3391803) (lf 9002803834970951778346) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 8707800055974254477374) (lf 4765048839)) (node (lf 16443138213) (lf 136347898544152) (lf 16443138213) (lf 16443138213)) (node (lf 123709085556937) (lf 8855446078252865290324) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946257) (lf 9003056021156922195982) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 927848736225869854) (lf 12013707411) (lf 12013707411)) (node (lf 138001260109995) (lf 837769590141796392) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 1004403882979688484) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 828760198708920370) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10551960965571011592206) (lf 954868685058244672) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 97926681115943859833552900) (lf 7822284278442500816950) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942183) (lf 116011227922492) (lf 942183) (lf 942183)) (node (lf 3440913) (lf 8560118002699601379364) (lf 3440913) (lf 3440913))) (node (node (lf 4094042155) (lf 86869874556952) (lf 4094042155) (lf 4094042155)) (node (lf 1679437) (lf 8855337980866691924032) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 8560054936911655288840) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375433) (lf 8560226092389193351210) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40133852209157) (lf 3383707) (lf 40133852209157) (lf 40133852209157)) (node (lf 93696104730989123407855638) (lf 7600878300367170224158) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 1004403881100640264) (lf 64327135043605) (lf 64327135043605)) (node (lf 16175194321) (lf 855765297222090772) (lf 16175194321) (lf 16175194321))) (node (node (lf 1237015) (lf 109964249595944) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 1080966172666970152) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810635) (lf 122606687060006) (lf 1810635) (lf 1810635)) (node (lf 16711884985) (lf 127554087092284) (lf 16711884985) (lf 16711884985))) (node (node (lf 319523) (lf 1080973869248479299) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 7822347328837284118582) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1597603) (lf 1062965523690389572) (lf 1597603) (lf 1597603)) (node (lf 3440927) (lf 765703200144965670) (lf 3440927) (lf 3440927))) (node (node (lf 16040468647) (lf 954863182198259736) (lf 16040468647) (lf 16040468647)) (node (lf 14832738501) (lf 9150539929242110165056) (lf 14832738501) (lf 14832738501)) (node (lf 1925227) (lf 9002839845076273135624) (lf 1925227) (lf 1925227)) (node (lf 3539279) (lf 1071953475719888944) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 1044936275599523896) (lf 1335431)) (node (lf 1450033) (lf 1116998268757737496) (lf 1450033) (lf 1450033)) (node (lf 8781650092016033906830) (lf 8855446071655795523656) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315693645) (lf 828750301896310798) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624500363) (lf 105564055535640) (lf 13624500363) (lf 13624500363)) (node (lf 35737953558553) (lf 8855301933377975222302) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827033) (lf 950356288330924052) (lf 1827033) (lf 1827033)) (node (lf 66528306159701) (lf 801732003874881574) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10330573028832560988180) (lf 1080963973643681827) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738356228145) (lf 1080976068271767592) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101305045) (lf 1071972721200316458) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544365527102) (lf 1099008062188847212) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1035927981061849222) (lf 1080980471888609364) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 9150449853951027707962) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 87970057519112) (lf 16443547813) (lf 16443547813)) (node (lf 3162419) (lf 8560226090190170095654) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 1062957271447273532) (lf 11074084997)) (node (lf 12550856883) (lf 1080977167783411736) (lf 12550856883) (lf 12550856883)) (node (lf 7583965261) (lf 9150593979034708475980) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573222) (lf 7674638246268285353998) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 3288457225) (lf 10939777048) (lf 3288457225) (lf 3288457225)) (node (lf 1531963) (lf 9150512888952648220702) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 116012436684880) (lf 5973385289) (lf 5973385289)) (node (lf 8121147495) (lf 1071950180540858410) (lf 8121147495) (lf 8121147495))) (node (node (lf 12550627475) (lf 954870335869190202) (lf 12550627475) (lf 12550627475)) (node (lf 565315) (lf 136347898544168) (lf 565315) (lf 565315)) (node (lf 1585320401457348696) (lf 1098994319367241776) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3252619) (lf 8781415881189735350308) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 136352529105016) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 8855392020763685584954) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 9002749773083725561864) (lf 15503777959) (lf 15503777959)) (node (lf 3408193) (lf 9002839863767970807850) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355786375) (lf 3506553) (lf 8781695128555888640080) (lf 13355786375)) (node (lf 16443187349) (lf 900806791724859422) (lf 16443187349) (lf 16443187349)) (node (lf 1008921229322191048) (lf 1080980467258097748) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856716849) (lf 1062937482922655764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46730922074131) (lf 1116999920575774750) (lf 46730922074131) (lf 46730922074131)) (node (lf 1126004372998013082) (lf 927841584031383592) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 761931) (lf 1004407181514620964) (lf 761931) (lf 761931)) (node (lf 13872496543863466033208) (lf 1044932980823097394) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86441664369572064459407374) (lf 1080969474624847936) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377215173) (lf 864791192469504054) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990885) (lf 116012436029500) (lf 1990885) (lf 1990885)) (node (lf 3178773) (lf 936838887815741476) (lf 3178773) (lf 3178773))) (node (node (lf 7315365931) (lf 109955994943512) (lf 7315365931) (lf 7315365931)) (node (lf 100344827939109294114947140) (lf 7822338327135587500096) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789404873) (lf 7231916385199915925512) (lf 132506789404873) (lf 132506789404873)) (node (lf 3490121) (lf 801737494722134064) (lf 3490121) (lf 3490121)))) (node (node (node (lf 40134926082057) (lf 3506559) (lf 40134926082057) (lf 40134926082057)) (node (lf 101717107957927) (lf 9150404802561591132190) (lf 101717107957927) (lf 101717107957927)) (node (lf 134704470204565) (lf 950373879711924232) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507057856689) (lf 1062930883168141332) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3691192343) (lf 123156241842216) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705567) (lf 918839882200645672) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056415) (lf 1098994318696153126) (lf 2056415) (lf 2056415)) (node (lf 1040507) (lf 936853186835775550) (lf 1040507) (lf 1040507))) (node (node (lf 1368227) (lf 109959619084323) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 8265096208204882935862) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 1099008065611399276) (lf 7852597349) (lf 7852597349)) (node (lf 3178789) (lf 7231916401692590342182) (lf 3178789) (lf 3178789))) (node (node (lf 12819194023) (lf 100064014286872) (lf 12819194023) (lf 12819194023)) (node (lf 1695823) (lf 9150666030031676768320) (lf 1695823) (lf 1695823)) (node (lf 7449960523) (lf 1044909887320457224) (lf 7449960523) (lf 7449960523)) (node (lf 3424597) (lf 8560172052492199690288) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 8707908134668730171440) (lf 90119)) (node (lf 16040419471) (lf 954865381221548056) (lf 16040419471) (lf 16040419471)) (node (lf 100948774286038799349235726) (lf 8855355999663247949896) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726059) (lf 8707718961494147710984) (lf 15906726059) (lf 15906726059))) (node (node (lf 109960357789828) (lf 107212987154456) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802102669479) (lf 7600896314765679738910) (lf 135802102669479) (lf 135802102669479)) (node (lf 729159) (lf 1004392886386851854) (lf 729159) (lf 729159)) (node (lf 16174948529) (lf 792723705108496420) (lf 16174948529) (lf 16174948529))) (node (node (lf 12282159251) (lf 13087260712) (lf 12282159251) (lf 12282159251)) (node (lf 12953575607) (lf 1116998268757737512) (lf 12953575607) (lf 12953575607)) (node (lf 2056395) (lf 1004403883382341674) (lf 2056395) (lf 2056395)) (node (lf 16846250171) (lf 1044942876427747396) (lf 16846250171) (lf 16846250171))) (node (node (lf 15369281669) (lf 1008918479804039244) (lf 15369281669) (lf 15369281669)) (node (lf 57729259987013) (lf 9150593966940080570422) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 639585917903945736) (lf 7852564549) (lf 7852564549)) (node (lf 3162407) (lf 828753594928267302) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597587) (lf 3260771) (lf 8707746009480191049784) (lf 1597587)) (node (lf 925745) (lf 1008916274136809496) (lf 925745) (lf 925745)) (node (lf 5436465229) (lf 1117002667207360584) (lf 5436465229) (lf 5436465229)) (node (lf 1080994218402152652) (lf 1071944681774759950) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 2080497675) (lf 112163272884248) (lf 2080497675) (lf 2080497675)) (node (lf 35737953443865) (lf 7822320294045380313118) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023635) (lf 122606553661476) (lf 2023635) (lf 2023635)) (node (lf 13724918087124272316500) (lf 1044926383753330726) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 2080595987) (lf 1116992771199623222) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 1117005965339246632) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1810637) (lf 122607358148656) (lf 1810637) (lf 1810637)) (node (lf 16711950529) (lf 747687702123823140) (lf 16711950529) (lf 16711950529))) (node (node (lf 31339370061863) (lf 1080987066810892384) (lf 31339370061863) (lf 31339370061863)) (node (lf 119310502109321) (lf 8855337977568157040698) (lf 119310502109321) (lf 119310502109321)) (node (lf 7047274567) (lf 1062937482117349384) (lf 7047274567) (lf 7047274567)) (node (lf 3359031) (lf 792726996932493354) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 3506545) (lf 1071971067906097212) (lf 11074183301)) (node (lf 102816619585683) (lf 1117009263874179096) (lf 102816619585683) (lf 102816619585683)) (node (lf 101553901350691461298487368) (lf 9150539936938691559502) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 16175194343) (lf 936826793187835918) (lf 16175194343) (lf 16175194343))) (node (node (lf 149538950201352) (lf 878301993499017246) (lf 149538950201352) (lf 149538950201352)) (node (lf 94905178124558541550665754) (lf 954849990877544478) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510288921) (lf 130856850292846) (lf 6510288921) (lf 6510288921)) (node (lf 16712130803) (lf 855780696961564720) (lf 16712130803) (lf 16712130803))) (node (node (lf 1810593) (lf 102265521160250) (lf 1810593) (lf 1810593)) (node (lf 1663171) (lf 8264979114614571089974) (lf 1663171) (lf 1663171)) (node (lf 15101272273) (lf 122607895019576) (lf 15101272273) (lf 15101272273)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 1400875) (lf 900806791724777496) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 9150666026733141884986) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642313) (lf 8560036922513145774088) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 1062942977796046890) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 3391869) (lf 9003083092232709718120) (lf 13356032135)) (node (lf 134152365310100) (lf 1080950779504033822) (lf 134152365310100) (lf 134152365310100)) (node (lf 696403) (lf 87970057707528) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 6789167512429386874900) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1243039678253408260) (lf 100060054863912) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 499771) (lf 100064014286888) (lf 499771) (lf 499771)) (node (lf 679963) (lf 1062972118612672548) (lf 679963) (lf 679963)) (node (lf 16712130745) (lf 1044936279357980728) (lf 16712130745) (lf 16712130745))) (node (node (lf 8191210140077751713934) (lf 927851485340483656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7822338331541218279556) (lf 9150485880549023481910) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892547) (lf 129757338239036) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 8707718976887310499876) (lf 3408153) (lf 3408153))) (node (node (lf 1351139265865973802) (lf 136347495235608) (lf 1351139265865973802) (lf 1351139265865973802)) (node (lf 12249124504285802504260) (lf 7822347334334842257472) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 136905372803273) (lf 801715504489578504) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457357) (lf 8707691961886615994416) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3440987) (lf 9003074054247129382960) (lf 1106053)) (node (lf 16040583311) (lf 102263037575192) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300559) (lf 8265069196502723313736) (lf 114912858300559) (lf 114912858300559)) (node (lf 16846250155) (lf 8707800026287440527368) (lf 16846250155) (lf 16846250155))) (node (node (lf 5033287691) (lf 100066497314840) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 9150422816960100646942) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 679959) (lf 122605076447246) (lf 679959) (lf 679959)) (node (lf 16577896691) (lf 882795697656070180) (lf 16577896691) (lf 16577896691))) (node (node (lf 819742003734659206) (lf 900819985864507427) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911309471) (lf 954873077803057192) (lf 105015911309471) (lf 105015911309471)) (node (lf 1810525) (lf 1004407181917274154) (lf 1810525) (lf 1810525)) (node (lf 1711434936395595868) (lf 1062963872007028816) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10847144912192706764834) (lf 112163273293900) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 1116992771602710582) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 6493920521460625080328) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 855775192826740774) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483101701) (lf 3211625) (lf 882809985133166652) (lf 2483101701)) (node (lf 16174817457) (lf 954875276826345496) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192783) (lf 9150512914241415659596) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307833233612) (lf 738668408241160206) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 113810124955787) (lf 123158389325848) (lf 113810124955787) (lf 113810124955787)) (node (lf 11511056563710617518104) (lf 900806795349000222) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1826967) (lf 116010289201200) (lf 1826967) (lf 1826967)) (node (lf 16712114405) (lf 792727003643379754) (lf 16712114405) (lf 16712114405))) (node (node (lf 1302683) (lf 864793393975787578) (lf 1302683) (lf 1302683)) (node (lf 12953575585) (lf 1117009263874179112) (lf 12953575585) (lf 12953575585)) (node (lf 778271) (lf 950373882396278832) (lf 778271) (lf 778271)) (node (lf 16644833472) (lf 6494019616045590200356) (lf 16644833472) (lf 16644833472))) (node (node (lf 57728185999399) (lf 123158389571680) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107132035209) (lf 8855355991966666555450) (lf 128107132035209) (lf 128107132035209)) (node (lf 6912794663) (lf 6272631650169745866760) (lf 6912794663) (lf 6912794663)) (node (lf 3211577) (lf 8560081977201117233194) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1099005860212703292) (lf 1006706695)) (node (lf 12416606357) (lf 123153758814232) (lf 12416606357) (lf 12416606357)) (node (lf 123709085573321) (lf 9150666037728258162766) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080995317913796814) (lf 8707800029585975410702) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1204243) (lf 900809546275553310) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 9150666011339979096094) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101272277) (lf 950356289404665892) (lf 15101272277) (lf 15101272277)) (node (lf 16577781943) (lf 1062946279820984368) (lf 16577781943) (lf 16577781943))) (node (node (lf 34636696870935) (lf 918841539252813888) (lf 34636696870935) (lf 34636696870935)) (node (lf 97926090784102505085681668) (lf 7379562420672666271798) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 843877) (lf 1062965522885083192) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 9002803831672416895012) (lf 3293449) (lf 3293449))) (node (node (lf 15772115115) (lf 1008893184392282136) (lf 15772115115) (lf 15772115115)) (node (lf 15772278987) (lf 7600959383852160712768) (lf 15772278987) (lf 15772278987)) (node (lf 108807751488355205487820872) (lf 765686707470549000) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3293509) (lf 7674728333653995716650) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4899020807) (lf 3506557) (lf 4899020807) (lf 4899020807)) (node (lf 31339772796967) (lf 7084369466302363254814) (lf 31339772796967) (lf 31339772796967)) (node (lf 1990867) (lf 950352988990685192) (lf 1990867) (lf 1990867)) (node (lf 16175194349) (lf 792714902304587796) (lf 16175194349) (lf 16175194349))) (node (node (lf 14295408773) (lf 105564055535656) (lf 14295408773) (lf 14295408773)) (node (lf 35738356244511) (lf 927843783054671912) (lf 35738356244511) (lf 35738356244511)) (node (lf 104576584825608356753915930) (lf 1004399485067329574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712114361) (lf 104464342564924) (lf 16712114361) (lf 16712114361))) (node (node (lf 15101075617) (lf 1008916280780783688) (lf 15101075617) (lf 15101075617)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 1925283) (lf 1044951124778221630) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 8707908128071660404772) (lf 3522841) (lf 3522841))) (node (node (lf 16040468651) (lf 900819985864507416) (lf 16040468651) (lf 16040468651)) (node (lf 14027432133) (lf 927847084810944576) (lf 14027432133) (lf 14027432133)) (node (lf 1117020816129425608) (lf 7674674271766769500168) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408207) (lf 936845484885508144) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 855785088431390776) (lf 1597573)) (node (lf 1071961176731369614) (lf 954868679756480536) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8191291231262545068174) (lf 8855392028460266979400) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584194637) (lf 7674512145478718750734) (lf 7584194637) (lf 7584194637))) (node (node (lf 1663115) (lf 102265520603160) (lf 1663115) (lf 1663115)) (node (lf 9076653868811560468630) (lf 7600923336363444011038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1062972117136277518) (lf 974871) (lf 974871)) (node (lf 9224480056519836713138) (lf 1071946882005975076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48932092846101) (lf 927848737836482614) (lf 48932092846101) (lf 48932092846101)) (node (lf 1581121) (lf 109959619084328) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 1044951123436044330) (lf 6241820749) (lf 6241820749)) (node (lf 1711431637323710524) (lf 1071984265401319528) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 12282290311) (lf 1117005970372755534) (lf 12282290311) (lf 12282290311)) (node (lf 99135754527523827993837576) (lf 7822284280641524072506) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906676933) (lf 765699906710355976) (lf 15906676933) (lf 15906676933)) (node (lf 3260715) (lf 1062940778772791334) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4630814725) (lf 3211631) (lf 1098982770468175932) (lf 4630814725)) (node (lf 11289920815357227327522) (lf 112158642372632) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 5436448841) (lf 9150539935839179931724) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 7674611224670521081870) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13892706439) (lf 131954482479128) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 9150503881753393463326) (lf 136902151184567) (lf 136902151184567)) (node (lf 9076798002143725928598) (lf 14161281084) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023543) (lf 936842191719497770) (lf 2023543) (lf 2023543))) (node (node (lf 10671579283) (lf 918841538850160698) (lf 10671579283) (lf 10671579283)) (node (lf 12953460897) (lf 123153758814248) (lf 12953460897) (lf 12953460897)) (node (lf 1843297) (lf 1062965522348212272) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 7674611236765148987428) (lf 3162371) (lf 3162371))) (node (node (lf 57727649128485) (lf 131952335110256) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262138234951729288) (lf 9150512904345811009594) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257831) (lf 7674584199774221926408) (lf 15638257831) (lf 15638257831)) (node (lf 3506491) (lf 828755793951522858) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9597689991) (lf 3424633) (lf 8781713133058793504830) (lf 9597689991)) (node (lf 16443138197) (lf 819741997224230942) (lf 16443138197) (lf 16443138197)) (node (lf 132505178579145) (lf 9150593983432754987092) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856946225) (lf 738678309751390228) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 855786745484361882) (lf 864791188308672552) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 116009483075620) (lf 16711950553) (lf 16711950553)) (node (lf 66528306077753) (lf 97867272781874) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10551960982613777399830) (lf 954870336271843392) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111747322053) (lf 8265006136212335362102) (lf 117111747322053) (lf 117111747322053)) (node (lf 106994141370981130044981282) (lf 122608297689148) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3457297) (lf 8707691955289546227748) (lf 3457297) (lf 3457297))) (node (node (lf 7315267627) (lf 100059182333976) (lf 7315267627) (lf 7315267627)) (node (lf 59928820162635) (lf 9150485886046581620800) (lf 59928820162635) (lf 59928820162635)) (node (lf 108807751488355205487591464) (lf 8707628889501600137224) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3408201) (lf 8707800044979138199594) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2751668233) (lf 3408255) (lf 2751668233) (lf 2751668233)) (node (lf 93696104730989123407757334) (lf 7822239229252087496734) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632900) (lf 74772361216008) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194289) (lf 882786895388966932) (lf 16175194289) (lf 16175194289))) (node (node (lf 1677910035) (lf 112163272884264) (lf 1677910035) (lf 1677910035)) (node (lf 69823350956063) (lf 1116994970222805032) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 950363986120392742) (lf 2056413) (lf 2056413)) (node (lf 136904835801273) (lf 129753110380604) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 352291) (lf 1080973874818842696) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 8855364996966898057270) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 1062977069569114216) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3473695) (lf 6567833615037838524454) (lf 3473695) (lf 3473695))) (node (node (lf 12819243151) (lf 1008906378532012056) (lf 12819243151) (lf 12819243151)) (node (lf 15906480325) (lf 954868682575216704) (lf 15906480325) (lf 15906480325)) (node (lf 7449976939) (lf 855758700152324104) (lf 7449976939) (lf 7449976939)) (node (lf 3211601) (lf 1098975073886765104) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3539297) (lf 1062950674377441336) (lf 1597575)) (node (lf 4362477609) (lf 105561572507672) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 9150593976835685220424) (lf 1712209) (lf 1712209)) (node (lf 893029) (lf 87970460172302) (lf 893029) (lf 893029))) (node (node (lf 1679499) (lf 107215269134360) (lf 1679499) (lf 1679499)) (node (lf 66524816023607) (lf 9150449838557864919070) (lf 66524816023607) (lf 66524816023607)) (node (lf 1777863) (lf 1004399483859370004) (lf 1777863) (lf 1777863)) (node (lf 7852679253) (lf 828753601639153702) (lf 7852679253) (lf 7852679253))) (node (node (lf 84628054252196339615170568) (lf 1080963977066709046) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738222010417) (lf 1117004865827602472) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101305037) (lf 1071979318270083114) (lf 15101305037) (lf 15101305037)) (node (lf 14093884494345342271550) (lf 1099009161700474990) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 26940786663461) (lf 1117009266760155220) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 864793391492759610) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 855771899257929736) (lf 15369543845) (lf 15369543845)) (node (lf 3195187) (lf 8707800042780114944038) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221568645) (lf 3375473) (lf 1071964470836232252) (lf 13221568645)) (node (lf 12282388627) (lf 1117005965339246616) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192777) (lf 1008918475173527628) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 828740400788733966) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 5435940873) (lf 8456265752) (lf 5435940873) (lf 5435940873)) (node (lf 34638710399027) (lf 927828393113272350) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 122609506451536) (lf 8120901717) (lf 8120901717)) (node (lf 8121147447) (lf 1098971778305130538) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1008913531397734458) (lf 12550627467) (lf 12550627467)) (node (lf 581699) (lf 7084387493895012302902) (lf 581699) (lf 581699)) (node (lf 1585320401457348688) (lf 1099000916437008432) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260675) (lf 6789194542823244169252) (lf 3260675) (lf 3260675))) (node (node (lf 31339370061833) (lf 86864103194648) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 954865384040333370) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266164902) (lf 6494001586253917896712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440961) (lf 855777391849996330) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10134610055) (lf 3539321) (lf 8781713142954398154832) (lf 10134610055)) (node (lf 16443023509) (lf 918821190502776862) (lf 16443023509) (lf 16443023509)) (node (lf 1080978823360118984) (lf 9150666047623862812768) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 6493992585651732906004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 46730922074117) (lf 86869874597918) (lf 46730922074117) (lf 46730922074117)) (node (lf 1126002723126591642) (lf 954863182198259752) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007709) (lf 1004410480049553444) (lf 1007709) (lf 1007709)) (node (lf 13872496543862660726840) (lf 1062947379332612146) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 88521357582479) (lf 1080971125838446656) (lf 88521357582479) (lf 88521357582479)) (node (lf 117111478853765) (lf 7600959378354602573878) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876163) (lf 122609505796156) (lf 1876163) (lf 1876163)) (node (lf 3195157) (lf 1044925280483246116) (lf 3195157) (lf 3195157))) (node (node (lf 4094042149) (lf 112155286634520) (lf 4094042149) (lf 4094042149)) (node (lf 12249052440094493458500) (lf 8265060184905422045248) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 136904835915977) (lf 7674638242969750470664) (lf 136904835915977) (lf 136904835915977)) (node (lf 3342667) (lf 8707664940288851722288) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760605869319544422404) (lf 3539327) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 101717107957911) (lf 819742002056183838) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002018649834406084) (lf 1004417075240370184) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16175177937) (lf 8707745989688981749780) (lf 16175177937) (lf 16175177937))) (node (node (lf 2080563219) (lf 123158389325864) (lf 2080563219) (lf 2080563219)) (node (lf 69823216672799) (lf 927847081589604392) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 950356289807319082) (lf 1826971) (lf 1826971)) (node (lf 1007723) (lf 1044939577892864062) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 109964250038344) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 8855392018564662329398) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 720654014831771656) (lf 7047258181) (lf 7047258181)) (node (lf 3195173) (lf 7674638259462424887334) (lf 3195173) (lf 3195173))) (node (node (lf 11476983951) (lf 864793387331960856) (lf 11476983951) (lf 11476983951)) (node (lf 61028331806795) (lf 1080969472141819968) (lf 61028331806795) (lf 61028331806795)) (node (lf 7449960491) (lf 1062924286098374664) (lf 7449960491) (lf 7449960491)) (node (lf 3473749) (lf 8707746005082144538672) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 8781695110963702595632) (lf 155655)) (node (lf 12819161231) (lf 1008908577555300376) (lf 12819161231) (lf 12819161231)) (node (lf 100949364644900102929465358) (lf 9150503904843137646664) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846282987) (lf 7674728314962298044424) (lf 16846282987) (lf 16846282987))) (node (node (lf 13422895238) (lf 10939072536) (lf 13422895238) (lf 13422895238)) (node (lf 105015642742935) (lf 7822257243650597011486) (lf 105015642742935) (lf 105015642742935)) (node (lf 974937) (lf 950352989393338382) (lf 974937) (lf 974937)) (node (lf 8892402629997261095088) (lf 828752502127525924) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 837769597188259894) (lf 10671546503) (lf 10671546503)) (node (lf 106115691372703) (lf 105561572507688) (lf 106115691372703) (lf 106115691372703)) (node (lf 1663131) (lf 116009885728810) (lf 1663131) (lf 1663131)) (node (lf 138004951548090) (lf 1062957274937262148) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 125355399856260) (lf 1117004868713644108) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1008906380545622070) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 7674485120582419595272) (lf 7852564517) (lf 7852564517)) (node (lf 3211559) (lf 7674674288259443916838) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 8707800052675719594040) (lf 7158066364012550996100)) (node (lf 4362477609) (lf 1080973869248479256) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412361) (lf 7822347340931912024140) (lf 53331750412361) (lf 53331750412361)) (node (lf 131957302051044) (lf 1098966279539032078) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 2080497671) (lf 113262784528408) (lf 2080497671) (lf 2080497671)) (node (lf 66524816023593) (lf 8265042151815214858270) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728663) (lf 122606687879206) (lf 1728663) (lf 1728663)) (node (lf 16712114419) (lf 1062940782262845478) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080595979) (lf 1116999922186387510) (lf 2080595979) (lf 2080595979)) (node (lf 1441187618913452080) (lf 113258154016808) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 794719) (lf 1004407182319927344) (lf 794719) (lf 794719)) (node (lf 16175079617) (lf 7674593222366639472676) (lf 16175079617) (lf 16175079617))) (node (node (lf 26940786663433) (lf 1080987068958376032) (lf 26940786663433) (lf 26940786663433)) (node (lf 128106595131529) (lf 9150485882748046737466) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274535) (lf 1071944681372106760) (lf 7047274535) (lf 7047274535)) (node (lf 3424567) (lf 7010555475006696325162) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3539313) (lf 1098992666072973372) (lf 13221666949)) (node (lf 133603213631667) (lf 116556688949272) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858317001) (lf 954876379156611150) (lf 114912858317001) (lf 114912858317001)) (node (lf 16175194319) (lf 1044913185855340558) (lf 16175194319) (lf 16175194319))) (node (node (lf 149538950479886) (lf 837759151492251678) (lf 149538950479886) (lf 149538950479886)) (node (lf 105015911276715) (lf 8855446048566051340318) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120901705) (lf 1004393987374891044) (lf 8120901705) (lf 8120901705)) (node (lf 16712130791) (lf 882802294725836848) (lf 16712130791) (lf 16712130791))) (node (node (lf 1810581) (lf 107214866989114) (lf 1810581) (lf 1810581)) (node (lf 1613893) (lf 8855274924974350483510) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 1004407182856798264) (lf 15101272225) (lf 15101272225)) (node (lf 3547567) (lf 8560081973902582349860) (lf 3547567) (lf 3547567))) (node (node (lf 3959775243) (lf 918821190502694936) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 1080966173606936634) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642281) (lf 8707610875103090622472) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178821) (lf 1071950177185005610) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7305658333200028598407) (lf 3416479) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 134152767963284) (lf 1116979577059868702) (lf 134152767963284) (lf 134152767963284)) (node (lf 942163) (lf 122606285029384) (lf 942163) (lf 942163)) (node (lf 13577312605488242360368) (lf 765693304540315668) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1220755) (lf 107214597963816) (lf 1220755) (lf 1220755)) (node (lf 532541) (lf 864793387331960872) (lf 532541) (lf 532541)) (node (lf 1007691) (lf 1071979317867429924) (lf 1007691) (lf 1007691)) (node (lf 136905775456441) (lf 1062950677867495480) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12953329823) (lf 927851487487967304) (lf 12953329823) (lf 12953329823)) (node (lf 8412634141899923931268) (lf 900819989488533558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892515) (lf 130856849883196) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 8707745998485074772004) (lf 3424537) (lf 3424537))) (node (node (lf 11879669927) (lf 8456044568) (lf 11879669927) (lf 11879669927)) (node (lf 14027432139) (lf 8265069192104676802624) (lf 14027432139) (lf 14027432139)) (node (lf 9150666052579048063176) (lf 7674647250169005228040) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3490125) (lf 9002839867066505691184) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 8707691962986127622194) (lf 1138821)) (node (lf 855780697633505422) (lf 900825483422728216) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 131405666967695) (lf 8855365006862502707272) (lf 131405666967695) (lf 131405666967695)) (node (lf 15772246187) (lf 8781587002582412951560) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171595) (lf 100060054863896) (lf 1171595) (lf 1171595)) (node (lf 9076653869361651925142) (lf 837756400565698590) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778263) (lf 950363984509779982) (lf 778263) (lf 778263)) (node (lf 16846332147) (lf 936838893184614436) (lf 16846332147) (lf 16846332147))) (node (node (lf 31337759301653) (lf 900819985864613942) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 1008916274136809512) (lf 12819325087) (lf 12819325087)) (node (lf 6510321749) (lf 950367284923760682) (lf 6510321749) (lf 6510321749)) (node (lf 1711434936395595836) (lf 1071971071261786192) (lf 1711434936395595836) (lf 1711434936395595836))) (node (node (lf 10847144904496058220550) (lf 954876383787122766) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 7379562422871689527354) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 666607515668217864) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 882796790993616934) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 936853181466918972) (lf 4630585349)) (node (lf 16107700401) (lf 1008918473160097816) (lf 16107700401) (lf 16107700401)) (node (lf 6510223439) (lf 927853681880711244) (lf 6510223439) (lf 6510223439)) (node (lf 131957302001868) (lf 8560027918612425900046) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13892706443) (lf 131948911812632) (lf 13892706443) (lf 13892706443)) (node (lf 11511308769138242404392) (lf 7600977379558972555294) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 2023623) (lf 122607358967856) (lf 2023623) (lf 2023623)) (node (lf 16712114389) (lf 801734202898137130) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269907) (lf 878307492936286266) (lf 1269907) (lf 1269907)) (node (lf 106115288670369) (lf 116556688949288) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843423) (lf 1004417077924724784) (lf 1843423) (lf 1843423)) (node (lf 16107962560) (lf 6789167521225479897124) (lf 16107962560) (lf 16107962560))) (node (node (lf 57727112241161) (lf 1117024659922944112) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 9150503897146556252218) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040927463) (lf 6493992579054663139336) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 8707655929791062081578) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3252619) (lf 1071986461069115452) (lf 2617319431)) (node (lf 16443187379) (lf 1117024657037197336) (lf 16443187379) (lf 16443187379)) (node (lf 132505178595529) (lf 1080977168723214414) (lf 132505178595529) (lf 132505178595529)) (node (lf 1974385) (lf 8781587005880947834894) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 900827138461597726) (lf 3422724115) (lf 3422724115)) (node (lf 138001528610987) (lf 1080950780444147742) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368585) (lf 1004399484933111844) (lf 14564368585) (lf 14564368585)) (node (lf 1117028513516142774) (lf 1071953479075741744) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 34636696870927) (lf 927847087293972544) (lf 34636696870927) (lf 34636696870927)) (node (lf 97926681079912863791333380) (lf 7527136373262611120182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 1062972119954849848) (lf 876645) (lf 876645)) (node (lf 3375377) (lf 828752495416639524) (lf 3375377) (lf 3375377))) (node (node (lf 1053944578863022218) (lf 1080950779503951896) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 13893197963) (lf 7822320312737077985344) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820840) (lf 7231889363602151653384) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3342661) (lf 8560172049193664806954) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677795333) (lf 3539325) (lf 1677795333) (lf 1677795333)) (node (lf 34638441930791) (lf 7379517371482252951582) (lf 34638441930791) (lf 34638441930791)) (node (lf 1728659) (lf 950356287525617672) (lf 1728659) (lf 1728659)) (node (lf 132507192107185) (lf 8707655917696434176020) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1745045) (lf 107215269134376) (lf 1745045) (lf 1745045)) (node (lf 69823350956091) (lf 954865381221548072) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827037) (lf 1004403883113906214) (lf 1827037) (lf 1827037)) (node (lf 136905641238745) (lf 107762877497404) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 123158188531870) (lf 1080973869248479267) (lf 123158188531870) (lf 123158188531870)) (node (lf 5302198343) (lf 9150503894947532996662) (lf 5302198343) (lf 5302198343)) (node (lf 1990851) (lf 1044957721847988286) (lf 1990851) (lf 1990851)) (node (lf 3359007) (lf 9003074047650059616292) (lf 3359007) (lf 3359007))) (node (node (lf 12819243175) (lf 918834384642424856) (lf 12819243175) (lf 12819243175)) (node (lf 14832771277) (lf 8265096213702441074752) (lf 14832771277) (lf 14832771277)) (node (lf 1117024664621465800) (lf 8560117987306438590472) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3440975) (lf 1044931877553012784) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 882806686598266936) (lf 1138823)) (node (lf 1071961176731336846) (lf 1008911876090232856) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297806) (lf 9150539933640156676168) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 925805) (lf 738678309348737038) (lf 925805) (lf 925805))) (node (node (lf 11476787339) (lf 102259078152216) (lf 11476787339) (lf 11476787339)) (node (lf 1515577) (lf 7822284265248361283614) (lf 1515577) (lf 1515577)) (node (lf 103367511432038938879508502) (lf 1071979316391034894) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2007157) (lf 1098968479770247204) (lf 2007157) (lf 2007157))) (node (node (lf 10330428896601853558792) (lf 954870335600754742) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356260921) (lf 954875276826345512) (lf 35738356260921) (lf 35738356260921)) (node (lf 761941) (lf 1062965521945559082) (lf 761941) (lf 761941)) (node (lf 14093884496544902529118) (lf 1099005863165591656) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15503646887) (lf 113262784921678) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485877768) (lf 8265006138411358617658) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676901) (lf 792721504474628104) (lf 15906676901) (lf 15906676901)) (node (lf 3326251) (lf 1098969576328626214) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122437) (lf 3244399) (lf 936856480001851452) (lf 1122437)) (node (lf 11289920813158002606098) (lf 954876376337989656) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62128917192781) (lf 954875279644983372) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 8707628892800135020558) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892837519) (lf 136352529055768) (lf 13892837519) (lf 13892837519)) (node (lf 16711688377) (lf 918821193858514974) (lf 16711688377) (lf 16711688377)) (node (lf 1777753) (lf 14966587452) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 1044928582776586282) (lf 8121147507) (lf 8121147507))) (node (node (lf 10671579275) (lf 927848738104918074) (lf 10671579275) (lf 10671579275)) (node (lf 869299194036617376) (lf 1117024657037197352) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 12986944728738600517712) (lf 1062972119417978928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 8560054952304818077732) (lf 3195139) (lf 3195139))) (node (node (lf 31338833158153) (lf 131949851967555) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769480) (lf 927843786276061242) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577847527) (lf 8560027915313891016712) (lf 16577847527) (lf 16577847527)) (node (lf 3350935) (lf 7231952432688632627242) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3449251) (lf 8707800059272789360708) (lf 10134560903)) (node (lf 12416491669) (lf 837756396002148382) (lf 12416491669) (lf 12416491669)) (node (lf 132506252353741) (lf 1008922873220038740) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856913489) (lf 792721505279934484) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1126004372998078634) (lf 900819985864507432) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 122606552842276) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164312) (lf 855781796473192498) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399822) (lf 1008911880586788928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907840344261) (lf 8855301946572114755638) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 116011630624828) (lf 1892581) (lf 1892581)) (node (lf 3490065) (lf 855774093315112996) (lf 3490065) (lf 3490065))) (node (node (lf 4093992997) (lf 102258474024984) (lf 4093992997) (lf 4093992997)) (node (lf 59928551710789) (lf 900825487046672448) (lf 59928551710789) (lf 59928551710789)) (node (lf 108807751488355205353373736) (lf 6789194527430081380360) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3424585) (lf 8707908131370195288106) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4899151881) (lf 3441023) (lf 4899151881) (lf 4899151881)) (node (lf 93696104730988573316399126) (lf 8264961087021922041886) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762089264516544363790356) (lf 116007604027400) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16175177961) (lf 936830091722719252) (lf 16175177961) (lf 16175177961))) (node (node (lf 2080579607) (lf 113262784528424) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 102263037575208) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810587) (lf 1044957720237375526) (lf 1810587) (lf 1810587)) (node (lf 9187586568371679461560) (lf 130852622024764) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 417827) (lf 1117002669690388552) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 9150512902146787754038) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 1062977070374420584) (lf 1876069) (lf 1876069)) (node (lf 3490079) (lf 6789194543922755797030) (lf 3490079) (lf 3490079))) (node (node (lf 16040583345) (lf 1080963973643681816) (lf 16040583345) (lf 16040583345)) (node (lf 15906611405) (lf 9150593972437638709312) (lf 15906611405) (lf 15906611405)) (node (lf 7315742795) (lf 882780298319200264) (lf 7315742795) (lf 7315742795)) (node (lf 3375445) (lf 8707718983484380266544) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204363) (lf 3162467) (lf 1071957873766400056) (lf 1204363)) (node (lf 401449) (lf 918844280247222296) (lf 401449) (lf 401449)) (node (lf 44535523156041) (lf 1008916276150272072) (lf 44535523156041) (lf 44535523156041)) (node (lf 893005) (lf 855771899660582926) (lf 893005) (lf 893005))) (node (node (lf 1679493) (lf 109955994902552) (lf 1679493) (lf 1679493)) (node (lf 31339772715033) (lf 864777998329970718) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023641) (lf 116008409333780) (lf 2023641) (lf 2023641)) (node (lf 8121131109) (lf 91270203015206) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573028832560988168) (lf 1080963973643788342) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11806208975238779568176) (lf 112158642372648) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1843421) (lf 1098994318964588586) (lf 1843421) (lf 1843421)) (node (lf 115457101795695841518534718) (lf 6272640672762163413028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 31338833174565) (lf 1117009268907638868) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 7600959380553625829434) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 882793497022201864) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3227955) (lf 8707908129171172032550) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1220741) (lf 3408241) (lf 1098986069003108412) (lf 1220741)) (node (lf 16308953267) (lf 113258154016792) (lf 16308953267) (lf 16308953267)) (node (lf 6510223433) (lf 9150666036628746534988) (lf 6510223433) (lf 6510223433)) (node (lf 132507192090831) (lf 8707691943194918322190) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 5436219407) (lf 13087260696) (lf 5436219407) (lf 5436219407)) (node (lf 34638710399019) (lf 8265096195010743402526) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 127558315409512) (lf 5973385241) (lf 5973385241)) (node (lf 8523800691) (lf 801737501433020464) (lf 8523800691) (lf 8523800691))) (node (node (lf 1319067) (lf 1080966176089964602) (lf 1319067) (lf 1319067)) (node (lf 614467) (lf 7379535399074901999670) (lf 614467) (lf 614467)) (node (lf 1585320401457315920) (lf 116010422599730) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 792723698397610020) (lf 3293443) (lf 3293443))) (node (node (lf 57728186064937) (lf 819741997224149016) (lf 57728186064937) (lf 57728186064937)) (node (lf 7181279307) (lf 8855446063959214129210) (lf 7181279307) (lf 7181279307)) (node (lf 1908841) (lf 6789149491433807593480) (lf 1908841) (lf 1908841)) (node (lf 3473729) (lf 882798990016872490) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11208351879) (lf 3187075) (lf 9003074071839315427408) (lf 11208351879)) (node (lf 101167016476820) (lf 927828389891735582) (lf 101167016476820) (lf 101167016476820)) (node (lf 1080987069898670284) (lf 1080987064327864416) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 747678906030800916) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243006692703223812) (lf 107212987940894) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 9224227823600260169882) (lf 1008906378532012072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761883) (lf 1004417077119418404) (lf 761883) (lf 761883)) (node (lf 13872496542763149099064) (lf 101165807665208) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 8191075032088930599054) (lf 1116999922857476160) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377247941) (lf 7822320307239519846454) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876131) (lf 127557509644348) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 1062939679261163556) (lf 3277077) (lf 3277077))) (node (node (lf 7315267621) (lf 116553870016536) (lf 7315267621) (lf 7315267621)) (node (lf 12249124497688531386436) (lf 8855355995265201438784) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 136905372803301) (lf 8560081958509419560968) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375437) (lf 828759092486406192) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9195012228) (lf 107215269134371) (lf 9195012228) (lf 9195012228)) (node (lf 135802102669491) (lf 7084387480700872769566) (lf 135802102669491) (lf 135802102669491)) (node (lf 8117540287063797563540) (lf 1044957718224109576) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16175177905) (lf 8707800032884510294036) (lf 16175177905) (lf 16175177905))) (node (node (lf 2080563207) (lf 131954482479144) (lf 2080563207) (lf 2080563207)) (node (lf 106115691405495) (lf 954868679756480552) (lf 106115691405495) (lf 106115691405495)) (node (lf 1728715) (lf 1004399485335765034) (lf 1728715) (lf 1728715)) (node (lf 1007675) (lf 1062953976402378814) (lf 1007675) (lf 1007675))) (node (node (lf 1466531) (lf 927853686511222860) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 9150539923744552026166) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 6051171642093026263048) (lf 7047258149) (lf 7047258149)) (node (lf 3260709) (lf 8560081975002093977638) (lf 3260709) (lf 3260709))) (node (node (lf 16040419495) (lf 900822184887795736) (lf 16040419495) (lf 16040419495)) (node (lf 61028331806791) (lf 1116998269160849472) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 1071931485487333384) (lf 16040960235) (lf 16040960235)) (node (lf 3490133) (lf 8560226095687728234544) (lf 3490133) (lf 3490133)))))) (node (node (node (node (node (lf 548883) (lf 3359067) (lf 9003056039848619868208) (lf 548883)) (node (lf 16040583335) (lf 1080966172666970136) (lf 16040583335) (lf 16040583335)) (node (lf 100949364644900102929432590) (lf 918844283602698312) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 9002893888271801679880) (lf 16040943819) (lf 16040943819))) (node (node (lf 13422895236) (lf 13086556184) (lf 13422895236) (lf 13422895236)) (node (lf 135802505322663) (lf 8264979101420431556638) (lf 135802505322663) (lf 135802505322663)) (node (lf 729111) (lf 1004396184921784334) (lf 729111) (lf 729111)) (node (lf 7852679219) (lf 90170691387428) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282224791) (lf 878304194132918326) (lf 12282224791) (lf 12282224791)) (node (lf 12953575583) (lf 918844280247222312) (lf 12953575583) (lf 12953575583)) (node (lf 2056347) (lf 122606955495466) (lf 2056347) (lf 2056347)) (node (lf 8255348797) (lf 1071964474192019524) (lf 8255348797) (lf 8255348797))) (node (node (lf 1368103) (lf 1117004870861127756) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 9150666024534118629430) (lf 57729796874309) (lf 57729796874309)) (node (lf 6778560549) (lf 8559928836122088685576) (lf 6778560549) (lf 6778560549)) (node (lf 3227943) (lf 8560118003799113007142) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1089541) (lf 3342691) (lf 8707908139066776682552) (lf 1089541)) (node (lf 7583703081) (lf 1117002666804314136) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434569) (lf 8265069198701746569292) (lf 62127843434569) (lf 62127843434569)) (node (lf 1080994218402152652) (lf 6125057700878335901710) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301854223) (lf 116559171977240) (lf 5301854223) (lf 5301854223)) (node (lf 66524816023577) (lf 8855337962174994251806) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827015) (lf 116009886548010) (lf 1827015) (lf 1827015)) (node (lf 16443662549) (lf 1071947981517602854) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959676955) (lf 100066497904694) (lf 3959676955) (lf 3959676955)) (node (lf 12953575609) (lf 1008922871206674472) (lf 12953575609) (lf 12953575609)) (node (lf 778319) (lf 950367285326413872) (lf 778319) (lf 778319)) (node (lf 16644964576) (lf 8560036937906308562980) (lf 16644964576) (lf 16644964576))) (node (node (lf 57727649128487) (lf 1117015865977405536) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668971721) (lf 900822188511789114) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449927751) (lf 1098966279136378888) (lf 7449927751) (lf 7449927751)) (node (lf 3506487) (lf 7231916403891613597738) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13221798021) (lf 3424627) (lf 1062977062656868412) (lf 13221798021)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573325) (lf 8855446074954330406990) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040943823) (lf 1062927584633257998) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331226120) (lf 878304192522305566) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 105015911276699) (lf 9150593953745941037086) (lf 105015911276699) (lf 105015911276699)) (node (lf 5973286937) (lf 950352990869733412) (lf 5973286937) (lf 5973286937)) (node (lf 16712130743) (lf 936845490254381104) (lf 16712130743) (lf 16712130743))) (node (node (lf 120957017735316) (lf 900825489529700416) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734412161093) (lf 9150422830154240180278) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 1044951124375568440) (lf 15101206689) (lf 15101206689)) (node (lf 3178761) (lf 8707655926492527198244) (lf 3178761) (lf 3178761))) (node (node (lf 10994736881380117200906) (lf 927828389891653656) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772262603) (lf 1116994970625966138) (lf 15772262603) (lf 15772262603)) (node (lf 62129453998121) (lf 6494019600652427411464) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195205) (lf 1098971775351881770) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1122313) (lf 3441021) (lf 1122313) (lf 1122313)) (node (lf 1499191) (lf 86869874638878) (lf 1499191) (lf 1499191)) (node (lf 1745107) (lf 1004392885984198664) (lf 1745107) (lf 1745107)) (node (lf 13577312604388730732592) (lf 7674611227969055965204) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 14295408787) (lf 102265520603176) (lf 14295408787) (lf 14295408787)) (node (lf 1564735) (lf 900822184887795752) (lf 1564735) (lf 1564735)) (node (lf 614427) (lf 1098994318561935396) (lf 614427) (lf 614427)) (node (lf 16712114409) (lf 1071957877122252856) (lf 16712114409) (lf 16712114409))) (node (node (lf 15100813471) (lf 954873083104755784) (lf 15100813471) (lf 15100813471)) (node (lf 8412670170696942895236) (lf 7822338321638029361206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990891) (lf 134154579509308) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 8560226089090658467876) (lf 3473689) (lf 3473689))) (node (node (lf 12819243179) (lf 837769590141796376) (lf 12819243179) (lf 12819243179)) (node (lf 13758980293) (lf 8855365002464456196160) (lf 13758980293) (lf 13758980293)) (node (lf 1117024664621465828) (lf 828737102253850632) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3539277) (lf 855780690384879664) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 882803388063383602) (lf 1204357)) (node (lf 1071961176731369638) (lf 918839882200645656) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 113813078204559) (lf 9150512912042392404040) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224444023324234301610) (lf 9002947931467330224136) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1269899) (lf 107214597963800) (lf 1269899) (lf 1269899)) (node (lf 9076626847213796245654) (lf 7379562407478526738462) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 974919) (lf 1004417075643023374) (lf 974919) (lf 974919)) (node (lf 16443662515) (lf 1044925284241702948) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759301641) (lf 900827140072210486) (lf 31337759301641) (lf 31337759301641)) (node (lf 12819292319) (lf 1080973869248479272) (lf 12819292319) (lf 12819292319)) (node (lf 6510321741) (lf 950373881993625642) (lf 6510321741) (lf 6510321741)) (node (lf 1711434936395464764) (lf 1098992669026058320) (lf 1711434936395464764) (lf 1711434936395464764))) (node (node (lf 88859811120682653817520134) (lf 1008919579315667022) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 7527136375461634375738) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 7674512142180183867400) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 936839987327369254) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483200005) (lf 3342697) (lf 1044939574134423612) (lf 2483200005)) (node (lf 1466419) (lf 1080976068271767576) (lf 1466419) (lf 1466419)) (node (lf 7583965263) (lf 8265096220299510841420) (lf 7583965263) (lf 7583965263)) (node (lf 1957999) (lf 8707601871202370748430) (lf 1957999) (lf 1957999))) (node (node (lf 10671480967) (lf 131952334995480) (lf 10671480967) (lf 10671480967)) (node (lf 12953526455) (lf 7822338308443889827870) (lf 12953526455) (lf 12953526455)) (node (lf 1630359) (lf 116010826072120) (lf 1630359) (lf 1630359)) (node (lf 16443547861) (lf 93469226270762) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269899) (lf 900822190994817082) (lf 1269899) (lf 1269899)) (node (lf 12953526449) (lf 1080987063388209192) (lf 12953526449) (lf 12953526449)) (node (lf 1827023) (lf 1044951123838697520) (lf 1827023) (lf 1827023)) (node (lf 136355549806784) (lf 765702100633337892) (lf 136355549806784) (lf 136355549806784))) (node (node (lf 31339370061861) (lf 1117024662070427760) (lf 31339370061861) (lf 31339370061861)) (node (lf 7969930299079227113608) (lf 918836587021303866) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577798375) (lf 6789140484234552836104) (lf 16577798375) (lf 16577798375)) (node (lf 3359035) (lf 8781442906086034505770) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 1099008059235991612) (lf 2617368583)) (node (lf 12013838485) (lf 131949851967512) (lf 12013838485) (lf 12013838485)) (node (lf 132506252353743) (lf 1117005965742243918) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 9002947934765865107470) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 10134659219) (lf 10134659219)) (node (lf 102816351084699) (lf 1116979577463177246) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885013) (lf 950360687451242532) (lf 16711885013) (lf 16711885013)) (node (lf 2039929) (lf 1098975076840013872) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 927848738507571264) (lf 34636696838159) (lf 34636696838159)) (node (lf 97926681115941660810297348) (lf 7600923349557583544374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 1071972722139840568) (lf 876647) (lf 876647)) (node (lf 3408145) (lf 7674674287159932289060) (lf 3408145) (lf 3408145))) (node (node (lf 3288686629) (lf 1116979577059786776) (lf 3288686629) (lf 3288686629)) (node (lf 8634004080183119200394) (lf 8265042170506912530496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 7674611221371986198536) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3293511) (lf 8707746001783609655338) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4899020805) (lf 3359103) (lf 4899020805) (lf 4899020805)) (node (lf 34638307680295) (lf 7527091324072197799966) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1004399483054063624) (lf 1744981) (lf 1744981)) (node (lf 16175194345) (lf 828743699323617300) (lf 16175194345) (lf 16175194345))) (node (node (lf 14295408773) (lf 109962102112296) (lf 14295408773) (lf 14295408773)) (node (lf 35738356211743) (lf 1008908577555300392) (lf 35738356211743) (lf 35738356211743)) (node (lf 1810643) (lf 116009617293350) (lf 1810643) (lf 1810643)) (node (lf 16712016057) (lf 114359947362364) (lf 16712016057) (lf 16712016057))) (node (node (lf 303139) (lf 1080973872671359048) (lf 303139) (lf 303139)) (node (lf 5302181895) (lf 918834387998048310) (lf 5302181895) (lf 5302181895)) (node (lf 1990819) (lf 1062972120357503038) (lf 1990819) (lf 1990819)) (node (lf 3408159) (lf 6494019617145101828134) (lf 3408159) (lf 3408159))) (node (node (lf 11879637135) (lf 927841584031383576) (lf 11879637135) (lf 11879637135)) (node (lf 15906513101) (lf 8855392024062220468288) (lf 15906513101) (lf 15906513101)) (node (lf 1117024664621449416) (lf 8707691939896383438856) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3457359) (lf 1062946276330930224) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 936849882932019256) (lf 1204359)) (node (lf 1071961176328683662) (lf 1080969471201902616) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092566125265038) (lf 954873080621727816) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584194637) (lf 792721504877281294) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 107214866432024) (lf 11476885643) (lf 11476885643)) (node (lf 35737953558569) (lf 8265006123018195828766) (lf 35737953558569) (lf 35737953558569)) (node (lf 1777875) (lf 950352989795991572) (lf 1777875) (lf 1777875)) (node (lf 8121131123) (lf 792724804620124198) (lf 8121131123) (lf 8121131123))) (node (node (lf 10330573011789929414664) (lf 1008913531129298998) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356260913) (lf 1008918473160097832) (lf 35738356260913) (lf 35738356260913)) (node (lf 761933) (lf 1062972119015325738) (lf 761933) (lf 761933)) (node (lf 14093884496544902398014) (lf 1071986464424575084) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15503515783) (lf 1008922877850550356) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485861384) (lf 8855301948771138011194) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443547845) (lf 828750301493657608) (lf 16443547845) (lf 16443547845)) (node (lf 3457325) (lf 8707718977986822127654) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10000343173) (lf 3285391) (lf 1044942872669356092) (lf 10000343173)) (node (lf 11289920815357025861650) (lf 1008919572671741976) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6510223437) (lf 8855446073854818779212) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291535) (lf 792711603769704462) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 927828394254614662) (lf 8456003608) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 136352328261814) (lf 8855364983772758523934) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510288981) (lf 122608298491966) (lf 6510288981) (lf 6510288981)) (node (lf 8523817079) (lf 1062942981286101034) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550660251) (lf 954865381221548067) (lf 12550660251) (lf 12550660251)) (node (lf 1597507) (lf 131949851967528) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 1071972721602969648) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 8707628904894762926116) (lf 3227907) (lf 3227907))) (node (node (lf 57728185999397) (lf 131954482593904) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443753096) (lf 8265096210403906191418) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577781927) (lf 8707601867903835865096) (lf 16577781927) (lf 16577781927)) (node (lf 3375425) (lf 8707691958588081111082) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208302727) (lf 3473785) (lf 8707908152260916215888) (lf 11208302727)) (node (lf 16443187365) (lf 864777994169024542) (lf 16443187365) (lf 16443187365)) (node (lf 132506252353737) (lf 9150666041026793046100) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913457) (lf 87970862825492) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 1126004372998078618) (lf 918834384642424872) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1117015867454554312) (lf 950363985986175012) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 13872496543863466164280) (lf 936846589766008882) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10551960982613777367054) (lf 1008913531800387648) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 112713432342661) (lf 9150449851752004452406) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 122608700391484) (lf 1925349) (lf 1925349)) (node (lf 3522833) (lf 882795691481989156) (lf 3522833) (lf 3522833))) (node (node (lf 7315218469) (lf 105557411561496) (lf 7315218469) (lf 7315218469)) (node (lf 59928820162629) (lf 7600977398250670227520) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803303) (lf 792708305234821128) (lf 136905372803303) (lf 136905372803303)) (node (lf 3457353) (lf 9003074050948594499626) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899282953) (lf 3473791) (lf 4899282953) (lf 4899282953)) (node (lf 105015777091763) (lf 8855256897381701435422) (lf 105015777091763) (lf 105015777091763)) (node (lf 102762974726248130400632852) (lf 122604673794056) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507057856721) (lf 1044916484390223892) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1677910023) (lf 116561319460904) (lf 1677910023) (lf 1677910023)) (node (lf 69823216705591) (lf 900825483422728232) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827019) (lf 1062965521677123622) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 134151156957244) (lf 2056315) (lf 2056315))) (node (node (lf 1351843) (lf 1117002671837872200) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 927841587252805686) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 1099005866588143720) (lf 7315726437) (lf 7315726437)) (node (lf 3522847) (lf 792724797909237798) (lf 3522847) (lf 3522847))) (node (node (lf 16040468623) (lf 1116992771199516696) (lf 16040468623) (lf 16040468623)) (node (lf 8707854109071898132676) (lf 1008911878103760960) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742763) (lf 936823494652952584) (lf 7315742763) (lf 7315742763)) (node (lf 3391829) (lf 7674728336952530599984) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335435) (lf 3195235) (lf 1098979471933276216) (lf 1335435)) (node (lf 532529) (lf 927851479636181016) (lf 532529) (lf 532529)) (node (lf 53331750412365) (lf 9150666034429723279432) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057873101) (lf 936836692953399310) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 13691338884) (lf 109955995164696) (lf 13691338884) (lf 13691338884)) (node (lf 66524279136297) (lf 7527172388865490616350) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777815) (lf 1062965520469164052) (lf 1777815) (lf 1777815)) (node (lf 8121131093) (lf 855775199403425830) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330573028832560971784) (lf 1080971125167358006) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047702584) (lf 1008919572671741992) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 14832804045) (lf 1004403883784994864) (lf 14832804045) (lf 14832804045)) (node (lf 16712081633) (lf 6494001601647080685604) (lf 16712081633) (lf 16712081633))) (node (node (lf 22542605918217) (lf 116559172321364) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 7822320309438543102010) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 936836692550746120) (lf 1892455) (lf 1892455)) (node (lf 3277107) (lf 9003074048749571244070) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1351813) (lf 3457393) (lf 1044949469739221052) (lf 1351813)) (node (lf 12550824083) (lf 1008922871206674456) (lf 12550824083) (lf 12550824083)) (node (lf 7583965257) (lf 1080976069211586636) (lf 7583965257) (lf 7583965257)) (node (lf 16175194347) (lf 9002839848374808018958) (lf 16175194347) (lf 16175194347))) (node (node (lf 5436219401) (lf 107212987236382) (lf 5436219401) (lf 5436219401)) (node (lf 33539064487979) (lf 8855392005370522796062) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510288969) (lf 129756533358700) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 828759099197292592) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269909) (lf 1080971125435793466) (lf 1269909) (lf 1269909)) (node (lf 1614019) (lf 7600896327959819272246) (lf 1614019) (lf 1614019)) (node (lf 15101305041) (lf 1062965522482430002) (lf 15101305041) (lf 15101305041)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 57727649128457) (lf 837756396002066456) (lf 57727649128457) (lf 57727649128457)) (node (lf 7181295691) (lf 9150593969139103825978) (lf 7181295691) (lf 7181295691)) (node (lf 66527500738633) (lf 747672308961034248) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506497) (lf 936842186350624810) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 8781713156148537688168) (lf 13355835527)) (node (lf 134152768077988) (lf 954849988058611742) (lf 134152768077988) (lf 134152768077988)) (node (lf 1080987069898670280) (lf 1117015861346893920) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722499121) (lf 7674593213570546450452) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1243039678253408274) (lf 100059182333987) (lf 1243039678253408274) (lf 1243039678253408274)) (node (lf 4362575931) (lf 1080963973643681832) (lf 4362575931) (lf 4362575931)) (node (lf 680011) (lf 1044957720103157796) (lf 680011) (lf 680011)) (node (lf 16712130805) (lf 855785095008075832) (lf 16712130805) (lf 16712130805))) (node (node (lf 8191210140627843104918) (lf 107215269642304) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111747289221) (lf 8265042165009354391606) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925351) (lf 127558314950716) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 1071946878650122276) (lf 3293461) (lf 3293461))) (node (node (lf 7315365937) (lf 123151745089560) (lf 7315365937) (lf 7315365937)) (node (lf 12249124504285802504266) (lf 9150503900445091135552) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 132506789388489) (lf 8707655911099364409352) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391821) (lf 7674674293757002055728) (lf 3391821) (lf 3391821)))) (node (node (node (lf 109960357789828) (lf 113262784528419) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091751) (lf 7379535385880762466334) (lf 105015777091751) (lf 105015777091751)) (node (lf 9003002018649834406036) (lf 1062965519663857672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175145169) (lf 747687708834709540) (lf 16175145169) (lf 16175145169))) (node (node (lf 3691241495) (lf 136352529055784) (lf 3691241495) (lf 3691241495)) (node (lf 12953575611) (lf 1008911876090232872) (lf 12953575611) (lf 12953575611)) (node (lf 2056403) (lf 950357389318963242) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 1098982773421408318) (lf 8523833403) (lf 8523833403))) (node (node (lf 1351717) (lf 954875282128011340) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 954863185017077814) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 6124958618387998687240) (lf 7315693637) (lf 7315693637)) (node (lf 3309861) (lf 8707655927592038826022) (lf 3309861) (lf 3309861))) (node (node (lf 12819193999) (lf 918836583665713176) (lf 12819193999) (lf 12819193999)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846266603) (lf 1098953083654209544) (lf 16846266603) (lf 16846266603)) (node (lf 3539285) (lf 8707800048277673082928) (lf 3539285) (lf 3539285)))))))
set_option maxRecDepth 524288 in
private def p34752 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dd48a18320a2cb119c28f847ea2c7119c23f516186a611ea8afc5890c49457676f831b1d85456e233847aa103206440b4087a1020462042c0850016021a8acc4870a71455e03a8390a2ab1a943558572a2a708e416951518dfa0b84387514f84720b5a880c52922014536438880ea29714c4182810702bd440629c880f10e21db44379100a2930c2416b510b897a118c8855147a0de0c7c8a2c817228720643df510fa21e1fda8a0c6f920de44bc89fc80f227b21c4437513b8d8e041c89cc23905620a3289bc5290d820bc438b513581ae051a899c80f20dd44c63758334a25f14a436082fb0e2d44b60e58572a2570c2c0839074a2530654149512789ba1c3a892c4c30a71448e38b912190de21c43db831ea23f0dcc1da511da12e1c3a88dc86510c5446629582eb024e054a88bc7fd103221ac38747d390ca1f4a3fcc8550ff1445623184b708ee426483751138a521be463d87172223218c887c86510e5442e23b811922131fdc4328762a203054c2498716a1fb1c3c29c9097a12e218a87dc239051943e640c8774a1ef019c0634e0f8db2382e40b881910b1380618f8dc18eda361643887b698f71be4387462d8a5a18b263cc4cd0a4211f2410c51f06a611f23cfc2a7099204722dcc3cd211516de2dc85b709651e4e0bc85b921f1001e8618db3000e43ea2cfc8590b0b20643b443b78b12179a1b4c58b0bcd05be0bd9110800f44247008e051bca43f47028de506d2383c34390c31b6616148848e0102de31e463d90f71b9e1e4c6e0817903e207bc1db8e0d1b0a02240e38791109a1e744108233046e099c13480071bd6154c0eb859f0b42382c0cc8e090f06018c03086e50de612ca3c9d0f71b9e38146f283691c1e1a1c8618db3221238040b7826f04661e7c41b87890f2644046c281f71c1a17ec2d49112a20302240279101038d43de7028de506d2383c34390c31b664424700816f03d207940f58d851b823834137804f0b5208cc865819086d3430c6d983690aea16042be8e0b1c1219e4866910a876f07940f890f71b9d0da61b483b71c1543f615d8df6876f430c87e8db286d30da48878e09076e37da0c0c16f03010ede8848e011c0a37948618db302de07546e781e903ca36146e0804f04de06841db910d0301443e33c910f0459444e0c88003038d44266fb91132212373a889d0c31b66079c87dd0fb1bb5444604881cc812f025c284510f8666367a3c1c6790b1216cc2f3418b82de1ea43d6885d106e1e0c3be818b0312152c0008180a213430c0ea8db2a203153c0c84e05a18636cc7028e0b21fb07846fb4e05a20243f40988e04a1fb44048618db305a24422702cc7918f6441c70247cb901a1f2a702d10b0c0643f48618db302de07940f581e91b8238346c285a9009e19f431385750b2616247028e09006606840c0818d221b209c3bc510ba18636cc884cdcf03aa37da883c3e907ea1422882c3750769440e1f38508a20305f48618db31bee07540f08dcf1c16435604890d4a1ff0ddc0124d8f867211c41a743698b22430c6d98027006600bc7028d8f067e11e41b450fd9bb6430c6d990fb83b637da87cc06303314276022909c827717f43124139827604e401250f78bf63832399c733001143d609c82d68e6b1cd400450f38b2a1892878c3f30c5543be3058508a1db0cfc1b4c3f306d143ae19c858308e20d423ccc85d0f311dae08e87458e8a1daa02fc05f096543a619f8368a1cf018c259484b8f9220dc425478f8f1e21743e2482790ba1e0a3c3c5ad0dce179a39cc7390f0d1d0e2a98743104d439631190e38bfe180428450c3a1ba383c0bb803f030a165486150e1819a08c286fc13105ad43762cc90d182ee434286dc33f008e166c1b250d98ace189286bc33f008e166c1b350d58c0607323afc17103151cfe39f875ea1a705dc2c790d1807e0612867c85d0f1d43363018624a1971e143cdc85f0f35432624f8290a18f1334862c52108fd430e6fb87091c1543060bb80470b36061285fc60d01320732316c51909961522314c6290aae18b285ec8710ed942ee56580a7189542e6152829b054e274a4f4c29f055227a285bc04d0b4a063285acb350d3e2ca2859c68f0b161ac2858c32310a621543dd50ada15a296455485c5154d42be42087d6a15b42b453285c314c542b62e385c9159517be33f85ed8bde15542f650ab834e066c6da50a98a5a111c1e28412a14f04ac0ae508d8a5e4232852c17102de05cc78e50a38c0e192a850c2db213f1c0c3808572a0ef41dc0b1813500490ede2d2818e87630edc24d83b0a13b0cfc23c859706d1181e30386050a11426e096812f0049426640885d590ca1fda2e9c5d50a96174a84bc865102142561dd83daa1270f3420c448d8926123438b50918a5e0dcc1e284450825423e296844b211b0dcc20b508b86e614b42258412a1130f141fb50879b7637540d58ddca10b14ac26480f5054e055c841c11d21031db44388760a0ff14ac09386ff02aa41f638b907b8eea206443c47f38c1a142216ac7c710be1fca169c2d50a0e0b4a83cc5a10bf618ea83bc1010266058a83ac13702bd10ee19c843b086a0d32839c4c905421b62838c6550ca2411a837c525096e143429c506d8256057a835c0ff02a541a62928441098614f2833c50f0a4a10dc29ac4c30a69419604780930a11) (ReplayFast.packedGroup 6 0x1c5238ec5290e3910262938408880f149c20344018a4e1002202c52708091d0640c87408eab20643aa47d990321f6239bc84d0e6d200e42f88028e6b217c39a47c790be1f1a3adc85f0eb51dee42f877a8fc721043f1479790821e5a3a9c8410ea51a2642a8688892b215424a47df90aa214a3e7c8650f9d1f6e43287de8f6b21c43ed47af90e21eba1e1c7b5078520763da8838901b1ed441747cd8f6a1f321b8c80d06e11d2e406874a8f5b20dc3d6475d906e1d72403c85d100d1cce42e8732901721744184689908e1a22404c8490d11154e4118552900f20742a94805904a154a401c81f0aa513ae40584ea8fb7201c27547cf901213aa24ac80309291d06402849487871f6c1e143718f9e0dc2004c74100111cee39d80088e6f1cdc00452438d6e474637f812723a149062d2818f82e2063a91fc0ff02a714ac0a9523d898614de2928536a2c3133428f91608e3714a438d50738d7641ca63cc46718f143ae01890eaa14f14c485350938a5e424a1b0c33f06c10d9e19f83668d2711ac34940d588da03520c2c177030906660bc81988a9314b42a4448188ce120223ec46708f90f3e1a183ce86c70cfc1b14365867e0d92209c52f08250dfe1a0837e839b05ec0e644158a5e1052208c52f0821105e2978416883314bc20c4db3a18636ca6f2ce051bc9091e0be8246a0db14c4836415d8a6205720afc53102bd05862988160902f134440b51cb8616472a8c6c165231943560bd90d4a17f05ec85f51c38d6e470a91dc4d50bc61bd291cc12b246f041c18781638a62058a1c9c5bd072511fe267852108ce03b423f52358c263b92919c375096548c60a884e7080511fe356847ea45f03e429ac4c30a4a04748ba8534a45b130c837876b8ed6206a915d1a10db148a601a807ca44f162c35885610bcd11ee2e4847aa44b14bc1b984b2a44706b4791522180ce0d141d7439f873e12ca8fdc30b020e0a32892c4711a71215e2de83ac902f14b428d84510a911f9643587d790321f923e9c7c310d51da61b6909507221f4c3ef47658a4a449440b88131032215442c876523f511ee233807909920aa442b8493091e04743b38769108220643eb885907261b741a2869508f547ee26482a900f217248fd45398a4a14e290fc29f0d761b6290ec8630e1d475607a91d490af119c26482a90b92486c36d849110ae216442088190fae1da41c98115068a035c23e521b89920aa403c85c9243304742cf86daa42f146c22383f6a42b14ac07a8152a42745cc08e4d859b0a0c8a908c0d722c5483e2e486daa41b1edc19047d590aa1f52905d17502294826263811ca3f747ec08e51b18a521bfc8d8486f90e214a443787168f3b21343ce52079c161b6a902c6ff0a520bdc3608716a2034404243848520f9480e26086ff05f24402900c29f23ff1aec36d51fd818a06ec061447588c611d28d7c52b235d47ee24986daa3f320ec33251f786da0e528fac11f0e9947ce0bb825ea3e30d1c1c747fd84be1ff4130473d8012203439e517b8a5645ea8f7c0f5023147b6039811ca0d714ac17d906aa3d7118c06b84768ffb010c0c247e9887e3ff23e1c8190ff91d5e3e187568ea304548b98750823f21c43f44115823e121c08a51e9a27a20ea8f3c11923cb45cc3dd516188ce4582410c4671041478e2e484c500ee0db42148394a3c3206c8efc7c106494776178831e907f210441f51db8f6e0c8a843cf7d0382421a8ecc0670769475e226908ca3ab1bf435b91d09c0314ac70051c18db2218e8e088629b830bac07a831f1b8244628e9d11b0f71474617c907d8a5241f28e2c4c92389473e8d586d8a24714a489151cd83fa0a228b6c0e9004903be077916ca39714c4083813702c547261e28508a38f099413c8262a327149428886f923251fde28a87f6a38b04648e1c59f0db147064328850a37f08e4169828b83ca0a2614484b105151fde37c86b708c612ec34f87f6a37b460c36a507da0fa054a8ddc4f309ea0b5a8dcc4630d3e11da895c531225546de170831ea36b035c8d9c131028d46c635b82ed224546be0a98dc1064546b66c283208fef11dc3fb87fd10ca2064428887310d61b5438a864f0e1546ae2ea8850a3531adc88950fd8a4a130428890fca18f119c86347b190ca1ec28d3c463068e11ca8d2c035013d1e8e43887a2a347214436c51a1a27a213a8cfc36d100321c44008494a33b451419150c588ce43128cdc4e9225d456637c915922691f063e187c0a26b1d8489a8118a33321dc3f7c8410fdd465e03a811ca32b12b41d9507b8a560bec83d51938e2e44fc29c51878a5a059c8c3512da13e44b28c8c23904c1463e17e8334a31b04ac8a5518b88d61422896c30905ae0b64122912c8bd316cc2f4518980ea001a8c3c107061e41b28c2c0a90049460e2478394a3031be4897517f8922045a8bec075022d41d62989074a0f71be483d906aa0eb0c0483a515990e221bc89b476d8f6e1efc43888190eda205c8ac8152a2f7449407a881b02a61dde3e18776a2f30c2414647a590aa1e928bbc11922eb204c8b9c8550ec945c636286c30ae545be28e9162a0f741ec897516d81ce0092700ce0102a545ae43288630e2145a63db87bf10e220643b6881702a6137429c512185e2448489b4d859b0a21ba8b3c531061a41d28a6d14d0ed9450e2c485e88eeb)) (q (ReplayFast.packedGroup 6 0x21c91f52d986da4b629d8c6bb27194ebe30e87109f87073c0ee81db1f854eb60ea81d71fdd4e9e26093a6a757011487452d980ea4b629d4c4db0a714e9e25d84c9147d16c61d3839b096516be2d885af09654e969d28c53098213242628a22a74b12dc25e84b91445314e52184c318a54e8e360937fa6fe14da8bbd17720cd4e8607c8118a73f1adc9c6539d868e11d29cdc7d318f548ae37c922b0e2d4e6636c93979c1614da9cac6b70d7627e29c9c6b70d762e129c8c69f25cd4cd61a39334a71f137426d907ca71b12ec9c5c69f0a2a4b9a9c4d073270f4684902538586e611341da5383888214ea9a3d3470a710d6e1ad80eb18f14d869b083aca7030bf411c91baa6ff21bc407537d8d3e1b629bdc4d50bc60eb29bcc00d00fd1eae3e387aaa6ef02540125375816a10629b9c305055e472c11c828903f60b4a9b8c61307bd4dbe30190f2a6db1b1c15990fb04721bd4130825f0086163c0c2536ba56e101a9b4c6f9253147b615491eca6cf466c4075365889210529b1c05724514d8601d90e8a6bf0d0c284535d8b321ac29add0e11c1641ba9acc077018d4d5e40d8757018d4d562868536a6a71a7c94653518392064c012534f8136009287dc49f093a0bf487d47a78f4e1e9487c934d90ea41aa9a5c12705f21bfc88053498d6e1b629a3ce0b20e54d1603982a90a694d0e40287cb06994bbe05392ef08094a4e949811ca683072c16c533f814e030a99ec0a702a14b8e09392e290e301cc438533b8f9a1e0299cc0730a2221c20aec59306c904d609a80ab02b90dfe1bf84b2a58303fc9605337814e49f2934c47324d20f8a99ac513212a49a423953338fae21e28d5d1ab0da94cc637e87b48e831d0442c532f81fe4cb68c0932b8d82125443a52f7a5ee0542994c37b016642a2993c1891f094c968408538a647029c70f5321895a0ed298fc37308214c7627283dea637420429d531987761ed2361c6c30d254c5e0208362a62b165c1b35313814e0552933c50d096e10c41a39266a4d749ac23b531182c64c3e05480af00494c363698ee4a4031724900530b81424c2622483c524e14c1e291909b028d4aee1b692baa113112484451bd80ee17248de5305880e02e43324245848a1a4a981c6c124b94c061e28418a5ff166c87452fd9e123a840d08e8ca5f709748598264a5f31fbc40a52f78922100a97ac2f5024e48fa979c63325e3101c202849125df139c0a852ed86e61172975d13d023e4ba637c86330e2a123c20346399052202c31c52e7a39e11da972c62f0e294b8e17c9214a5c301041b252df88e64b763e9870aa5b714a407c86c10e8221e438a52d981ea029c08b92d7a2e64a3a96ac08d013d4b4e097809ea507113494152d188ae4b3e28e92cd89a215220afc12b020e0c3c0af52cb86da029c965928ea213442423b52cb8faa0e528bfc7d507210e5e1cb839508e245fa964c11108ed4a2e263869509020d141cb928b07214b1e248811ca58b00ec03f52c38142058a960c12724994afe029807ea5631be435b92b0a57b03d495dc0a710a54ae643a80f909294ade3f78772a3d71a548f552b58df21c52959c4930db14ac63198714a55f0fdc0208366847b1b2411e8692a55b139438a4857868a215a955c4e90e2d4aa60e482d8a54f419404f52a58ec2466e85e913d20d7466c83552a3879618f420852a181220b4a94fc6f9253b1adc38a529b85a2142294cd12f234241ca94bd2810b3e47fa94ac13702c54a4e3a2887aa5231584358525582064952947c7710fda214a946d2810b3e41ca939c2fb24e644ba945c4910da60472944c035013e005403f52878dfe4a1635b8716a4231a5490851ff854247fa941c37308254a0607c82a1023949fe35b9192a4fb0db4201527b8b9a200c41552798b8646f293bc5910c4949d61e3850890ab042442a527390f243e40ab52718c8a1052937c50d0d3e41bc84cd09908e549b685e8150a27f44fc29c526b8baa204429c52698fc61fea933c4750baa204429b526581da1ac2931c10100494986173925f8d6e497637c8716a4b7184c3315259898614f292bc49f214d41de83b83b2a4ab08ec06a52538b2e0d92928d1ab08e5468e1e28410a21712f434f851508ee442c2ea84932345493e269851d0a91493637f82f520f90e1635d84bd08c61a7c28a9073109e214440085d5070a11ca925c3bb080549262738402a48f143434f92458a6e426423b523182020352917c48121b60992901c73d1009477670290c304bd47562c68364a213442408b51698e661d6288ac6090399438634f9072a16f04748b988130a7942ae1dd8400a0ff08e41445077895a1bd24f4c373075921c614e922e90cb1a54385485f80b212ca42ec35d22b52156081802490a7149c918484d8a4a45a23b6c5250ed921262989076908f049c8ea4841824e480a41cc50d222920de14d91dc90630be483f482f8bfe1892412c2a513d1208e0d290aa903f05d48704819835a42da0aac52b02a906260b881888a7b149429e423582ea08d2119c175046508de0ba8236846305d4118418d82e206320c8c1710321071e0b981c6869b0ce41a6434f86720d3a1a5c33906950d4619c83508807149c201447788c611da239c46308e514ee292853a8e2f14a438b41598a5605620a8c52b02a1055e29581568e3314a438c47158a52) (q (ReplayFast.packedGroup 6 0x51460b681469ad31bbc37583130a5a1cb432686cf05ca33c46af8d6902e216942bc85cd1052209c0c68819009e31dca278c8a9a0705ec0e68569004913de29883131a060c4427b82b1293935360e78cd49a8b358c69181dd19a913de27b948f28bd350e0a0826489ef0c4c27b868128a113de189947909ed342e27d84ed028d13de2548d03062607b425381f50b7651540be8d0b1a060c4c0f384f709f207d4307852d09da1caca3e91550042004c19f83f7013d342e189948a9a070c4c25484ab2946342c6a18d45062a519414881e5045a340c33e81d91a9935be2cc81849a17528ca5294ad1ade435468581d519b252be01f9404a95b07640f08d0b19b252ae04894a9839a529e01f855703095296189852d28ca0ac439554a3862614b4298816d196935161728d529a87350c6a2548da91a0602a50d1e120dd527e189949d8a5a1caaa4dc687046d52660939214a92f163ca4ac0390309524e0f382daa8ab12a4255853128a94f4e9e98180a9230bcc1768a809a8b34946a2831b1aa5523e1899462a91b1d2c3bf548b895214b424c872b0e5a1a0437a547d8a5a1a0c39654798a5a19f439646798cf208b268fcd1f18fa06c466f4d1f836651e2638c5b318e13346651819b03663294a3e8cbc98e319d41db4c6f98e2334466681b518dd33460dd81af18cd31c668f8cd1036231c2a44c3ab0101521e2b18197004952166668c6f037234c2a41c5b3033119de25384990b6619dc1d785eaa903015c0298210a8ff2a541a38a8e9903029c64054658a625194a3f945b28af515c54e547fa8ca14c45358b5919db0be459d4ceb99da347c666819d19d533b6a3f8cc5035e33b2a3fc1a303363342a3ec5b328f7015c0cc521981ea4862a3cc1bf18cd51de1998cb4a86712a42559432a8eb51d46758c6f033e3332a3ad47503360694633547598d206c46624cb7866632da661c6330666330a83cc3ff20f151ce27d84f9229d51c6a389473198a06cc67a5473834e066c66f5471999a34c40d08ceaa8df19ec696546d904e511a960c6c1258151ae88694469a87350c69183151a3d51a6288934aa8cb14c4a32946785e60bc41768a68a8cb14c4a328b4905d629eaa32c53105d20bbc54654638a5a14c40b6545f996a32b418d8cb0a88314c4a20853128be295ca30c2f91609517e29882eb28bb0bb4533545b85f60bdc53e5459809a50e2a2bc2f51735515618881ed051d514e160826904655146296872ca89f14bc298942ca89b14b4298816d196d350e18b83191a85512e32b94498b42173aa23c04f287151162978531288a2aec17b8a70a88b14bc17c82f516ed510e2978bb505f62cfaa20cae514aa50fe1798af4a87b013c0c6543b8b5a14bc2fe86690c9550e62d4818ca86f023405b5435809e16940c65433855e0a42a18c42d08822c82a17d34b13a950b6046941ea85714ec29e84d90906100aa14c06728294d5625b9354a84f0634a12c5cf284720343c6541f80a602da6a4d41f1a92347c0d98cd0a84303fc17d87a704e9507ea0f8d31036e3332a0fc1af037a337a041c4d5010511e612f847904b950762ca862aa83702d48e546418c820de420854198a3e0f14224862106ba0fdaa0bc36b0c5e10621d2c3a50b1a00ec1b3507789aa41daa0ac423267d48fe25c923ea82712fc2128536a82312fc29e514d8906124429b914d02a54be6215863328221c54242848f0a6e4be4200541190ee21e43f790810802120c29b53e38d6e4f8a6dad4111ea23c9c0d48db4a82350440ce81b51b8550466f6819f1f0d500641f8814a7df4fbc40a4dbb9b7606cc0d381bf1b5136eea0081b9034236eaa00d4011b59503ea078fc11eb6073c7f6540fa81e07440ed8f34a81f3d140ea8faaa81b09940688246a8170fbc22e4f3f9f4a3cfc0ea8fe6a8135024a058f6303be3d52a05c1db03ba40c2a04cf3f1fea07847f35407807250162ca8184a80726944b58427131d491625b92449f6b11c47da5397a72e1b6aa00c1ad1e3d481e26085c5240e14e29ffc437088228ba9fec13705a607a40b053fb89b214da9fcc30720d94fde2878536815702c40558024a7eb019c9e453f3898610f403a853d22ea4a021b8c33b0b460dc441685cea7e314848ad538f81fe1aec26082fb271e4d9e9b38538a2d300a490a815709c60494091804b092a038419d9168a4231f7c8b99210a7df20fc33153ed8a4246ca9f5c75d01c14fa63b987ef0ee214ac053836d092a137c20153e789920462908c4c9242241ca9edc4e5080148469088118a6670eec31983df26661c528c2d3c127b641b4095816101d604148c253e589e613d416c53e38db2468438a53e1879a0092410c4cd10414f7e26683b4a7bb00f4020847ca1df073485f90eea7b7148483693c10256127c082816108fa02340208024a7b31bf4387537188724dc29ebd31d0e154f562618538a7a720343c053d18256148c0a353cf8dfe4dfa9e6c50307ed4f2e09b8160a793127c25783b2a4d71b048c952318a1a49aa099c13324614f1e1808160a78b040483a53c38db2218c38953c1820241b29dfc12b028d383e7078538a77b0eec20251c58d2a4712931c10524c54eee25d84c514414ee601a92bea33f149c8cf51cf8d3e473a9dbc6130e214ed630986fd0e214ece05a8160a39f473c239523f8a260d1c934408781fe) (ReplayFast.packedGroup 6 0xabc87d47f78a521fda649c4cb1925440637f82ed250933f631993db0e311ece37c82f322011ec616187b30f6243e44398cfca42f105c20a837b27c1481e41f8666a38342f429586fd2232049c24587b4a2bb1adc8e08c7aa21b099412e868f0d61336621b83e319b24d52878c33f0a4243b6076847ca0c31bfc97c505985c24ed26ddd15d062a0c5c75f4d659fa63ffc0e890409aaf130c25e89969a9b12c437a4d498b8a41826a2c4cf27e134964398d1fa2361c2a68dc4212665345e19f8343242d3446265851922b5342e3828508994b1a7c6524d07a0ae3ff43299058999b141c0a348239b7633344118f270362370a67ec12719e30be4675c71719cb124c0a94ce380e614d2165c2cb0a11337e219923e99bb0be49894cdb99b6107c218896499b725f4212896099b31f8c40a4cd18026006c03e4ccd9b7637747a2819f1ef9332619f834126f5330e2678cc18a4211f265ec4cf08f932de4a5834712a532c64c5897b068e2682654c2a727cd329628a92dd08ed328e21c925a93d311344f44c9584a20b4a649c51908f91c4e1118c8e8e1b1c3426d8712991f18543314c8b8982491a640c4db09d245ea538c77710f61c62397c4c9270e47fa33bc36707ed189e6a18334887713b433c8c65190e320c53890d528e619dc3138c81191618a46668c650a5e14b41e883ef07e61cbc6948587006606043bf87cb08760d342138b1e990313b433c867718ca321c86a8c8328e6320419a86270c06129c2968531093219d433d872128de34c464983f3075a3254694462798ca321c6418a710c06328c0ed86270cea19ec390872f194a357c253852d0a6212641d68c951aad189e6328c870c0614bc6458c8f1aca50ec32586271abd328e6328c87190629c4301852f1946322c6478ce52876192c66f86278aaa198431383ef0e5d328e6328c870c0619d433d87210e5e328c652c59321e1328e66f84a70a5a14c424c83ad19b632561c38b1314b22c44586938f15a9324e31581410b220992647cc650a5e14b4645865928161cba645c53115be298c17d8b36990f321c6458d0703b63322645c1d11a99321e6918ccd03aa33f2641c2ff21a9320633c84ed066251c233bc67909da19dc6759475055e0cc46684c6f8b161b9c2f546778cf213b46328677055e31bc6a48303289e50eca3990d5042519de2768c650cf24d8c68f8c6f0b660ad40cc867718d3002c00a809e98cb351463281db03c234d2632cccd03be338a33bc5b30b120edc1f986768cf313b433c8c6498cf01042c990ec98cb14b4298816d28e129c666c8d5303b63492397d45519b918fe321863f0ae519e6276803f030a1654a3184f9995a32d40ef8cc089db13b419484ed03ce518c27c8cb489db19e4276944c8cf313b465b44f998ce32a2276c4f714e214bc2768beb0a622a7433c9463190113b6538867905ce13dc29784fb09f214c427681f103de079416c8c871a36322c64982f915261a0c1ff8d1089db29c417384f709f613e429884ed0e5e519453582d718ca14c4296816d1905319612594848e5f29c417384a90a5a12ac29882910526092ca3e44ed94e20b9c27b84a90a5a12ac276849905f21cbca39829105262e5414a944105620924125824d173227ec8b186b701ea2e4c286922d240e019c6348b968e5f0bec173852f09f613e42969465169e2d4c16c81eb03d21cbc5aa80a7085a1a0c647472f85f614bc3978b4e94e319e41738c65192a32c4a198a7105f23294a214a7185ce32c4a19822b0a5e14c465181eb14e132566328679192a32c60f28ca3866632a264ac2e7286632546518ca58666320664081e91951328e29794451769325617394330a623252632c2e709f613e4298947305b207946328ca3192b325453d4ca3994613ec27c82e705b207a41998c809947319427d84f905ce0b640f294730a5e32545bb4c6589f613e417382d903ca07a40f59473045614bc66182fb065e0ccc6408ad9196232940d4819d0356319465194971979330e297853114e3330c64a8a70998714c464a8cc314ed32561978333190732c41368ca48e5f18cc0538c948cf319e4199872f18cf07540ec8ca3295e3302397d4770cf313ec27c82e703860b6425484ab28ca5104641829105260ac4124872f042e19e4a27910c8cf307540ec8ce30cf2513c633472f838614b467881d503b2338c336872e99e333c466a8d17034250ec6af4c8389ee13ec27c82e703860b64297853103e207bc6418c8b057a35941168d0b05f22a4c1ff86831ab5342e2978531153a029c5f54c938a5e14c417c8a930c662a62645c52f0a6229f40538b909907322c0ea81d9190652bc6494cf5849e0b5a662ccb51982078465144f7998a523ca2f84f7062633d4a4582531a15524e0be817b05b5508636094209a2f345c68381d71ac5345e0ea81e11a2d51c66568cb503b6328a40cc1711031443663b8cd5033e33c2662c3130a5a14c40b68cc49ad344340c04cf589f613e463e4cc589ee35a427d84f909da051c1258c7da9260b5a634c68118cf31a46628cdf035a319a634ccf518d2068463e4cf5833e06e467a4d699ad213dca38824b06265216296853128fb05b4685547980ae01f2668ccd11959347e68f9484a8e313ec27c82d703f20b6aa2acd2d03b6356a6b4d49f1ad20c4c27d852d0a6213b4377947104aa)))) (q (q (ReplayFast.packedGroup 6 0x1aec4e188130fbe483c40883d129ba1a5434f89c90a4248ba907c295241d53b6833881322e61a249f9807314b153ae88894e0a7db204427287db07b54d1e9f684c10a1e0f4421b8537101e44f4a7994eb23021a5434f9347148953962908480a7db419c40987df20e6203c85e92f50a1e13049b393ed27e62e9a9f6c6950d3e0f44a7293478a4248bc19893eca68b0e5ca7693450982143c21b85371022537434a869f218e27229a2c4c10a1e4d1c07c850f0d2a1a7c8638437268a297aa88d4e1140553ce85e936729df4bd450554eda9de130428794ed0d2a1a7c8639367148953be260850f20ce4d9c40987df20e61a54863869f29cb03fc40991732a39483e90789baa88301d459e53cf8a1e54144208a02a1331134a2047658f8611ca1cbd4f5072e1d9484c89bd07a2148415794eea13353d43b293cf072e539429084c10a1e29b421b80750a6e204440987d522e642629e7c397218e1a5421b951120cd1d96a7a83970eca4f3ca72c4c10a1e10dc29b881107a2148415794f3245d432624e90c8a79f1484260850f086e14dc40888130faa45cca9086b7269654949e794e516795496260850f086e14dc408852107a24fb4a9292e129e61202950d2a1013d54961e886af066248baa90c4c10a1e10dc29b881322e61f54408852116ca27e4a72c0752131538e0de81c1018d538637e9524973f04b492a4765872e53948634397a9c21d941cb8aa314e6130428784310a6e204488d83d12a36549a1cbd4e10eca5414555839713a11d96a7094e32a4254bc287934b14062e7c3b28aecaa5f143c1e8951b2a5d5486260850f0a72204c8b99520aa5f2d744f8876515b54f3e28789e7279e27aaa91d11b29e10e5e03a8396a9c3548ca70552da4be1be4a95d1112a4954a634f86fd05c643f2a47d48f1fa94a1e17c9286aa47538c1e8951b0a1e130429c88112236548ca93cac3150a1bfca92c2e3275d548e28784c10a72204c8b995212696280c07a91ed15d95486522951f81ea54768f68b2caa370abc17e9516aa3301cc064551784720b4c12e950d81225432a78c69f29e1541634f9504aa2b47b456d54e1886e143c260853910221f6ca708b7196e2544e30e83de96e30ee41dd946316e15446a6e8810a8c71134a315099a51653721cbc4c10a1e10c429b881322e61f5484c8347072e0e4436984910a69543e132950d807e027aa85c6b717115426076852102ca4efaa78c6f929e1033e095906d02c2023406755079236247c01252ed87664bb41d855058df2130428785391022540e88d94f0a9d313349085465a236175428b84bb0d3e11cca749464a13310c41a390990a6d383e35b8e0eaa03105420c837308c153fe03a928aa9fb187438654fb85c63bcaa7cc075161d53de1548b28a9eb1b3c39354f38d2a5372a78c61d0e1553be8b194e58d2a53b28b1d4e522c553b628b84c10a7253aea738810a9d30f5438554e7886e5372a72c4cd245d538e21b94e18a2e130429c881129bf1a7ca6ed11b0fb6145c30e93d6a9b7436c24054d982ee0972a6bc21d0191535608880c299b311c466c53cf88620be49e754d3a3de45d49ea54d184420c8aa67c0f523a1519e17782eb16914deea33937b1519533634a869f275a27c218ec31d2997474c38654c985e61be492f887310ee21ec88d883f0f821c2c33386d30645416628b82e120b2474c190511f89a2112c88f54c79dd6151c8164833900620caa62c3bb014e054495b8402a9871a5434f93ad15d9527ea4f8edca25f0bbc07a82a7251a41cc427885b217a1f0489754c181ea0a9c17994b924be21d443c917321f21e7c05c8156a25f055c05c8322810f03e408c80870ec213a489e912ea97f0b7c6e0505d824e0bac8d750559d96151c7ff4e7da0ba39f42389054a97b145c17283250f721f6c88d931d0e2152c6a588ee4a96752cc77954bb907620f489e87db0e2e4c7626d931ca9731adc1798323235e1edc274886ea96f4a142749214a96b3b042a38feaa967151c82054b18a8e4092a56c0c50e9a42f489e815509d24a12a52c30920fd528e28e84cb21d948662649218a93f151c80b549d8daa218e431870a9f5b3d1c9378fac9c6b1aec35b8b589c5f391c71781d51c69523e7db86d31fad521e1a084690965494625d9250a90b079c0f28290a8fb155c2af85eaa8ef3fa47a081e11ff551d60be8179051d40ce7f48ff308e239aa738ce71205611c4819547386ee01929bdc2eb26f551be096817d048e15b484d546588c6144c3e746d78dae121436e54638c8a4c7aa2fc6b728b718cc38d91992779494692886dca663049c9984ca589763292a2ac26504ba1a3c12348c3815a424a460c8c111860092a26c30d2795444e35b82f3222551162908131288703b40a354418c8a4232a1dc4d108961522a05c517068e473a9f0c695275b14749d653bb8a2e1a7c1a391510fa71f4c23953b5893615229d6c4cb01da458a9cec5132739033e08280cf00494e1e2e285c313b14dee17482ed14f54cce1a28d10a3db13248f6528d89924a3294bc4c9252d49ce07f9272a62705e4a4352f985e2516a3c3c58b0f0d4b7601b807ca48b143492252818c065072937c1cf2759314e9d38c52a3ff12dc9374809899247fa344c4c925011196232880887871194344433d867a0f0a92dc6f9226d491e26493baa1f7) (ReplayFast.packedGroup 6 0xf4436786952662051c09094ed052a0abc913953f0c2614740b591b32a8e17147885547aa8a55045b884bb09922772aa2c6bb0d6e2b8aaa1c5570ace1ac2a9fc2952a77542c295950529ee1b64428946516f6290494c8c58aa1712ec2648a40a9ef1aeca8554eda7261b3c96983d123064cc4a9d922721ba4434a768557065205ac28e91b302de184c0a3812f07a254fca7b55418dfa1be457a553f813e00d4a9e953f0b8a3dac0da8e10aa7f27944ea953985c60be481854f7a0363edc0ea8f52a9db05ac367851d2366460c9138147025e04841e8933129da14ac1e8809f0c3a00d4a9f953929ee0aa417c8a06aa7f409c7a981b91bdd54f672c81111b4554ee28e816b028e04b48d9833521ba1b3c886825d0ab20c0c12354f7aa0a145ca9c925f10e6446ca3294f72a2154e652782a9166d54de0c98290aa6b155c8865533806a2192a98c597008243a2998d3312a354b4e9699392aa5703d499e52d3899605ac29083d1028e4f74969551d8a2e0f8c3f2870aaa0b1bf437c8bc4a9db27845788847166d3496692925ea79f126428453938d9e460c3935391a18209729a8c5910b261202998c5590ace188a926c2e31409460e0a4872504e92ede34f80ff0d76530c9268b2c96f314ac9984397946a469c50f427584ea0d641cb8b7901ae10dc64580ed13912de65bc86f901ae03b45db8c8b194a0f5c8ff4bb7a0ce204c8b98bb70552297a5dbc11500e6297a5bcc0d701da2edc561439781ae2b2437c80ed13522af21acc27506b22de41cb5109883e4fda5bcc0d716f203b49c78a45176f10dc6454b7981fe419c150917527cd0e5e1ac839704e913ae404811b035a09ca1cbc0d70a2e0e5c525918110e6175407683d3a74e46e451f439781fe1aec06b82a1271a03b49f39173269a3152043c2fb010d0d6613a94f506b20f4c1cb80d7086e322c07689f087a753d413a8359072e0f4c15784ea96e3218c36c44eb89d60bf407680e501d208e4169828902f65414454935090cb024404f44eb81ae10dc64580ed14890f4e1cb80d701da4f3c260850f0a56282c52281270dfa118c64591b9194a0f4c3fc84ea872f0e5c07a84c101ae419c4099173022e20442ea87db0a1e46e443280ed086e01d45b88b5c90cb419c40885d50982143c06b91b9102645cc8f782a9052a0bf407680e501d208e416982890f4705ec47b9350872f419c40885d50982143c06b91b901ea204c8b991ef05520e5c92180ed15d90e5e83388110baa130428780d72372204c8b991ef055203b4596435984ea0d644f98a4b01ae0e5c502813105fa03b411c8a3f05ae1bdc4d443978a56049c17c86ff250a21cc076918286b309d4a7a80e901ca03b41ac84c901ae145c1cb87a3146e2de411c82fd05a621941444a378df226a630e8ca490cb05ec4cb93508f4754743d1435981da145c07a84c901ae0d645db869f22164424a76807517410d661ac851701ea132443282f929da315460e869f00ea44221acc51709920d6442386fd024e14ac62a94650ede5262432c8470f47442c62a4397852a0abc9c9939116f10d665e08bb724be443c8dc4275872e0d6413a89cb15921be407c86bb0f461a5434f8abd218e298490d8aa48f47145c4d4907284eb0d641cb94f50f4654ac52580ff0d760bec8c088750f4a0bfc13a829504e208bc8dd8331236509d611582ff230221d43d2887322361be417d851701fe49cc05080a7146e191410a818704ea08bc30e886504c154ae15080ff0d760f44a9582fb23021be443a929922e61e9434a869f04e208bc131952f29b7148486394daaa5f47b4593552b81fe2ccc26486bb00e6486c9469353183a1a548638c54aa4f46ec8d9551b8b221ac29a6c7712699538615086bb0fbe1e9483982710d2a08bc13047a38f4628149608a4aa307519451f4deb86f610623d1c7a31782460437c929910ea1a5434f87df176e20248638dea8f474b0417a80ff0542132428b86bb07a2187417194e12786218434a869f0f4631541388521218e120411790db04c50d661cb94f507a20d6453a951b150e272c28b86fd2a4e0b9c8c18ac8aa4f0abc5648a870a2e13241e882e304560cd4a93952aaa5b1484284552ba2ba1a5434f814322c62af2a93c2a914c10d661cb835913e60f44a8d9521940a292c37e93478a2e0be48c1d52b24bd37ae5d085c915dd17be17c952c86b30e5c1ac9183055e1b3ca909347108e3074599843300ea17240428ded0bde37aa9a3c3d12a3603d45d08bc1268e549635b921aaa430aa49a388472a3b0aa4599534787a2546c577518396be03d4264843300ea4d1c08e8767215e2b742e49183243553ae34f923ea387145ca754359872e0f441ac91c30d2a1a7c8638b792a362edc4238c54a387547428b80f52a42470c8f68763223653828e1c4c91782470c8f6552195de211c599551d81ea13241e8951b15ba47b43a2885b27261b629a2c6f918931b644d4d50310a10d661cb94f5268a53b426690c718f20d6487886a7055203d45778127108e26a4a798861217a054405080a7189218fc8eb54f38a2e5382a76c2a901ea14ac5778127108e1bf462a94650ede054405080a721323122a74c09504294d1e1548adca68b0aa41cb83d12a362b72461c8c3082e48be0598024a41f1484a744397872e4d149a384c129da270c28784310a6e)) (q (ReplayFast.packedGroup 6 0x1a7ca5f89451286145c07a84c9089e489c5d384d106e644bc5a48645173e230c92889e9075e16f4033859f8dba167c3cf5251868a00ec92885bd223d489e34f851701ea13248b4c34708e61ffc3a280750f3d24de15394bf22d2489c34f8936a44f0a9c26486b705e6489a357c6cf0e52147415394bf275a528c26594c10d2a44bc5a492ff06b603b45cf8943067e1a9c35784570c7e230c9a3cbb50846213e30e884e91870dcc46152ff974e11ec57a52838c8a1a123b2d3470ec9445e11180c88ecb1d9462480f525fe2e6c35b8b930d3e118c2688517099214ac30e9283222e53c45b8949d068a0444430886b0b7a20043aa836b282a0eb42258b90a5ff145c07a86cf024e490c2448bf317d64bfc3b781510e520284322908e8ecb145c264876517262e6c5c6869f29e20d1c3e947658a2e03d4264924329e62fcc5ea886b0d3e0d1c3b25347a75a4d1ca5144898a5612229a3c3450d2a4a0e30e851701ea1b3c624870b10c221aca8e90bd0fae10cc21183e109ce0ee4394921502a202849a382f9171a4a0c5c8534797aa4a0c5f544898776029c21194c502a21224936c7cf0edd445e624861d194a2fcc9a38b929a3f0d1434a8d10909f145c07a84c9014e347c2478b710db213a4936884e9a3f029c1dd8517298a100c2748d1f0fd5312637c86fd17352e1639d875d01b90f4e28b8c4904ea2e1450a82e50c3a0f4c4f990cb85360bbc07f8e0087a708e452586b705e61be4692912307a61a5414a8260a13b1aec14d86d8947f427401243d381ae03b451f83d30d3e445a624cb852a411e96050820c84e30a9c3ef91730f4a20248398ca90f3e09c41398687019a08dc8658818970b3124153940d2a8e0bcc1778b84aa7303b4a9c540da81a3124153954781ea3802a06cc490a2e0bcc17382a704ea5034098823905ae0b9437b861d0e2221b459987c12a83086c192552f84ca164488654db8d3e1c3a700c51705ca38028b5c7b909d245aa700c31f2a5e3802624c27518920aa457f4c4981ea09d41e88c4916a61aec5fb86f9246a4a6411794daaa731abc8624c4984ea145c26483d12a7208e45fb86b70df23124a6dc6950d3e2fb407694db04c554e613a8b95108e2fdaa97c7b909d218748b5550b8e7a1e2a8b4c2a701ea132429586b705e61be438b94b710ea21e4427876121f21b643cf81190d3e45a2a76c37d0b7552de85e913d296d530e3f787faa81b50345ca82f31781503617582f917ed33362798ccca72713f420c53518b6e0662685c56d0ad20d0c68545e58ab6158c2f252e789764b9a998c4190ce2104a97fc52b024e1bf4a3252cd80ee277290cc5c52431011e02392fea3a303d48e88aeca52f155c2af85e6a4a700f443252358f4e0bec13852278db2213c85e913d255648528f7d40d04bd47a62ab85590e09460e2908481218e4d4497051638a42408e0769162976f413c80581db1ed92c9e265916f24a6324a4d4c13f0a110f8e30181cc87bb0f7426c83e285eb26a417c82f5170926a65e082fb168509d65db89a923062c9c13a9023007a0f441258327254109d60b590230d3e09d4a7691bf246a4606aa382a905422b6a811c27501ae53b48118295055e4602811c61323d21a7c811816b23de551c50183032a7147be15494fb298547a60b58ee4a3031a7c30991ef13ba29144f88439044e17148c091e90ccd47be34f922723de0be417d8b40a44f1a7c5968b7f00e6171494b51efa4be21d48b984c923dd481e2e28b0a964f460c4d4869f176e09d43098a3f164e171407a952f0ece10e41139206a3ab0e848ea509d83260a4a4d4cbb723064e4c4d4816b04ea184ca855023965a0aa452249a98a3a05ac13a86130c9a035c28b83d10d9e4274998922701d2094c12d825913524a8417382fd1a4a4b3481385c30b8a551481149a98c26035c7828e911e22170c2e289a92a823292a85d4ed1e314b3628b92cca6d3193431452cdaa1612ec8dc8ca50ff6175427287e310a20f841ef834708364b349b4553b897646e2a85ca452a0b0a845bf54ed84ea19341e88628a047408c7a9938d13514da65b290731451460e0768bb6935300cc2c3834f09d71f2c3bf818084eb035c28b86cf01da09d414a91832a1626a434f90b5055e29045bd86bb01ea31648c082fb10ea53b43ef87a509d526a613a80ed23060a5406b82af26d117be03a8073161509d606b814904ea03b48c1950b02d617bc4d495050d3e46fc62c8b7b2a76021aa82c0d701da460c4d4814904ea05ac2f791bf2a764da24d4ca4f0df226a28dfc2fd237e463a2f7c5172a0a1a7c5dc85ef18b1551e4ee829f13e154ee1508b7b146e2e229b4d4f7271a290462c936916f5543e24e849f0519541628b861d2a0a329462c8bb905f234924d4c9a9148153b63b08763227a175492f91b918b14b4e34687049a93029c2014bb78a2e0f448c192d3272653b4a9d86132a1e18a415782950a3a05ac0a3812f025a04848d986cf013e002c01f803504c6091c2ac85610bce06646a4832f0d3e208c5db8ada9a933524aa3554b80a601f2692c6f91a4955263098f18aa7f29141a38a28aa774e4c0b5851d23664b4caa48295028e048415791832a7e54eaaa4d4ed2726543e28e816b028e04bc1e8950eaa7b54f4772553f8d3e29045dc884718b153b69c9816b0a3a46cc96991830a2e) (q (ReplayFast.packedGroup 6 0x48ca4f4c0a702ad227e2c98360913b0b94889485790e620de88d83d38a2e0b949d742758a2e4542075c27501d60f4a3f3c3bb014e47623e7c5bd0d2a1b521f0c21f06450e5e16f91b081d703ac138839707c21a7c52282f30fa621ec3e087cf05ca0c823e7c22513b91b7685886d887c303ac28b82710dba0a941f089e4872f4f841cb4667845241621edc60d079d0e5e3a08667072e13441ad851701d609c422b87cf29460d141ed829b0fce0f8441b483d8846425241bc3d1281627e23f3ca0114160eec1798d1e87b7145c3f38a3d0df21f4c439887510f221ec3ed87df21f21f041ed47e78776029c21190950fba1f843f3811f0fbe1d5c8ec86d710ae030a3e7c51705c21f3c8898a3c8ccf4f843678729072e03ac28b866707c220da1edc2f30d6e1b64191848720fa055c27380bd07b520de1cb80eb04e20f445058e01219627e23acd09f0a11199e8a8886128c60ee48e043e18c3a27a21cbc0eb04e243fc92383971442227444f8a290d3e145c29586b705e61be44f491130fa621cc43a85d528ca1f7ca9d84730246049436c803101ba0f5c18d8759295a0294399439787c20e5c21985170d3e28d41dd90af0fd61f6ca894397a48e145c1cb87d30ccd0e5e43988770baa1fbc85783968ccf291451e953f215e530c23943e18866491c28b83e10cce1a7c52082290c26532452246678a2e199c520834708e61fd489e8a4f0fa70bcc92f43e1a48e1f4c219844f107a1a7c5018a4505e6497c43d87c107c21c2481688370612533241ec4330c3a491c28b89e9148a54fc93447d38a2e0ae49dd87d32a211f663ea838e8f9f029c1dd85170a56049c17586fd02aa12243b7848b0f9d1f4e3e982e105d6049c219851710c221ac43690bd23821f643e0911902aa0f54190849101720e42333c2290866184c2e18667107a446c3ed851727ad27a61798d248fa71bf417082eb0a2e1c4443687558f821d3e10f832087c3145c1f082f30df2497c439911b05ca1c421f0d2470a2e54fc52282e50d3e1f4c38640eba2de09c40758a17087209c41118ca907c21d3c41e85bd0e2618bc3aa8a111133029c0624755a11e447c05090f687c3184c21c8223195220f433340eb84e245bc2688457143603ac509869f09761be435b85170c3a53c4a4e886b0b7a1d543e18473068a0ec44f48067282a2842075d16f04e2286c37c8899113618740758a11014e108c654874f018a08744eb40eb89a2145ca3180eb077243146498695068a1c2c3f283e0a3b3108c2014d1fa4be21cc3ed85170c3a349468f83e081d7039c075844f0c8a485c05980ad01dd45be1388a0d0866187487f94eb142543fe1e89360a15f10cc1dd933699531f6c30e94dd29be0f7434a9333142520c635b88308ec718a417294b28dbb087c85746af899645ba2dcc4d106e6112c1d742718dba0a9c07a92ff0dba1abc3b185b9054e03d415c821f04e242bc34a912f21fe035c65491730f7645a61728324a25f1a7c5bf50ff8472503401f8262a15f0b9430e94cb064939361a090fe8b731474233835b275a528c34a8345225e16e2700c35b281516e629683d1254e027c37b808d0b7250345bb861d0846547251bc43301911d8e36e83d10ec64d8415380f5298228dc34f8b7f05de380251bd4c10a2e03d4264912f16ca45a45bf47638dba1abc1e89361054e03d4a6087630d3e305c2198a368ec7145c11c813106120b5c37b8e4d2a061d8a726c79f23da01d45894e3585ca53f251bc61d043e52f2427ce4d0a8e388a36ec6dd0c9a1d0636787288dbb42bc35786dd05520a843a08ad28ecb54c4132474185520a54150874115fa1d9411c83d1146e035c910825c8ecb0aa4582474186b6503456946dda15e1abca6287650a2603d429586dd1c6a1d04427485786d647623a0c4d101ea14ac34f86f90e824a6422b8b54909f13445fd84570d3e1d0236ec4d10eca144c1e886dd10ae106c225845717ce1a7c42748578d6e118c07a84c90a561d0434a92a101ae4f9c3b087630e8a20042ea885b06d611d442b86daa54308e41319221807e4a823a0c46309921d0236ec4d10a2603d42648bfb08ae1a7ca9087630ece1d142ea875310b611cc36e83450b7a27a41d8942917d51d0691086d906d61d023b2c4d1026203d45f78bf308ae1adc37c954716a24d349398765014e2f8aaa3c51701ea1324295823906120b5c28194630c3a2f8c1dd842309120f7c27187dd0fc220043ef917306d61b6c08e91d98b7a4762a62d0af0d5e03d426493ad0d2a531471a86d910b21f7c2c29547269a47b4569554781ea132471a86d910b21614a90d1ed160953161ad940d87a2502e11c92a186124a829a2c4a509420192857d0af05522bdc1e89361215e0aa457e869f247f10cc30e923ea15f0f449b084c90a2e503434f90af17aa1adc9a250af8d3e145c2648347281611cc24787fb215e10cc8ab540d81ea2f345f986b724362bf29b0c0ed164f1474593534786da4af2593c4cb27ba2c9a97fc21f29714946225837309a24d8488f52278b2616241d6522189921b6442888590baa1614239922102391d9626487df22e61b6c08e85bd00ce447a138c2a701ea09c2357c6af0ec909c635d82ef04e224de3dd8322918701d4053836d25ae1e7a357c6af126e0a9ca5f86cf17761ca434f82a7297e4d1c153910b01ae) (ReplayFast.packedGroup 6 0x19341ac84c10a56432c2d1881322e6214c35b86f90982432c407913d0e2a18bc07a881322e647b43ef88112236047c85e919305ce1444921892693f30f149b2492781da20845cf82af0a4608ac493848104ca05dc19f835e924f1a5438586d50c2216f4342841b08922b9c95d8aea86bf148c8b28481093a127c1af829103264d3a429c0f523da1adc8e845a38982432c40987df10221754407869f0daa1b6415485a28f9f249c299814906b228cc4938533029255b43268359098214ac29188bd1172432c4078813217a047c3ef912f272a27e407f94ef02622dfcab88759147a10b405392bb10a628a41b5845322c20d4c26687cf07591d66233852f078a1124320875896ff130486588130fbe20442ea880f0d3e2dfa897c4c1124e432c40885d50a2255b4907912ea39314bc8e444e5885a029c08f90bd09d2139497b520f855e35bc06b80ed237229126b7c23904ba098404e8d6ea25f130486588130faa203c89e88b9117a148c5058b9f2a5255a40768821145244bc1e284490c8a49c48d180b3015a126ca8e512f947a478c4f24b7fa43e168c36a4b77878a518a493c0f50a6605241ac84c12aee249c5b793f305424d6c8658c07241e30d2493d5770982432c40885d52a0a03d4409917323da206c3ab880f023e42f4ab69575124e20845bb93f316252dde07a8b65087a01d495d80c326162dda493c4c12196249c9ad951e924f04c426090cb10361d5c40991730fbe20442ea852301ea249c4948b7f225e47fc95083452af2044499f8b772af714bc1e284490c824224310861f23154cfe216933eaaf3130485b811d0dae2d9403385bd08a60ec2a82c5110982035c07693d723725412abbcb9f055e03d4299814906b20c0cabb8239294a0b4c0bc8193039255e44c5916d2a2d55e626090cb102645cc8f68903013a0092abbc0f50a6605241ac84c12aea432c409917323da2c72abad56d01ea1304865880f102642f48b991ed2aea05440938af4aaeb028405393091649483e9078812aae745cc8f68ad6a16f10f403a90b6a5e7029c97951c59042458406b91c4aae327c49c78a44aa3f204c8b9951eaadf0fbc1f48410a45f02b4917556d8d9e55ae2998726a9df4e3ca77556994064a1c522542fa85e27922d1c5110982118c8dc91ff100200c42bd85a30706559e2e7834d2acb1f1c41555638e7e2012ab0c83f0e25557e21692eea5e3029c978555d90aa0a42aadc25120892e7e0728b9ea4f301d493c5559a9aa045a3d5c6150e150e3e2488493072a0e3c36a86db00ee01bc2c1869f05561eac1a8555781da1202aaac3c5088a4c7aaa9c075018d4fee3b990bd0fde203c9fd8402a83314bc320918a8eb350643ac555188920f14320852f06e64a8c8c5862106aa42228c5c573213e462aaa7c3bb014e4bdaaa6c0a124e1551e0a08820aa7f17641d8424384860352889c4252226504a704ce091ece067c7cc51aba35611da954c13925520092894c309225154ee2c990e8a92704c4a49552183ae3abaa8ec47d06be0092a88c02b2a0716040c054fd85be22eaa75c81d0f1950fe175943ea9bf03ac58b5325a64a1efaa69c77b0301519e1799466a99b0bac1798ba6a99703ac50e54c9834a5162a62c31506323b02077c0ef218d530e0509090a97b36ec77554b382fa05ec16954ad80ba0662a4ec1c9042d51962c9859122b5510e3f8877702a150a637c86b7293950562af8624a21f497c88792a0a81b15ac312508381ea420c0a853e785c61c428e7c6a7047945ee288917a96e31adc37c91cf211e0f5c5b853d78a22534a9ddc6750b754ed60298024a6fb12ec9be5201898a480206fc81f019a1e8439f80df01ba00c48ff53af887a03229d6c43720594cde2909442a3bf130486591c1854e45e68ef881aa10b0b9410f8324970b0b94aa04a3f844a3652045c08b06261b3c395499f8c2a30fa461c3eb192522ee1148320916f146c22a8548913b145434f889c8fa7049c66e408b8116167e3e9887b0f820bcc1a4c2e50e9d022e4618817273211543169247133e022c15380f5297e2eec5d3869f0b3e2bd2045d247117622dc5228a291416145434f812705d64544430886b217a47043e1911902aa022ca9d847301f603f41a48b84933f230c28d939908aa152424f849d0936205c3169179054e267c99b8b7f182e0bbc03a90850142029c8548c44933f0a9c99b82391342267c098814706120394074809b147d45e65229179272a27e414d91b5271945e624f849d047245e428a8131028e035ca9d87ff23bf0b9410f91de8b3f0a9c03c85c90b3d45e614a9178a7330c4c3a05337a36a442a999d1e50649380631683eb2945230e18986cf1c0228cc15394bf175e1ca44618c352216035c97fc51d2365230e316841b089e115c46143cfa0ca0f3a3bac0d72719054e3ba8152a1ef203c87b907ca567130486552a18a2a54ea461cc07118630b2934c4a10a1148ce28a9150a4430a9c6e052078a36111c9da91a2a28b451486551b1888e15228bfc35d1a2145be21e9410a22745fc40950ff8ae6187c307c3c70396183a87bc4dd0a71432e2888538a1631444847c4c12731230e07a88c2a0bb121c95950598442323a816c61d263a0f4a700c53301d534962e1920699db0bec6764d1f8776476236ec6dd090e417236ec2eb20ba124c36e4ca98d96))))) (q (q (q (ReplayFast.packedGroup 6 0x206c3ab8b7300da2b62091c81b0eae2b545b0806d80e6089c0644069898603d440790bd02a235bc6298125024601b403488e315aa237c56c87330e6a4244aaa84450f521e1410482ad264d139608e8117055a1ea40648223123a24645bd80db01b21cca1b7c4c301ea0d2cab5847f1022446c407811f217a10b405384e5167e557c95e81510676169c1b784dd024a048c6b7806d1c262cb44808b370e7a18c43d5869b0d422012709c923023e42f417d92f315bd35be07a881b0eae204c8b9955902392cfe053842d101e42f407a8c5309ba05421a5cb3f0695314e26180f510361d5c409917300e655646714b3f829214cc0b682fd026208e416b870105a60abc1448b9f2966064c0e487211ade2cfc07480250ab61ac43fe4b758df2029c939434b829214cc0b6888d0695248e08f90bd014e055c0aa84912491190607a81568697148c098822b05fe52cc3208721069627b42168b748c831914320892296eb28ec5adc4c3219527b6288853a86971c8440790bd023e44f41a5862f0c8a2dd407f906b2abe313a1a5c22b05fe1c84a59852316b619044f6834a8c83140c22491a30c820d0484f862107ee1634342434b85fe0d2a5adc7210262148c49189ed05fe04c429189230697203c89e811f217a1c84a598b5b06962dd407f906b25de313a5bac11f217a27dc5ba80f52abd2d6e5ad913d217a03fc8358a510a22338c59c4b5b93ee144407a8ce315c10d2e1a589ed885a28ec6278b751243144426193668697203c299834b124212dc6294921901e44f485e892120d6294414e8b38924714bc1e2844924d2468a490c81b0eae204c8b9880f023e42f45c589f716ea24844918b7d0c6a03d495e8637014e0dbca6a8151022e4914092812300da1a6c3509202869744f408f90bd0262148c0768821069627b407f906b189e4aec61149ed823e42f45b189f7268e2dd2493cc8101ea130435b94b721ed243640d87c101f9242e3b680fc913300fc96a488b8bbe222a44ac49f0525224614a828c911b052429980c502d9222e2ec857291131f6c88d93ac90a711a49af47cf85ca1c3a3e6c81b0f6b1f041a447a3898249fa3c5d35d04b91d3e098823922911cee2168bca86fb0df42594737a09e3f1c0e98ff28d2f144463d45f9832652922dfc17d29b1168e408911b08cb144411843c3878a10521e0c51121960e3e84b871087071d743e4435f88da11ac12343599022446c118c6fd0c2a4f9a0a5c441085a2dca07ec2df0e9d03ee216889881bf0b9487e40c58f9e031406f853302920d649c789ed0d6e130428890cb23264d2c40882e713fe1754157873b2a2e28ac06b91b881bf03143e7956d01fa0f04118835f01f6122c9c786b7098214ac28890cb0df2464c9a5880f1022204c840814b11222254501913d0baa446c3ef87b5237247fc34f87150bf2037a1afc23101da20849c78533062605241ac84c10a22432c9a5881313fa1f7c3ea843d071e1724a1742318d6e130429592430a22432c37c822b101e2044409913d22361f7c38a862f06be280c23191ff0d3e200438586d5070618442de823113f90d7e26090cb10261f543ef88112236203c08f90bd0606144444b8893173e0abc076892710420d7c4fe8695087a46f21e0d56d0f9e03140a780fc8463114c342414f855e05046b740fda71e1adc299831302920d64260851121961be49a5880f13ce44f438a822b0c5e168c35b86f90982432c407913d0e2a14ac288848b2326052c3da85f9029e03ec07e88130fbe204488d85d521024d2c9c78889111a08c4ab891b923fe1a7c06fc0df00621c2c36a846501ba15dc2d0956284631adc37c84c12196203c89e87150bf2279c098881b0eae204c3ea87df11162224446888f0a461d6407689ef104210b431b83c113d6030c1c7806f0b7e1cf490187a10d2e08c41e145a38982432c407811f217a14ac39b85a32ae11cde26090cb10261f7c408911b101e144423191ff0d3e200438586d50c2216f41c1868508a627aa2d1c1311116223c291875901da27bc410842d257627aa062c7cf2ada031407a92430a6605241ac84c10b46432c409917323da2ba22d1c533029219341ac87370d6e1e2c17e80f50a6605241ac84c10a560abca8b80d70b460aa49eb45a38b462c523c5c7370e770bf415780ed2a2d1cde07a938f0982432cab98812818b148c3e786b70a660524ab683590982214c09887a3225e432c37c9193101e0b9c89e94b30e2a18bc1a580ed01890d2e22487590682468a062c82101ea1304865881322e647b435b86f9101e44f438a881b0eae42f4237852324864e3c06284c12196206c3ab881322e61f54408911b0a2210f403a94ff019243f40ef870a818b03d4485890d16b610b40538635267e0544062806900da049409180090e6e1cf439d87cd0f221e2c3ae834b038e06240708e1307de0fac73d81df1ce5384e7338e5f03f6384a897c0f50d6e13049c7864d0a56432c2d1881322e654523d1d56d0f9e214c59f87cf0d6e130486580f5102645cc8f6852b2ada1934299814906b2168c42982fd055e2e7c11c82d3051235bc07487a296ff07248b64b3f855e03b46b7485381ea490c9c786b70a6605243268359098214ac42990cb0b46203c40d8b41217a047c3ab80ed10422cf4a20843d2576030c9858b3e90a703d435b85330292) (ReplayFast.packedGroup 6 0x14444854b79a2322d1e85e87b701f9123689e90bd09192cfe59f82f905d62faa59fcb9105e62ed2575cb9b0c662e5a4dac11f217a4bc2491c22526b1121e29d853d09b2121a42ec42d1246203c83546a98d52133c42e493d826251ba473d46726f5091636482448f6712e49ce47878cde1e1a3b4c2a1242117d62179304870b03e41c245a38a221eca1acc42927d10d5e25d9352867b14a499740ad883a1da2051c2f9024e029c2168cdd229a4fea036c48f0e3900265a38cf100da51a40048a4f08fe2914056906e80132d1c678806d001251a409380f508fe028c834880f217a054405380a121223114056c50d06b1028e62c906f101e42f40a880a1014e4244626400980122d1c678806d28d2293c514916f1022446c23f8a450a1a08c2004cb4719e201b4a3480ad08fe002426185a30a7901c63848de08013049c07a84c328d202b429e880f217a054405280a3102645cc408911b07a2316461089b1136a143403a8071022e036400480f508c6049c85e81510146029c37e8b79067a17d49f340ad888210f4610406d99e22d1c0348b9d00da282c5e290690882551c5dd850d06ae2ed484880a101590d5e22080a70a1a02b66298af480db0524299816d00d2551c0568a03140e12dc286906f08824d9c407881b13ce42f408f875705664bcc500806d13a902b6aa381490a6605b4034892106ae11045d2893f127a2d145dc90912aaa0acc363906f0c5e203c38d82e7015a0824148809d10a90d5e49084c301ea0524299816d00d214f440790bd227a2bac8489555014218bc0a884e90e2a1acc40790bd01ea4244050815705ce054426e844506e6555426184d51ade314c03383af067e0d5c56888e7056602b4104955c95d701a4261853d101e047c85e8b3f25e645b40398aea967f2ec459f8af0974b11042168bb0973b33c4034912f174a206c3ab8b9d14162f145d38075222d2e760348b9d19e244bc5d2880f023e42f450392f314022ecc50184b710361d5c40987d5227a1be41e289fd2372275411385c7018e0e5405091fca37327f484bc07713a92e760348cf1225e2e945d9880f01ea425c5ce91b9098601a489780751ade028440783c510361d5c40991730faa204488d913d0df247f41c880f5098601d408b8069225e46f423891d0a3fb0dac24792e50831474637c85110d2e1c2c0ef80c8a37b01d488b8bb8a37344bc5d1916d22eb01cc573516d90361d5c88b4b9da25e14cc22f8b9d00ea45960428006a25f110421e8ba2a12f047c85e92f325762e8a678c1490a6605b43908b46976711fc5a34ba5a2de14f426189fc96c7049c89e90bd0dfe33c25a3d56b00d222345d983c508922d1ca3185110a664e9429c880f217a2d8c21e912f1412425caa68d6e96c7308c51392e317492d1e44680691766551c5a381490a6605b48b28b62a25f5534093815502a20be489751658a5e119c29185071a1611241578b9f01da16fc04d809d004a0dec9519149a5a61c14348826096c7119c291813d23912d1e5a38127229242f4407916f16c641ec6115149a5ea27dc9718b8a976701a44468bb3085a27b440790bd2292282459f8af2a293029c0938cdd02a244be07a8a50a12f2e9403a8a0897672ecca348c4e968f28245a38921178d0d2e07f834aa0d7029c216906b0a7a137426c848302aa4adc6a44487890e425a87bc4dd0a75425e0539443080937ae8cd8deaa0fb0bcc3e6c6f90f9a432c24287170f6a21ea246c15502ae13a424647cd85e61f32835c42d0a76248c407484d909a0d22827d19b1cf71edc1a44e6785e610b472fc34912461eda437c86f0f6d1c6e85e913d0e321c6c2748ce49c270bcc3db87bf109a44f484093a9091937ae407853a99fb45d408b4b3786620ccc79d49f18df21c42480c075162122ee17288ba900b088430a842b27dd1cf638d848f19f901a639e80688f574204865473d829214cc189816c8e6b10b499c4631a12207dcaaa45a7878a37aa0a5c07302951396220887086df420487c93d509ba48521a5c6c120f9053e2f183b08247130c9eb40fba63621e2034c1490a6605b40a7806880e301c406d811680d30d2c446806920de2d6c07d847f13da110452040fb93da11045264069829214cc0b682ff29660d2c0988523101e42f489e956b056a01a407d84410246293a07dc069029214cc0b6834b2ad611fc15a8815107e206c3ab88130faa203c89e811f217a13945228a4f096e279411380fb147a0f14036836f145103ee40d875701f5139683589f513e24bcc25b89ef078a274c113806d13d60dbe03b85c7018e19941ca80a1282d01b611390912aaa111405081f723fa3f7a034c1490a6605b4291834b2ad60ad44099173101e44f485e82ff296604c407a84c306de01a4220843d02462e2459b806d02970a7408e4123887a1104835814b123e2d8429783c50df21354aaa862f0c92191c38a918b22aa1acc2f086f480d30dbc26180f5029214cc0b6834b2ad611fc15a881b0eae203c89e90bd05fe52cc034906b024642dc03a829d222e2cda091c0f5102645cc098852300da04746b7829d01422c948488b1280db019c0398b2512062c4c29783c509aa55541b984450c92191c1da85e1231501a6261888d00da01d4288806880db03d440d8757102645cc6b780a50146535c272406980da01a4a61812280db)) (q (ReplayFast.packedGroup 6 0x222607a82a729711d5607690c48e831f7c9be4553854e42120a8c15115bd0ace444881082a305445aa82e505650e568b98936856705445aa822505662d141ca8b8113ea0a8c03983250f7645cc08a80d70aa62dec25e811d25fe03d40b38a768aa705445aa822513ea0a8c116847f056e3f721cac15116aa08941ca881b0f820c9415189f4872b432c26189f4856705445aa82e105660e541758a7702ce27d45c08511098614e440d87c115be137e1519540872b0acc0a88b5505c20e540b38b8113ea144426183bd8a721d5440d439594ee27d4093815116aa0b8407a821f02a50ace0a88b5505662e1c1de8b810a3a2e242698549083611fc5bd89f5097a0bb428a82e10dfa247448c83490f6e1ee43dd913d0fb6446c3ea917324ba1c64816870f0e22124c24786bd0d7e17cc5b586a1100e205c4148b6100ea0e548cb82a30b990ef61598b8708fe2dec28a815116aa12dc29c881b0f8227d41de82a315bd0ef60a8908516a90ace3a08151923629dc4fa815105ce2e24159877710f60ef45c0872324be2e1a159d2e305650ef64fa815105ce246c53b917b024e0ace17f8b4482a32e2448d8a7713ea33640b58b8100122dac833843710361d5c48f86f913ea246c53b8cd902d62e040048b6b0a1e419c409917310221f6c407913d023e42f418980f5111a2e1c21b82b3098614ac48e891919c6553c0a88b73014218a430e951329ba0f741dc84df077a1a542c191fd1002458c35e86bf16f64fdc2a984710f5a45dc736811703760ab2671c9f5123629dc66c816b170200245b590670a1e20443ed843709ce544a66cc91b14ee27d407a8cd917021c8c5c380eb29ee2dac40b8b6124362b7a66cc91b14ee27d407a84c30a22432c9a5881310362d148b9875719b22dac29193ef23653366299891b14ee27d407a831329ea10dc5c382b3066a247e10c951915bd0ace14a8ce30565246e48f891b060e4fec5bd89f526a62e040b2906d0986144486588110fb6446ca0a926301d24f443148b6b0c3a396421b931d19b21c2aa0ac30702ca023488b53fb82ca46129fbcb8116d6419c409917309864fbe06b811700e62b7a9a9c12b1236247c1839352a7d304ac180935285672b7c1598b00a7cf13541da53c782fa05e41444c538af6314a88cd1191e4a06b4704511982fe06e47044fcb831a508c2e64dcf9f960e2c6e742a5854a172435b9118a7673aac76081d51d0546a628a869f23514a1637c82e5235a4a129d6d30f03fe4f02905d20b0a71025e85f8603012e07328b0c45d22c2117a9d2c17d02f60b729d0c5d525414e765ee8a9901d62fe29cbc21f043a088c580539580ba083a9c1c5172a254dee2aa9414a6f3550c93b536787de18a289dc30b227541c69b39071207e193c8205367a086412432d904ca4df4d9c7e1926f1f454d9e79e8f5d03a63cba9b2c00f048d4ac60da81a91e4518f631e931e936b10bc4da46c38ae6179c84f86a504821b0a0b4c169278d4666319919925614d7e319842f0df2328c41d811f227a42ac247871485170cbc145535382d214749a9535d8986464a8d8c51b23614d663d5886aa6a7051c067c0e9019d4d3e183816506691ec637f812705f21ec25c2c2a310361f045c25325a4ea15ca1e1c44707854bc60b3912aa2731b1c89c52ab8a22130c99292f0a27f10144075101911a022a709c4c1227e44023b6c7b71c261db489e848525554aee18792ba823303e41508118a68f0a6489053438d6e0a9c89151138c4215ca25fc4bf06da444a835c41f27ee41ac407533f86724d0a6ddd4bd1b76531476e52cd85fe07322f7c5ef259a2882425c58d06cd0e861eb838906990d861d083608d4711c46c7884b0d454ce624f828126350b067588eeb05760b04757532f9de6075475b4235846a4c9e13382b69d630aec15f8eb0a6371e4c0cc806109654c660f08ecaa61751ac0c05305979e10a45f24015802a4de2006c015001a01f21a8c35101c108d63438234a5ef15f40c052f5833a0602978c29917d54bbe14c93a0a5cb16342f55197898e465a95ec30727654aee08380b5256f04ac0b152ad87a211bc1a393171b3948d6360923488431084a2d435187060d42951c0cd01b949a693492ed08c149fe1ba83b2a4e30084009809e803f007c008809ea4d313542698460a4931084a2f511989824e5a87bd0f7223146668cc8406819f0504067521f8aee16941c6865b0b9d48462bd8819069a1f1c3c2520f88c205ac5e851ff9d0e073c75751e1885a27b28e8d4e90399043e2638491021e0e528dec12b266d224630581cc8f5f14c409588528587203c40d87af0f820b0c18f822f112146de249886ea343130429e4405823e44f4202516d89920a9c36c514d8c0617fc16c512f9e763d440d38f20a2333a0c74281bd1d1d445e0958160a1ef43dc0d981af1dc543de76481b71d7d394e74a8e5308e23a2a1bfc5b706fd09ce36082729087143c21b853a890720ec421811f210214ec29e84d909061002835c5270a1e4c626b7c43d2aa510162038405091e4ab2678c5890bd51c760b392d0890f10b44da880f21ee121a204c15702aa124424984e709d210248cc871c99bb059c8364c5387160d32622c2f1235a496a5f5c2e9236d2ed63198f16976708a48f093828f171e2c1304bb1a342496a246c2f309192e9605985a6973b) (q (ReplayFast.packedGroup 6 0x51c2919270a88310d44c9898d2456263c921c4c116c148ae8de843513260cfc2b6855b02d614748d9899501ae4994688898d0fee1c944c851bd886a264c91589130d762294150924311a205948de898d0eea10d42b6855b0d6248ac0118247002649160c28262a48748ac48980ff126a10d44c99243132948ae49a8435132622948c688d1108e26528dfc52d09a6521a21ac47f131a1c8c4c782b5086a24d44ca922b11a2450448982fd237e01a44be9517086e035c922869526d948ae21a8935056a004c2b4855b0602059488b83350e4207a40c28625218f48ac863443588fe2634391898f0a1a12dc23482b90dfa51044688531231a04ac48989951a161b0417b852326fe25f420d8cdb086a33244c854418e462654a34898ea8731b1ca17c531020e521aa13c0c502ca234240ec2eb17891fce07a87f28f2b20743ca5425a1c6457a8fbc043030917d62fa91f6a847432c242925c8ffb130c9354743a3e61ff20b8c1710b521d0aa0bcdb1034a3c8a5c3c42b0c662e1a1cac3950239476e11482f10e7a476a3d3c0f523360a643d353db86da109c31993db2539505605a9308a7f706747f052a9a9264aa29fbc50907ca4a9a899c50507ed1c6e38d91328f4f1d848cb427381fe1e9c1395157868e455a9f7c2f123360a648ed5177885e45da9f5c6ad0d5d1cf689e811f0c6610bc39e517785e610263199177014e10228acc0f922b14ece37c82e105da46b2890c2e122414ebe05a944ca35b46b438c4d1b8d6e1be430985171a354dae15791be892b0db431980a726d64cf21acc359092a138c99e52d789c612528bec4c722f9476605091d8a597029c214836d01ea4b5c8cb50e788524b2a3f9c4c700ea4b2a1bfd0e706fd0b763f982dc9fbf3a8c0db8e7e9f0b4ebc7ef8f8503363d3a9d7d3af1e86068c79253af833a06bc7bd538b83960b72629c02d18a54d4e00d80230216521a99acf8703663dd2997d2b11b7d482603c9208815b0d1c0564f739ede3ddc15f8f72a63b130c98bc0f902951d6628f8758a30b05941839184a61b113498f52e9886e21c23e1c28105061f0a912c073024e420a8ffd50b287119a62c486690c4947561f591d4a20716349704e81822200a403d45d38ba63a040ec92250c22431c8608eec9d7712cc14193509d5f16842e791ff105120b60209103254d20660b9808900961cca351c1ad0d451f2601a954a8d4716941c5802d0afe484440c86172849174e3089225218e3a040ec81d31d82434c86e8ef11dee174c72b86a31dba092476980cd1dba00c4238857f065e20b46c793eb0f9120b61c38eef100f1a0c11646a39dee1b4c40380310afe363c35187cb0c2a15442e5c82d0b95174e0ec90dd1dee434c7788255049e3b7476985d3100f0e041c580851b31174e36981d903a63b042bf88070c2a174c2e581ab0b423a740f88ef4900f1a1c2bf83390bee05cc4148799100e514c2d08eeb03ea3bd26c7c0311b1d3a069128e8121ba3aec3848eae81c743ac018847101c54a6e02a807ca51706842d2804f284d4a161c083eb25c10376066949a800b001406e50c79d023a440ec8e8686cb01041b290c721d148ae997922583c254827e5c5a51f9508d606688290f3208d28ffc8271031479633e862898773c441c58f04963b3c649868f109313159c315485990b20e0e4c493b303a247fa071c38301c5267e1c0807e931321647558e8103b63aba42cd4af1093212442c8eb703a23bca42cc1df03a63aba424ceab1d96076476047c383260dfa388d30f10911c3e51986cf06260a9c2648989186a1a7c28a91e5156a21645d7870f24661c444358867187616143e187df23fa11cc82e86d7180e0e2c3cf4989862626244cf816723ca2ad24cfc6cf0626022c55a899f23fa301c03a93e1251a057c5b7499f8626262242ccbe1146621640b38989987626249594859946613241539445225630d45b7869f0d7641cc9c5885901ae420497f92b31875262640991731312035c4cf4989902645cc3ea87df17c20a9c58e8c35131214846038075087a465c945905c963b204c8b98be10fbe0a9c58e91ed241b124c9be499f97c20a9c08a80731639262607688130fbe2f8429990c718f21a542cb907322da2dbc359848f13122ad40b6808a9313148426684671022446c407811f13162624298812b020e0c3c654922502c630b4050842d080613641dc8509213e45445d7471198821c449ad8b6e8e2331045f0906f054e1c4406b910a8e23204488d8c4117c21a7c9198baf0616545a387cbaf052a1c3c61d8711156a52fc519470f852a0b8428a86fd20de451c40882e922362dbc38782b10d3e3102388c2950e22461c5b747118dfa0b8428a8beb0f72446c38787110d3e310438f899ea3cb03d41538b1d210a47948f651fd8e3a1ca23b4c0f90ed11c6e179871aa2ef1ddc43d87730fde029c9745163890a04728a2c4cd010944fe01a807ea0cf01d421480c29a73498c2594ce385e64a1266cc2f316c60b8490643dd8c3a0f725c4c3bb2a252e1e89f935497030b848a2832096f712ec5b9c69f0d6e48aa5b5cd210e1234e25b0c69f24612d56167929a968b479408a4adf8a320cc4a1d4a7780fe001a4fac225018d043e94580d7022a045c369810e926f0e041a38433262e3c0248fc4c50d3e4cd248ed06d03e6429a48cc075275d) (ReplayFast.packedGroup 6 0x3cc36d815907c215a42b685630ab6235c46986b10d3e18dc46685e50b86192c46e863320c518de0b586368db701b439346998a8e0eba31bc817119e235c2b4856d0ab60564358862311a61a7caa4463585be0c922fac4cd27e1170619f80130682006c268845701ed03f617680fc8aa71bfc1768633235912460758982866f1f6c84a40f381e60cdc036851d0ada0ae42b487050f5e11a42968d0b02b204f424888b50116220a248c2df092226e446c853b843e3362248d22111ba234c17691a88917042c4694465867e042c48a433780da1caa094c6830cfa154a085c0ed29c903de03e83ae81e701b44ae83e108ca255c4af810b0d6e1bfc260842d11da21f419f833700260d0400d889b00fa0aa403991a1101e204c89e87df0faa45cc38a86d90db6478c8f681150c6e18d42de85c11292122c07b80f3000e0ecc22984cd1296254c835869901b604a4901446588ca23b4036895d07c22324053889b09920aa4912446585721eaa210c4cd21e1101e649825b1a21056626590f082170f844ad842f00da25744af86ff0c664a7443c9081021646844ab410b92b60f84036895d12be18cc37f929d10ea1f5443b87ef107e042c4a4887921f210bc20384910842049c17c80a702b110861f0806d12ba257c31986ff253a21d43ea88770fde20fc085894923fa2322203d0ab080e252c053881702ce2322085c42f098a170c1b685f4814701d403988f080db01b41f088a5084214449a5810b014610b423288cf231a03ec4884465821601b41f088a5084214449a5856d057215a4382842d0a461ebc441923d1022446c390846511ad042e05183e10842042c03688a5057215a42b6894b0e0a14449a5853b1191028e21083e1085a143c08587d3113648f4407913d00da229426180a311920f44009801b240a242436382b12872041c187828d09aa08bc03e88ed08b201cc6f247d388420f8403688a50a1e0eec830842d0e4222cc261923d0146203c46b913d240a1a868c6891a884301b4468856d057215a4382810b12ae0f8445286a10f5e04ac8c681650a46245c4c186c105ee0c1c0b080a10e4210844d247779dd63ac476a46a180da042c4ab83e111aa1f4c3bb887b0d41234628a847f132d229645e89ab085a0ae42b4856d08fe26849aa880f217a1c14452898b0a461ebc46e88bf824e54aa452c42d10ff4d5440887db0a1a2e22350c2f90e424d2c35089a48a77148c3d744898332085a07dc0fb240901b6085806d0e460ae43d588c8880703d4244406d824e042c1f080a70e3e1c8c44d895b01ea10bc37e933d12be1ddc43d87730fde18cc17c806d080d055638f89b68217042c29d812705d60f840538b4702a9042e201810b057222ac3d5c53108d214742d1c12b1a1514ee08588828807100c0858883024e168c45e44bfa82614ec450841b08563324459440382160ae41f085690ada1bf42888705117a0bb409587af0a42148c45488a3096e107c1dd910927464dfc407888f091e0c3c08f840285d30cfc1a084d50bc633441d942c388ae3322085c2c305d20bb417086fd268e042c25f87ab054621fc093917b11f521fe3d582a3117d1eae17682e10dfa52fc18f912311aa1efc24287aa897f0f8416184bf05d1042e00980230042006c08588c10d66533a25fc43501e21c7c25f88d70c6608a49d944bf85da2de2174c8dd297e0a8c48142c38ada0ae42b4870505c20f843d7850b0a3a14842918d57058626ac4d0898b2556432c20f8929103650e43ab84d505d225ec658914724ce044425f42c387c215b415c85690e0a1ebc290851d0a460b8437e833f05da0b0c4cb8983268e245ca1c84d512d60d1c187902a85870bb42b682b90ad21c143d785210a3a355c29182e10dfa432c955919310221acc247911b058653cc48842c390361f0418f82a3020e203c08f812b061e0b0c0b188f309ce4762201c403020e4b0a401c0f926564812174c12b05ce0ba449481072872058c26a80a112f6248c48146a18dfe18cc38c469b935624a408384348217004c01180210036042c8df869b11824aac46a469b85c20bac0938dc122f60a6448b4553867e0d0c29183f687c30f844ca44cf8a5a14740988852886b1b1c8df43e1899e229421a894f0aa61a6c4c686a110c2219c436913d0fbe1f0492d89271226264c36384d3285e234417983e08d4310d44a782e50d36263428a8c7b13e21a7c4c984cf0c2a1c7c4c8469b867e528c2674553914a10d44a782a311e9133e4528435129e21fc19b85690ada263c26189950a22432c37c880f1022204c40d913d22361f7c3ea87c124b6244c267898d0aa6234449389930d8e44eca1789350e0a135417682e122a225948c98719063e0c844f886a10d36123c35f82a30be6194c40187af1056148c2e6897d19b647c2493c2a70d6e4df22a9c995086a253c452898f0986432c407913d24b6244c1798b63124e24d44c9823905620c24a5282d311ea13de0f282e50546086c7ee44cf932a229421a894f131e133c46882f3124e11fc4c944cf886a253c27b8995114a263c26190cb101e44f492d891310361f0408384cf0aa6264a267c4cf0d8e521a9a1c2df26850f6638483d8a45704c418851bd8a6204dc4294b718d3e14442608b70886b48ac4c784351326509c8de94452456263c21a8993284e46f4098944101ae)))) (q (q (ReplayFast.packedGroup 6 0x55c4bd90bd05861edca6889b6880b496c43c90f905de03fc4f483e08147028c4d580a302c223541f0840509ee269421789b5097d13de07980a309ee1c844ab4405814613dc4ab80f3080a0f8227bc0a302c201b449d80f307c21a6c11c82b111560c24a5282d309ee23ea34dc8d516ea245a0b0c0a30d3622ac0b080a30d3601b449d80f313561be489d89170edf0b949a3469b82ce058405180f300da1dbc3b889450d3622f414c80f90a3a46f437b82e504520c943dc87bb223645cc8cb897b102e262c28b93b68ee305543b7c7ab09a650e41f085690ac604dc3b7864d0c9608a4009801b26be1ebc40b807f0c6608a4217833f1e0e36943b8888f11420bc41c5873d23f11dc603a8771121d1ebe45189110ee30a648ed476f86261be428e871f02a222cc3b8829901f244f489a847f097a26620b0c0f302c21c8c38f84d3287201b41f0892d1212256c21784cf0dee257c36b86332ac221da0b0c0a312ae0594051806d127603cc4d583e102c21016319876e82c30c0409b8161014226ac202876f8e422692202c42f080a12fa36ac1bd036e36b2051c0a324e118de40d87570185168e2ad85690c4624cc463893f014e184c72544d989aa0eca25fc83b0e25052e1849138814703cc05183e1085a22f40a588a926aa203c08f90bd097e220c05392f3091a18dc45944bf87c2168c0a588a90a1a136489d86d5097e18de390889a89b301a44418165227612fc44d414b867e052a051c0f3067e18dc051814b81da1362051c0a30b460f840a5913b07c20db429387af0ede45ba3d7c0a30f5e1b523b7c81b0f82130c390876f1212421415188e48edf204c8b9880f01f2465c3b7829908c6254a3b7c0f905322004360895e8297130c216896926aa204c8b9913b121e03e40a588f08c6f03cc05186370ede1ebe29981650e591dc60a889b7226e256a3b7c0a30c6e1b562d186d50b46156c2b486250e2a0ad4180833527964ff40f4824f218d1c56299872c8dab148c8d940a38036008405b83e1085a14cc009871500fe1dbc051845f26461b52051c42d0ee2029c0518d7a8ee3233403a8d9f0e421a0c464821f1b291dbe009801b00fe168c1f0842d0a6601a40b688cd00ea1c8446e83e10ad2158c325845f11ae18cc70647158b460f8421686370e2a01a446e88d70c66120c03488dd0c6610b438947158ad218dc00d8021016e0f84009855b0daa029c3128e211c3607840c28e148dab10b446e88d70c66120c38945a380da0f8421685a3127e1b5449889ed101e204c85e811f22e6225c38a88c725e6251238ac4d52872241c98e88e88daf18cc36087148dab14cc03683e10702117c44b8381085a004c00d807514ed168e036801308d2006c31b89310a46225c03f80750daa14c42d146d580da0f84010801b016e231c05380091af518de2298cc889b3147c65e44bf897e223c45e880f227a496a079c0f300da25041f0813109b218dc05080a702d2236231bc06d1282136417f80f3099e26e40b58159026214749b589250d8222d44ce84bd08c61bdc1f08021003618dc05b906d093e1524392841b135e18cc95a92db10ee0db43f78977277a205c4c3463782d2236417d8e1c89b303cc0368941116a0f844ae89b902b2267425e851d0262136446c8167230e249414c915889b3029c07a82f3092b055c85e8e7a81e722d4036894107c2269c21680f311b2125405091cb124a5134288923d101e44f40b2895d24b626e224ac0f311b20f840368941116a269c2168511247a206c3ab849512ba04dc0b2914b124a21c447f449591fe122e03989f481e70f84010801b029202dc4d3872b090e26e40538633135e08ac45a8013003623fc03e8073043a3602036c48b01e601b41f08495134e144426c88d9231a249421680fb13711366245806d092a269c288934b13711256245806d116a0f84036848b0c6e26bc079816b09b2205c4bb84270a3a14b415c85690ada11a44dc87051a161ebc09088d901ea125226cc06d091626bc079816b07c215a42b1855b130e188c30989b90c962ed2245c0f309b21c9436a88ab0916211c4d546d589160f8428892b31082203c36a88bc89b3122c1f088cf09b2269445986d7256513661f084d90856122c8d0880f16c622f421591a10daf203c36ad0bd117d136646784d90b8a23ea26cc8cf091622ac1f088bf119e22ac264848b00da0cfc2b6855b0ee21f7c3ea84d90d2a1ac49328c7912d6500c93c44d98ee61fbc3b887d50fbe1dbc2ea80eb1306148c264814907c2008400d88f50daa1b5c24780b7014e10bc93c8e4f1ca235244b583ab22c213646c492c9132d23d619f869f2aae265a2e4c8f50b86172447e48f592e6171447848cf891601b40ac856d0ab61ac446788ed0d6e533c479c69f115123b634f89a091a31a7c4cc48cf81e605ac1718ef690fb029c71245e58ba63882245c87d0bca03cc171848b0e4a2352245c6fd067e43f434a869f0915229606b80ed1916234a43ec5e501e60f8431b822b02ca46340958531057211a468586fd0a16148429193a7060e0cd414a887b10fa245c4cb82f716e521f643e82f7122a2dc4488487d8d6e2dcc9bf841f130121ee49489ab117a262c4d086bb0542107c34f90b08fa73f147d781db1e711b6e7df8fa903b63cca31bc72501e5179615c84690db614b428e85a300da) (ReplayFast.packedGroup 6 0x35c1f080f31146258407bc42925b103ce0a486cf0ada158c2ad816b0a3a4dac366852d26a60cfc1a185690e4a18942a183f68117037c0a480a30d9e0f842b680210ab6006c04580f312ae056435889530d3e03ac05b894b014e1ca422a8e4f0b8210a44a440f38116037c05180f30b3e26aa079c08b01be028c07580df01460f84079859f117903ce153833f00260d0400d92cb2982262c4bd84d108a203da045c0a30d9e14cc395406d8146022c09086cf00da05ac393406d80da022c05180df02421c94079412180da028c06f808b0242241c4a281550e4a24ec3d182e704560abc19a41558ad201b44a280a30d9e0f842b1893f0e4e192c31981590d9e15b42ad89390d621a7c78d4121928a0d0c2b4856d08d24e3c49d852d0e0a41ec090851d0a1103ce062893a811701b449680df0292028c1f08021003602dc04591011275022e4968149112e0a9c96589310b8224fc217808b0a8e150420485a281bf03cc03680df02aa1eac49d415581be03cc0518155115605840b2918d20ea245c24f86bb054243c44cb877501be055405180f302c2059483a849f21e2265c8c6891711564f444c189ab0542145435d937d2a4621420b0c15501be028c45584c912ae0a9c0b089170d7605a41c2899706164df21c2c33f0a42120434a909d06172ec44d541699156245c35d8957054e035c9c6816882c3028c06f81551156255c15380f3020e0c2c8e5816101ae442c0b4c0ed132d05860b090f1093a08e416981fb0525058636780130ada156c35882392489055607992f101e604dc05186cf07c2055424f8167070a147426790f10a921bdc20d872902d246cc05080d7084210940b088bd0fee22a2212c9290fee24520b0c4c90d760a849c689a10c66466468d93e306da260440b8160884353dc0a888d1133222cc150851525cd0e1621083e1014603cc0aa8167093e149c45b86cf067e15b42ad801b0b8243c439289490d62254c44d8909196e44fc34f83851c0d1086079815502ce127c21088b724e110869cc80a282ab03cc0b3916701e5043e3f6887527b5037e07980df014601b40878155112e24c48c693f3120d05560b28154854b456c12d847c82af093c128848082ab41d424f90f106024f2c895810f0036004c03f853301461b3c1f085630ab6055c11581ef0bd605542e4845f085a061470441578026006c03f86cf0ac6156c0cc85eb02aa0614411415591ee23949ad8886821f055434a833f0bea0f84216815726e6043c0aa83010146130419f853d10261f7c8b982a5122a2024344816520da16f49fa42a58d3e028a087c1550146043c47941558842055c18080a307c2004c0b2815511520a94451841f1916035c8d9886527c90a969e880d7085a322a0aad18d01460f840aa89150d760a84288842d211d05560b280a3231a13041f0850d20de48c440880d70fb64f440aa83bb083e544a0abc0a300da225c2108939231a4d6c483410f8d2a0cfc2fa40df81e6028c03683e101be24b444b810f014601b40ab8511054e130419f85392416204c06b87df22e631e43cf920d1271043e4968897054e24c42129411102645cc3ea87df06da130403a90b70722045482e84711272148408740df81460f8406f82a512be1adc37c8511026e130444d90f1093e13344a4842528264dfc40d82e70eae058c0509066854b037c05183e121e2148426684950d6e43c426684c1085a14f440987df0a16228428882a5110d142e290833f22da1a54aab4495898222f44bd90cb054e109485b80751026124c3ea9173021e42c206fc49501be14dc05184c10a22142c45491c10a71142e8de86f70a1514de05180df0d6e15b4367855b0d620f844a9850d0d3e226c2168c8b211e4d6c06b829523222422285c0a30d3e144435b84c10a721e8c87e8813062a1d0206fc4950146257c47691bd0dee037c05144958a4612541f080a3098214dc88488112236142c37c94f107a6254a29bc0a30a46252c4c084f78df21a7c06f449592be262c1f080a309824424408911b11da38d221ac30b229d058634f896882ab2444451935b130103ce05180f300da231c1f080230026006c01088d511060554460842d0d9e10d424a88a502c112562b6855b0d6243c4a2290fb02d910d628884c10a6e203c89e82392376498446e41618d9e0cfc2b68481047246cc3c582af02d9055628884c1085a14dc40987df067e438483988d30d2a042a079c15901e62324051806d118e234c34f8515099e1bdc46e86b702aa4df4428911b0f9d0556153888281e701b446380a302b214740b588d32366035c46e87f70e4a235a051c0f301461c8c0aa816101460f8407985690e3e158c32588dd11ae232431982e511ae15a42ad86250c2a41320aac155092a10d44af449582aa028c0b080f307c215a40108563003610d438f895b0c9618cc05b80a7085e213a21ac0f30e46028a0abc07311d105560ab80f3014605841f085690042156c00d81550c9a02dc053842f086a262c31186131c96151c7104435917a004c00d851b081211444bd807f00ea151c6bd4409867e0d0c2b4855b0c4a0fda0abc2f3014603cc0ab843501e20f840538494880b1be438c8877107e41620abc0f301460f8400980230042006c0ab871f2a0e45dc49442c3885e10220abc0f301460f8420288bd05320bbc07f80a72596)) (q (ReplayFast.packedGroup 6 0x3c7478f81d11e45249e4938f71039e3dda493c1db03aa3dba492c0f52459246e322806d0c7d24560488d029227174c77249118ba63ada487c6c7052116be2d785ea921322442844907894a128c14649039e223c141c38f0a91ff155494848fd84d63b5247dc13105b123de47b8fdf1d3523de47b8ee3033a3a3a47bc1a103563a1247ac07514b123ce220935720d123c612e9455028e005c49e48a99076198a3bbc441086e2c62160c777058222a415e8eac91db53e44f048e98472064c144469384821a4a472c8e5036a06ec7a248e59fc206c47a848d98a92134c394485790ae496a469c5150df20a9c35b869f243a4df2468c321084b1edc3df913d2102508a08cd173084a035c08c48cf918242e4151829713ed1f56083830f26210e4626387d522e64b1c1c848c7918e02f405f8d7a918f365405d8e16918323044eb90b913c523064608ad305422c0a460c29921722b8245fcc11014e2aaa45ac6f924e5179e2c785e6916713541d748a985823b4a44fc89f1b7d16362c6858b22b5229600780808c7315dc2f986390b99227e44f8f9091471a0c1d848a1835a3fb244fc1b91e45225e22383c5255d223e672925c910f0c34988487d8d0a1cb243dc46b08ce1ac2438c7290e4e0cc440b43618b1a0d82427cad9164a0bec52e47ed8fda35ca425cc9f1af211c46b847ed9af21b4c6a547ad8e1235da3cec1a728691e4615687898f5a1e223c0c4670942125ca9d889f00760ed22e8c5a90ebd152e2a3872a81bb1e443ce80dc831f00e403e402f831e33ec682802f198e52bc0ef8d14831f00bc66390dd0a9634742e8802f198e010c68e8c6b0942128c24b90c104aa06146868d010b1e344c37a83b30da607040c745d1805e331c2e890d31a25174664b802f198e430468684710942125c2a585bd076631ac23385ee8a9700bc6638177108200bc66385d104b6152a2e8cc97190a1744680802f198e140427e84670942128c2528497292a525c86085991a26343468e86f508e21b4c59581ab19d207c420c81ed1886058c0538ac08ba300bc66382570a973474a4a85951a2a1c246824541807654ea1b1c57d034216942e7416187020212017c02f06c608b41b1867d02c10e961c58540805f0d8c0178d01065a329a0b0c7ed1a0900be6828161005e0ccc653402f9a0a00bc67481ed1a120c5428084ff05b212940f78163190a128427e81f1083234641d28a5715262a740db86331a261a0454c43a5814e2cfa0c7c38b162100be233854b031e00bc0f9836382c23412017cd05005e05860ed8cfa805f067401781611a1a00cc642930b1a3207d40c742338b2204ea0b0c781101a1dfc3a5819d08ce01041b18d0f109e344c1d2884b18d60e04015804d02c208ca1b1c04108ce47541f58d132a620d8c2d28d1d07021b4c2e8484f88ce319c68a80410b4a196c2e785cd07021b4c98a8d1c805f00bc233854a831f119c0c7854b8b0e16046868c671a29063e0c787850ef600be97a802f0467325c0a08ca6831f3424136819d08ce08cc3cc8779109e49040c78d130a964bd4019802b1a1a0e94635484f833a119c000804d25ea4bdc63585871a260e9468642339a0a342413684a3052a12940c38291033a140427f846b08da0b641238cff0ebe0aec2a88232908300d4234846d011a4ed23fbc7ed19c2076466347ed83c2075468a47cf993a044463a47af892e4f3a3d5c5a9288e1e7ea75863a8f37410405e8e468eeb18f45f04771887a1104601476d88ce54b23a0c4b9234d1aa6246880e8d372f3c5e9888d151d19a621c84411801103e29784a1081e142231ec70f1881188e2198bd08beb151c23045c98f0a1e6c11942cb859a0b2a2e0d05d0f3d168e05092b68b070e2c1a7457f85e61db22b1c4b126710a2e194828a8a8300b49084537898e42da08cc4c90231028e28b80a281ef131c07b450b8a1e4ba21d0c57f0741133e2fe8668896b0f2c31e44958b06363a04cc09907b5124628f86a888cb345c036442581f25382210c4bb2355102628b94f087c303fc91a43858d9644a2185c2f319d909160ca829082d31c041224161822201ea0aec5230a4243a20acc04118ce0fcc9ef815c82ab3d440d68f20825304a40aa8f43034e3d9a0aac1a103363ff2094cf991ef606cc7924121a01a09bc81040f381e6048484381bd0376370a090c0f31b7a3dd40df8f8681e703cc09081a5034e37b2090c0f31baa06b47f040f3834606ac0d48ddc81bf03cc06f912f034606ac7a240f381e64cd40d781b71ef903ce7908f1f037a3c9a06fc19b03424fea062c4370866288a051c4231711022e54a869f153501b6045806d01be052405186cf07c215b4010855b003603cc0908523016e031445589ab01ea1adc053812902aa4b2c4b591c50d6223d41988e3e82ab0aa447d41298d9e15b42ad91b324ca23d471240c58a46130406291b301ae2d840949445115104a6959881322e6148c06291b301ae13045b086cf0ada156c93293d702320a54232918f02521c9a090c06d01be028c09080c5288a15b405186cf0ab61ac406f8121018a05241f08021003602dc43e80a301e6037c090806d0ada1b3c2ad86b1018a4dac1f0869f08ca4e3c43d412181e6037c24880a281e7037c051853301d6037c0a480a30d9e01b42b6856302d614749b586cd0a5a4d4c26884b52366) (q (ReplayFast.packedGroup 6 0x370e1c0845a9b833a1c0ee8ef286c7161c019834d2aca0d8a484c0bf0172390a165c2cb12111e7e2d4879f28b136f60a1813d0a1136960bd909f1121365e01a929a9b1f180c8af4d899642110458f482b80664c2a2e7c38d18490eae1d58084800316942e788291056209c3e3818d00020d326c2c03928f13606006809e87530a0c259439da53602041ce83a91d7535ee01a94888ee310dc3b84d77973e00926abc04110c9352632794489a3f164c9704d1d84da4902689cd131385346e1c084589a3300e4aa54d1788e217ba685c0731a15345600691a49a27532c5134d0f91ea270c03b89ba91eb01cc47a4d0da9be2cc2685c0751619342603b8a2296cf049c5b34bb1941e03ac50c49f18a2e27c250dc61d156101e603c8a1b1a120bb45338073176134266428a7e943732f44e04079943650fca6682f300f22ec250dccbd14360be44fd481d9a16342440e8bfa9a172a6456682ed1511342617982f9172d34160758b109493049c93649cb945a272c0758a489a0315dc7e54cff8ab2436267dc60b0e0933b62e98f1699d351fc5484ce596c6218266dcb930d3e2e62668c5d31de533261e390bf259a25fa663d46514e926262ac8988848b1b2c12247d98c2a18745ee434b85f60d2a087c10f0b861f6265ec07500e62bda575caeb17211da63b48874910f04dc4434cb18da63fb2653ce9b033e3a120b8c1710f19325e2c38180975325941fb473d85ce1cf23b9cba90ee5322e03a807713c9321603a909684e70bec1394c6b92d23baa620c5a90c7530d649a92168c1f1c0c30748cf8626233a2c1c57b0b0530ce32a90788ac712942b14c31835a487a4fac34113e91a4e380869290f7164443d42338cd608ca1d0c02d074112d622684b4926f11bc49b4c2f87024ab2612c1ad1d5d15f62be928a923f107448f4c0182f64eb23f9c4290fe52ffe14d82a71379262e72683b491d308e418488e9070a262ca5981388c7f427c31f90fe97b31c048e74bb194160bac4e847ab87fe1eaa5d4c7ef16492e260508d1e96ff498c5604b79847e04ca5bad119000d2dce59291f520cd2dc611c91fa964b0eec59249f58ab615b44fa441986820d0c20c4b6785d6054a0b4c309278e05a216ed09f05ba15ca0b4c1690612529447481950272262a5b0c0731b2d262e11c94a5061205e44c54b478f26208a592c41d24f9253e178894e962b10fc8c44ac980e60a8c08e4ac1826e0c349d293108d8b427c99244938d8a45c484f9274863f448c18f8493090a479a557c6c705621bd2090c1211f112a2e0bc817b041929de158823a94eb438c3124a5d8caa3b32515c645137127864f0825e93ef0bb41798a8a93eb246c1a1937500d927b614c829713c90a369608bbc84770c3c14682910476064c38849e985da53f244bc51b112d22a621786330e7a22a24f0d1eb04b926e622391a2936f4e6c23b45e98b1217a24d7c36d083a047c92549a785324ccc97749a59cae3bb42388ef693433bbc4d08d9907123bb24d0ceed1cae125477b499d9d2e3b240d68d9493330f941f68508932f44748654995836a3cf24c9cfdd1fce09b47bb49918462474ca7e4135826a02c4012498f80ea10a4063498d8a8e1a123a8c7510185262e84f938b0ae5198ea5d8662930f10cc0034981aa0211724bfc5030a0a0b5a4bed0fb02a125de80d81dd1e9925ce4b98eea92d30cac4b4497386523b024b4c3331fcd259630f911292c3382c84e495d8b1e166437a4419883201b24a9c0b50e5f106425792948daf0cc4760468992c228ac61a868917521b5c557918d16ce0bdc360872f26ba30ba36bc689175230d43979469185d1a264b0872f185e1b5c6198953130225fc4ae8aaf060244ac9e29075279628ac5b393f317fe4acc40987df22e64c3c40486890b7a019c02093c892bb1cbc6178953186a28ac49089648daf25845158953186a1cbc61784c312d2203c89e895d155e04dc89d8b670e4230c437c86d7257a30924b4c72f219630ba4aecc350e5e30bc4ae892116cd25769b589538e5e30bc4c0897f12d2254c5ec8165155e22344ae4969986a2d9c360872f185e254c5ec8165155e28ac17d935c92c3254c5ec472f92c22abc4c0897f186a254c5ec87230e4a30cc618918d27d228ac5b38ba90e5e171458a44bfa5d618cc25f496192c228aa4b2d36b16cd258658a807312c230c44a98bd90e4630d461986b7055248624b0c9530e4a2f624a9cc351456254c1128b1492a7258417382ed05e20bcc4a98ba916ce2abc6128107252a02848c38c2f085a478440d8757018e01cc58a49618df22c541bfc2e506920a8c039837e92bb30cc4adc30905622e7c474951716fe454a4a9c2ed05e20bcc5d48b6728362aba4a7d137053236121bfd1230f76124c2429212850f02641654285850a0a1c1bf494b86fe16dc36648f981d6298a477c17702f20ec441188ef087a23e24a2d2231b6124f60d08f8290a701b429788529273249c0cd819f127d1b6e36d893d03aa24e249ec93d1eb125060ea8fa6927f375c0ea8dc6927b1b6c0e88f4292733efc0e78fea926b0d041a1841100d924ce9378933126a07440ef8f36926b3d1c0ec8f2a926749bc7e181e11f5924c611f90f485eb0bd453a8a8705ee2b223a0c5130e8124b64968f4d1f66073c7ee492d925a3e840ed8f2c925b07540e88f3a9253) (ReplayFast.packedGroup 6 0x341e8008ffe8cb3341c32c865f20bd195e32b866120b5107639d841c9c5307647144dc1865e0cc46e0915da2ba076c98c515d9d06077c7484dc19b821b5a4bbc9771fb90a9686082a4a2b717b40428a50a2b307ac0f484188ee31be44cb428d851a2b122f3d4f514990da61b485e704c9136e26d834a851b0a3462e46698ee219a28a8d3c722a13066039916492e71b9c01b46698cd230642198c3692d325a44b951519aee55728a7d34b1399452e527910f1481046617d8118a273555495f411982324d32524c52b1492526289ac65b1fd944ce13280d104bd1e960c387a524e544be0d58e96a257282444689bea2534a9498b5119937e0bec5054b599dde198477847fd85ee1ff2528cb59223236440df8e8e93a327445284477897a11da686cd0d14c1447603980c290c71adc37c869f10c64df288ccb59036606c46d05113898603d43b593d499fb130c07a8cfd27a9442e2fe864a914b005c4524037807200dc132510985fe0ad483f9153032a07f49b681fb039610648aa49e182fa05dc4f050ff8bba167239dc43d0e7543f60be91f2a003193c80050f582fa15740bb856f0d62097a479c073044e23ca72fc44d0761352602083b082af43040ab46d7865e1b5a664c4231cbd173e32a85ce87930f2466446398b4218e214ec2a30539158e2bb8d48895712ac2b14d1fa86619e24fac3f31a3d24de2b889f48927128c24948f1a36623c211dd475047523be20d88ee8c73193c31c492987a224da493c927125143c605a806d261d43863819340a1b30cd415a872698d73b74635826d1d390c861798320a173174c77e50b7a17e33ec28450ab92361a1284bc42d091533ae2168bd68aff07cc105868486430c843db857f217a44f426e84db19d5423e23f8a08a0f339b47fd8471201541ae2388ec4871f143430a838f20dd265e2888996997b144465e4c8fa6aa50046474e098d4a08f265ed35927b12f66261829922f2432a159c2b3108528de21e84371791068e0de81a31d4526be7048cbd20d5239e4d787dc8fcb1f941ef40ad897202b241dc075146d1fce37c8015802a4212368c83b20f10c2e473830a86b30db42148527099203d405392cb0fe64a3c36883589437016485446fb8a2a1bea41bc6151435005641b87b88017002c00d913e801744fc00a800b0032014c71f48e997b223a2833ca170e3e2862519c439087e2f22201c517024e100a401c529100527464e880eb146520961118dde853b209414e8b5682c707b40f78162998f419c5fe4b599b2a3b240dc8e8294d7295ca308ae486170c2ca2b8b589177119c663430b861622ea110c221139d22ee97c8a6a8443294417c8a0882a7185411088bb02a613748b54b6185462d82843c5d32a7908c628a8230a0c7418c52650798c6610bc389507584523362831c9cd01d628ba71ac0f516cd339667294f29b4f53cc3f280a2815b144c05649b79b2a3b141c58ec890db14a436092b924b51ed61e987b510d91c367878ecf017e369a37dc5170d111ae625d869f0a2a26da35ac2a7210a1eec8b987df0f72446c2ea84c90d3e1454885937d20c641743868e3508e6036c35c86b50df6465c30d933ea0d701dc5065069904a2302833ca9d01d62f825d8cbb11381337628e816719ba127c2a450638a2a536a825c51d02ce495c2a44d87a096105a6bfcd7f1b0d41865e9843317bd35fe6bf81a11af941662e98da2a097105424d84f10a9140860398077144d3f8648089e28f13322c58944318a2a1a7c25d915c85571e24155441f9e6e3f821d4c555083d0a0614083a8883b10745ed441f8abe18aa20ec41d0862107c5e54583805a160a806c423086e2f927f0d03f1bee0e2c81a4fdf9cee11c48254fc5810a48a426a8fc380b20eb27d7c24105ad3eb6095922a9f3312bc2dd440b88160262756cdf90352406220ecbcf083a2f92587d431087a18c4587419b9d5a066c7bb4e07886e2be26f6cded1fda3f740e08dd69bab375479e8dd703723fb2484c9091c0e375a7c3ce4703a638c273dc0751b31381e73d8fea90bf381c76046f380aa217a1cfc6e50de64a6c1cf80849eeb13d48994ead83363ab479e45b5838206b47c145a78c0e16d4325446188be169c23047cf8f9e35027b7cfb32036075c7a64669887e19a27b3cf67265e3e0a7b3cf67033e4ac47a64f679b6206746f34f518282431a79ccb0700ea276a79bcf37206e0e346fa4f37870e0e246fc4f1b9e36411a795cdb11bf6075c6e54eb19d624102792cf251eb636c40e08f4c9e4b3c940da81b71bf13c9680c81b91bcd3aee7dd8f5503ae40c244fcebb113d3c6e7ad81d71f813aee75d81a1035a36c2783ce2b03ae38c275dcf5b1bf2067c7c847ab833e1eaa758cfbf03ae3d62757c13d0c0e0f3a756c19f1bad39ee05d8e369ca30bdc17d8a889c9f05b46684e4b967e2a4a69cc5311a7138fe93190a69c4b3a1c70d8ef10afa3a7270ed26302c50f3e0a183cf1b7924264848df7017a360a703ce071c350a3e0a08b2680bf2154147405b816e016c02f4e179f2a3e342388e5c9c1b069c6df405b80b602da705c0bf1ddd359e6b38d5508e23272704ccbd13ad381e05c8d989aef064c6bb4ded9bda37e40dd90189bdb06fc0de8de69bcb0774823439d80ae00d41ce4dd59baa36c40df8f5a9bab06cc0d88df88337505c0d8819b1b7d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30f494486290c3a368a523c451089630f431492d52176187471049a382d6117617c812705c641ec22e4969a7f22b2a22ed1251dd50bf617e9152851b1cb414686a1158a3174393845d177a1cb414681511346442222ec72d05c60be44b4821d165d0a3639689a3051a0bfc61b8165275e459c092856d148e127c25780350082117420c8b2f075e306261bcc3729ea316a61bca47158a11fc62e8c51269a12f48b99317165d0a363968c37060e0a3261bcbbd051a1cb44d1812b02ca4af42b68c471b4e30da895c307019d44961818150a1434744107509f834a047284dc0e520db43c4661506581ea2d9a82bc12b25762e7c3ea809d08ba10641168feaa05f08b47f34b67843e0b7c5b3502b861254da805c14520c9400e8da8a888c6b087c31a4fd5805e3f540e881cf19a53f5669081d519953e2e7c58df3205640bc35190309f630ec422987309d5736947608e8321aa3aaa011c131025a008a755c1d51d553eae01e813f220e4a9a7d3c22316693e964ef8add05422cc27cdd12b14093db68108fe09e97406c36990469e8b07647d24f359e8a3cd48014f4583a2077c7ea4cb180423d140ec873719623f727a2cfb11f421b4c7d54ead9d5a385a79ac1d91f5538fe04d8d38935305144d44e1da0823d640ee8fea9bcb04440da948d00f536968ae8ef31d0e077476042918c1215ca0b4c6c710aa0a42009c01302d12dfe0098b7e9b37004c8a84d77802648ba055c013015529de0098a769a73004c6bb4d038026369202fc01300bd33f60098d389987004c71f4cbd80263872362c0130d892ea60098ba885bb004c16e48e9802623a231fc0130c7d1c4600987109583004c560423b802608ea249c013092504d6009813492cb004c4b2495b8026256a65bc01322e11f5600987d49933004c98848878026221a640c01327d1318e00992629803004c60040ef802603ba613c01325511b0e00986c29117004c4454a71802655ea4d5c0132aa1260e009918a92f7004ca0c475980261d62067c013019d215600988548273004c09c496b80264c1a4afc01322a9255e009912c9293004c84d493d8026427a49dc013214115ce0098572804b004c0124937983e03ac60148f991f22c6249acf371bed245e9c38a270b8e278a485d1c3240923760e8948e8043400c0108fe291af1574a0648d59b563c740d48f2c919b07844668def033a3712466c1b5033e3e22464c95d23ed22f645e8f6b03aa3f5245ec1e103b23cd2455c8ab036e24f2455cf2303563d3244dd0571f3606ac812488391063d6c6f28fec9107220c0ed81e12005220e7b581df1e89214e0e88daa8f4f3f8c3d39002909307647d347a783563dfa38cc3a919e11aa67b08f6d03be3d2a2b6c09b013a14f22b4c6611d1d156e6939125193114f6009926320d9119630e8615175510662328419084610b461b4465885e10e42208c268833311c21b8c2887ab04cc878436f8ba63c2a1a1c51d02ce4efa1a0c4f327990cfe009817b26ed01b68f7874326ca061200dc2e31979004e009806d067e49c400985690ab6189423240138026006c39340218da6402a009c013004245bc04f433f889e45b2175c12705d6143448542e98ae224ca011c2af048d006e2b6916f06820d0c4c189ab0686145c4248341004615b4174896b0026006c03f895700ea10cc00386f9067e19ec49b88d502da0bcc3d38d9d18c6366c6d1891706120f54524893a86871c7c2b643418ada24dc2b682e900460d044a4843d109201d428885330026006c03f806d067e05b44648d9d1b3e33f422480d7198632da1a0c84909861064865836f10361d5c2b682e9126e01b41a18341266202844668075087a030a20cc0230a2215b4174884900da0d0c1a0897b12be01d421e9411101e206c85e8757266202846b7893711ba444c18c864086df130c179836f190221e438c862f126a106420d80a10d5214f2424c8491106008c44d856d0e3e22ac83e88bc909324dc2b648258df229c23d2c6f9129d19b695d816c8adb008c93885690ab61894232872c8047004c2ad8185004649c4291856d22b2156c2b486250ae30ccc863456d80da0cfc1a090890cda55ba011c0130042008c04f4469a2820542011d17b00da14bc00983430ad215b423480230042006c2b88d030e0a36f442445718ae20cfc036852322f6422439182ff21b115c6291813110a61bdc036833f068645ec1fb844521121c8c2b8816502820cc41959109230a098411782d1104a01a48c489170f4a26aa412c013003601fc44188cd11ae01d430a8824a31301a448b942113554616036852f0dd21b7c9a9517b8ad2156c315916f0c4931161728c44a2df01b4224916d8c8a24d28b5c3c721c60fda4b0c4c112c24aca8b2c6ab12ba09928b0c30922a51d9602387648b57059409592bd00da46120b4c2b10472097c18481692a1e2572092d3c121e2445a06dc265292e2aba043c69f2711014637c84bd08c60a64139886d010e41ec93980510b56036406d81252a1650f271ac2e11c69417e8a98239056247325bfc1c916fd1da63b4925a9187230c316505b8c5a03b4a5183eb164d40163db87bf023e4204a1546578432195c32c4fc783be074c7e08fc70da63eca800c399074612ca7cec42f08522f42708cf9d033e3842683cd071ffa400c32890049a0f341c32d86552011) (ReplayFast.packedGroup 6 0xac32694590f3e1e142a694d291f319140f487591216239438f83f90c9a23e46d68f49009a16a439286751e8e17cc31d879f106a06a439c8f3b264e064247cc6450eb2242c47283f90c9a23e46d88f5f034a1e7c2f986751eb9242e01a91392a6523e60ef8675017e36da472c75903d207ec47288f912163c8c78f81df0cea3ca2485c90b1eee078433a8f7e9217076c0ee86751f2523e67be8f2703b63e42472c51d089e19140f4871f0eb202d40fd80b3012a14cc0bd85bd0d0a0f8c098890d1046447c48588f911ca0e1c6828a58921b180c48692c50b265554315490d826214740bd8a712a65242e2de8823223e23e44728345070e29c458348f99b5202fc78f48e591ca27d47bc48e583b627d47c6433f81ca03a419f48b186f24b923acc44f03d2191404a875907c61c7c34282f703f607fc850855f096a17aa3acc0b30eb10bde2ca82f68eb305ec01f950d0272146c3ac89ab21ae29c2221c3d70712110a2fdc5fb0112071a457c08d00ba0092456c13905b522566ba8d730a11223e6978d310a1116b624e8894852316b4148487f85ca137a2d7c58b0b5d216e1c08447162a44fc423c0531435200e6b58d6d09651dc634887048e9f23943a781b91e75084610882128e9f06fc4724703888210f455346a19c2a364405d8e8c8cb307a40f39116842309fc10846578f6e1ee485e913d2236449c44745e7a1c6164c31544bf885e12fa2f2c51518f516ae06a80248a7713043b8450f8a1e14ec7fa81d11f9114ee0ef8f448a1f40c47dd81d31fcd11a60e68137197904ee2ca813a88bb341c32b865d0cb110c6a02818505ef163c342420b84aa092409942058af60e1c2d09566838b409c81290290b9e3e22021c043149d03ee0a0825c8087010c0e28a068087010c50b80fb139a0bcc102904f02a108160218a1705ca03ec4e68043142e0bcc184821f205d071607d89cd008614ec50b40fb915e03ec50381c5051a04360868342838b010c50b81c5020e054410f8c44838b03ec503830d0086285c29988af252a028405a8a39085a40140e2821f05ca415a0e2c1510086285c178834881f7010c50b86ff05da071451782050a1e4ffc42180fb101e054408f913d020e1c5c24792bb061e28e45c492b6840b0a348c38151051a0d0c01e81c5145e010c50b92d52096106c90288730fb6446c81641c58086285c45788b1115a0bdc14681670686205c067803d0136289400582df043e330c0ff81f31f46375c0e2806b00ee01bc87882050416032c0688f7323fe3fc217bc043142e0bb417b8a4108fe1e8c52642f78086285c176890d20dd010e45782f70862117402189cc88bb0594180856c80870bdc218808700d251140218469148110c617b80870a22281c8a788af02ca4f4404e809b21350bde04382f702a21a844e685330bce1444457934b2212281a17bca2f05ee242c50342f7810e14449ff82f7010e4ffc2188a2f026222bc2d592bd148221fc51c4431810e14440b282f79bd62732021c74f0e06010c45782b105ee257c0ca94a485ef004c0214273aad6021a021c043142e021c29985e68087293444e8043010e1ca423f8a4080872904299847f0e4d004e15886c70472098412f80430025046e37f8a4880a303d437c84bd0532466c139894f00a21d8484f410d861a033a043c28d02d61174043811b139a22bc52786a10686320450380d7021a0bdc40b905b2295046e3918a4c810f1c8c043811b135a2b2c6308c3d19021a844858bc28237021c314816b0a3a043441b8acd1562046c1508151086253ec5444431a366494c17e411b8a2e05ac4318abf02365114544411b82d60b8c6d3901b156e2b7c82d410d8686007c895408782d61c8c40b8087183e2a9c35083430542035c9d8905b1825021e0b5881700ea021c223810d02362b3421882a914c510c635b816b0a3a179455f938d0862035c17191b3151117960b58e008237131c03a8723231a1a841a194f701f20a8406b83eb02361d1442d92010db21a5468890b4821b131c0b58723135a2b2c6308c4b19021a84005836d17860b8c6398802810f05ac28e87230a92127c4b4851d02d6205c03a8549093e126c31684c727f22b3455f86b708c6145434f808702a243ec54482e327b21ae42188861021a467c5628ab6810f0a840439003276111764d1828d02d614742f2854909a21c8c22e8937051a17944d1845d02d618b439188f918ae24a461e445d82d614742a484d109361c8c4238c61183e117403a8bc3158a46cc62580d701ed211e268849b0c5a291c6098c210d3e1be4423929912fa2e8a523c0f500ea0d645238ac5a40e42a410181f7010a36546cc81d11b25268e146816b0a3a17942a484d102921c8c5269063149e2cbc51245e582920a344d185e516422b145278b2f82d6147459791b31186290450385150d3e0b8c943911127b12cbe1c0816b01ae416c8a582fb05f205449b58a0696430a34562845114492b16146872320c5179614689a301d605ac28e8ac5164230fc6018629108e112c5d58c292366029c01e92d510ca1792590c16b08a2111c6108c0d0df2211c0538ba324e64dac0a84ac5851a268c1ac80f511f2111c523cc4d0d6e486c59048f981ea03ac0a48c3f0d6e486c47c49a3829205ac28e872318c2268c5e191b301ae00f45268a47183e01d407b8c4b088e)) (q (ReplayFast.packedGroup 6 0x5ec68188550709075e3468695010a33ec96989330ad61814a3e82191a723cac03c89af063a186c0eb8fbf1e5e3f041c681b91111075e0eb8f5b1e463d7c2e78f5888f322dc0a0823d0d5e04f422a851b192614b4233882d0d1a0d7438f827713ea021404e809b02ce1c9432685bf08f208bc1b389330d0216bc4868855173e23a469c80250a9a4ca44b486cd06fa37ec0eb8db08d9b39947df8dcb1f8204441c689d88b5f3dbc2d78f2d03c23eda2d7c1d503b23d4a1b3c2d119f508f645b814106ce09941b3823d0c4215742ac855508aa09dc04288b70282027404d81670e4a146c38f83d10c9a14b498a8c6f04ba2ea4844822f09fa1b7448686cd2636016c2a685af0f5a36bc0f08dee8f5b1e2468783e115aa274c9658ad88dbb08bc042823912d234e42a6897d06fb1e2468787b1190a2b9a1b3c23d0c4215742ac85570aaa09dc45b813d0282027404d816708aa1c9428d871f07a219342968295056e0d9c34a931518de09345d484fd0d1642243e1837c8d170c244bf437d810a07344b490a5126625f410c80790db90d9e31085570a3614b41318239039a1dc449987f7105a1a042ce423d84ee22dc09e8141013a026c0b384550e4a146c38f83d10a5a0d9c88683cd056e1eb444b83f7068213f41e387c30d16098c11e817d04fa09ec2b9837d00491a2e15b829506ce0214326869511fe31bc358824d0d1615bc42a829305ce21ec10c895703ce42944b4897d0dbb343c36e89ae92fb37d46fc8dbf126a0d8c6d846dd86461ee488d86dd12fa1be432b46dda97e1b749198a4292fb2f1c5dd86b5141525a617282e317222e6453e8b8d06b227ea43dc93304021a123d6c8b7027a050404d871f0a5a187c1f4867d0f5a098c43d86b10d1a441a3d6c52d047207343b88fd51b79176604290151bce407c68b8e6e84ef22dc09e8141013a026c22a87250a361c7c296882112fa1eb42ec89cd12f625a41aa90c1105a19cc88683cd056e281c13b954325a509de8e3826302fa09dc4c5954b042d281e8b082b6939b1c9445b813d0a5a11540a088210f5a176428d897b21820d5438f8803221925a6296845512f6430428d8969126517663d6852d08aa22dc0a0882112fa04f404d87250e3e1a042ef85d921a624cc681817b1b7a42fc4ab82b722191eb62968455116e0504410897d0a3613f41fb90c10f5a1a044d6c9a3199626ae67081df19a5268e4d181db03c234ca4d1cd6103ba34823d6c52d08aa22dc0a0882112fa146c27e83f721821fdc0bd87ac8fef1fdc0178d6103ae334a4c3cc8919de15f46ae47ad88aa146c27e83f706aa11ac45b814110421eb4855497d98ce19d41d684a112f525a6048817b0d0a182488a864312f60f9c1aa89828f5b22dc0a0813d02ce1154392851b0e3e05ec29681e903d607940f386810cfa1eb44018969105a25ee1d883ad245212b43794969812222441a082d12721243646088cf20d2243244ad0bf1b79200e04e809102f60f3415b8e4d10aa0eb465483551a0620b23d6c3810c9a128c250846b0b760eb41aa90c10c7e1ac440189370f5a22540d0857d14d60b94644489599ee33e43848cee8f5b13fc27e88950f5a357249bcce719c21c2466948038942128c2528803191a335c2be8cf2921b0a7483348a5a11a229461a490b92be1a4a472c0f509924b5c90a48b185e22dea3acc077130d0cfe6d68dd91b1637846ee8181070e4cec24a42d5867e3ffa04ac2d50c8a113c04a904b0e4a1c7c4fc90990a66021449b80070e3323e410f888908661dd452d8ce3163516e607480e5004916be6f3949f017638ea1e6cb9f056d0b5604a9099089e191404287250e3e10543068505082e0de41bd84a1095e126c4fc852d02f642fc16a85eb12ae18ac9a882b72a1a153216ac44f0c8a025420a90bf21320214392871f079a140c20b837b02f60b54340867d03ca079c4bf858d126200940c1854d9b6a22ac2a688cd035a0704790458d84720ada2a6c8cd1b6a36bc0d58da885ab113c3228095082a42fc84c8d87010a13c420b837b094212bc24d89f90a5a0bdc16a882303f24d44221c23912fd0b56227864505ee021438f83f90a5a193488186750b5e16340a0854d05aa0e861d0844312d236b2221c1dd03be36c21d0cddf1b6e076c6fd42d58bde0b5405f907885ab14cc16a947703ba077c7ab42d588860b541d0454d810a001c70e85ef1cfa077c19fc1e11e850256322844f02f6025405981ff03f607a43ac871f0a3a1534472890b0b721c9438c8f8528fa0adc0e6833f047204c44bf82630b1625ea38cc64503d21d6428e88e5121616e42a6844f000e02d40ff80950a3a113c38f817b28fa07340988719234622c453847198e323ce22dcc52d261a16e427e85030a0a20b238cc71f0a66343c3c4871928120bcc0758b0291cb153428e844f0c8a07a438f8759016a07ec05980950a6605ec34281290c060f8c098890d11ca447c00389379a1e3ce40758fe08a9b1474227864503d21c7c3ac80b503f602cc04a817b0a9a1a1430183e30e4a04c44868823223e2394315859311f2087c44482e51e6d22265898a59162222244ec48f995ee10cc57c48e5878a18844bd454d8c8a242c47c854d03b6077433a80bf1bf5153647c88e50cea19140f4890b07f224dc2a68ddf12d307846eb49379fe20784804454d833e) (q (ReplayFast.packedGroup 6 0x26f21bec31722c21c7c1be82f3032a0e121e6d09928c602cc6bb850307990c5e058837f062e0dfc38f82f305da27dc4df82a70fe50dfe058837e872f15740bb856b0c5624ca1bfc195072e1a2438f837f15662714221c2e511a50dfe0ca83970d1222740ca871f14620bcc37c837f16350e5e38f819508620dc41ad839714622acc07a844316ce2eb2221c2f328160e121cbc43106b60dc42658519032a167c4e282a70ed20e5c537940b150110c60ca9360879b08fc45643858df2087c3da8c4516d90df6058871f032a2acc4e786f914ca0a8c00a43178df21ed209ac6f905e61ed2058c343026a059c38f871d06fa25d439280b1007a0394005831720d90df609a83710e4a02c41a1803d0e3a0e144b3837c870b0d0c06b869f254212ec2ea87f910a2219c84e9233070a2e9c9788b64870b443c35c8315273d0df607290f1068600f40b3871f209619fc33d868306fa024410f893304b60954658413586e21c940588343007a035c0b3871f0e3a065409a84b9070a1a7c95087ff0baa1d14428800b062e039421883cd198510c687a8295269241748cb88b8879b028401e80d7019e02ac173910f0c7a10cc48f83cd14790e1609a83710e4a02c438e816700160e141a180e5007a059c38f8195089e412c055892913090e1618b834301ca00f406b81670e3e06541be80a1070a2614878437da14e330c08382b721e90c5e0b3808d05ca412c341885e826b1c94058871d02ce04d404682e520961a0c005885e826b0c5c1a1803d02ce1c7c38e819506e2266c6318cc301ca028409a837c862f1c94058834301ae059c38e812b032a002c2188e7b266e0a9c03a81150ece1d4c3b0913d05c21a24219883b079a0c5c050925f289a2eea218c34302ce04ac0ca9337007a1a244538a45019e318c66186b705ce028492e887701ca1fbc09a8b2514690f3603a82a70ea10e163d987f5023e2c9451d8075185d0df65218c150d122dcc62140b182ce1c7c058812b06fa4cdc5f8437d8e3e06540588bdf0e3a2f4c830834301ae1ecc1a387fb0fc60f72058c34301ae1c7c058846f06fa443c9cf82e7052a43d4067437d832a2f8438e80b10d3e48fc5ea40b182ce04ac058933717e502c61a1819506e21a244a880cf05ce497c43987db01462f8c227904b011a02c42dc43718256059c99b435d927e36b214ed069119e0a74460431d805e0c740e881d91a650c7669081d31ac10a7614e8a1885f70a941fb862121aa255c11c8384854b110c85f4235846a271a052c6f924e6029c0524285a2e61eec84242358852270a052c2fb24be21e487c887522e61f7c36086f901fe14ac26482a1253249cc404931711ca465c34e80a506e1081e032802483af1a04792901926c622aa0cac4550e3e146c39281d709a202140ca84cb21ae026c11a849b1456127404e94af21a60fdc1a08505040e33746cd8285054a33d41be42a592d20c2c7c5428588aa33740eb84cb09a2065486b851b295e0fdc2828341013a1c7c3928085013608d424d8a2b0c9a0a140f282d912d20c2c4869012850b10c40fe82d90616143a103c455295e434c04e809b02ee127c24d857f050a019410381ed08610a162dc854512d508d60bb849f09360f3415b8249013a52bc86980251a7201942bf85ac832b075c24f849d0e4a1c7c22a864d046a0654142817b03920a9415b858d06120a4c04e8d38854b193422a871f0e4a08d40ca8285039205ec0eb849b09a2021424f831d06ba26bc1be85b900ca07940fc82a486bb127c24d835d06fb151497f435d839205ec09880e901ca16e403281e503f24c4c1d089650e023eba18ec4550e3e146c39281d70936193411a819502620a140e5817b09a2021424e852d040607ec0f4831d135e0e8431083e92776260a18ec1d7050a07fc0f482a58a8a36ea142c1d70a8a026c38f87250c9a115411a8195140e04c40eb84cb0a36051c142867d0b5e243487a85f90b710a1638f87250c9a115411a8195140e04c40eb849f0a3614b449982850c42187c1f48309278e09144c14235a30e0d0c825816719ba00f460081f3050906560eb84d10996146c22a809d032a073c2a290c6839f05bc85f85570ced065604d871f0e4a075c268849b145625a404283e3032a36c46e581cf0cfa375a0cac09b07c6075c26889f50e3e1c9424d8a2b12d2021422a89af00f219f436d82350436375479e8f3f19e224e40ca8310846b02fc7f4838904690a1615b890d125909de0d68e26846b222457b41d7916e059c22a87250a361c7c1e8864d028209dc04281d72182434415294af21a60fdc84485590b3213f418e82350f161764117890d04720a146fa8d8d1bf224d46ff84710da63052142c52d0bde01e473882851c2e06a41be423589fa43442cc85750aae52bc15290c1010a14b415b82490f860d740b784790bde385c2e79037207a40d47399039201e08d461845cf874a3f7a23ccdf51b1a37e46f18dbf1b9624d46fd8dff006205d434385a50bee4cfa18ec96906ba243418e435d84721a2a18ec085056e0c746f787091be10c7617289ae847b37bc0ec8dc8838b17bc11e81d9038908f67318fb51f71075e13b88b7027a050404e809b02ce1154392851b0e3e14b411e846719260d74357882d13ea11e414a83cd056e093418e92d303ae15ac3028969174a009218ec2b7140e) (ReplayFast.packedGroup 6 0x3a6c0f581e91dce386402790d31dc6193c680400380060624136826b1daa3bf412887091dfd062674f8ea11d4a09a42e98e9921a25434127855707da46cc0b740038d9e0c4c15687a9104e433c0018ea521ba1c24754400383121d7c001804f0a9e16a40c58911038e0af485c418b83d607a4711406581260ca4199832f062615c40f581e900ca1b3c33b83ab0316150c7448e931c2a39fc1368791288d150e18981e11dfa150c752418b81260ca4199832f04320c4c74e8c6b03163a1a1d5c32f066619dc049869d065e024c19988f707561a2a34ecf67119a14fa345ce8d1e160784777406580ca1a2a103c4a5094211b4103468b84561c9a33bce851dca078476e45e9a02e40940f08f4e8a7f39fc0d48d9080cb15c4049822b06520ccc19783130a66021c29f85e900ca19dc30a8e911d4a52c477e854384da062e0c582ac80cb150c1158533010e1c8c0f58333236218540328b39176a2c8a032c33300c917a629980870c2a3c2a29fc22b0a66021c391809306660cbc29f85e9259e17b22f4c615113514fe3918571012608ac199832f0a7e23dc2f69297102e14a4098816e8bbf177c75d42059c5e3c1c0f0828a83e316bc7b388cd069623540d481d91e510536758814d03b20784799414d9fa607547b440938d16053410281ef03e2079411583330bd2361482c85d31c4202ec01f836f013e024c4c0468b87a208140f781f103ca0ca419985e9218236146688ced2172244482c85d31c423c1415e90d31e2217ec3c78c528bd308140f28570869736ac0ec8db6851738a4717414d840a079419990c704561c8c19985e9102e17b40f89207065e0ca410293630a66021c0f781e52182445c86890dd051615542ac819900c21a2c0a685d31e2105362f690ad2172416448985d31c423c64383814d1876070436988bf06962b82345c5ed0a5a41c42a1894b0c2a35822f4c32f06660ca4102852d03ca14748638c6902f200fc86889490aaa051c0cc824f26d6241c1e4d1e9254d0816a5783c903e208ac199832f196a3b7477a8cb31d0e10841e883f507de0fcc7778eed040a3bc43c186e722be17fc7d58264840b00cc0db8204884308ac31443c9845618a41978333295e0f240bc83f5013a25ac8d98017032651521e4c33303ca52bc9b1857f03e208ac345862907de0fcc2108793116617a41e4869d008601cc476469d8d3a075474986551d191a7675c86551d651a2e19981e518e20f2406b94af26c615fc308822b06520cbc0768c67084233fc314937923de0fbc47d83b10dee1c9c2f78533194a021c8108901122d108601e8179045638fc31443c99d6a0754a578e8e851705e401f8e3e81a3359c0ec884a80cb19dc04d88170a3605ec06890d503d20fbc0f291b30a92021424d849f00ca16e2068c67707920a2c0f281e9102e05ec197809b013a02142108855290a128c25680d100ca2522210c677102e02140bd809b013a146c478813f0b724d14068428b8e4a0794194867702f615b419788170a66021c28d86f70a0e0d9c0a3828b01ae416c36785ed010a46042a6954504be1a542e1851508410f26194867702f615b419788170e4a14cc04386cf0a5a07942f683c90996230c3168085027e0f941f5854d0eda4fc437b83670d2a0a2c77185c38d9e42b42e1938715aa4a6458943c98cee07ac19788170e4a14cc043851b0d9e17b40f481e50d3a0f240a380d101ae0d9c145825f0d9e17b434a8085248e1534aa286d91dc621449d08d24879304c409f868a81a305ec04d809d102e146c29681470a124fdc1e4854901a2021424d849f040d1a766a58d4f0c9e351a33bc7250d9e19dc34e832f066618a42d788650a3a010401e8c9323661a2a34ec7250d3919de39286770d3b05ac3148da48d1754d40b746778a3a0ccc14a86cf0cee14a44328091026204fc02081cd192654d233bc7250c5215c230dc0cf0685186645e8f1a8c0b2624a8d45f98e4608b200ec01d001e027a2fbc1d91e39177e2ef81d903aa3d8a2efcf3103c23f222e7c3f52365167e863867d1d5515fe6c981d51b2114ae17883230f6e1efc89e9081275244da294d253028d146630985f30c3220cc31d4191968a0c8a0b8c171032113a607a82f3064646bc3db87bb09d244f48b991630e2d13862b7890a862f03fc18b42058caa08120b4d3c702d112e612a88c8895305ec5bf44938dae3b7222ac1092055110e0d58d1c88630c2482f43d98a2a218a1b3c69106cd0f4e0bc88ae852305ec14843cd82fa1a3c2b94385807e0fcc04f437f82863aba0a9c2e502a50df62548492867705e469c423b820e08ea0f1c3470fba1fd41ec8740815b108c1a380ad0172239c84a41758ff61f8c1a385131079014625e81e305320f8419d817500a10d6e3b98640862f0c5c27184e106950c5e294932c843703d417982a304360c8c8d787b70f7613a489e91730e2e121456441e3a0f6138c43641c386fe0c5c0e186f907a60b9430e88690f2e087c0f14337aa7e0ec42ef8982862f14cc1bf837d01d60c5c0588517070a110c44089c922c210c4a5189bd06b60f341a282f12606271c4398423066d110e37c837d0d6e0a9c22182e52245110e1be82a709920e141bf85170d6e14cc075831701620bc422182e50c3a4f849e14443a2c229ca1c2c37f06fa14cc07583170162110c8b08bff1162)))) (q (q (ReplayFast.packedGroup 6 0x21463a4493867200c42c188190f89108628084ff18f90ba686082e886f70504659435d8a0213bc0a342e9807e0ba4250849721a636041d9433f867e08941138bee867f2bf41148b28865f092437a42e9a1a60ba41f7803f065e1144229850109fe119c23684a3094a13bc24b8329063a02440a390d10aae16640b78ac102da4b3416b824904721bd41ae833f1ace34846a08d5d230206f4595435d8946125c37a8d331a961fb46b981bd1f4d0cfe0ef8b6a865f434c24b82e908a6095412d845109461bd43934329800608b2174c4a1092e0ebca4b83ac84672cc40048a64832f278c59c8d0d14ca248457040278842009c0a2813f028214a4174418186ba076c119402785d2180c0cb94af131218ac2c8802706620cba013c37b032e0ba486a86030c5616448c185930b1215d431483a9190652bc8dd866b0cf631a4013821504f20662013c091028646ec04f851d03f64e04411802707621c8414a83290302381448085ef0d3e1c320c0c8230762124c0c087790efe209c3e589a103b63a5c19f94591d99124e6c88e530bdd110e74a8ecf03b63bda1bdd53305d10cbe0a3802304c50ca64e989dd13b6278c4ef86bb0d3e10dc85842e985d20cc40cb42e9a95e0e0a119c8531b59065e3148197000608cc9408c830c4d08ce3358003032e0ccc195837b007e08ca0cbc591131218a40cb872124c9065e2c8862b0bfa17fc30181972a86119ca8485210006029401f82e9028e13ec95342e9865608ce96a8212832f1c8431440a5814a110c19482e90cf6000c1bd83a907e6159433a86db04660cbca22832b02820b4c04d809d198208fc012849b093a065c2dd447d83821b52197c3a907e60fd42b285610abe3f546438705220e3eac23e813d013a25ac24d849d0b76017402b88c6814b0ba419486750e420dec2c880031faa321c35886050ade1a3434783f51f5654bc1938331055e02744b582d30c9a0b04052832f0b3d110e00182e9065219ec36d86750e4a0dec7ea8c8708861644249862b0a42438a249c3f301da124a221c0030885124e41086a712ca02144774443827a2162194c00305d20dec31483f324ee17fc1948fd5190e3eac221937919261c9a221c2e906f6000c93b85ff1faa321c1948fab0c52164420c82b5027a027419a830311e10eae33086550fa60eac7f84419865229d21dbc329027e50921d5c1d51e910dee0018fd5190e0ba41bd862704ca097c0a2813f1f56438c164877086f70cc4199c00310b10cbea078a51034e015c49340a595a2275457a8af3014a2952163c2c9058e441a194c3f50c510aae04e809b004908f633e90c6836b32fc65081e1196506762cc949482e308f46f3415784da0aac22140939d5a16d4134400386520ccc115800308360eac0ce81eb03d206d40ab809321820d0486885230aae0fdc0b7850519ea46ca0abc41b083242343344093875608ac0ab817102a2024c1978329033a024404e81690e4d05c61978333036a19dc049822b00060eac0ab817102420ca410c8c6b03c23a241368e7e836b067411580030756055c0b8809306660cbc301915f0a85067611580030756055c0b8809306520ccc19785d30242150ca57819d0f92133c10b419d9ece15fc65381b50a7d05c61468b0f06f5055e30a83ab0006024c1158333065e055c2178441087e05c45868631163d05c619783330456024c00183ab02ae106c194812126f6235c0b8819d076e133c8af86e70c06085ca5787c907e60234459826506ee16e20b8c09306660cbc0b88542833b23dc86094070761055e1bd862902433b94752812102ae0674a4b8e90875708ac04386150a3e08ac04387230006024c1948333065e124c21f8439083618b42f683ab0a9e2c4c5858b11160e46c486484bb0df2145434f85c32851153e0908543a95e23da1d5c43f085e106c3168c09181e2c2460885150755147e001841b06523372249c00308360ccc96743ab8b8a12ec34f942886f71ddc1468439162d0af68648aae855b1bcc914426b86f602cc2094003800652bc1358003012608ac199832f11ee0af415685930aea07ac0f493671e1a387c7468ea110563c0215ec00304564334199800304560ab2135c00304560ccc2c4826b21a20ab69b3806484d7000c1158d8e84d337e46f381ab1b7d071e7808ea1074a3c220b8c22b26f6450a032ceb31dde0754746400380ca000c049832906660cbc0b841898de601f2043c533010d05c68608177045600fc86890dd21a6155c2ba81210ba607ac432809102de148c9b591b3049e16e402481891d363b7c7708ee31dd23b4477385a5067209bc34385f302e1062686081891d463c0c7898ed91e2a071c19c85f30b521a1c0b8418983560624753864f02a101b60e685570ace01b2090c1211dc9055e7728ea50352368a090cea503563c42001c06521ba0cbc19980650006024c11583290432055c01e824f030a0a242c7826918d6071c09087091dd1071e0e3818884d32b840a886151639071e13688fc82af430413081571dca3bf47798f051d4a3c6472c826d08e24304171810b15b64dac576418b821642d20abd0c10c2a187458c8157165242d44d28f0f05c62bc41f691b282af147c0ab40038d9e0194049832906660cbc10c8313000633442498e9d18d607ac0f482ad1dea386ca3687a880071b3c00189131dca) (ReplayFast.packedGroup 6 0xc443fb8fad09da1aac12f859d04ca0b240a2882c86fb050c9fb40dd84560adc38f800d04560adc3558311057207d40f981e702da174c33e90c712223c5c7108f1904aa09242fd8e5901ba3b6a1afc89f1e6e108213bce8903c2414c7cb8e491c061eac82841d785ca153a0bfc3eb1aad005e0bc931313050036006822b053a0adc33e801703d2079c340822b0d06005c0bd90d103ae05fc1d8872b032a219401e8b27221905fe0bf85b483af34540bfc1950b85005e86885ae801b1a0c0eb82770e3e00340bf8017045623ac0b186830cfa1a042f4868b029a05b40a0813d03ce07a4048856506be352465e42778e3e005c13b82e508fe086419287bf21020df4599906f16590df66228add20de2b6a13bc68303af0034276801704ee075a145cd1507e63f1213bc1e10cfa1a04102808526c6135413b81a11f1233dc37182ac84ef02148138d730dc63f146cb9000840b078410281e51c2206e40d08dc4840b07840ea817f0c3206e46e941d7801a05fc00b81d70cfa1a0410286e30d020034276864d010a4d8c1c08fc50f92365c4c39000840b227c0f28f2b03721862006c71f001907c61778cc8801b1a0400641ad85ca058a006c22b001a005c0d682e515a611fc1158afd02c62bfc9aa880f0a1a12dc2318525160a1b044eb80f90a6a200403389af06d61a0c9f341ada1a207c40b186cf0c9a3d340f88f5b0dd619cc33e8f611ebe3d742bc85a10be618e42e68829104e202c31d83ff1c5607bc0f98f231eaa0bc43af400d801a03a400b90d108fe13b411586830cfa1a040aa80852a9601f426a801900b20eb49d581ad0b5e079c2e141ad8cfa1bac37189370de5055633e8205083a19f4340837d040a05540d6824b051609da1bec1411d1d0a2e33e822b02f207940f685df05a6033c18542778cfa1a0405d868306fa0e6205dc1e903de09da006c01721a20814006867d0d0202ec0f481ef069609de30c851f035a17da05dc6810cfa02ec6be828b1c5a079413b40bb8d0619f434080bb083b36bc6db86eb0e1236e205dc0bb073305340f28b7482ab05540f285ae86fb02ec713400d802e434420e8ccf09de106c2df8265010a1354006822b0cfa0df436f85c5073200ec67e44ef883a434400b86831e9d1076868868306bf02142f184d508fe13b433986eb0dc6098c0be837d073200ec94d90e900fa12cc02b846b06be16ec31f437d810a178c7e2437983ce07a495b420589da3d340f88cd30cfa1a0437186f1055a3d6c6d8853f03ca07bc05d820485bb430c81a8e751a2e41120f8c6831eb1058e1158aff085a10f42a18afb16ee2bda036cc330f2a17ea00bc71f052a005c036822b02da43440f8812b08fe007c00e81410eca3454132945502c61a94870891b196e257c2eb82dd03d207947cc92b685bb19f42ef88fb0a06254c14a867d0456195422c85a9062a3c920f8c30d003a13ba0b1c5e3114501b686880170cfa01b401e8865218d01b600b801d28aa099412e868f288a1ac497f867d218e007c48d867d045608640f281cb0ae632dc2eb85bb06ea23dc1bc84590d1618c420e4017a1a2148c04e8017027a04fc47840178cfa01b4316809b013a148c86886a5032a13b411582dd282a0df40a085bf18c6181400b846d16f248a485b865502c607c232ac2190d0605343188aff085a2bea318c60f15ba10b456c460f988a27b2302c5bf110e51521bec09b013a4f4432c80e520da00640bc922903e2238430288ea85bb026c04e852321a21a940ca84ed045605b447890c7036a094c072817b03d6079c0f28025216e0b741be865480db1d0c87e867d0c5a43443188265226607ac0f28091007a01b4012860f048232dc2b986558bae53b2318d0d11ea20992316c22b0539181614c88848bfb213c2fe842d15b917f617882ef14cd170e2d780910b8617160b686768b874adc04e8c628b6b430402088650b5d16a620e85648b3f2bfc0048a568aff10dc0648753102a210a2b8c36f0ba6416405d8e208acb02144d780068a9f1cec98245439c0e2bfa29fc945037206846df451f9e523dac0d68db6874b411c1d2903889df0504a2a4497892e46e2267cfe91bae3fb41d28f76897718242fe8932892f32148ba442194b2029c584437b80060cd21aec05300490cb607a815281a30ba4042832d21a600fc0bb814106ba03440ec802f03ca02440f4820681a30cb40a090d3295e0dec068846705d2435c6b88d4b1ae631fc64f838b022228821aec37b01a2119c17490d71aaa31d43e78d5d07162882196d4af06ba096c1278421092e0cb42e9437ba95e0dec127846705d2435c1bd82511ace12ec0ec802f0122079401f82e902ee07a4042820689770dec23382e921ae093c128884a86f71084196802f0976096c24b81d906f5125e251849701a2434c37a832d005e119c69f8d611af20afc172800319b512ee06890dd04c10cb601f817703ca02440b781e90aae525410340d188ce0ba486b803f295e43740c282550492155c210816f005e0344277850104aa051c196822d007e52bc23382e921ae13f425d92d50d060fda25dc2e904aa021401f81850aae0924210816f005e434ca57846721ae12ec6b88c9f1a7e35cc6488c7f019a124a25dc03f030a155c124842102de00bc12a90dd21a6119c17490d703b2359c69e8c9d1aba32240668d550926)) (q (ReplayFast.packedGroup 6 0x2a4115864d00da023c0bd81e703d207940488865261232f40b68078811f01b406e822b00ce1a0c34083b1135e02a433e800d218e05b400e9237061e07bc96a85df068223ec24b82df05da227c3c4406d81ba019c3418681076202a433e809d007a023c03681e903de053430c838d020206e405d889e82032c3421b8b0680db02a4115816d001a01b2047c67d001a051c27890c703d2079433986830cfa1a0406e80670c9a105403c815f003901e61d8868b0d4201e41af8e1a80f304140f08902801b023c06e80670d0219f434186730456193409e8131025604fc863817b03ce07a40f2816f0aae17c4006810100f209dc77541018762010404f896b10aa51ca06ec6810cfa1a0c339822b0c9a042406e814f0a0a04f4098812b082a040434590c726c602140f383811c4a04147498e891c2a0ffc725414f8cfa037411580a9021200743408683246e05b434590c7036a3314080816303ca48a468a808511ee0154291814f20020e8c3638802829f48a402a8d1503ce05ec34182fa81bb07a406e4109803a19f4084812b020e48dc1bc80dd8f920372084c01d0d0219f4054822b0c9a05b486381e903ca04049148d15010a042429183811c4a0e0401a867d218e07a4339817b0d0622940f281e7198a1a2c0da801d0d0208ac32682df054a0fdc80083550d961b2431f81051d263a2470a83ff167e2a0a082c1e11c423a942be8f10820336446cc81e11b4502a6115819518d202c491486830cfa1a0438f80e301ba001c0f481e510ca025402083b10e3202a46bf81c30c7a10cc45f40e3832a14cc0718bb100e6295c57c82711605038e0ca8533038618f44e8807314ce09c459c40dd9e560d2c0f081d51ba502be5eb80a7152102a620d808511f202a43ac842917ad02a65e48423179501b691b801d803a02c403640938c8a02d420b40458072021403e845709a23f0a00ec01d00da00342ae822b0cfa1a0439586ab0b3a011448e8093061a4a540f482d3047e0104443409380da04ac298800d23d2024c23681431059024e0068559048e0504131404584561cac00685590aba01b400e86810d5619f42ce8531094a0404082809323d2091c131804520160092049c00d0aaa15642ae806d003a1a04115872b0d5619f42ce8093095604043398041026e0c34878949d1979024e8f7826522660114443849f1a990076006855d00da0074057822b01c602a40f481ef03e604ac0ad814f030616e4aa581f70b321cac8608d450b1e16542ba86830762024c0b881c50bb1024e34190c1001a163c00e81f300da02a405a822b01c607bc095815b029e060caa583b10aba02bc2dc871116f247a42cc872b1a8a03442988557079e037404982dc829f1574105818319310076006806d0aba00740f392b703060244631401d801a01b406885310aaa007495b849f09624c6c3398216803b1a0c115800d00da1cac0f681f501c60c348f4801d03060b9c2cc90c11a8a163c2ca80d10a6215d40a181411b7a3f1495383c507620f4416e814f0bb2024e0aa80930bde09a20aac2190c62058a0a7c3b105ba3cdc14a824908f226bc2f79147161a342c684401d801a060c006858f0a62037400e814e81bb08ac86094150d063f141d881d701ba15920a7c683001a163c06890c10aba08ac61a815509aa053c1d684ad0311055604281d701ba16a2071c22b001a01b4395858f0b2a43042ae891d093e12bc2588101097219cc34183ad0306021409290f1186a079c18693d10b5233440eb80dd85be125c86140818c3a038a036c683045600342ab806d01ba1654040816d218205540d6c1ad2366148ca8693e4835b04c4127814519ea0b4c1a0852882ab0c2c0b790b8824306ac7e540dd8cfa0204006855d0aae155411580dd12be1caa06ec08100da08ac06e85df02423d44185813109e6514206ec00d01ba020411581ad00822194291816d02a906b62ce85dd056d0556006855702de04c404881e503d2037414a808100da1574115852923664c242dc82b7009217742ce83eb06aa1a2c0428155035a227c0b185fd1dd506b600685dd040a06b20aac00d0bba1b3c2ba864d1cfe3a3c0aa8fca81bb0204006855704560374132803d1ea205bc43281410a4613b416485c521fe0a72164c13104be0d9c0da882c81bb003404086ab01b904862ef88fb06150376115872a810300342ae85570aaa08ac29681950d0603740408c691a2a066428e871f053a19f42d785e90b6a025404c886502de00f40988265066e162c2a6871881031a0c0368673001a06542ae8555003a543401f92d5186a020206ec22b0e3e0ada040cc69286e1222036c22b03ce07b40f981f50622037433e806d0d06003411582c901021c7c2cc8120859317742c78121853a16ba040c22b0e3e0a740ca82b90b5e0e6486081211a2a40647c190150d4605c2036c1e701ba19f41158311057207d40f9800d0d061a04164859901020e640909019203a3ecc80b806d1c750e667db9029204e38f40369024824307643848fb8810308ac00681e703e607d406e867d05921664a4580d10e561a0434181ed0aba08640c18fad21820c44040826105b605041a08d150ae102068608311049e08fc61a83990a46050c634841d0102421c2d485d30242183c4e9441d89aa25ea1ccc16d23650b26115800d03ce037433e872b0d02) (q (ReplayFast.packedGroup 6 0x24410082cb07ca21f20f6d53307d2435416694af28e226a46508cab03b632ca0d6c09102f616e40298057012254cc08281ad0429062e0c58caa835b04fc2918017010a42440f694af2182525417481ad0aaa19e422990a283db021440b80171b4a51c41f7866b272e32ac1db828b0e4d07367d481d91fd5071e0ef81d91cc1009e49990d121a61664013415583a2374a02dc08d00b5037e73481d11cd9021e043865f2269021e81f865d1fd5009e65880271f8e23747a540278e6e077c0e88fd6802f000c0aa83350666005c28190bf21be092401140178006037c6568333195602440f68145027e055419a803d02f61424448860b04aa3694741802707e60fbc1e88ec51d8e16e4072826b038e021c33a86211d92005c1c383631d2d021e001808721b1071e6558cad0c9a457c9bd90a314ba3b220aac1ed0006037c6558cad06660244966860b0c1a26a206fc3330006037c0aa8da52a1a000c19980df02aa024429191b3038d037e199800301be096c6d28c8303ed037e19980910006037c1f181c7839a529c6d240df80060bfc06f8334831732fc0ef8cb281bf037c072813f007a05141998091000609546e082b528e2110c01383f307d20fbc3018205038e21c42f6915b03e6062a0e3c3d10cea188400b80bf038d08166cc81db1b21037e199800301be36940138c830f920214914881700ae4364335821483ef096419a41f396b2076c2b48e8c83db000c19980df1b4a055686a85cf004d037e199800301be0c9c868824904aa155ca93816e81bf024419a94a72599031604d85b8814b326c69d84711a51008e01180a503da04f406280270b220fa430190d50c4a0f34168843b0e421db447f40c583da050c0b28331065604f40528091004608bc0018c65135a50240ad82d1105a031404e91c9133208e411f80bb184e0554a0f8057042a037c0b2816b0f0e3f14427842d1f4a29840d4cb3307c22b720b1cd89286210bc14640df8f0e037a0aac0c5013a000c63281ed014a26b40ad832b028602441688023028208fc09e89990176472441681cb281205940b583310d1e05f41d0816303ee05540018331074207cc72688b30762222c1b485b30212233459b81a91e3d07de1d080bb013a05040b2816b017e51dc1c4819d1c9a22cc97d83b0833b343c0348b0c82c708e411786ad1042055442787ad085a3e920aac0731a12002411a40c5800626b40f68143027a3194052815b05a220b428481cb028205940b5832b00461a3ca9983a102c605542c583cd052216cc10a840b0176081463c81f700e603140ce4205a166008a0aac02303da05ac00189ad028604f463280a502b60b44416953302c60e840e583cf02ca0cc4441815503ee397c393416380061b9c39086e924d2058a0fbcf6d1a1a223468741ed8006008c0528da50d1e000c013859107ea025c641814722624992052c023000624cc052802702ca094c9e8402382fa000c0f680270046321c0528fd502560594883856d0d220c9c102402383da009c291800321aa090410b802303ed085e1988d42841743541689106840b0c0418291ee83ef0cd4162830323dd025e28384fb0a0213d4167809683eb07d45db4023849646cc0a3816f0ace008a0f6cdc103d907d635481e103ba3fca0f6c003126607b4162862683e725dc0dd899483db000c4998091135a319485f816f1122159c8f783031b7a0cd20ebd00d17b50756a2e8a54838b37ac26e84da8373007405d41b58262148c362419d939628c444689c4830704dc186893109520b620b8c6c708a9058e97686690175055623e874e82130864084893318ca056c9cb816b02ca088c146821d02aa01a4531415b812242fc4488dbc82ab08740b18219126654cc1d080bf0176055443280410a8e49a20aac219126654cc1d0821f02aa042463280dd02b608740b1d397166a05aca7a415b8122176c2f08d031b7a183436190be82ab483c03a8042829f04f416b8894829b318c64c4109934626aa082c05300ae083488a82148203215414940e3803a08b206ec17702f624ca05dce1d05aa077c0ed8f68808b3e745f3843f1795007633e800d808a003400e81952a19007602281e503ce0034115801d017605b4a55823920fe46ec12a91b281a34f242d69195052502ee0838378808b19cc02240a9935e070c3c48c8b00e628a2047d0d1007e0f22036c2b1121d01163408683001a4304115806d011e14cc0ca84070e3e02c402280e3076237ec8618dcb126a37d40b98d1307ae1a245e486b51809023e006803f00da05dc115801d173e023c727406d8456003403684ed01a2434401f801d22c21cac8f481950a3a4a9a047c12b0fa901b6047800d2182007436382b101761a0c86e808500da4772047c00d2182007436382b1017608ac5cf871f0d06023c0eb81ef015102ee3408683247606741d840a982ee00fc61a408f8456007415886c70e3e1a04341800d21ba2abc15e923b093607cc20b81d680f3027404d833a80db08ac4d782df22c2125a006c0a9045619f4006806d008201e43fb808f02da14c400e9237061e050c41680bb21e215ac2b794b30e0902ee5cf801c811f08f403cc06d008208ac054867d01ba0034033817b03ce07a40f2809110ca081c65e852302da331400e882d10aa2244168872b0d8e0a4a036c00d01ba019c340867d0d06) (ReplayFast.packedGroup 6 0x5c0a1808f01f6024488a846d08ce26b4174803f2a1a073c48a845f0166118207dc15b29563192047c0170282023c06fc0df00fe39940e98e6a811f24cc01f813f002e059402e80fb011e01fc0d2850f02ae185430e81c7106e026c1398acd1ca2054419d8168838f0be40048c3e82af119430a80091511023e0d2813f0232035c0ab811105c604fc19a81430a1e0c74499805d011e44644f34157866a050c09e831d126605546c2820f041a023444c944f283e181c8a491c880bb04fc00b81a500461c840b2814103aa017408c81ef01be04440ab8155838e05546ef41c783b2077c6e340df838e037a0f7c2e31f3501760d281d50a1e005c0a081650e42008c09f805d1fba39ac0ab8dd70222009c11041579b0a083c10686452859017603f813f002e008c0b281d50282050c0e98fb300ba399205ec07f03a600fc1e98d85028a02e46e5405d834a0174109820d0ce23614484405d834a143c189889900ba4304844405d811a50dca0f81ef0092017405e8dcb0cde3dc408881571f8107be9ca943683ab52ac011c017028204fc011825c81f7005c00180fb03aa10ec0f741d5a95603ee001813f269e0c7449980fb002e06940a1850f05ea023e01f87270d8e366c04d90d1011e12644ae41bf8c2a01fa08cc1bf03b207447f140fb81f6000c09f8017034a1c840b282f50a1e075492682e317822efc5a18119150d07be4d6815a81f70c0c00e82af06f607bc01180fa83df4634157872103de143c0138bbf18be0be456341efa17e0abc1bd803f01220cec6cd82891a3e128c13e41d59aa635440ad41bf9f42077c7db41a58656005a0cfca6b287e07520c7c09b013a41b2089c01d1265025e04b820a817b02f408981bf1c19044e08981a50cde3e42089c66f1bf102f67bb8dd70cde228203fc0bd045a3fbc03f904d0ce2044c9cb40bd80fe41341168fef208202f472380bf1bf6014c0c78133840624ca089c22d1fde037403f904d0446044c1018933011a3bcc0b2813d028204cc820813f065602fc80d90311bf63614115941f1f261914136925502a104ce03f904d081a02340b2941f0ce204fc6fd80430212406a089c22d1fde088c03f904d1ac2358c72380b9017a37ec7799041006a05ac09e814106fa39e437b8671027e010c146901b02260f0203fc1331bf608b47f780b91c8e01fc0f78f932182434c0cf889883df04cc6fd822d1fde02e4723808d00fe00fc0c28555067652b2000c57b000100e601c8177011a22649dc9555283e0c1c0b2853c826708b403f9497208e00e47f78133030a15d4aa58e4703de3e4c3ce878d101a02141c0944a83df361403f419f87a20e92099c22d1fde04cc11e8dfa826701fc7f78d851f26069c869904680ff3d7403f825b0266067c6fd80531ac2358c6bd9047034206dc12c8f92833f06c40cf81ee8267358c6b0807f04b6097c499808d1de6094c6fd80dd045600d40a09533027a056c1be82d10266507c22293b884a709ec7c9807f04be3fbc12d8f5d0056094ca64427d9b7a0b440ad427b80fe097c13bc1fb1265094e3c2877b04a609ae1f5826980824b5212fc003100e096e03f825b0f9237ea0f7cfef03de3e4a12dc25b045a3fba12dc0bf208101fe723822d1fde01fc05c8dfa84a7325c81c4109822239e40a08ef280ff08b4317825300fe015c01a8933012235846b1809f07da0f9410a82cb027a041203fc253021200d4116893300fe114ca994259873a406a129c22d0f363fba084c22d1fde0424779424f88e2124a120c58b079908f60df81b1208e434c7ae41f3807251ec2aa8184809f1694027826f0b9206320dcc46b1faa05ec301857282df1054208840f093604f42a441459f0e38da006c14502de0034395416f828a147400681f3047a05bc0dc86830a96369211ec195028a00345ef801d126607d46d288650d3e15149ee868882df05140068533016206540f98cc7176214742968423086608f41388be920c250ec25a837309a205041318265045e0a541f08b5704fa09ec11c84b302de1fda11eca9b151e1874968814104ca1abc14a83d9152907ce0ca81c30c7a087c172861d003a3fba0a2c13f1a86005a09fc331002d0036390813f003a24cc00686850c8a1c7c0a2814104c60d9c4998201012212ec10189ad18ca03741bf809d08d205b20a2c01d1b4904fe00e893318ca26b404881f30de2099401e813f028a4fdc87782d104bd07ce11e893318ca0904131800d02fe09941b39533074235144d682b51b4a07cc9c289af0bde0b9410f90328483098c49989ad18ca11241b381f31b49003600690d3126626b463282410497056c6d24241a1a624cc2eb85dd0122340c4d68c6501ba08d437286930ae618346de8da4847b05046d242358bae177487e90d304ca1b843408c65126626b40488d03027e05144d490ef0c1a13842b9422d8006038a115c035011a0d7210cce090ae5085e1ca91b70645081624e932083ef39cc72e8e770d4639e20f0ce6d1cd6078472d41f3812204f46de899907b507b62c890cc835b1a4c2b9418b82f60e5a082d5330a46062c0a38131002e04140f3816f0aae4354a4a8da4820b00d404895330a46051c098817b12d6038c082418b802e038c0d681ed09f23694a4b8017035a07b409f953303e6062c0ca852301220b2c1f288d883e754cc00b818b0a46))))) (q (q (q (ReplayFast.packedGroup 6 0x186c5e48613061a2e349b3810b85c601fa055c00301622f444a3861b05ce0d0c01e816717a603945ea86b702162f2451980ab2096429c661845b095e424c11186170c5e198a055c0a101564924005410b8006251c0c7405d836e0174880810b036d01760a481b709ee042c0ce81b70a221e8c70982e70351004e0db847f00ba44ec0e3801313860bcc3e681b68027073c34a8012839f2d6c408911b05ca1a5a0e3cc1714522c4c28884b7170a14e202ec1b700ba28a45ec8b6480bb06dc23f805d038e41f453641c78d820bc40e7926a80bb06dc0e3805c839f4d7425b8a20838f0bc4212834880bb06dc4f58b5b10361f0400e82e510fe01720dbc0030e56000c5e78a23183a1be40db876f16bd06de00181c717422f3c0db913b1549071e60e80030dfe2f3c1768a23038e4d0c60d41c780062f3c51182ed039e2a940ea81c716bd07560018bcf0dfe1dba0e7c00320ca2f3a0e3c00314462f3c18780851a162c3415182b11bd106de0018a23183a05240b680f5043e0bcc17281531d82007414641ab80061cb4001851d02ce23620d2c00b034a2a9455581c3154e0b94114842f065252d20d2c0030e2a000c29989c302da007452c808511ea28fa085c7a309ee2a8c07682ed05e2069453f8a6d0d2a08e408590c104c506a617881a50d2a04ac07687550216127c02092b7011a06a459e892f173e05320d4d4b316f2221a0d2c4c10a2214ec18a8e0e833b477c5104197853645e495941878c3a01fa005cc110006002c5e58187181604260e187288017000c0c38c0b143e258c5e58c1103861be4606819715420d0c0b3861b01ae493c00582e708b60fbc1728615063e04246cc419780062f2c0c38c0b143e30440e181111819061e0018bcb143e2d6c40d87c110fe2c220c2c2990a550606314807e82d73b3c8358e5482d33fac6eb83891fd101c60388dd682cb3fb47ee8ded035606dc7bb81f31e79058e13186eb04b9055e33d9366827f0b9435a41218db6503c1c68181083d03de0018afb14ae03dc4eb411f825632f208cc9490b5503f6098893a811f000c0eb843719d5018e8b987bb10fd01860308add00c6023c08c8a530bf203f208cc00313a62b4c031815115c6044607a82f302a503ce30984390ec502f6173861a811f000c39480638006018456e8ad303862b8a030c00315a6018c529806113a6130c07a884c80c7000c569808f00c62b441868ae301e604440a880bd0c662b6405a872f078a0acc56b4111803a03f60018ad305ca017610f805c81e7000c047806315a22b4c4e98b5b101e44f4186812b15c64384470811f0d9e237c471862f256a1acc24786bf0d7a02f40a8801d0c861914270857315b215d42ee842d08020efc93d82e5043e3fb205ec00315a6023c23f8adb0452110464740b380060ada047c00315a6233c0018ae12566206c3e0908515a5018e0018ad300c62b84959881b0f820a7431a406380062b4c23f8adb20de206c3e080fd15c501860018ad305e62b8a02ecec102ce2b74690853113a601847ee847f15b6050473581111bae017437486df0559017602e826480c3000c56982950dd61bc4a50875515b5017686090328093044476081411cd500e67359033019a09447ec40279266375c02580a110be050473590331d02095c7ee402384ae07f412a82491fe63e8c7ec8e6b019a093a010c0030e55005e39680038046000c869804900420ad401f90d1295621940d287210aaa155c013801728f6552c04280392122192a00bc049012200fc0bb94ab21a2166401082b5002e0504130823f004a069401381650aaa1c843918865295e430483b805d01e652b40fe846108ba0a3402180690e06306202ec049012200fc0bb94ab21a2166401082b5002e0504130823f004a0d9c0d28027028604f40b285570aaa1c843918865011e046403080630166117c02e4063842a081c8e4864a80c352b403181fd2602118402ec16323b9012601082b5002e43040bb8003034a1c8c390805d05fa325416994af007e4344869823f0aaa155c0b2804918d20184a3d9077014a023c08c8155017a375a08cc075033902966f681191e6a07040aa4061841a083c059864a809300940cc808d0419008600b816b0e4e04fc0b4805d034a00fc013801d0041009e17e907f03920cea010c02102d2017486e803f030a1654860810b002e05940a08261045e009c04782330092018403481a880c3294c52f935b14c101267d280690542294a013c19710ca009a010c03f030a163c2aa802100923454079404998d20662010c16900ba437401f8185002e050c860813102ca05dc5388049028208742c7855528f637b40c390c102160984117802100c22b1c4e78ab90e6a29e2030c06918be50845c140218aaa0664030858f0b2a15648608027004207f409082f72302114c2ad80a509ae252a024c16900ba430400b90dd028604c40bb8a71034a00fc0c2858f0b2a042c0b280f32a96085431781410092055c10e903323023f720abc21d0f4e048414f82a913de26f424389f282431c247f24049a1ba069401f81850b2a163c079807d009215d4860810b0c9a071c10e87a70e12401c0ab81211fc9071e10e903313262df20b4c16b002d00e601c821482af3e7c7ca81df1f0103ee49989ad18ca092a02ec05d295e008a047c9df001226ea02ec00300ba) (ReplayFast.packedGroup 6 0x283a12cc0031429094e00189d6849f000c5cc424b80062b9211fc003167508f60018b8e8467000c4fd423180062e52115c0031255088600187288427000c54d420f80062a5a106c0031531082e0018a94840f000c53e41ef80062a720ecc0031381075e001831083ab000c5fe41cf80062d5a0e2c00317f106fe0018bf4836f000c5f741ab80062fea0d4c00317ed06960018b9a833b000c5cb418580062d4a0b7c01d21a6113c94181218cea19ac33e8185223e113c0ca89f5012a0484a0e86010bfe14740b741858cd600d40ca818525aa475a0c2c1952511038e1f9801d2182038c09880fa81c7430407183f307d600342cb801d001a1a340ca80dd1266024468180211236175c34240e380060fcc0c2818701c626b20c3c46705d2435a0c2c3e707e214240abc0030cf102a600180a882a70b9403f41218242049e1d8800a821304dc21a40e9878a01a698f800a80bb000c0ca851b11b1004e33d841e8017000c074805d1842002c0db81951452301c009806904e2308a034c05d01d23084005871f036d004e00581b700ba03a40848c20801701740098ba70016049c03494cd1739002e02e8aab00d2017451484c30256004c5d392ab21962d9440d8757246e4aec050800b212e2c4a009c15700d2054c00941818c52057e172818682af03a402e8c2082a703a402e8c210e3e000c0ca805d180e28a4611827100ba04260588aaa81e70bbc19640e980ba03cc5b2864d00d20b9430a807f01d22aac08481b70a222ecc14c8a288213000c314852302ce4d9c46c40e980d2017407980e916c903ce001864d0e5a01a402e8109174e04c44bc864d25e228a455580f501e6054c172861505ce01fc8a692770c4a45fc60b813f0222308a079c64d00ba01a40798c06821301740848aab000619348c3815f0cda117c0d5410980d201741148e35145103fe001864d0e6103a607f82ef02a50176074800300d20614055805d021214740ab88d881d306040748003033a04240c2805d0a3a2364034815702a1067637c876f00d1055e30a82e502ae01fa0c0c00302121ca2074c11101d1004e009802081d3000c08487290006042402e81850a3a236403480e9033a069422d83f9030225b44b88ba3154e300c5b182e1038e533c43086bf0d7a14644f84181833a0694034818114fe2a7c17686668303060403441a580d202ac4fe907513850676269805d00d246c400581a5033a45dc055419d80d206940c0c2f301ea01a410f81531c6a2e8a074c003021201740c2851d11b201a407483ef043e0b9466886591d8103a6084818500ba01a40c086f9033a03a44a7815f1679067600180690a3a017446c8343007a0b840ab886519a1060600181850212017428e88d900d202ac4fe82e1033a060450e419d87de06fa0c0c61303010616001872d02130074034810900ba048e1728ec08213087c03440e980d208a45d1405d80d2087c02e810901d2044618494b300f1042602e847f00d204440db81090246130c0c28b5d02e31be4172838e8223048c034816702221e945364111824601a4088810882970a8c03984e8824701a462289ea821301a408481c302ce02ac553812327de0542091c0690212070c4b780e900f20172084c0e900ba01a40db847f0026304c021896f097a06140a880798562529403c895a81d301a40748167036e042409182ed11a1048e084806901d2059c0db89fd16b6206c3e0832505462b9a084c2e500d103a603480e9038606dc084806901d2070c0db89c314fe130c1768b8082130b9419040e980d203a45d18a7f022227f2074c06919b2000c03482df05da01740b684d30a3a14b44658aa713d2154c3dc800b22362644a7986150a2a2a7c03f8aa3013a4ca44a488ba80bb000c03480e902120172074c0690042070c0b38c1f1552044451340c583a601fa055c1c3008501a600180ab036e283426190cb102645cc034931d15ed01a600180690256251c5a58b9f018a03a43ea40c580062e7c0628bcd00d204ac4a381230d2a1a7c5e982b104ca00fc3ea4123800602ac0db8069141a130c091913b00362e32091c00301561caa062c003015611fc395406980062f540a58131151e02ac0db819d0a4601a40a380d70352000c0a58131151e02ac0db80690a46051c06b894708fe03145e68a0d2282048c5a5829502e106a600180ab036e2f4c9219445179906760018bd50156052c54781b7179228dc42181c510222d2c88d819d17a61a6ca2284091799067600181cf0297000c54780ab036e2e34a348bd48157000c0a58bc901562a3c506819d00062f540a58bc90a2e02ac547871f17a2184c0d48b8d146607545a5907b2336139c3ee83de83ab000c0a581cf928e256a0d4c00302962f245ea80ab19ca2a3a0cec27117a5052e0018bd50df206540ce80ab151e06a41e189b9014212bc39492731696052c5c68b6310c211fc001819517a208c45e641a9800606545ea819d078a02ac5478a0d0a3a14b44a3862f0c8e19240e38b8d0262260c0d490a906d61ca42488bcd08c612f419e84311695071e97182f9104906a60018bd50df202ac54780a124e62d2c1019160833b000c5ea800301562a3c0ca8bd1001618cc4da86d08157000c4a381670c360b9c0588bd10156134c5ea819d2362088c30a88a90015067600180b117a202ac0b3924f128e)) (q (ReplayFast.packedGroup 6 0x16c43728283016500ae499803d022639ac026802902fe3fa41d0807f074e002c03a802b010207d2015c5b30b161bb42f54005935a3194499803d022639ac02683a11e7a00ac014817f00aa1df43bf875d0f96047c06c8fd9254601d4005839b000903662d982410c1a09f406c411f9cd63fa403f81f50c3a43aa089c14101b307ec42f400580fe3cf42c0802b1fd231944d68e6b00aa1df43bf875d0f960d3400283d118d20362002c07f1e7a16040158977009200146f240d98502520a02ac07f2a063cf2026c07f126600f40fe8ff1005205fc79e8581074200ac03788831baa4f4c2b1403d805224cc0bf803d001601bc33f8054807b0e847bb804d033601fc79e8581005600a4499817f1fd202441c08113013e00f4735811f092a0d3c0fa95111bca1de43bf8977104e1e643a5824d00f63f6406c80fb057208dc2a8818c823f01fc79e8581005613aa089c029020b114c2288016805324240828113028201fc08f83a1126602fc1018e6b1e7a3fc40fd80290b02066c7bb8d6928b1047e86990c10675044e6cc80bf1d8104160828381121201fc7f58df7017608740e98fbf0406410c0fd8f8f29921e34406856321a640fa082c90900fe002c08981d3020a356c6ac8df701763bbc7df88990282080c1e88e75208607ec0ff8f8f29921e143e390c1068240d40a790eb2ab5041603f811303a608740828909017e10a463a8c77074202bc6e58d99040637f40fd81ff0be636fc6f98c41106a1ce42e8826f1bc6434c13e83e70675044e082890902d2375c134807501c6010a082c223087e3faa024c0491fb901ae035831c81df024409790ee815f01fc1d081d32a1a372a035c21f067603bc0358df5032a025422b80b118d2002ca1b885f1b060a3c0578307068e029c15a406b843a087c19d80ef00d619ec0bc807f0742074c01f8dcb10ca02440fd81f910be047c19540ef843a0cec05c806b0cf601fc0ee81d301de041444c8276820b114c0fd8113001503be7208e45028a38ac1c5950d018b114c005408d86aa3fc432e904880d7023433d868300d624cc6d28547028203141f28c65135a06c2062c08d0d0601ac33d8da50a8e24cc03f8c6511060e844d6817f0376397c0058369071607747f4406b811a01ac0ca854708ae002c86d80c480d7023403580ef07d6114c00580c59b323bc41c58eec80d7023434180ef07d6114c005806b00df375c1b38fec80d7023433880ef07d6114c005834b067e0f941f6803f0d0619ec06e864d018a01ac63a8c771b9602440a0821f04fa04f4165821507aa0caa035c07f00d601d403794c90f0a1d6c089814103ee04146af8d5d04fa4a8c8084105820a3402089cfc107163ef2062c08d0cf60312077c03f011a19ec03f86710d061934a8680ef0702039c0898f7703a63dc2089c1131fda3fc42bb8c248227074c05c92d51c6103be00590db08b20cfc1a583f90be61e7c073cdd703a6372a046c01d06762424020808d02260e140bb859b0d0a04cc86d8047099a0ed44c584af06ee04b407380d501de1a3c48d413381c60cea089c01d1212004c0998684820b1b3c010405580aa08b418e8ec080ab050402a405b8a8a1a6202ad0d300aa0884377826480ab1b9c1104013820a004c33a80550b1204f4116805b1a42106202dc0130cea0c7202ac52d002d004e11694af002614b42978cd51a46357c0d9831d043e19ec17a82a1085a356a009c055002e01540828143028204f411683430a8a151c08980131212081488f836500b5044e914808506ee0d94089922707e6439202ac22d0cd60d8c02a8195245254cca4043638cf608b41b1837912110156082805501090d96250846718ce0eb202ac37f0cf60504914837700aa0eb491383f30f0240041bd836486ff19ec8a28c671f8a00821bec547002d0dee36f802086f302341f98041013d004e00589f500260cec1f785f4820b08b476081051b32382c33d831c820b08b408288588377050404c81b184fa058e0b18020835f06c40d789951bad06be0dd81af1b6106c66f38f4d03623f721b4c3a111060e2c7ab436787163fa21b1c013024d0d7e7778eed070e3bc21aecfeb1fda0e1c7f440138cea004a097c12f026252a21aac6530c9e3fb21a5cdfd20760e2c824433f9b7e3e341c58f90867b3fa44248ffa86770ec420f800a866f0e2c005433585da3f9a199d19d24b105be1b9800a82a718540a9412189a2002a089c4d10759025604a816f0242044a198c01d2505000e001833e808b000c02240af800602ba196c0030a850cae001859e864f000c9ce432580061632190c003135d0c7e0018fb0863b000c9cb431580063e72185c0030615067e001819e8627000c5d8431180062072183c00319d1022e001808a860b000c3ec430380062baa180c00311b10bfe001862285fb000c3ba4271800609c217dc00318910be6001895885ef000c4a642f580062bfa170c00312a905b6001816c85bf000c5f042dd80062be216bc00317ad0b560018a90859b000c5ef42c980062d32162c00317b90af60018bda856f000c5f442b580062f8a157c00317cd0a960018a108543000c57d429f80062e4214ec00315250a6e0018b4e8527000c5f2429180062fca145c00317250a260018a1284f7000c5a8427380062fb2136c003160109860018a5684bf000c581425b8006) (q (ReplayFast.packedGroup 6 0x4ac0c3819d05f2062491b809b02a2010c6618167051a1ff40d5418980060be405090f1016a0394157834300860a3426190cb085a18da0c3c00305f2043400b418382de104a0c0c6fd080505fe28b81e2817f02fc77840af815e3bba02dc6c700b505ce1e8818082ab055400240ad8a2602b20b4c70f05bd002e1da800a82cb0eb4005415d875e002a0acc44d0015053e1a9800a8297178c00541458bb6002a08bc4cd001502161ba800a80bf1354005405b820e29da028cb5b098603e414c876a8007014402d80430442000c0a882b105ca087c531832905463f72001c051028a016c0218003097a0a6402f807314c501460a2805b002e010c00184bd00a2054404284d10442036e15886f905e603d4172811b0692019c3dd865722e61a5408b80d701b5021602d80850235051602d804300062b340a280f5136612f45b3821f02362f14033807902a20a641778394828b26c409f8c608287019c08dc2e50009017e92d80f92525016e00b8043000612f423785330a3a0be410681ab01ea09b4039805f058a046c26883272252054436382b102861d843ee811701ae459405182af28760dcc92886e70bb6099409780472116346402d411b80be0b1400b853305fe002c0018043041a09b40d584bd064e44a40a881450286123c3e8915680bf09b400b8043041a03d40d5800300be002c08d95250389046e02184bd2252054400580f500e61be428a846f09a61b1c15881450286123c3e8874d0ec22184904917d01ae459408d82af112e1844385869508e20e4c557411b8016029c18a94e321cd017e0018043041a09b428a81ab05f212f423182212252054436382b102861d3402f82af014e01e40ce8311038e046c1fd911c80bf026c17c90912aaa082431781c7033a08e404e805e82870be45b18142828b0be4a67814380f20672001c003028606da001c043028a050c62c8b290006052a0a2cabf028711fc11040998a06141404c82d88207040c121413389424e4a097c50307960862096c4570015047e228800a810f021c03f41138a660bf44e88a8d04e22f1a082c03106a103be79a807f1fda074c7e0404584461fa2017d49709420ba401788410826002c077821f03a201146ac40ef8a0213fc6938d2b070e223a073d0bf21de061c1fb40df82ae03ba06ccdcf070e0e346e640d19fa23f341c48dd080570ec400580d101b200ac6ed40d9870e0e346ec40d18762002c7fe8ddd07123fe2065c1db1d1502fe74781db1d9102e610090de815f3a340ed8ec681531b6ca07838706ba25047a040a5a2ee26fa046c3b1066d02260e68d648103112c005407b814e42bc965835b0fe20c643ab898e80df025438f8c4e80d7257c65b81ac80ab52044a4404b926617fc300855f0aae06e464385088073151c6d2402987160e24441867f0175003607d80dd126600a401c804d039624cc432804100aa0e84002802901ba005c00680210dd2257c373927f009501360958091013a013202ac0291266024406e803501f604c401c804d98c60c340c18c99019e0b4406a403982da3692014cda502ae24cc4d6851d02b6072c0a08029074200e40268221012a06541438865079e0104168870129460974358858b131a07f405980d10151013601c8157126626b40ad8141009900e60148005027a26b40ab893302b605040b3851d01ba11fc03c8039001a07d41328263052a08bc168831d105a0784a3b847105ca082c14883e104f500e601483a1000a055c49989ad02b6072c06e895f0072176c025c2e5064100e626983a11106151c05d9105007100a60ab8933135a056c0e580dd006a012c26980290d5632dc0c44029aa6604f40a0815704ca098c1cf827d00520f9c7e2404d84ca0c94131404b926654cc0ca8220809351dc0ef947703b63d9201ec13105b500e61c6800a805b41bc40d87c11022446c11284b70df242141728295078217940b286110d2a08d2015cff707163ff2014c3ed07ca09f40a340238b0e35a2002c22d000a008c633846713ea0fcc0208629031600a4015867502b100ae33d80048053164c0ae84a706ee25242f340278766002a011c023067600142c48027000a00b40158d231a4200a4760402d800a31d463b80291b3100ae05f8e0b1ab63564014c13d0831009e33a80048047001433d9367000b00a400290d3007a0134037800b004e008c082950c804f00f4002802b21a60134037800b1fd201fc7f685771bae00a444c820907a211447f8808d18a60c7c2d087cb0d9e172a011c03d1f4605cc6eb804d1fd200b419c800521a601bc0058fed007e00a406e81450096022401183d108a2314c3e287330196026c18f8e4d09b1008e01e8fa3028a02246eb804b10be05cc0268fe9000a00ac8698fed18d2050406f8039004e029486880230aaa08440cc4027807a375c0258fa3009a3fa4016800521a601bc7f6802700f6124c02480cd04923f6201ccdd71fd200b419c8fed0e8e1d2439987c70072160a026d0c1000900f600290d3005201ac13583eb02fe051405c80ae805700ac002803d009a43047f68f7700fe039c3518fe8809b434c002403d80fe039c00280290172051413590d300d500ae002802902fe54341e890d300d6133a002c029126605fc002806b1b4a19fc1be4005874231944d68029007a01342d9802b000a06bc03b84ab0016) (ReplayFast.packedGroup 6 0x1b602180370076030426190cb10361f040368a55287e0d22036c04300da2ba408980e500c20ac4363809d047501b606082b30075010e01d8225006e0a8c072811308fe010c06084d300da2d040648167018d01b602180c10226134c01d80370546039425e806d1692031c0b38a8d01ea0202036c0430182044c269803b044a00dc15180e500da059c1a180c701ae241405e819080db00ec01b82a300da035c142811480db00dc01d82a3008603040b98003044a13a408980e514d21be40a8810d09a6031c42280f100da058403b40f1806e12f401d80f101030a1408e406d8226039453482b109a61b1c8b282e7173e231401d824500da064c0408ca305560662040c8c501ca29a4089862f0c662a0c040816f025e1042086c03b044a00dc15187c122d1032601b8bbb09d22a12021c0c910361d5c02140c996b600da021c0370076032426182250f821d1456480f1008503ce261822505464964199881310360b9c8b987571592122c07885a2819314cc089847f006e00ec151816d01920ac40638b6102c2017a064c0e5006e2d044928a68818f055c15186c705622d8465782ac8077031c11e8037007603041258073043a15fa01dc0c7047a00dc12580730226039411f86c70a5a134c0d280c90e3e000c21c822726be0a7c003816102de03cc01d81650dde25ca079c16102de552c03e841309fa1bca064c037049601cc06480950102000c0b085c701e601dc6d040f38226031c079847f06c103ce06480810226031c11e80f3068e0522079c037049601cc064808102c2151c6ce40c9834a031c11e824b053e03240968003044e4d7a064c113018e1c7c6e140c78496031c06081950006089c08984d30a5a148c01b8073045a03cc14f861510b646c4223816f21521f2409e8c6d001650946ef40c7806e092c261821d2196206c3ab89190a66005c06380a1006e130c865881b0eae092c10e807326120a7c21680c8818f044c02f80370986432c40d87570496087403988f3018e000c216814b01c6043414f40f3834a18541158223115212fc17380a70c36081a072c0e5030602c406080f3006e130c0bf90ca830703cc1038037034a060c49080c0830703940b9c71f022503ce07281130e3e0622072c11308fe03940798003006e08a43d28a8d177606241a180d7006e12f40b987ff0e8a4bba0b9c515006e12f40c482990686035c97789a708ee1d848b98707227a1eec89b8323128602f2072c0f30006044c01b822b040e05cc060861b02ce0d0c17381a5249e035c981841b10e621dc2ea883f08fe0394145818f097a145423a823d068e1c4c040830282e705cc01b417f902645cc98e824a81e7000c01b80f3018206240b9c51109ca092a0a4c47f051503ce00180370292099c18580f3034a466c16187dd053e05cc0b782fb20f649cc26e84e7014242a49b8823c82e700dc079814904ce044c18581a505860a7c8cd876103ae03e4263843f22fa0c5ca6380d706d64fac17d828b20f649cc27380a102fe42a411e4113804205cc0b88003016206540e1811282e705c4001824f004214cc0588195040e03ac11e41718c9a08820a7c1170ea904ae1e28182821f145496f4107832a000a03bc077087e151c003405b806a016a052c0030296043201bc0371412282c35b810f01821304119818913ce2e7c0a789ff112644048c989bf05ce041c95b809d21e100de505810f018211fc5018233006e41bc40789bf014a000c0a789ff0e36123431780a113f2399c5004037821e030423f8a03046641bc408911b0312279c5058107025612dc28882b1173e224c08d82e5077a17941738695006e32620a7c10f01820acc119410f814a08cc0558a0a814b08cc32680a502e627fa052c0a50466043c0608a0b08fe05c450140a58466043c0c489e70182029450492bb220226fa087c2330452282c0878c4513cd043e052889304662e7c15588470235029650585231402043c0a780a5033a280c08b90ec829f282c50086330466109c0a780c10452120c33285c713a9053e5008427141618cc0cd8232821f2804505810f140606740a780a58c9a0294110419d8c6608cc060818908562e1c38d935513ce02844df880f020e1cf495b40a5941608cc08f924f02ce02920a7ca0b0c6608cc213814f0182066e0cd8404829f109c505863304662014a08410f868a2804505814f211e0db421384c5021d066e449823305ce0bcc30d89be833352445d7419788fe2bb20c6c16f082e062e322800283130b940c58189211e065c060418b8182130c07c8299031214dc08b847f01da1d546608695068a053c0c58bad0a222d6c4cb843727d9062e4b080c08313062414c829713a90626060818917b2280a0c4c0c1043e52820c3c01d000503061188bc115de089437c80c11686253c50240c197821be41188aef044a281403982a304362a1c083815105ce4adc05080c115de08c443f8a0481831ef43a980c082a3085c191848510dd04360ac816f02c90216042816480cf017c0b7800a808701cc15180c10646028417392b68007005c02180030686035c0c3918702a2019c086830d2965019e0338299031212f4977876122e644f43dd818b17d62f120c5d25b00cd06260338c5917721bf4890418786e2000a033c067030e067431483050215019e0c3819d05c60014033809d0006)))) (q (q (ReplayFast.packedGroup 6 0x4a47bd8033004650d200ec0290446011c1f9802b006a00bc048811f004a267c1f9804b07e6011c014804f08da00bc072808507ea129c04b80d502820072017c0290446011c1f98115005e02a436d940f0756012c0b780c88097011c014812102ca017c07f402f8052088c02383f3005600d41f483f5023e04bc0988157005e01548b54047845a022402381450096434c7ea404b8112012c023858902a202fc08583c70a4600a46de8076817f005c044404b8a5a005a023c0890446148c0258029013602fc092804701be0032025c04b0113061c06280e080970224025822d028a0386869800c8097012c11680bfa1a624ca025c22d0b12047c08a80e102160fa41fa83f3087e00a404280bf025a012c3d78157028e525c250815c811300a4111822d1a5a34ac0b186db011205dc2c7810d022a052a0b1c163028b16240a24163805208b486980ba824304840b240c98c9a442a01bc0c9006d039e32685a680db0ae4073402f8c9a00ba001c06d0005019e0338002807b00f4001401d8c9a007204cc099006d056e5b8803681bf0ae406f406580ca000a035c06b006d01e603c8036805b00b4001406f80de000a0acc33100050546326882e829b0ae4926414b836a00da0a4cb55006d013602680368223044401b40e381c6000a0a3c2c7006d04260848036828b1934866413d8572056a049c093000504ee86f80368273070c0014137a2c200da058c0b1000504c6326813a825f1934879412d91f600da092c2b92229047e32688d6823b24c401b41158c9a4dea089c2b9033d04363268cfe821719348af4105a612000a081c2b907c503f6326936e81f744ec01b40f7800629c401b40f1930600da077d445006d039615c90d481c324f401b40db8c3e000a06cc71f0005034e33d800281a319c400140cd8cd6000a065c6210005031633a8002811b0b6c01b4085826200da00bc64d002d01261848036805308b41f7802901f652ac0468049013a005c1168084811b00a4046404980520314046402980520124062c161023d021606286712902267a024c049018a005a024c161005100e6029899e80530fbc1f5822d000a02141d08049019600e401480168197031406940858262027404d822d07de03741f280cd0a6203241868085029a04941ea90d308da09f406540cd81a2151c0b640cb800a0fbc1f5822d02aa03bc066833d01960e2c069c11f002d034686983ed0262051c06b822d07d6034400b8449018a26dc007821f01ed03461f5822d032a047c0018223136d02360468004819f185408540cd87d6088c0e881df00063f3c065c0c5071619fc07740af800a00ac0e880ae81930c3409b8a8b197900ee02f803a816714c405940c782b2000a038c0711bbd03063418002815f02bc09340bf81fa00da05cc12d000502ce296816c815f03640684085815e0504067817d010902be0bd80ce812b072401b408d85c600da033c14b02b2019a023cd2b1a66194469b400b824e002c0238b468107025400140818fca1c2a03bc549000210fc090406d8162070c55d80eb00dd01960ca82d7038630b2027c49f095e0592013c433087a0af200ec301002d0006000801d00c9000600e800106de501c869802707e64792013cf091b3e0234780401d800207a470f800103ca07ac7868cb919763a84013860321aa00740f382b90c5243cc8af81ed1df2025c78492fd1e1e3b5c343804e804f3c2c34590d31e12193c0c340019d8e003c0008027070636940578603087a01dc866862b07a201b203bc001015e369401385890b2602fc1af83870195009e000800f00ba0e0c6d28223015e087c0bd90d500060cb417a813101c60fd42168a710541000600794af004e000403f8f0b1dca0c6c03b805d05ea52bc220842d21a6000c19882a080ef52bc86990c11205000600090d32182077c1af406d843e00f616e819505e90006000803c80bb14740908548807b434c0ef8ef08003003ca5785bd0cba02f442c90c103fa077c7768eef1d3a0f5c0004027849252bc86980bd004e0954666803d017252aa01ecedb00fe3adc01e82bf006d009e0ef90d31de23b4c777857704ae095472b80cd2182395c77689a507ae0412007c859004e434c0074031847200da013c00f1b4a180c33a915e801f0874764800f133a3a5c0d08e83280e03040078ec91d2e068474182571d9e3b043848eca801f030400782490192031c00780c100621e4c0f990c1136e009c02f80b280630ae472a8ebd019a099c40f87a12182095c39f8ec502d600c4070400f818e05e476080c114a2015c007827904fe3af40428077057600dc0e480350272040c012400f80ae32ac656947b0ac201740368247001e034c2db8083016501b66558cad10b20b3c1688da5220e0ea202ed47b019202040368da5075201740b140c99d7a3b0401b8859057607e476140c781820954528805725b9030606480c11d923afc0e080c71b29030687b94af0181032606481a31dc6069c74d40c99d9244bc75f40c79b0a43da060c0c103be3b940de8f10817b117405e40c19dba06f477840bd8d0a000a042c2c105a600da040c1f910b101de77d8e8903663b0a036c2d303ca36941f795328087052c001403b828a021201bc037028600ea01bc0e5008601840369187007601b4021811315ea134c0728061006e29540cb84bd01b5) (ReplayFast.packedGroup 6 0x5b406880d3026605541d08091027a00fc01b4001800a00046ca80d303be368a007c009030e004c00180a1247205b40074029800e130c2888539101e00a401580090026000c047843700320b7c16480b523360b52015c0090052001c26180130a2214e44099173005600b6164931d05b900ae01480070986004c288853910221f6c9c180a307ba0ee41a2802b0536062c06380688057001c2858013002a00441504029802a009602f8043155d0066063818c8027000c009847f0041004e009800717b200240098019000e0a64001802500521a243f98c548053087c00384bd01f20a640a18394804b000c1788b328033001c07c800300e6089402887a518aa12f40318ac88027002437d8025000e000c00c8061054601cc0098b8316da444c0148a788027002400c8061000608b4172801316de1a240168b6880330b940048025000e00640158b5b10361f040198013163500ae0048003002630e200cc0090df6001c00c802b16b6206c3e0802f0067137c003402f8012001c25e82b116b620442ea89e102221bf4175802f02261ed452d402f80b6046a015c2b1000e00ac1518225030e3f72015c00900062c5c009c01302bd006600480030d1200640158c55026a2af2015c00905661a2200cc0090d120acc00482b10d8e056c37e86890006006462a4029800e014421b80f300c100963678014800f00540038023a4520024634400782360024003825b108620443ed802300ce028c15240238012001c12d884310221f6c21b847f05120d1c1ee401d82de024a003c00314960024001800713e628b400e8258800f000c00a800714960964011818713be089407d8259029a0cd2011c30f000d007637c885680330bb43da401580060082007c00f05b9001e001816d002a061c0034015800605b40c3821f0245001e00782528007002429980b101b2000c18980ab13a1000e06c8533002a000c01280eb003204e400381f11715001e00e80d90a66005401280eb003204e400184230302029c011800700e62ce200cc01d01b202c4299801500060094211818101d6029c0ea88b5039e008c00380730031009600480d9002a000c05382fd027222d416682c90052009416e86b7099203d40538527055247b4841876109c644f440083fd253d009600480d905fa04e401240298012005400e80d905fa000c0538139059a20c40118007004b01cc16e40238012061c00e80231c8638e401a81d1013e025471940238162020c02980b7012a04da00ac00901b202c400a82d500462aca00ac0b1002a07bc00a80250006108c37c851707761874040402581b202c49f0808a802b050c09c80b101b22b3c46d8015027e2b0a00ac1390162036456782a727c24a3453d801504ea21ac43385850fbe170200ac009010a020c296804901321db437b80148007002405880830a66009414e80031559009600480d9010614cc01282b7000630aa012c0830a6603ac0324023827205a200ec025003a04e405880831576007409c80250a66008c075806e804b002400e81390162009455a80b90052007401281390172106c05880c1158602b4a5a82e5003900a626594a32a724a12012c0b906da007409c841b014e008c3f3807b0fe21d5c49189e48047002400e813901b20bf200ec009017202c4041801d05aa0b5c12d835901b20b3200ec0b1010614cc00e829d01d6036415b401d81b202c405c8023215e0764263851d04260074265847b04c1008e3f587db0145007600482d50416144c1a38175011611ca00cc533007a097c1388260801b083c004800d0579004602f80a4801b03ac0df4009845a00a400e80e3008e00240068161005500360088029003a038c04d81070046003406580db0206008401d806a801b008c0088029003a038c02380090056041c05e80350c12006401080250019008e014801d01c6011c004802b0022148c083802307ee00d449983c700320084012c0470052013c04d805f02ca12b402c85b912be0cbc08c4019820e00a400c4023803a038c0238029001200aca03801d01b6032c008852301c6041c0148c8707d2004c171808501e2006601d8020802300a400e80e3008e00240158019002201f2004c01d020e00a410f800902ee05ec06e82e10db6033421e842d01d20bda004c01d01c6011c0148023067602bc171804d003a038c2918029008e008c19d82e3010a03dc093821f043a0f44150803d04c210a40044023843e087400e810705ea0274aa58023043e0874014809b013a0a84216802f006e0092017c029003a038c04d852305c6356c0098f75017601fc03681d31f7d0096130800980120002011c01d0046027401c8104804700a400e818b01d100760148223003a008c21f86151ffd008e014801d0046009486080ba804b011c00e80250046196c8608882804b00940148047003a02f40488125004601040428203025608040fe83e707e2037404382231a6a3ffc6998f7f1fea05242178fdb01ce09bc08082e50535009600e8023218224ca011c029003a0d047ba80231266012c24d84ad019e011c046825104921bd40b84023803a00a41118047005600d41a080bd01ba024409282010046047401240238052011c015805900950076111804700520fcc015801d00b2012c0148223008e0fcc015801d00ae014c01780fd087e01147a18ff71c72)) (q (ReplayFast.packedGroup 4 0x3600480070016130c00985110a7220444099173263a003c00682c8801f001c03980110012004c003800b0986000c288853910361d5c95d800f011e030a008c0070016130c288853910220036002869529cd002e004801300060af40028695000e145c30e800b037e003400a8011011e0a4ca6e83bb1b4e214404090730dee04240c2401582c20052008c0130006002c00680c70039002e009800308fe09cc00580090026000c15e861d000a1a5466f8007097a145c385810f10d60d143eb801101460a4a00ac0090026000c15e80050d2a005428b861d08fe09cc66f8067011e0a4c1dd808100171be40d440058006008400280270049001600180050026061400382f500e600a4139800b06ae06fa005c009004e08b4001800500260bd4014805f0086008c20d808f001600442a081588047008c002801300060bd410e822d000e01cc015402780120014009800305ea0874116800700e6009c0b0802b9bb6034c0384029800e00ac0148075029d00ae0048521052a408a014c0ed001214840098003000a0af40038481218a0d1408b802707221f841ee4005805200060b081870012001c03a80030026009c26185110a72206c3ab8001000a35bc0158dda800b00240018013004e001c03a8001000a076c6d980c30057346c05080b30006) (q (ReplayFast.packedGroup 3 0x33c0b8800500f20b22002c001001210e422082bd04b610fc20d817108fe1a2425e805d02ce0b5416f912905b9000e004800126d2054a000c007000a1a5400584c300360004001800d02da03ba000c0090016001c26190cb10220034002869500260004a7382d48003002c00384c3000a1a5400d80090016001c26190cb101e42f4009800f05ce217432080a100220b5c0008018801f002400580070986432c40880050d2a003c004800b000e130c865881322e6000c006816d000a1a54009883901ae333409d8031002200b2007d4e70d11003600480070016130c00980030a2214e4408800d065a001434a94dd05b9) (ReplayFast.packedGroup 1 0x180050002002c003822d20a9000600493690001002e1118000800f18540004005802e0002001c0030012000421c801f26d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34752 : (runProg 6 (evenMask 217) (s34752,get4 s34752 0) p34752).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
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
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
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
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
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
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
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
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h62 h64 h70 h76 h78 h84 h87 h90 h94 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s34752 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3716,Z7675,(R u1 Z3 1)⟩,⟨(R u87 Z1189 87),(R Z5005 u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2017,Z5791,Z2017,Z2017⟩,⟨(R u113 Z2713 113),Z6857,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4054 u76 76),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1394,Z5260,Z1394,Z1394⟩,⟨Z2206,(R Z6108 u16 16),Z2206,Z2206⟩,⟨(R u128 Z2884 128),(R Z7294 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4309 u84 84) u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,(R Z5378 u84 84),Z1601,Z1601⟩,⟨(R u109 Z2324 109),Z6410,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3150 109),(R Z7377 u16 16),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z907 u26 26),Z4628,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,Z5698,Z1837,Z1837⟩,⟨(R u49 Z2529 49),Z6736,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3496,Z7510,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3769,Z7744,(R u65 Z30 65)⟩,⟨(R u22 Z1216 22),(R Z5023 u76 76),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2052,(R Z5813 u127 127),Z2052,Z2052⟩,⟨Z2772,(R Z7064 u16 16),Z2772,Z2772⟩⟩,⟨⟨Z300,(R Z4088 u76 76),Z300,Z300⟩,⟨Z1423,Z5278,Z1423,Z1423⟩,⟨(R u107 Z2232 107),(R Z6234 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z2963 62),(R Z7314 u16 16),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z618,Z4501,Z618,Z618⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5399 u84 84),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6458 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3308 128),Z7401,(R u128 Z3308 128),(R u128 Z3308 128)⟩⟩,⟨⟨Z993,(R Z4692 u127 127),Z993,Z993⟩,⟨Z1875,Z5720,Z1875,Z1875⟩,⟨(R u49 Z2576 49),(R Z6774 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3560,Z7568,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3830,(R Z7783 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u90 Z1287 90),(R Z5043 u76 76),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u8 Z2069 8),(R Z5836 u127 127),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2819,(R Z7138 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),Z4206,(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1477,Z5300,Z1477,Z1477⟩,⟨(R u43 Z2248 43),(R Z6280 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u43 Z3018 43),(R (R Z7334 u16 16) u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 (R u70 Z708 70) 78),Z4544,(R u78 (R u70 Z708 70) 78),(R u78 (R u70 Z708 70) 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5657,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2477 128),(R Z6534 u94 94),(R u128 Z2477 128),(R u128 Z2477 128)⟩,⟨Z3327,Z7427,Z3327,Z3327⟩⟩,⟨⟨Z1009,(R Z4927 u76 76),Z1009,Z1009⟩,⟨(R u45 Z1905 45),(R Z5746 u127 127),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2643,Z6800,Z2643,Z2643⟩,⟨Z3619,(R Z7600 u94 94),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3873,Z7844,(R u65 Z128 65)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z5203 u84 84),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R Z2101 u72 72),(R Z5870 u127 127),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2859,Z7215,Z2859,Z2859⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4266 u84 84),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u62 Z1523 62),(R Z5360 u84 84),(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u45 Z2307 45),Z6334,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 Z3083 128),(R Z7355 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨Z774,Z4592,Z774,Z774⟩,⟨Z1778,Z5676,Z1778,Z1778⟩,⟨(R u113 Z2512 113),(R Z6586 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,(R Z7459 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u22 Z1113 22),(R (R Z4948 u76 76) u84 84),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨(R Z1968 u6 6),(R Z5767 u127 127),(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨Z2668,Z6827,Z2668,Z2668⟩,⟨Z3674,Z7647,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3735,Z7682,(R u1 Z18 1)⟩,⟨(R u87 Z1193 87),(R Z5009 u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2022,Z5796,Z2022,Z2022⟩,⟨(R u113 Z2720 113),Z6869,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4073 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,Z5264,Z1407,Z1407⟩,⟨(R u43 Z2216 43),(R Z6134 u94 94),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2916,(R Z7299 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),Z4476,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u87 Z1609 87),(R Z5383 u84 84),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 Z2328 109),Z6418,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u62 Z3176 62),(R Z7383 u16 16),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4646 u127 127),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1850,(R Z5704 u127 127),Z1850,Z1850⟩,⟨(R u113 Z2549 113),Z6746,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3503,Z7527,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3793,Z7763,(R u1 Z37 1)⟩,⟨(R u8 Z1221 8),(R (R Z5028 u76 76) u127 127),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2056 8),Z5819,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2784 u86 86) u126 126),Z7069,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4100 u76 76),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1433,Z5282,Z1433,Z1433⟩,⟨(R u107 Z2236 107),(R Z6244 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,(R Z7318 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u45 Z638 45),(R Z4512 u127 127),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u128 Z1660 128),(R Z5404 u84 84),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6468,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u128 (R (R Z3312 u126 126) u127 127) 128),Z7407,(R u128 (R (R Z3312 u126 126) u127 127) 128),(R u128 (R (R Z3312 u126 126) u127 127) 128)⟩⟩,⟨⟨Z997,(R Z4706 u127 127),Z997,Z997⟩,⟨Z1881,Z5726,Z1881,Z1881⟩,⟨(R u49 Z2588 49),Z6779,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3581,Z7572,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z88,Z3840,(R Z7788 u94 94),Z88⟩,⟨(R u90 Z1335 90),(R Z5048 u76 76),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2078,(R Z5846 u127 127),Z2078,Z2078⟩,⟨(R u87 Z2832 87),Z7148,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4216,(R (R u8 (R Z379 u6 6) 8) u16 16),(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1505,(R Z5306 u127 127),Z1505,Z1505⟩,⟨(R u43 Z2252 43),Z6300,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u107 Z3041 107),(R Z7338 u16 16),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1746,(R Z5662 u127 127),Z1746,Z1746⟩,⟨Z2483,Z6552,Z2483,Z2483⟩,⟨Z3352,Z7431,Z3352,Z3352⟩⟩,⟨⟨(R u87 Z1082 87),(R Z4931 u76 76),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u109 Z1925 109),Z5753,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2648,Z6808,Z2648,Z2648⟩,⟨Z3637,Z7608,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3877,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1361,Z5247,Z1361,Z1361⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5976,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2867,Z7223,Z2867,Z2867⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4272 u84 84),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1573,(R Z5365 u84 84),Z1573,Z1573⟩,⟨(R u45 Z2311 45),Z6350,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3090 128),(R Z7360 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨Z813,Z4600,Z813,Z813⟩,⟨Z1782,Z5682,Z1782,Z1782⟩,⟨(R u113 Z2516 113),(R Z6596 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z7475,Z3437,Z3437⟩⟩,⟨⟨(R u87 Z1177 87),(R Z4992 u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u70 Z1979 70),Z5771,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2677 u84 84),Z6840,(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3680,(R Z7653 u94 94),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R Z7700 u94 94),(R u65 Z22 65)⟩,⟨(R u87 Z1197 87),(R Z5014 u76 76),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2043,(R Z5801 u127 127),Z2043,Z2043⟩,⟨Z2734,Z6874,Z2734,Z2734⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4077 u76 76),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1411,Z5269,Z1411,Z1411⟩,⟨(R u43 Z2223 43),Z6154,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u113 Z2937 113),(R Z7303 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z579,Z4484,Z579,Z579⟩,⟨(R Z1621 u127 127),(R Z5387 u84 84),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6428,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨(R (R u62 Z3182 62) u64 64),(R Z7388 u16 16),(R (R u62 Z3182 62) u64 64),(R (R u62 Z3182 62) u64 64)⟩⟩,⟨⟨(R Z962 u23 23),Z4660,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1859,Z5710,Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6764 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3521,(R Z7534 u94 94),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R Z7772 u94 94),(R u1 Z44 1)⟩,⟨(R Z1275 u26 26),(R Z5033 u76 76),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2060,Z5824,Z2060,Z2060⟩,⟨Z2790,(R Z7098 u94 94),Z2790,Z2790⟩⟩,⟨⟨Z344,(R Z4107 u76 76),Z344,Z344⟩,⟨(R u90 Z1443 90),Z5288,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2240 107),(R Z6256 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2993 u126 126),(R Z7324 u16 16),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4520,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u128 Z1670 128),(R Z5409 u84 84),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6476,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 (R Z3316 u126 126) 128),Z7415,(R u128 (R Z3316 u126 126) 128),(R u128 (R Z3316 u126 126) 128)⟩⟩,⟨⟨Z1001,(R Z4717 u127 127),Z1001,Z1001⟩,⟨Z1886,Z5734,Z1886,Z1886⟩,⟨(R u113 Z2604 113),(R Z6784 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3591,Z7576,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,Z7804,(R u1 Z104 1)⟩,⟨(R u90 Z1342 90),(R (R Z5055 u76 76) u127 127),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2086,Z5853,Z2086,Z2086⟩,⟨Z2843,Z7165,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z4228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1510,(R Z5352 u84 84),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z6312,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3061,(R Z7343 u16 16),Z3061,Z3061⟩⟩,⟨⟨(R Z746 u16 16),Z4566,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1756,Z5666,Z1756,Z1756⟩,⟨(R u49 Z2496 49),(R Z6570 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3394,Z7448,Z3394,Z3394⟩⟩,⟨⟨(R u22 Z1097 22),(R (R Z4936 u76 76) u127 127),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1943,Z5757,Z1943,Z1943⟩,⟨Z2652,Z6813,Z2652,Z2652⟩,⟨Z3652,Z7618,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z156,Z3881,Z156,Z156⟩,⟨Z1383,Z5251,Z1383,Z1383⟩,⟨Z2175,Z5992,Z2175,Z2175⟩,⟨(R u128 Z2874 128),(R Z7257 u94 94),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨Z512,(R Z4280 u84 84),Z512,Z512⟩,⟨Z1579,(R Z5369 u84 84),Z1579,Z1579⟩,⟨(R u109 Z2315 109),(R Z6368 u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3097 128),(R (R Z7365 u16 16) u94 94),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4607,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,Z5687,Z1807,Z1807⟩,⟨(R u113 Z2520 113),Z6638,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3463,(R Z7492 u94 94),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z1181 87),(R Z4996 u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R u70 Z1987 70),Z5776,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2681,Z6846,Z2681,Z2681⟩,⟨Z3688,(R Z7657 u94 94),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7736 u94 94),(R u65 Z26 65)⟩,⟨Z1201,(R Z5018 u76 76),Z1201,Z1201⟩,⟨Z2048,Z5807,Z2048,Z2048⟩,⟨(R u62 Z2751 62),(R Z7058 u16 16),(R u62 Z2751 62),(R u62 Z2751 62)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4082 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1419,Z5273,Z1419,Z1419⟩,⟨(R u107 Z2227 107),Z6186,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2949,(R Z7309 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z588 u16 16),Z4497,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1630,(R Z5393 u84 84),Z1630,Z1630⟩,⟨(R u109 Z2356 109),Z6438,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3235 u64 64),(R Z7393 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z986 u84 84),Z4680,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1867,Z5714,Z1867,Z1867⟩,⟨(R u113 Z2557 113),(R (R Z6770 u16 16) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3553,Z7552,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,(R Z7778 u94 94),(R u65 Z64 65)⟩,⟨(R u90 Z1281 90),(R Z5038 u76 76),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u8 Z2065 8),Z5829,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2809 u23 23),Z7112,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4118 u76 76) u127 127),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1466,Z5295,Z1466,Z1466⟩,⟨(R u43 Z2244 43),(R Z6270 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u43 Z3007 43),(R Z7329 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u109 Z663 109),Z4532,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5416 u84 84) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6486,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3322,Z7420,Z3322,Z3322⟩⟩,⟨⟨Z1005,(R Z4728 u127 127),Z1005,Z1005⟩,⟨Z1890,Z5739,Z1890,Z1890⟩,⟨(R u113 Z2617 113),Z6791,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3615,Z7595,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3863,Z7834,(R u65 Z118 65)⟩,⟨(R u90 Z1349 90),(R Z5199 u84 84),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z2097 u72 72),(R Z5859 u127 127),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2850,(R Z7184 u16 16),Z2850,Z2850⟩⟩,⟨⟨Z463,Z4244,Z463,Z463⟩,⟨(R Z1516 u94 94),(R Z5356 u84 84),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2299 45),Z6320,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3075 u64 64),(R Z7348 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z750,Z4574,Z750,Z750⟩,⟨Z1771,(R Z5671 u127 127),Z1771,Z1771⟩,⟨(R u113 Z2508 113),(R Z6578 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3412,(R Z7455 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z4943 u76 76) u84 84),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1964,Z5762,Z1964,Z1964⟩,⟨Z2660,Z6822,Z2660,Z2660⟩,⟨Z3658,(R Z7634 u94 94),Z3658,Z3658⟩⟩⟩,⟨⟨⟨Z161,Z3885,Z161,Z161⟩,⟨Z1388,Z5255,Z1388,Z1388⟩,⟨Z2201,Z6006,Z2201,Z2201⟩,⟨Z2879,(R Z7261 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z522 43),(R Z4294 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1588,(R Z5374 u84 84),Z1588,Z1588⟩,⟨(R u109 Z2320 109),Z6394,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R Z7371 u16 16),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4617 u127 127),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),Z5693,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6694,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3488,Z7505,Z3488,Z3488⟩⟩,⟨⟨(R u87 Z1185 87),(R (R Z5001 u76 76) u127 127),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1996,Z5783,Z1996,Z1996⟩,⟨(R u49 Z2693 49),(R Z6851 u94 94),(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3710,Z7668,Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,Z7678,(R u1 Z8 1)⟩,⟨(R u87 Z1190 87),(R Z5006 u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2018,Z5792,Z2018,Z2018⟩,⟨(R u113 Z2714 113),Z6859,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4056 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1395,Z5261,Z1395,Z1395⟩,⟨(R u43 Z2212 43),Z6112,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u128 Z2886 128),(R Z7295 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4312 u84 84) u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u87 Z1603 87),(R Z5379 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u109 Z2325 109),Z6412,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3151 109),(R Z7378 u16 16),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u90 Z929 90),Z4632,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1840,Z5699,Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R Z6739 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3498,(R Z7522 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3771,Z7750,(R u65 Z32 65)⟩,⟨(R u22 (R u8 Z1217 8) 22),(R Z5024 u76 76),(R u22 (R u8 Z1217 8) 22),(R u22 (R u8 Z1217 8) 22)⟩,⟨(R u8 Z2053 8),(R Z5815 u127 127),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2781 u126 126),(R Z7065 u16 16),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u8 Z302 8),(R Z4092 u76 76),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1430,Z5279,Z1430,Z1430⟩,⟨(R u107 Z2233 107),(R Z6236 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2970 u26 26),(R Z7315 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u45 Z631 45),Z4503,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5400 u84 84),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6460 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 Z3309 128),(R Z7402 u94 94),(R u128 Z3309 128),(R u128 Z3309 128)⟩⟩,⟨⟨Z994,Z4694,Z994,Z994⟩,⟨Z1878,Z5721,Z1878,Z1878⟩,⟨(R u49 Z2578 49),(R Z6775 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3572,(R Z7569 u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3831,(R Z7784 u94 94),(R u65 Z69 65)⟩,⟨Z1292,(R Z5044 u76 76),Z1292,Z1292⟩,⟨Z2070,Z5840,Z2070,Z2070⟩,⟨(R u87 Z2820 87),(R Z7139 u94 94),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),Z4208,(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨Z1489,(R Z5302 u127 127),Z1489,Z1489⟩,⟨(R u43 Z2249 43),(R Z6284 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u107 Z3028 107),(R Z7335 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u78 (R u70 Z712 70) 78),(R Z4550 u127 127),(R u78 (R u70 Z712 70) 78),(R u78 (R u70 Z712 70) 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5658,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2478 128),(R Z6536 u94 94),(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3328,Z7428,Z3328,Z3328⟩⟩,⟨⟨Z1042,(R Z4928 u76 76),Z1042,Z1042⟩,⟨Z1913,Z5747,Z1913,Z1913⟩,⟨Z2645,Z6801,Z2645,Z2645⟩,⟨Z3620,(R Z7601 u94 94),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3874,Z7846,(R u65 Z130 65)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5204 u84 84),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5965 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),Z7217,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4267 u84 84),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u62 (R u22 Z1528 22) 62),(R (R Z5362 u84 84) u127 127),(R u62 (R u22 Z1528 22) 62),(R u62 (R u22 Z1528 22) 62)⟩,⟨(R u45 Z2308 45),Z6336,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u128 Z3085 128),(R Z7357 u16 16),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨Z776,Z4594,Z776,Z776⟩,⟨Z1779,Z5677,Z1779,Z1779⟩,⟨(R u113 Z2513 113),(R Z6588 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,Z7464,Z3433,Z3433⟩⟩,⟨⟨(R u22 (R Z1119 u6 6) 22),(R (R Z4949 u76 76) u84 84),(R u22 (R Z1119 u6 6) 22),(R u22 (R Z1119 u6 6) 22)⟩,⟨(R Z1969 u6 6),Z5768,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2671,(R Z6830 u94 94),Z2671,Z2671⟩,⟨Z3675,Z7648,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3737,Z7683,(R u65 Z19 65)⟩,⟨(R u87 Z1194 87),(R (R Z5011 u76 76) u127 127),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2026,Z5797,Z2026,Z2026⟩,⟨(R u113 Z2725 113),Z6870,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4074 u76 76),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1408,Z5265,Z1408,Z1408⟩,⟨(R u43 Z2218 43),(R Z6136 u94 94),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u113 Z2921 113),(R Z7300 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u76 76),Z4477,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1610,(R Z5384 u84 84),Z1610,Z1610⟩,⟨Z2329,Z6420,Z2329,Z2329⟩,⟨(R (R u62 Z3179 62) u64 64),(R Z7384 u16 16),(R (R u62 Z3179 62) u64 64),(R (R u62 Z3179 62) u64 64)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4648 u127 127),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,(R Z5706 u127 127),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6752,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7531 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3794,(R Z7769 u94 94),(R u1 Z38 1)⟩,⟨(R u87 Z1236 87),(R Z5030 u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2057,Z5820,Z2057,Z2057⟩,⟨(R (R Z2785 u86 86) u126 126),(R Z7073 u94 94),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z341,(R Z4104 u76 76),Z341,Z341⟩,⟨(R Z1434 u26 26),(R Z5284 u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2237 107),(R Z6246 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u90 Z2987 90),(R Z7320 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4514,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u128 Z1661 128),(R Z5405 u84 84),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6470,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u128 (R (R Z3313 u126 126) u127 127) 128),Z7411,(R u128 (R (R Z3313 u126 126) u127 127) 128),(R u128 (R (R Z3313 u126 126) u127 127) 128)⟩⟩,⟨⟨Z998,(R Z4708 u127 127),Z998,Z998⟩,⟨Z1882,Z5728,Z1882,Z1882⟩,⟨(R u49 Z2591 49),Z6780,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3582,Z7573,Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R Z7789 u94 94),(R u1 Z89 1)⟩,⟨(R u90 Z1336 90),(R (R Z5050 u76 76) u127 127),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2080,Z5847,Z2080,Z2080⟩,⟨(R Z2834 u127 127),Z7159,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z406,Z4218,Z406,Z406⟩,⟨Z1506,Z5307,Z1506,Z1506⟩,⟨(R u107 Z2269 107),Z6302,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u107 Z3045 107),(R Z7339 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z736,Z4560,Z736,Z736⟩,⟨Z1753,Z5663,Z1753,Z1753⟩,⟨(R u49 Z2490 49),Z6554,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩,⟨⟨(R u87 Z1083 87),(R Z4932 u76 76),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u109 Z1930 109),Z5754,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2649,(R Z6809 u94 94),Z2649,Z2649⟩,⟨Z3639,Z7612,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3878,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1362,Z5248,Z1362,Z1362⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5978,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u128 Z2868 128),(R Z7229 u94 94),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u78 Z503 78),(R Z4274 u84 84),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1575,(R Z5366 u84 84),Z1575,Z1575⟩,⟨(R u45 Z2312 45),Z6356,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3091 128),(R (R Z7362 u16 16) u94 94),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u78 Z819 78),Z4604,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1784,Z5683,Z1784,Z1784⟩,⟨(R u113 Z2517 113),Z6610,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,Z7479,Z3439,Z3439⟩⟩,⟨⟨(R u87 Z1178 87),(R Z4993 u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u70 Z1982 70),(R Z5773 u127 127),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2678 u84 84),Z6842,(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3682,(R Z7654 u94 94),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R Z7733 u94 94),(R u65 Z23 65)⟩,⟨(R u87 Z1198 87),(R Z5015 u76 76),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2044,Z5803,Z2044,Z2044⟩,⟨(R u62 Z2748 62),Z7047,(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4078 u76 76),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1412,Z5270,Z1412,Z1412⟩,⟨(R u43 Z2224 43),Z6156,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2942,(R Z7304 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z581,Z4488,Z581,Z581⟩,⟨Z1625,(R (R Z5389 u84 84) u127 127),Z1625,Z1625⟩,⟨(R u45 Z2334 45),Z6430,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R (R u62 Z3184 62) u64 64),(R Z7389 u16 16),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R u87 Z979 87),Z4664,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1861,Z5711,Z1861,Z1861⟩,⟨(R u113 Z2554 113),(R Z6766 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3522,(R Z7535 u94 94),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3820,(R Z7774 u94 94),(R u1 Z45 1)⟩,⟨(R Z1276 u26 26),(R (R Z5035 u76 76) u127 127),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u8 Z2062 8),Z5825,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2795,Z7101,Z2795,Z2795⟩⟩,⟨⟨(R u87 Z345 87),(R Z4108 u76 76),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1446,Z5289,Z1446,Z1446⟩,⟨(R u107 Z2241 107),(R (R Z6258 u16 16) u94 94),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2999,(R Z7326 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u109 Z657 109),Z4524,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1671 128),(R (R Z5411 u84 84) u127 127),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨Z2435,Z6478,Z2435,Z2435⟩,⟨Z3317,Z7417,Z3317,Z3317⟩⟩,⟨⟨Z1002,(R Z4718 u127 127),Z1002,Z1002⟩,⟨Z1887,Z5735,Z1887,Z1887⟩,⟨(R u113 Z2605 113),Z6787,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3595,(R Z7588 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,Z7812,(R u65 Z115 65)⟩,⟨(R u90 Z1343 90),(R Z5196 u84 84),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2087,Z5854,Z2087,Z2087⟩,⟨Z2844,(R Z7173 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1513 u94 94),(R Z5353 u84 84),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2274 107),(R Z6314 u94 94),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3067,(R (R Z7344 u16 16) u94 94),Z3067,Z3067⟩⟩,⟨⟨(R Z747 u16 16),Z4568,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1768,Z5667,Z1768,Z1768⟩,⟨(R u49 Z2505 49),(R Z6572 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3395,Z7449,Z3395,Z3395⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z4940 u76 76) u84 84),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1946,Z5758,Z1946,Z1946⟩,⟨Z2653,Z6814,Z2653,Z2653⟩,⟨Z3653,Z7619,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3882,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1385,Z5252,Z1385,Z1385⟩,⟨Z2176,(R Z5993 u94 94),Z2176,Z2176⟩,⟨(R u128 Z2875 128),(R Z7258 u94 94),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4284 u84 84),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1582,(R Z5370 u84 84),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6370,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3098,(R (R Z7366 u16 16) u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4608,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),Z5689,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z6674,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3464,Z7501,Z3464,Z3464⟩⟩,⟨⟨(R u87 Z1182 87),(R Z4997 u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u70 Z1988 70),(R Z5778 u127 127),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u49 Z2682 49),(R Z6848 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3690,(R Z7658 u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7737 u94 94),(R u65 Z27 65)⟩,⟨(R u22 Z1212 22),(R (R Z5020 u76 76) u127 127),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2049,Z5808,Z2049,Z2049⟩,⟨(R u62 (R u22 Z2752 22) 62),(R (R Z7059 u16 16) u94 94),(R u62 (R u22 Z2752 22) 62),(R u62 (R u22 Z2752 22) 62)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z4084 u76 76),(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1420,Z5274,Z1420,Z1420⟩,⟨(R u107 Z2228 107),Z6188,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z2952 62),(R Z7310 u16 16),(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨Z589,Z4498,Z589,Z589⟩,⟨Z1636,(R Z5394 u84 84),Z1636,Z1636⟩,⟨(R u109 Z2357 109),Z6440,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3236 u64 64),(R Z7395 u16 16),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z990,Z4682,Z990,Z990⟩,⟨Z1869,(R Z5716 u127 127),Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R Z6771 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3555,Z7553,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3826,(R Z7779 u94 94),(R u65 Z65 65)⟩,⟨(R u90 Z1283 90),(R Z5039 u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2066,(R Z5831 u127 127),Z2066,Z2066⟩,⟨(R Z2810 u23 23),(R Z7128 u94 94),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4119 u76 76) u127 127),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1467,(R Z5297 u127 127),Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R Z6272 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u43 Z3009 43),(R Z7330 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 Z664 109),Z4536,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5653,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6488,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3323,Z7424,Z3323,Z3323⟩⟩,⟨⟨Z1006,(R (R Z4921 u76 76) u84 84),Z1006,Z1006⟩,⟨(R u45 Z1892 45),(R Z5742 u127 127),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2626,Z6794,Z2626,Z2626⟩,⟨Z3616,(R Z7597 u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3864,Z7837,(R u65 Z125 65)⟩,⟨(R u90 Z1353 90),(R Z5200 u84 84),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z2098 u72 72),Z5863,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,Z7190,Z2852,Z2852⟩⟩,⟨⟨Z474,(R Z4249 u127 127),Z474,Z474⟩,⟨(R Z1517 u94 94),(R Z5357 u84 84),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2300 45),Z6324,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3077 u64 64),(R Z7349 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z755,Z4576,Z755,Z755⟩,⟨Z1772,Z5673,Z1772,Z1772⟩,⟨(R u113 Z2509 113),(R Z6580 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3413,(R Z7456 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z4944 u76 76) u84 84),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R Z1965 u6 6),Z5763,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2662,Z6823,Z2662,Z2662⟩,⟨Z3670,Z7639,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z165,Z3886,Z165,Z165⟩,⟨Z1389,(R Z5257 u127 127),Z1389,Z1389⟩,⟨Z2202,Z6008,Z2202,Z2202⟩,⟨(R u128 Z2880 128),Z7274,(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4296 u84 84),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1591,(R Z5375 u84 84),Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z6402,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u62 (R u45 Z3113 45) 62),(R Z7372 u16 16),(R u62 (R u45 Z3113 45) 62),(R u62 (R u45 Z3113 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4620 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),Z5694,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),(R Z6732 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3489,Z7506,Z3489,Z3489⟩⟩,⟨⟨(R u87 Z1186 87),(R Z5002 u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1999,(R Z5785 u127 127),Z1999,Z1999⟩,⟨(R u49 Z2694 49),(R Z6852 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3712,Z7669,Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,Z7679,(R u1 Z9 1)⟩,⟨(R u87 Z1191 87),(R Z5007 u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2020,Z5793,Z2020,Z2020⟩,⟨(R u113 Z2718 113),Z6863,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4058 u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1403,Z5262,Z1403,Z1403⟩,⟨(R u43 Z2213 43),Z6118,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2889,(R Z7297 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),Z4470,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1604,(R (R Z5381 u84 84) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2326 109),(R Z6414 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7379 u16 16),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z4638,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1841,(R Z5701 u127 127),Z1841,Z1841⟩,⟨(R u49 Z2531 49),Z6742,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,Z7755,(R u65 Z34 65)⟩,⟨(R u8 Z1218 8),(R Z5025 u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2054,Z5817,Z2054,Z2054⟩,⟨(R (R Z2782 u86 86) u126 126),(R Z7066 u16 16),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u8 Z305 8),(R Z4096 u76 76),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1431,Z5280,Z1431,Z1431⟩,⟨(R u107 Z2234 107),(R Z6240 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u90 Z2976 90),(R Z7316 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u45 Z633 45),Z4504,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1651 u16 16) u64 64),(R (R Z5402 u84 84) u127 127),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6464,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u128 Z3310 128),Z7405,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨Z995,Z4696,Z995,Z995⟩,⟨Z1879,Z5722,Z1879,Z1879⟩,⟨(R u49 Z2579 49),(R Z6776 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3575,Z7570,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3832,(R Z7785 u94 94),(R u65 Z70 65)⟩,⟨Z1293,(R (R Z5046 u76 76) u127 127),Z1293,Z1293⟩,⟨Z2076,(R Z5842 u127 127),Z2076,Z2076⟩,⟨(R u87 Z2823 87),(R Z7140 u94 94),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),Z4210,(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1503,Z5303,Z1503,Z1503⟩,⟨(R u43 Z2250 43),Z6296,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u107 Z3033 107),(R Z7336 u16 16),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R Z4552 u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1731,Z5659,Z1731,Z1731⟩,⟨(R u128 Z2480 128),Z6540,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3339,Z7429,Z3339,Z3339⟩⟩,⟨⟨(R u22 Z1050 22),(R Z4929 u76 76),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R u109 Z1918 109),(R Z5749 u127 127),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2646,Z6802,Z2646,Z2646⟩,⟨Z3632,(R Z7602 u94 94),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z139,Z3875,Z139,Z139⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5205 u84 84),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5968 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7218 u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R Z4268 u84 84),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u62 (R u22 Z1534 22) 62),(R Z5363 u84 84),(R u62 (R u22 Z1534 22) 62),(R u62 (R u22 Z1534 22) 62)⟩,⟨(R u45 Z2309 45),Z6340,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3087,(R Z7358 u16 16),Z3087,Z3087⟩⟩,⟨⟨(R u78 Z806 78),Z4596,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1780,(R Z5679 u127 127),Z1780,Z1780⟩,⟨(R u113 Z2514 113),(R Z6592 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,Z7470,Z3434,Z3434⟩⟩,⟨⟨(R u87 Z1175 87),(R (R (R Z4951 u76 76) u84 84) u127 127),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R u70 Z1973 70),Z5769,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2675,Z6833,Z2675,Z2675⟩,⟨Z3677,Z7650,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,Z7693,(R u65 Z20 65)⟩,⟨(R u87 Z1195 87),(R Z5012 u76 76),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2032,Z5798,Z2032,Z2032⟩,⟨(R u113 Z2726 113),Z6871,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4075 u76 76),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1409,(R Z5267 u127 127),Z1409,Z1409⟩,⟨(R u43 Z2221 43),Z6138,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u113 Z2924 113),(R Z7301 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z568,Z4479,Z568,Z568⟩,⟨(R u87 Z1612 87),(R Z5385 u84 84),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2330 45),Z6422,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R (R u62 Z3180 62) u64 64),(R Z7385 u16 16),(R (R u62 Z3180 62) u64 64),(R (R u62 Z3180 62) u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4652,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,Z5708,Z1856,Z1856⟩,⟨(R u113 Z2551 113),(R Z6755 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R Z7532 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7770 u94 94),(R u1 Z39 1)⟩,⟨(R (R (R Z1253 u72 72) u84 84) u86 86),(R Z5031 u76 76),(R (R (R Z1253 u72 72) u84 84) u86 86),(R (R (R Z1253 u72 72) u84 84) u86 86)⟩,⟨(R u8 Z2058 8),(R Z5822 u127 127),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2786 u86 86) u126 126),Z7077,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4105 u76 76),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1435 u26 26),Z5285,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2238 107),(R Z6248 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u90 Z2988 90),(R Z7321 u16 16),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4516,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1668,(R (R Z5407 u84 84) u127 127),Z1668,Z1668⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6472,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u128 (R (R Z3314 u126 126) u127 127) 128),Z7413,(R u128 (R (R Z3314 u126 126) u127 127) 128),(R u128 (R (R Z3314 u126 126) u127 127) 128)⟩⟩,⟨⟨Z999,Z4710,Z999,Z999⟩,⟨Z1884,Z5729,Z1884,Z1884⟩,⟨(R u113 Z2602 113),Z6781,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3585,Z7574,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R Z7791 u94 94),(R u1 Z91 1)⟩,⟨(R u90 Z1337 90),(R Z5051 u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2081,(R Z5849 u127 127),Z2081,Z2081⟩,⟨Z2840,Z7160,Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),Z4220,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1507,(R Z5309 u127 127),Z1507,Z1507⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3047 u127 127),(R Z7340 u16 16),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z738,Z4562,Z738,Z738⟩,⟨Z1754,Z5664,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z6556,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3392,(R Z7444 u94 94),Z3392,Z3392⟩⟩,⟨⟨(R Z1093 u86 86),(R Z4933 u76 76),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u109 Z1931 109),Z5755,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2650,Z6811,Z2650,Z2650⟩,⟨Z3641,Z7613,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3879,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1365,Z5249,Z1365,Z1365⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5982,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2870,Z7234,Z2870,Z2870⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4276 u84 84),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1576,(R Z5367 u84 84),Z1576,Z1576⟩,⟨(R u109 Z2313 109),Z6364,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3092,(R (R Z7363 u16 16) u94 94),Z3092,Z3092⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z4605,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨(R u43 Z1789 43),Z5684,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2518 113),Z6612,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3460,Z7484,Z3460,Z3460⟩⟩,⟨⟨(R u87 Z1179 87),(R Z4994 u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u70 Z1984 70),Z5774,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2679 u84 84),Z6843,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3683,(R Z7655 u94 94),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7734 u94 94),(R u65 Z24 65)⟩,⟨(R u87 Z1199 87),(R Z5016 u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2046,Z5804,Z2046,Z2046⟩,⟨(R u62 (R u22 Z2749 22) 62),(R Z7053 u16 16),(R u62 (R u22 Z2749 22) 62),(R u62 (R u22 Z2749 22) 62)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4079 u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1413,Z5271,Z1413,Z1413⟩,⟨(R u43 Z2225 43),Z6160,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2946,(R Z7305 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z586 u16 16),Z4492,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1626,(R Z5391 u84 84),Z1626,Z1626⟩,⟨(R u62 (R u45 Z2335 45) 62),Z6434,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,⟨(R Z3232 u64 64),(R Z7390 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u87 Z980 87),(R Z4672 u127 127),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1862,Z5712,Z1862,Z1862⟩,⟨(R u113 Z2555 113),(R Z6767 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3525,(R Z7537 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3821,(R Z7776 u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1278 u26 26),(R Z5036 u76 76),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2063,(R Z5827 u127 127),Z2063,Z2063⟩,⟨Z2801,Z7103,Z2801,Z2801⟩⟩,⟨⟨(R u87 Z346 87),(R Z4112 u76 76),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u90 Z1452 90),(R Z5291 u127 127),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2242,(R (R Z6260 u16 16) u94 94),Z2242,Z2242⟩,⟨(R u43 Z3002 43),(R Z7327 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u109 Z659 109),Z4528,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1672 u94 94),(R Z5412 u84 84),(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R Z2456 u64 64),Z6480,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3319,Z7418,Z3319,Z3319⟩⟩,⟨⟨Z1003,(R Z4719 u127 127),Z1003,Z1003⟩,⟨Z1888,(R Z5737 u127 127),Z1888,Z1888⟩,⟨(R u113 Z2612 113),Z6788,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3613,Z7590,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,Z7819,(R u65 Z116 65)⟩,⟨(R u90 Z1347 90),(R Z5197 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2089,(R Z5856 u127 127),Z2089,Z2089⟩,⟨Z2846,(R Z7176 u16 16),Z2846,Z2846⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨(R Z1514 u94 94),(R Z5354 u84 84),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2276 107),(R Z6316 u94 94),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3073 u64 64),(R Z7345 u16 16),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4570,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1769,Z5668,Z1769,Z1769⟩,⟨(R u113 Z2506 113),(R Z6574 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3397,(R Z7453 u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z4941 u76 76) u84 84),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1949,(R Z5760 u127 127),Z1949,Z1949⟩,⟨Z2654,Z6819,Z2654,Z2654⟩,⟨Z3654,Z7623,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3883,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1386,Z5253,Z1386,Z1386⟩,⟨Z2177,(R Z5994 u94 94),Z2177,Z2177⟩,⟨(R u128 Z2877 128),(R Z7259 u94 94),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4288 u84 84),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R (R Z5372 u84 84) u127 127),Z1584,Z1584⟩,⟨(R u109 Z2317 109),Z6384,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3102,(R (R Z7367 u16 16) u94 94),Z3102,Z3102⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4610,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),Z5690,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6676,Z2522,Z2522⟩,⟨Z3465,Z7502,Z3465,Z3465⟩⟩,⟨⟨(R u87 Z1183 87),(R Z4998 u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u70 Z1989 70),Z5780,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u49 Z2687 49),(R Z6849 u94 94),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3707,Z7663,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7738 u94 94),(R u65 Z28 65)⟩,⟨(R u22 (R u8 Z1213 8) 22),(R Z5021 u76 76),(R u22 (R u8 Z1213 8) 22),(R u22 (R u8 Z1213 8) 22)⟩,⟨Z2050,(R Z5810 u127 127),Z2050,Z2050⟩,⟨(R u62 (R u22 Z2754 22) 62),(R Z7060 u16 16),(R u62 (R u22 Z2754 22) 62),(R u62 (R u22 Z2754 22) 62)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),(R Z4085 u76 76),(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1421,(R Z5276 u127 127),Z1421,Z1421⟩,⟨(R u107 Z2229 107),(R Z6198 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u62 Z2957 62),(R (R Z7311 u16 16) u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4499,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1647 u64 64),(R (R Z5396 u84 84) u127 127),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6442,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3237,Z7398,Z3237,Z3237⟩⟩,⟨⟨Z991,Z4684,Z991,Z991⟩,⟨Z1870,Z5718,Z1870,Z1870⟩,⟨Z2574,(R Z6772 u16 16),Z2574,Z2574⟩,⟨Z3557,Z7557,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3827,(R Z7780 u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u90 Z1284 90),(R (R Z5041 u76 76) u127 127),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u8 Z2067 8),Z5832,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2816,Z7133,Z2816,Z2816⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4120 u76 76) u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1468,Z5298,Z1468,Z1468⟩,⟨(R u43 Z2246 43),(R Z6276 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u43 Z3011 43),(R Z7332 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 (R u70 Z699 70) 78),Z4538,(R u78 (R u70 Z699 70) 78),(R u78 (R u70 Z699 70) 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5654,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6498 u94 94),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R Z7425 u94 94),Z3325,Z3325⟩⟩,⟨⟨Z1007,(R Z4925 u76 76),Z1007,Z1007⟩,⟨(R u45 Z1898 45),Z5743,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2628,Z6796,Z2628,Z2628⟩,⟨Z3617,(R Z7598 u94 94),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3866,Z7838,(R u65 Z126 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z5201 u84 84),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z2099 u72 72),(R Z5865 u127 127),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,(R Z7206 u94 94),Z2853,Z2853⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R Z4252 u127 127),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1518,(R Z5358 u84 84),Z1518,Z1518⟩,⟨(R u45 Z2301 45),Z6328,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3078 u64 64),(R (R Z7353 u16 16) u94 94),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z772,Z4580,Z772,Z772⟩,⟨Z1774,Z5674,Z1774,Z1774⟩,⟨(R u113 Z2510 113),(R Z6582 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3417,(R Z7457 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u22 Z1108 22),(R (R Z4946 u76 76) u84 84),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R Z1966 u6 6),Z5764,(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2665,Z6824,Z2665,Z2665⟩,⟨Z3671,(R Z7643 u94 94),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3934,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1390,Z5258,Z1390,Z1390⟩,⟨Z2203,Z6012,Z2203,Z2203⟩,⟨(R u128 Z2881 128),Z7279,(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4300 u84 84),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1599,(R Z5376 u84 84),Z1599,Z1599⟩,⟨(R u109 Z2322 109),Z6404,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u62 (R u45 Z3115 45) 62),(R Z7373 u16 16),(R u62 (R u45 Z3115 45) 62),(R u62 (R u45 Z3115 45) 62)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4624,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5695,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6733,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3493,Z7507,Z3493,Z3493⟩⟩,⟨⟨(R u87 Z1187 87),(R Z5003 u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2002,(R Z5787 u127 127),Z2002,Z2002⟩,⟨(R u113 Z2708 113),(R Z6853 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3713,Z7673,Z3713,Z3713⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3733,Z7680,(R u1 Z16 1)⟩,⟨(R u87 Z1192 87),(R Z5008 u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2021,(R Z5795 u127 127),Z2021,Z2021⟩,⟨(R u113 Z2719 113),Z6867,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4060 u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R u43 Z2214 43),Z6120,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z557 107),Z4472,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u87 Z1606 87),(R Z5382 u84 84),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2327 109),(R Z6416 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u62 Z3165 62),(R Z7380 u16 16),(R u62 Z3165 62),(R u62 Z3165 62)⟩⟩,⟨⟨Z936,Z4640,Z936,Z936⟩,⟨Z1849,Z5702,Z1849,Z1849⟩,⟨(R u49 Z2532 49),Z6743,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3501,Z7526,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z35,Z3774,Z7759,Z35⟩,⟨(R u8 Z1220 8),(R Z5026 u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2055,Z5818,Z2055,Z2055⟩,⟨(R Z2783 u86 86),Z7068,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u8 Z309 8),(R Z4098 u76 76),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1432,Z5281,Z1432,Z1432⟩,⟨(R u107 Z2235 107),(R Z6242 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u90 Z2982 90),(R Z7317 u16 16),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4510 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u128 Z1658 128),(R Z5403 u84 84),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6466,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u128 (R (R Z3311 u126 126) u127 127) 128),Z7406,(R u128 (R (R Z3311 u126 126) u127 127) 128),(R u128 (R (R Z3311 u126 126) u127 127) 128)⟩⟩,⟨⟨Z996,Z4700,Z996,Z996⟩,⟨Z1880,(R Z5724 u127 127),Z1880,Z1880⟩,⟨(R u49 Z2587 49),(R Z6777 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3578,Z7571,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3837,(R Z7787 u94 94),(R u65 Z71 65)⟩,⟨Z1306,(R Z5047 u76 76),Z1306,Z1306⟩,⟨Z2077,Z5843,Z2077,Z2077⟩,⟨(R u87 Z2829 87),(R Z7141 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4212,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨Z1504,Z5304,Z1504,Z1504⟩,⟨(R u43 Z2251 43),Z6298,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3035 107),(R Z7337 u16 16),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4554,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1742,Z5660,Z1742,Z1742⟩,⟨(R u128 Z2481 128),Z6550,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3351,Z7430,Z3351,Z3351⟩⟩,⟨⟨(R Z1068 u23 23),(R Z4930 u76 76),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u109 Z1924 109),(R Z5751 u127 127),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2647,Z6806,Z2647,Z2647⟩,⟨Z3633,(R Z7603 u94 94),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z141,Z3876,Z141,Z141⟩,⟨Z1360,(R (R Z5207 u84 84) u127 127),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5972,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2866 u64 64),Z7221,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u78 Z492 78),(R Z4270 u84 84),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1572,(R Z5364 u84 84),Z1572,Z1572⟩,⟨(R u45 Z2310 45),Z6342,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3089 128),(R Z7359 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u78 Z807 78),Z4598,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1781,Z5681,Z1781,Z1781⟩,⟨(R u113 Z2515 113),(R Z6594 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,Z7474,Z3436,Z3436⟩⟩,⟨⟨(R u87 Z1176 87),(R Z4991 u76 76),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u70 Z1976 70),Z5770,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2676 u84 84),(R Z6839 u94 94),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3679,(R Z7652 u94 94),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R Z7698 u94 94),(R u65 Z21 65)⟩,⟨(R u87 Z1196 87),(R Z5013 u76 76),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2035,Z5799,Z2035,Z2035⟩,⟨Z2731,Z6872,Z2731,Z2731⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4076 u76 76),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1410,Z5268,Z1410,Z1410⟩,⟨(R u43 Z2222 43),Z6148,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u113 Z2928 113),(R Z7302 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z573,Z4480,Z573,Z573⟩,⟨(R u87 Z1615 87),(R Z5386 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2331 45),Z6426,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R (R u62 Z3181 62) u64 64),(R Z7386 u16 16),(R (R u62 Z3181 62) u64 64),(R (R u62 Z3181 62) u64 64)⟩⟩,⟨⟨Z960,Z4656,Z960,Z960⟩,⟨Z1858,Z5709,Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6758,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,(R Z7533 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3800,(R Z7771 u94 94),(R u1 Z43 1)⟩,⟨Z1254,(R Z5032 u76 76),Z1254,Z1254⟩,⟨(R u8 Z2059 8),Z5823,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2787,Z7078,Z2787,Z2787⟩⟩,⟨⟨(R u87 Z343 87),(R Z4106 u76 76),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 Z1440 90),Z5286,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u107 Z2239 107),(R Z6254 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2992 90),(R (R Z7323 u16 16) u94 94),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4518,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1669 128),(R Z5408 u84 84),(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6474,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u128 (R Z3315 u127 127) 128),(R Z7414 u94 94),(R u128 (R Z3315 u127 127) 128),(R u128 (R Z3315 u127 127) 128)⟩⟩,⟨⟨Z1000,Z4712,Z1000,Z1000⟩,⟨Z1885,(R Z5731 u127 127),Z1885,Z1885⟩,⟨(R u113 Z2603 113),Z6783,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3589,Z7575,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R Z7792 u94 94),(R u1 Z100 1)⟩,⟨(R u90 Z1341 90),(R (R Z5053 u76 76) u127 127),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2083,(R Z5851 u127 127),Z2083,Z2083⟩,⟨Z2841,Z7161,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z434 65),Z4224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1509,(R Z5311 u127 127),Z1509,Z1509⟩,⟨(R u107 Z2271 107),Z6310,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3052,(R Z7341 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z741,Z4564,Z741,Z741⟩,⟨Z1755,Z5665,Z1755,Z1755⟩,⟨(R u49 Z2495 49),Z6558,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3393,Z7447,Z3393,Z3393⟩⟩,⟨⟨(R u22 Z1096 22),(R Z4934 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1939,Z5756,Z1939,Z1939⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,⟨Z3649,Z7614,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3880,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1371,Z5250,Z1371,Z1371⟩,⟨Z2155,Z5984,Z2155,Z2155⟩,⟨(R u128 Z2871 128),(R Z7248 u94 94),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R u90 Z505 90),(R Z4278 u84 84),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1578,(R Z5368 u84 84),Z1578,Z1578⟩,⟨(R u109 Z2314 109),(R Z6366 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3096 128),(R (R Z7364 u16 16) u94 94),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4606,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1802 43),(R Z5686 u127 127),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2519 113),Z6616,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3462,Z7489,Z3462,Z3462⟩⟩,⟨⟨(R u87 Z1180 87),(R Z4995 u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u70 Z1985 70),Z5775,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2680 u84 84),Z6844,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3684,(R Z7656 u94 94),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R Z7735 u94 94),(R u65 Z25 65)⟩,⟨(R u87 Z1200 87),(R Z5017 u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2047,(R Z5806 u127 127),Z2047,Z2047⟩,⟨(R u22 Z2750 22),(R Z7056 u16 16),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4080 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1418,Z5272,Z1418,Z1418⟩,⟨(R u107 Z2226 107),Z6182,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 Z2947 62),(R Z7308 u16 16),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨(R Z587 u16 16),Z4496,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1627,(R Z5392 u84 84),Z1627,Z1627⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6436,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨(R Z3234 u64 64),(R Z7392 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u87 Z981 87),Z4676,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1863,Z5713,Z1863,Z1863⟩,⟨(R u113 Z2556 113),(R Z6769 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3531,Z7542,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R Z7777 u94 94),(R u65 Z63 65)⟩,⟨(R Z1279 u26 26),(R Z5037 u76 76),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u8 Z2064 8),Z5828,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2804,(R Z7109 u94 94),Z2804,Z2804⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4117 u76 76) u127 127),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R (R Z1464 u76 76) u84 84),Z5294,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u43 Z2243 43),(R Z6264 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u43 Z3005 43),(R Z7328 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 Z660 109),Z4529,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1678,(R (R Z5414 u84 84) u127 127),Z1678,Z1678⟩,⟨(R Z2457 u16 16),Z6482,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,Z7419,Z3321,Z3321⟩⟩,⟨⟨Z1004,(R Z4720 u127 127),Z1004,Z1004⟩,⟨Z1889,Z5738,Z1889,Z1889⟩,⟨(R u113 Z2616 113),Z6789,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3614,Z7593,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,Z7833,(R u65 Z117 65)⟩,⟨(R u90 Z1348 90),(R Z5198 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2092,Z5857,Z2092,Z2092⟩,⟨Z2847,(R (R Z7179 u16 16) u94 94),Z2847,Z2847⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨(R Z1515 u94 94),(R Z5355 u84 84),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2294 u76 76),Z6318,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R Z3074 u64 64),(R Z7347 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4572,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,Z5669,Z1770,Z1770⟩,⟨(R u113 Z2507 113),(R Z6576 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3399,(R Z7454 u94 94),Z3399,Z3399⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z4942 u76 76) u84 84),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1955,Z5761,Z1955,Z1955⟩,⟨Z2659,(R Z6820 u94 94),Z2659,Z2659⟩,⟨Z3656,Z7628,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3884,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1387,Z5254,Z1387,Z1387⟩,⟨Z2178,(R Z5996 u94 94),Z2178,Z2178⟩,⟨Z2878,(R Z7260 u94 94),Z2878,Z2878⟩⟩,⟨⟨(R u43 Z521 43),(R Z4292 u84 84),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1585,(R Z5373 u84 84),Z1585,Z1585⟩,⟨(R u109 Z2319 109),Z6386,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,(R (R Z7368 u16 16) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4612,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5692 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6682,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3467,(R Z7503 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u87 Z1184 87),(R Z4999 u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1990,(R Z5782 u127 127),Z1990,Z1990⟩,⟨(R u49 Z2688 49),(R Z6850 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3708,Z7667,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3767,(R Z7739 u94 94),(R u65 Z29 65)⟩,⟨(R u22 (R u8 Z1215 8) 22),(R Z5022 u76 76),(R u22 (R u8 Z1215 8) 22),(R u22 (R u8 Z1215 8) 22)⟩,⟨Z2051,Z5811,Z2051,Z2051⟩,⟨Z2763,(R Z7062 u16 16),Z2763,Z2763⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),(R Z4087 u76 76),(R (R (R u70 Z296 70) u72 72) u86 86),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1422,Z5277,Z1422,Z1422⟩,⟨(R u107 Z2230 107),Z6218,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z2958 62),(R Z7312 u16 16),(R u62 Z2958 62),(R u62 Z2958 62)⟩⟩,⟨⟨(R Z591 u16 16),Z4500,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5398 u84 84),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u109 Z2360 109),Z6456,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3307 128),Z7399,(R u128 Z3307 128),(R u128 Z3307 128)⟩⟩,⟨⟨Z992,(R Z4690 u127 127),Z992,Z992⟩,⟨Z1873,Z5719,Z1873,Z1873⟩,⟨Z2575,(R Z6773 u16 16),Z2575,Z2575⟩,⟨Z3559,Z7562,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3829,(R Z7782 u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u90 Z1286 90),(R Z5042 u76 76),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u8 Z2068 8),(R Z5834 u127 127),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R u87 Z2817 87),Z7135,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4192 u84 84),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1471,Z5299,Z1471,Z1471⟩,⟨(R u43 Z2247 43),(R Z6278 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R Z7333 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4540,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5656,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u128 Z2475 128),Z6518,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3326,Z7426,Z3326,Z3326⟩⟩,⟨⟨Z1008,(R Z4926 u76 76),Z1008,Z1008⟩,⟨(R u45 Z1904 45),Z5744,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2642,(R Z6797 u94 94),Z2642,Z2642⟩,⟨Z3618,(R Z7599 u94 94),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3868,Z7843,(R u65 Z127 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5202 u84 84),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R Z2100 u72 72),(R Z5867 u127 127),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2856,Z7209,Z2856,Z2856⟩⟩,⟨⟨(R (R Z482 u14 14) u26 26),(R Z4265 u84 84),(R (R Z482 u14 14) u26 26),(R (R Z482 u14 14) u26 26)⟩,⟨(R u22 Z1521 22),(R Z5359 u84 84),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u45 Z2306 45),Z6332,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 Z3079 128),(R Z7354 u16 16),(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨Z773,(R Z4588 u127 127),Z773,Z773⟩,⟨Z1775,Z5675,Z1775,Z1775⟩,⟨(R u113 Z2511 113),(R Z6584 u94 94),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3418,(R Z7458 u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u22 Z1110 22),(R (R Z4947 u76 76) u84 84),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R Z1967 u6 6),Z5765,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2666,Z6825,Z2666,Z2666⟩,⟨Z3672,Z7646,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3946,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1391,Z5259,Z1391,Z1391⟩,⟨Z2204,Z6014,Z2204,Z2204⟩,⟨(R u128 Z2883 128),(R Z7293 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4304 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1600 87),(R Z5377 u84 84),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2323 109),Z6406,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),(R Z7375 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z883,Z4626,Z883,Z883⟩,⟨Z1833,(R Z5697 u127 127),Z1833,Z1833⟩,⟨(R u49 Z2528 49),Z6734,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3495,Z7508,Z3495,Z3495⟩⟩,⟨⟨(R u87 Z1188 87),(R Z5004 u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2006,Z5790,Z2006,Z2006⟩,⟨(R u113 Z2712 113),(R Z6854 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3715,Z7674,Z3715,Z3715⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34752 ok34752)
