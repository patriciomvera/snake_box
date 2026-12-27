import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s19138 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252048936) (lf 57349) (lf 57349)) (node (lf 98967322140804) (lf 9002839860469435924516) (lf 98967322140804) (lf 98967322140804)) (lf 1071978770998018190) (lf 1040503)) (node (node (lf 110511187435657) (lf 122604673695752) (lf 110511187435657) (lf 110511187435657)) (node (lf 11476983951) (lf 134153170223166) (lf 11476983951) (lf 11476983951)) (lf 6510288981) (lf 3359007)) (node (node (lf 44533509398541) (lf 9127198728) (lf 44533509398541) (lf 44533509398541)) (lf 4362543145) (lf 1892581) (lf 3441009)) (node (node (lf 88520954929289) (lf 801722100888240148) (lf 88520954929289) (lf 88520954929289)) (lf 1026937276696404100) (lf 1941613) (lf 9371657641756916432920))) (node (node (node (lf 4630683653) (lf 109963645616186) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174565) (lf 11408900138) (lf 31338833174565) (lf 31338833174565)) (lf 53331750395921) (lf 16846250171)) (node (node (lf 11476787339) (lf 134154579869812) (lf 11476787339) (lf 11476787339)) (lf 4362477585) (lf 761931) (lf 3178809)) (node (node (lf 82814444134824463330082835) (lf 765699906978791436) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 138001528610995) (lf 16443613413) (lf 3506559)) (node (node (lf 1269787) (lf 8707908119275567382548) (lf 1269787) (lf 1269787)) (lf 57729259970569) (lf 140203907735787) (lf 8265096191712208519192))) (node (node (node (lf 9597689991) (lf 1966192) (lf 9597689991) (lf 9597689991)) (node (lf 57728186064937) (lf 101160438923312) (lf 57728186064937) (lf 57728186064937)) (lf 102762089264516544363790356) (lf 17047617728)) (node (node (lf 112159850864772) (lf 5570691120) (lf 112159850864772) (lf 112159850864772)) (lf 1089973376486105234) (lf 1663131) (lf 3375433)) (node (node (lf 117108257235091) (lf 9002812825677532119052) (lf 117108257235091) (lf 117108257235091)) (lf 106115691405471) (lf 15503777959) (lf 98965710602256)) (node (node (lf 10551960965571011592206) (lf 127554087092272) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 13893214411) (lf 62129856913489) (lf 105563719991326))) (node (node (node (lf 79791760605864921497911300) (lf 9371873840927309676616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 8707691962986127622194) (lf 1400875) (lf 1400875)) (lf 974871) (lf 3326223)) (node (node (lf 113810124955787) (lf 76974940848136) (lf 113810124955787) (lf 113810124955787)) (lf 99517816152213) (lf 778271) (lf 3375457)) (node (node (lf 2080563207) (lf 738668407435853838) (lf 2080563207) (lf 2080563207)) (lf 12953575609) (lf 1080992019110461608) (lf 8855337954478412857360)) (node (node (lf 123708011454623) (lf 747687701318516772) (lf 123708011454623) (lf 123708011454623)) (lf 130305886822541) (lf 16443662515) (lf 8855247895680004816936)))) (node (node (node (node (lf 1138821) (lf 1474612) (lf 1138821) (lf 1138821)) (node (lf 125356406513796) (lf 127554355527716) (lf 125356406513796) (lf 125356406513796)) (lf 62127843434573) (lf 7986913337)) (node (node (lf 7379382255801213173892) (lf 14966423564) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040419471) (lf 15570108496) (lf 16040419471) (lf 16040419471)) (lf 6510288969) (lf 3309861)) (node (node (lf 10035389090457605750796) (lf 107761266884616) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 106115288703145) (lf 1990887) (lf 3375481)) (node (node (lf 119307817394325) (lf 1062930883168043028) (lf 119307817394325) (lf 119307817394325)) (lf 13893181639) (lf 131957302051044) (lf 98966247473176))) (node (node (node (lf 11074084997) (lf 1523770) (lf 11074084997) (lf 11074084997)) (node (lf 26940786663433) (lf 9002839863767970807850) (lf 26940786663433) (lf 26940786663433)) (lf 62127843385361) (lf 14093884496544902398014)) (node (node (lf 7453250302387237781643) (lf 14161313828) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446953) (lf 1007691) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 1062937482385784844) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 138001260109995) (lf 16443547813) (lf 8264825971336519286800)) (node (node (lf 10671579283) (lf 90170691289124) (lf 10671579283) (lf 10671579283)) (lf 99135754527523827993837576) (lf 16175194343) (lf 139648178307096))) (node (node (node (lf 10134610055) (lf 123157785346106) (lf 10134610055) (lf 10134610055)) (node (lf 92919941079177) (lf 12751192112) (lf 92919941079177) (lf 92919941079177)) (lf 134704470204565) (lf 3227907)) (node (node (lf 43432789794823) (lf 1044957721445335096) (lf 43432789794823) (lf 43432789794823)) (lf 31339638579221) (lf 6510321749) (lf 3490125)) (node (node (lf 117110136316053) (lf 107761535320076) (lf 117110136316053) (lf 117110136316053)) (lf 140200686117023) (lf 7584161833) (lf 102264245534736)) (node (node (lf 88521357615247) (lf 12349341752) (lf 88521357615247) (lf 88521357615247)) (lf 1053955576194228362) (lf 62129722695729) (lf 1294366))) (node (node (node (lf 84122371432583) (lf 8265069198701746569292) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288686629) (lf 9003074055346641010738) (lf 3288686629) (lf 3288686629)) (lf 1777863) (lf 3391763)) (node (node (lf 13892706439) (lf 738678308946083848) (lf 13892706439) (lf 13892706439)) (lf 134702591025317) (lf 1826975) (lf 3490145)) (node (node (lf 10671546515) (lf 127552879132686) (lf 10671546515) (lf 10671546515)) (lf 1613893) (lf 1080992018976014504) (lf 112159850332176)) (node (node (lf 123708011454609) (lf 93469494558756) (lf 123708011454609) (lf 123708011454609)) (lf 1062962225558880396) (lf 7852679253) (lf 123156577386536)))) (node (node (node (node (lf 1204363) (lf 7600959377255090946100) (lf 1204363) (lf 1204363)) (node (lf 1324114368224616454) (lf 828753594659766310) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 44535523123217) (lf 1693418338862694456)) (node (node (lf 7379454317793767399556) (lf 14966489108) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 104465014505614) (lf 130857453863016) (lf 104465014505614) (lf 104465014505614)) (lf 5973286937) (lf 3260711)) (node (node (lf 88520417992841) (lf 720654015100207116) (lf 88520417992841) (lf 88520417992841)) (lf 105565532881064) (lf 7047258181) (lf 3506553)) (node (node (lf 119307817394313) (lf 8707664924895688933396) (lf 119307817394313) (lf 119307817394313)) (lf 13893165191) (lf 131957302001868) (lf 105563317338136))) (node (node (node (lf 13221601413) (lf 139650862661696) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241161) (lf 127554758180906) (lf 57727112241161) (lf 57727112241161)) (lf 696403) (lf 17114816703)) (node (node (lf 139277) (lf 1004403883113906214) (lf 139277) (lf 139277)) (lf 1378164162030895155) (lf 1827037) (lf 3440961)) (node (node (lf 1677893637) (lf 8560036924712169029644) (lf 1677893637) (lf 1677893637)) (lf 1126004372998013082) (lf 7449927719) (lf 8264852992934283558928)) (node (node (lf 12550627467) (lf 1098968479770247204) (lf 12550627467) (lf 12550627467)) (lf 1044953874296258756) (lf 17114718439) (lf 92369580261406))) (node (node (node (lf 13356032135) (lf 113262583201856) (lf 13356032135) (lf 13356032135)) (node (lf 101716168319113) (lf 15838576688) (lf 101716168319113) (lf 101716168319113)) (lf 9002984002601856041108) (lf 3350935)) (node (node (lf 9961593097067841052678) (lf 15571083368) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 64324987412501) (lf 761941) (lf 3391829)) (node (node (lf 954862087250813074) (lf 130851279847436) (lf 954862087250813074) (lf 954862087250813074)) (lf 17114325151) (lf 132506789404873) (lf 123154966773776)) (node (node (lf 8191210140627843104910) (lf 1310800) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 59928551661581) (lf 13577312604388730732592) (lf 105563719991326))) (node (node (node (lf 110511187370119) (lf 139651667968076) (lf 110511187370119) (lf 110511187370119)) (node (lf 7315218469) (lf 129754720993336) (lf 7315218469) (lf 7315218469)) (lf 1827015) (lf 3424537)) (node (node (lf 9346855575561) (lf 6125057697579801018376) (lf 9346855575561) (lf 9346855575561)) (lf 1098979476296319140) (lf 1585320401457348696) (lf 3178857)) (node (node (lf 31337759301641) (lf 6567779561946705330196) (lf 31337759301641) (lf 31337759301641)) (lf 117111747322053) (lf 15906726091) (lf 123154966773776)) (node (node (lf 1008911880453079184) (lf 1044925280483147812) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 61028331806735) (lf 134705544077493) (lf 105564391079976)))) (node (node (node (node (lf 2483101701) (lf 116560312827956) (lf 2483101701) (lf 2483101701)) (node (lf 15503515783) (lf 8560118003799113007142) (lf 15503515783) (lf 15503515783)) (lf 53331750395977) (lf 17114816755)) (node (node (lf 10403029131) (lf 1728672) (lf 10403029131) (lf 10403029131)) (node (lf 130854635749518) (lf 8707908145663846449220) (lf 130854635749518) (lf 130854635749518)) (lf 14564368537) (lf 3244337)) (node (node (lf 87970662170764) (lf 6789068428839538032652) (lf 87970662170764) (lf 87970662170764)) (lf 34638576115755) (lf 15906709733) (lf 3359103)) (node (node (lf 7969822190145161576596) (lf 9002839851673342902292) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 40136939708425) (lf 69826438291535) (lf 8265042148516679974936))) (node (node (node (lf 7231862348606289805445) (lf 1687630) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31338833158153) (lf 11945787440) (lf 31338833158153) (lf 31338833158153)) (lf 1728659) (lf 17114734785)) (node (node (lf 112709673787525) (lf 122607894986800) (lf 112709673787525) (lf 112709673787525)) (lf 133603213598867) (lf 2056415) (lf 3178821)) (node (node (lf 5704425477) (lf 1044912086343614476) (lf 5704425477) (lf 5704425477)) (lf 69823350956063) (lf 15638257831) (lf 7600815242275805528080)) (node (node (lf 156136825372692) (lf 93469226172458) (lf 156136825372692) (lf 156136825372692)) (lf 1044953874296242312) (lf 1974385) (lf 8855247890182446678046))) (node (node (node (lf 40133852274697) (lf 8265060189303468556360) (lf 40133852274697) (lf 40133852274697)) (node (lf 1044936279962468516) (lf 134148203872304) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 680007) (lf 3227913)) (node (node (lf 9731956871) (lf 16376291444) (lf 9731956871) (lf 9731956871)) (lf 64324987297813) (lf 14832804045) (lf 3424599)) (node (node (lf 1677910035) (lf 9003074034455920082956) (lf 1677910035) (lf 1677910035)) (lf 175926223028280) (lf 132506789388457) (lf 7527136352371890192400)) (node (node (lf 106113677910169) (lf 16375873652) (lf 106113677910169) (lf 106113677910169)) (lf 112713566560397) (lf 16175177961) (lf 131951999451166))) (node (node (node (lf 92919001325701) (lf 139654083887216) (lf 92919001325701) (lf 92919001325701)) (node (lf 7315267597) (lf 8707908139066776682552) (lf 7315267597) (lf 7315267597)) (lf 1630359) (lf 3391773)) (node (node (lf 44531361898505) (lf 747672308155727880) (lf 44531361898505) (lf 44531361898505)) (lf 1515577) (lf 15101272225) (lf 3162479)) (node (node (lf 10330573028832560988180) (lf 6567806583544469602324) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 125908377247941) (lf 16040943787) (lf 7526983234382605828120)) (node (node (lf 10773348927599102173188) (lf 97867541135396) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 100949364644900102929432590) (lf 1103514964915290292) (lf 109962437656616))))) (node (node (node (node (node (lf 90119) (lf 102266661453876) (lf 90119) (lf 90119)) (node (lf 125356406538405) (lf 104464611000356) (lf 125356406538405) (lf 125356406538405)) (lf 8781650092016033906830) (lf 17114783987)) (node (node (lf 110512261177481) (lf 1004403881100640264) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040419495) (lf 13153992772) (lf 16040419495) (lf 16040419495)) (lf 5973385289) (lf 3408159)) (node (node (lf 44533509398537) (lf 1044909887320358920) (lf 44533509398537) (lf 44533509398537)) (lf 4362543129) (lf 1925349) (lf 3457393)) (node (node (lf 101715094462601) (lf 828743699055116308) (lf 101715094462601) (lf 101715094462601)) (lf 1026937276964839556) (lf 7584194637) (lf 92369177608216))) (node (node (node (lf 4630814725) (lf 112162668904506) (lf 4630814725) (lf 4630814725)) (node (lf 22542605918217) (lf 6789203553321033809962) (lf 22542605918217) (lf 22542605918217)) (lf 62127843418129) (lf 1144052310303654074)) (node (node (lf 13624270987) (lf 1004393987374891044) (lf 13624270987) (lf 13624270987)) (lf 7583834161) (lf 1007709) (lf 3277113)) (node (node (lf 10403094675) (lf 87970325856268) (lf 10403094675) (lf 10403094675)) (lf 105015911211163) (lf 15906676933) (lf 5829855753602429288464)) (node (node (lf 253979) (lf 9003074038853966594068) (lf 253979) (lf 253979)) (lf 57729796874249) (lf 16175194347) (lf 116558433779736))) (node (node (node (lf 10134560903) (lf 2080894) (lf 10134560903) (lf 10134560903)) (node (lf 57727649128457) (lf 1044936275599491120) (lf 57727649128457) (lf 57727649128457)) (lf 102762974726248130400632852) (lf 17047486656)) (node (node (lf 1171471) (lf 14965932080) (lf 1171471) (lf 1171471)) (lf 133053390676114) (lf 2056347) (lf 3424585)) (node (node (lf 117110136283283) (lf 101164465455116) (lf 117110136283283) (lf 117110136283283)) (lf 140200686117051) (lf 9076870068535266164902) (lf 7084360451406527102992)) (node (node (lf 10551960982613777399830) (lf 129753110380592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 15772262603) (lf 62129856913457) (lf 109961766567966))) (node (node (node (lf 79791760605869319544422404) (lf 8855446071655795523656) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12550758539) (lf 9002839868166017318962) (lf 12550758539) (lf 12550758539)) (lf 103367511432038938879508502) (lf 3375377)) (node (node (lf 13892706443) (lf 8559919828922833928200) (lf 13892706443) (lf 13892706443)) (lf 134702322573477) (lf 1843423) (lf 3408225)) (node (node (lf 10268893331) (lf 9529851918) (lf 10268893331) (lf 10268893331)) (lf 12953575585) (lf 8855486620552901755048) (lf 7600977371862391160848)) (node (node (lf 106113677861009) (lf 6789149506826970382372) (lf 106113677861009) (lf 106113677861009)) (lf 130306960629901) (lf 16846315699) (lf 105564391079976)))) (node (node (node (node (lf 1204357) (lf 139650057355316) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 129753378816036) (lf 1368103) (lf 1368103)) (lf 44535523155985) (lf 7852597305)) (node (node (lf 7379454313395251101828) (lf 76971384635404) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12819161231) (lf 15838576720) (lf 12819161231) (lf 12819161231)) (lf 794713) (lf 3162407)) (node (node (lf 10035389090457605734408) (lf 9127460872) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 106115288703129) (lf 1990891) (lf 3408249)) (node (node (lf 101715094446217) (lf 1098959680723877908) (lf 101715094446217) (lf 101715094446217)) (lf 15503794375) (lf 1080994218402152652) (lf 98966247473176))) (node (node (node (lf 13221568645) (lf 139650460008506) (lf 13221568645) (lf 13221568645)) (node (lf 57727649128487) (lf 104465013653546) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192721) (lf 14093884496544365527102)) (node (node (lf 1155085) (lf 14966620196) (lf 1155085) (lf 1155085)) (lf 62126769446929) (lf 614427) (lf 3350935)) (node (node (lf 1220629) (lf 90169349013516) (lf 1220629) (lf 1220629)) (lf 855786745484361882) (lf 15369543845) (lf 6198817656675055681552)) (node (node (lf 10671579275) (lf 11007164452) (lf 10671579275) (lf 10671579275)) (lf 99135754527527676485877768) (lf 17114734831) (lf 92369580261406))) (node (node (node (lf 11208351879) (lf 139650460008506) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402149) (lf 13153894448) (lf 128104447402149) (lf 128104447402149)) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 9961376916589078724614) (lf 14161576004) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 64325255864371) (lf 6510321741) (lf 3359055)) (node (node (lf 117110136283269) (lf 9395896332) (lf 117110136283269) (lf 117110136283269)) (lf 12819325087) (lf 62129453998121) (lf 105562780467216)) (node (node (lf 105014032031887) (lf 1098979474886524984) (lf 105014032031887) (lf 105014032031887)) (lf 1679437) (lf 62129722499121) (lf 139648580960286))) (node (node (node (lf 92918464454791) (lf 8855365009061525962828) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288686605) (lf 104465953177656) (lf 3288686605) (lf 3288686605)) (lf 2023641) (lf 3293461)) (node (node (lf 13892837519) (lf 87970057420808) (lf 13892837519) (lf 13892837519)) (lf 134702591025301) (lf 1843297) (lf 3514795)) (node (node (lf 10671546503) (lf 129751902421006) (lf 10671546503) (lf 10671546503)) (lf 46734412161093) (lf 1925227) (lf 8265069165716397735952)) (node (node (lf 864779649745617040) (lf 828752495148138532) (lf 864779649745617040) (lf 864779649745617040)) (lf 1062970472097464460) (lf 7852564565) (lf 131952670539816)))) (node (node (node (node (lf 80273610948740) (lf 8855337974269622157364) (lf 80273610948740) (lf 80273610948740)) (node (lf 11342766215) (lf 11140464678) (lf 11342766215) (lf 11342766215)) (lf 62128917192783) (lf 1693418338057388088)) (node (node (lf 1006739467) (lf 122606553661476) (lf 1006739467) (lf 1006739467)) (node (lf 130854635782310) (lf 130857722298476) (lf 130854635782310) (lf 130854635782310)) (lf 729113) (lf 3326247)) (node (node (lf 88520417976457) (lf 639588118269378572) (lf 88520417976457) (lf 88520417976457)) (lf 105565532881048) (lf 7047258149) (lf 3187075)) (node (node (lf 119309428007049) (lf 9002812830075578630164) (lf 119309428007049) (lf 119309428007049)) (lf 15503777927) (lf 1957999) (lf 1245208))) (node (node (node (lf 11074183301) (lf 113263120072776) (lf 11074183301) (lf 11074183301)) (node (lf 31339370061861) (lf 129753781469226) (lf 31339370061861) (lf 31339370061861)) (lf 679955) (lf 17114783983)) (node (node (lf 5167521805) (lf 1044957720237375526) (lf 5167521805) (lf 5167521805)) (lf 102816485367955) (lf 1810635) (lf 3506497)) (node (node (lf 3556974613) (lf 93467883945996) (lf 3556974613) (lf 3556974613)) (lf 1564735) (lf 16040927463) (lf 86871082516496)) (node (node (lf 837756402512576650) (lf 91270202916902) (lf 837756402512576650) (lf 837756402512576650)) (lf 972888033719779464) (lf 16040911055) (lf 98966650126366))) (node (node (node (lf 7305658333200028598407) (lf 116561118134336) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128105521160357) (lf 15972810800) (lf 128105521160357) (lf 128105521160357)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 87420906365067) (lf 15839420524) (lf 87420906365067) (lf 87420906365067)) (lf 31339638464533) (lf 761933) (lf 3424597)) (node (node (lf 954862087049461892) (lf 134149814779916) (lf 954862087049461892) (lf 954862087049461892)) (lf 1144019871287689374) (lf 132506789404841) (lf 1179664)) (node (node (lf 8191210140627843072142) (lf 15570567272) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 100344237589254090412032012) (lf 132507192107241) (lf 8855337962174994251806))) (node (node (node (lf 110512261111943) (lf 8855446074954330406990) (lf 110512261111943) (lf 110512261111943)) (node (lf 7315218445) (lf 134152767569976) (lf 7315218445) (lf 7315218445)) (lf 2023647) (lf 3490073)) (node (node (lf 26939175854093) (lf 738665108900970504) (lf 26939175854093) (lf 26939175854093)) (lf 1098979476296319124) (lf 1585320401457348688) (lf 3211625)) (node (node (lf 31337759285257) (lf 6789140490831622602772) (lf 31337759285257) (lf 31337759285257)) (lf 125907840344261) (lf 15906726059) (lf 9371954874934276915216)) (node (node (lf 1008911880453030032) (lf 1062939679261065252) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 100949364644900102929465414) (lf 134706416615636) (lf 7600959370658021179432)))) (node (node (node (node (lf 4630585349) (lf 123157382692916) (lf 4630585349) (lf 4630585349)) (node (lf 126455112851590) (lf 8707691956389057855526) (lf 126455112851590) (lf 126455112851590)) (lf 62127843418185) (lf 17114816747)) (node (node (lf 11476770955) (lf 1826976) (lf 11476770955) (lf 11476770955)) (node (lf 4362477609) (lf 1099005860212703312) (lf 4362477609) (lf 4362477609)) (lf 15101272265) (lf 3309873)) (node (node (lf 87970662170760) (lf 81373255860236) (lf 87970662170760) (lf 87970662170760)) (lf 11585104751532957843482) (lf 16443580645) (lf 3383707)) (node (node (lf 7969822186296669536392) (lf 129752305074196) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 57729259986953) (lf 13503521126143666995278) (lf 109961363914776))) (node (node (node (lf 1006706695) (lf 1736788) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999397) (lf 1062947375842476080) (lf 57728185999397) (lf 57728185999397)) (lf 1744981) (lf 17114603713)) (node (node (lf 79174300680324) (lf 1728560) (lf 79174300680324) (lf 79174300680324)) (lf 102266662445202) (lf 1826971) (lf 3195205)) (node (node (lf 5704687637) (lf 1062926485121531916) (lf 5704687637) (lf 5704687637)) (lf 69823216705567) (lf 16577847527) (lf 8264898028930557345808)) (node (node (lf 156136825372684) (lf 11409817642) (lf 156136825372684) (lf 156136825372684)) (lf 1663051) (lf 62129856946281) (lf 98966650126366))) (node (node (node (lf 40134926016521) (lf 8855355999663247949896) (lf 40134926016521) (lf 40134926016521)) (node (lf 1044928033423917192) (lf 1099005860212703280) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 778263) (lf 3293449)) (node (node (lf 10671497359) (lf 16376389748) (lf 10671497359) (lf 10671497359)) (lf 101716973740197) (lf 794719) (lf 3359067)) (node (node (lf 2080579607) (lf 87970460073998) (lf 2080579607) (lf 2080579607)) (lf 175926223028272) (lf 128108474212521) (lf 7527172381168909221904)) (node (node (lf 123705863954585) (lf 1062977066146562152) (lf 123705863954585) (lf 123705863954585)) (lf 130305886871693) (lf 132507124990184) (lf 139648580960286))) (node (node (node (lf 110511187370117) (lf 122606285029384) (lf 110511187370117) (lf 110511187370117)) (node (lf 7315169293) (lf 9003074058645175894072) (lf 7315169293) (lf 7315169293)) (lf 2023575) (lf 3440925)) (node (node (lf 44533509398543) (lf 6789149491433807593480) (lf 44533509398543) (lf 44533509398543)) (lf 35737953542169) (lf 1013431976714764448) (lf 3285391)) (node (node (lf 10330573028832560988168) (lf 6789167512429386874900) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 117111747289221) (lf 16846250155) (lf 7600770210677578252312)) (node (node (lf 99517145063557) (lf 9002812838871671652388) (lf 99517145063557) (lf 99517145063557)) (lf 1071978770998051014) (lf 1103514964915290292) (lf 9371846801737359360040))))) (node (node (node (node (node (lf 1161938600137375748) (lf 105565196386356) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 125355601207428) (lf 107763145932836) (lf 125355601207428) (lf 125355601207428)) (lf 44535523156041) (lf 17114783975)) (node (node (lf 110512261243017) (lf 1044957718224109576) (lf 110512261243017) (lf 110512261243017)) (node (lf 12819193999) (lf 127556503011396) (lf 12819193999) (lf 12819193999)) (lf 729173) (lf 3490079)) (node (node (lf 10035244958226898321416) (lf 101164197019656) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 3825541145) (lf 1990885) (lf 3482023)) (node (node (lf 88520954912905) (lf 9932505108) (lf 88520954912905) (lf 88520954912905)) (lf 1630279) (lf 132507057873101) (lf 7379454317788934766616))) (node (node (node (lf 9463472261) (lf 113262180548666) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241189) (lf 9002812842170206535722) (lf 57727112241189) (lf 57727112241189)) (lf 62128917192777) (lf 2089087)) (node (node (lf 11476885643) (lf 122606552743972) (lf 11476885643) (lf 11476885643)) (lf 7583703057) (lf 761883) (lf 3391803)) (node (node (lf 12013707411) (lf 10738565132) (lf 12013707411) (lf 12013707411)) (lf 138001528610987) (lf 15906676901) (lf 6198790635077291409424)) (node (node (lf 483355) (lf 747687708834709540) (lf 483355) (lf 483355)) (lf 99135754527527676485877828) (lf 140203907735783) (lf 123155503644696))) (node (node (node (lf 11208302727) (lf 112162668904506) (lf 11208302727) (lf 11208302727)) (node (lf 57728185999369) (lf 1062950674377408560) (lf 57728185999369) (lf 57728185999369)) (lf 134705007239381) (lf 16107962560)) (node (node (lf 43432789811215) (lf 127558314950704) (lf 43432789811215) (lf 43432789811215)) (lf 1482805) (lf 9224371956932425629850) (lf 3457353)) (node (node (lf 99516071190661) (lf 9002839847275296391180) (lf 99516071190661) (lf 99516071190661)) (lf 12953575583) (lf 1908841) (lf 7527082309176361648144)) (node (node (lf 10551960982613777399822) (lf 130852622024752) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 13758980235) (lf 62129856716849) (lf 113260301500446))) (node (node (node (lf 79791760605869320014209030) (lf 131954818023496) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772115115) (lf 129754318340146) (lf 15772115115) (lf 15772115115)) (lf 1777875) (lf 3408145)) (node (node (lf 10671480967) (lf 720654014831771656) (lf 10671480967) (lf 10671480967)) (lf 134702322573461) (lf 1827023) (lf 3440993)) (node (node (lf 10671562903) (lf 78070694674446) (lf 10671562903) (lf 10671562903)) (lf 12953526433) (lf 1049465172316979368) (lf 8265060158517142978576)) (node (node (lf 123705863905425) (lf 91270471270436) (lf 123705863905425) (lf 123705863905425)) (lf 1062970472097464516) (lf 9224480056519836713138) (lf 109962437656616)))) (node (node (node (node (lf 1138823) (lf 102266661453876) (lf 1138823) (lf 1138823)) (node (lf 161630893957126) (lf 134151425392676) (lf 161630893957126) (lf 161630893957126)) (lf 53331750412361) (lf 1693418338862825560)) (node (node (lf 7379454317793297612932) (lf 116009215361044) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 16040583335) (lf 15972810832) (lf 16040583335) (lf 16040583335)) (lf 6510288921) (lf 3211559)) (node (node (lf 79724190736521) (lf 127552476479496) (lf 79724190736521) (lf 79724190736521)) (lf 101716973658265) (lf 133056612319460) (lf 3424633)) (node (node (lf 119307280490633) (lf 6789203541226405904404) (lf 119307280490633) (lf 119307280490633)) (lf 13490512007) (lf 131957302051020) (lf 9371756720948718764056))) (node (node (node (lf 10000375941) (lf 123158187999296) (lf 10000375941) (lf 10000375941)) (node (lf 31338833174537) (lf 107763548586026) (lf 31338833174537) (lf 31338833174537)) (lf 101553901350691461298487312) (lf 14093884494345342271550)) (node (node (lf 1140957195) (lf 1044957720103157796) (lf 1140957195) (lf 1140957195)) (lf 11216124835161333628944) (lf 1007643) (lf 3375425)) (node (node (lf 1677893651) (lf 747674507178983436) (lf 1677893651) (lf 1677893651)) (lf 1126004372998078634) (lf 7449944167) (lf 6641539514444890226704)) (node (node (lf 12550660251) (lf 882795697656070180) (lf 12550660251) (lf 12550660251)) (lf 99135754527527676485861384) (lf 16175194319) (lf 7379454321087469649950))) (node (node (node (lf 13355835527) (lf 109964048269376) (lf 13355835527) (lf 13355835527)) (node (lf 128105521160359) (lf 655408) (lf 128105521160359) (lf 128105521160359)) (lf 8117540287063797563540) (lf 3318163)) (node (node (lf 9961593089371192508422) (lf 14966882372) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 29140480991253) (lf 794717) (lf 3457359)) (node (node (lf 810731505810817156) (lf 127552744914956) (lf 810731505810817156) (lf 810731505810817156)) (lf 17114325179) (lf 7047028777) (lf 112159850332176)) (node (node (lf 8191075032088930599054) (lf 12751994942) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 59928820162629) (lf 62129454063665) (lf 102265185058846))) (node (node (node (lf 110510650499207) (lf 8855446073854818779212) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315267627) (lf 12348686392) (lf 7315267627) (lf 7315267627)) (lf 1777815) (lf 3375385)) (node (node (lf 7600770206283894702214) (lf 10738532360) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 134702322458773) (lf 12986944728738600517712) (lf 3539297)) (node (node (lf 711652314142883974) (lf 738678309751390228) (lf 711652314142883974) (lf 711652314142883974)) (lf 11953940561512800755716) (lf 16040960235) (lf 8855364976076177129488)) (node (node (lf 1008894837821472912) (lf 11006246948) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8707854107422429315212) (lf 7852433461) (lf 1376296)))) (node (node (node (node (lf 872488965) (lf 109963242962996) (lf 872488965) (lf 872488965)) (node (lf 15503532199) (lf 1044926379994775590) (lf 15503532199) (lf 15503532199)) (lf 53331750412305) (lf 1693417238545760312)) (node (node (lf 2885804043) (lf 122606687879206) (lf 2885804043) (lf 2885804043)) (node (lf 130853293572238) (lf 134156257230956) (lf 130853293572238) (lf 130853293572238)) (lf 15101272277) (lf 3506477)) (node (node (lf 720655664502898824) (lf 666609713886167052) (lf 720655664502898824) (lf 720655664502898824)) (lf 101716906541208) (lf 7315693637) (lf 3219847)) (node (node (lf 6789122479188201341064) (lf 101165002326036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1035941177416278150) (lf 69826572574799) (lf 7527109335172172431384))) (node (node (node (lf 13221666949) (lf 1638472) (lf 13221666949) (lf 13221666949)) (node (lf 26940786647049) (lf 134151828045866) (lf 26940786647049) (lf 26940786647049)) (lf 1745107) (lf 9408965512754617893054)) (node (node (lf 630797) (lf 14161362986) (lf 630797) (lf 630797)) (lf 133603213615283) (lf 2056413) (lf 3522881)) (node (node (lf 5704458261) (lf 801717702841729036) (lf 5704458261) (lf 5704458261)) (lf 35738356244511) (lf 16577798375) (lf 6862945479326081286160)) (node (node (lf 156132396138508) (lf 11141382182) (lf 156132396138508) (lf 156132396138508)) (lf 1044945627757707400) (lf 17114718415) (lf 7379508364282998194206))) (node (node (node (lf 1122313) (lf 123158187999296) (lf 1122313) (lf 1122313)) (node (lf 128104447385737) (lf 16375513136) (lf 128104447385737) (lf 128104447385737)) (lf 974937) (lf 3178761)) (node (node (lf 9731956875) (lf 15839518828) (lf 9731956875) (lf 9731956875)) (lf 64325255864357) (lf 15101305045) (lf 3539285)) (node (node (lf 954862087250813060) (lf 1062926485121794060) (lf 954862087250813060) (lf 954862087250813060)) (lf 1581121) (lf 128108608430249) (lf 139647641436176)) (node (node (lf 8191210140077751713934) (lf 15839002732) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 100344827939109294114947084) (lf 16175194349) (lf 116558836432926))) (node (node (node (lf 84122371432581) (lf 131955623329876) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288637453) (lf 1044936275599687736) (lf 3288637453) (lf 3288637453)) (lf 1826967) (lf 3522841)) (node (node (lf 44531361898509) (lf 90169080578056) (lf 44531361898509) (lf 44531361898509)) (lf 1098977826827436180) (lf 1585320401457315920) (lf 3309929)) (node (node (lf 10330428896601853558792) (lf 90169885884436) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 112713432342661) (lf 16846282987) (lf 6641539518842936737816)) (node (node (lf 1351717) (lf 1071946878650023972) (lf 1351717) (lf 1351717)) (lf 100948774286038799349235726) (lf 134706416615604) (lf 8265042157312772997160)))) (node (node (node (node (lf 1409392645) (lf 131953475846196) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 129753513033766) (lf 1384489) (lf 1384489)) (lf 44535388905489) (lf 17114816699)) (node (node (lf 13624254603) (lf 116011631378500) (lf 13624254603) (lf 13624254603)) (node (lf 3288670225) (lf 1099008059235991632) (lf 3288670225) (lf 3288670225)) (lf 15101272217) (lf 3162419)) (node (node (lf 87970662154376) (lf 9002677717688710758412) (lf 87970662154376) (lf 87970662154376)) (lf 105015911276715) (lf 15638241477) (lf 3408255)) (node (node (lf 7969822190145161576584) (lf 134150351650836) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 57729796874309) (lf 13503584177088541573198) (lf 112160387203096))) (node (node (node (lf 2617319431) (lf 1835104) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 1098976173398310960) (lf 57727112224777) (lf 57727112224777)) (lf 64327135043605) (lf 16175079617)) (node (node (lf 112159850864778) (lf 1826864) (lf 112159850864778) (lf 112159850864778)) (lf 133053390684339) (lf 1728667) (lf 3293509)) (node (node (lf 83418980840614172431630340) (lf 6789203536828359393292) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 1432213955031851066) (lf 16040911015) (lf 92368640737296)) (node (node (lf 156136825323532) (lf 1310768) (lf 156136825323532) (lf 156136825323532)) (lf 5302231115) (lf 62129856946257) (lf 9371756724247253647390))) (node (node (node (lf 40134926082057) (lf 8265069196502723313736) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962468488) (lf 1099008059235991600) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 974919) (lf 3326217)) (node (node (lf 13892722831) (lf 6124949611188743929864) (lf 13892722831) (lf 13892722831)) (lf 101716973740181) (lf 778319) (lf 3391835)) (node (node (lf 1677910023) (lf 10738581518) (lf 1677910023) (lf 1677910023)) (lf 1441187619047669808) (lf 132506789159081) (lf 7600959357463881646096)) (node (node (lf 106113677910161) (lf 1071984265401319528) (lf 106113677910161) (lf 106113677910161)) (lf 130306960629957) (lf 16577896691) (lf 98967321215016))) (node (node (node (lf 110512261111941) (lf 1004392885984198664) (lf 110512261111941) (lf 110512261111941)) (node (lf 1351139264657915916) (lf 127556100358206) (lf 1351139264657915916) (lf 1351139264657915916)) (lf 9076798002143725928598) (lf 3490077)) (node (node (lf 26939175837705) (lf 8560036922513145774088) (lf 26939175837705) (lf 26939175837705)) (lf 4362543157) (lf 876647) (lf 3342703)) (node (node (lf 10330573028832560971784) (lf 93468420816916) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 954875284611965060) (lf 15772246187) (lf 8855148807692109463576)) (node (node (lf 125906229469349) (lf 101166076067876) (lf 125906229469349) (lf 125906229469349)) (lf 999912930287337614) (lf 134705476960436) (lf 8265069178910537269288))))) (node (node (node (node (node (lf 1106053) (lf 123157382692916) (lf 1106053) (lf 1106053)) (node (lf 1026919682362613892) (lf 11006509092) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 53331750412365) (lf 139654554599654)) (node (node (lf 6198790635083801870468) (lf 14161117196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040583339) (lf 129755526299716) (lf 16040583339) (lf 16040583339)) (lf 5973385241) (lf 3522847)) (node (node (lf 10035389073414974177288) (lf 8560117987306438590472) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 11511056563710483300376) (lf 1925351) (lf 3252619)) (node (node (lf 101715631349909) (lf 1044916484390125588) (lf 101715631349909) (lf 101715631349909)) (lf 5302198343) (lf 132507057823949) (lf 8264898033328603856920))) (node (node (node (lf 10000343173) (lf 123157785346106) (lf 10000343173) (lf 10000343173)) (node (lf 31339370061863) (lf 101166478721066) (lf 31339370061863) (lf 31339370061863)) (lf 53331750363153) (lf 14093884496544902529118)) (node (node (lf 13624500363) (lf 1004403882979688484) (lf 13624500363) (lf 13624500363)) (lf 35737416572945) (lf 679963) (lf 3244351)) (node (node (lf 12013756563) (lf 87970326118412) (lf 12013756563) (lf 12013756563)) (lf 102816351084699) (lf 16443547845) (lf 7526956208386795044880)) (node (node (lf 3959676955) (lf 765702107344224292) (lf 3959676955) (lf 3959676955)) (lf 99135164195684672269221896) (lf 132507192058063) (lf 131951596797976))) (node (node (node (lf 13355786375) (lf 116560715481146) (lf 13355786375) (lf 13355786375)) (node (lf 101716168335525) (lf 1098979471933243440) (lf 101716168335525) (lf 101716168335525)) (lf 134705007206549) (lf 3162371)) (node (node (lf 43432789794827) (lf 101160640446520) (lf 43432789794827) (lf 43432789794827)) (lf 31339638579237) (lf 1810525) (lf 3391821)) (node (node (lf 117108257235077) (lf 104463000387596) (lf 117108257235077) (lf 117108257235077)) (lf 17114341567) (lf 7584161865) (lf 98965710602256)) (node (node (lf 10551960982613777367054) (lf 11946688562) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 13893197963) (lf 62129722695761) (lf 123155906297886))) (node (node (node (lf 79791760605869320014209028) (lf 139651399532616) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 128655344099466) (lf 134152364916786) (lf 128655344099466) (lf 128655344099466)) (lf 1827033) (lf 3522833)) (node (node (lf 113810124955783) (lf 78074452492296) (lf 113810124955783) (lf 113810124955783)) (lf 101716973625493) (lf 2089183) (lf 3473761)) (node (node (lf 10268893319) (lf 1062927584633159694) (lf 10268893319) (lf 10268893319)) (lf 106115624272032) (lf 1080992019110232232) (lf 8855355968876922372112)) (node (node (lf 123708011454617) (lf 8560036937906308562980) (lf 123708011454617) (lf 123708011454617)) (lf 990904631520952460) (lf 2007157) (lf 113260972589096)))) (node (node (node (node (lf 1204359) (lf 105565196386356) (lf 1204359) (lf 1204359)) (node (lf 161635054714919) (lf 93469628776486) (lf 161635054714919) (lf 161635054714919)) (lf 62127843434569) (lf 1693418338862825528)) (node (node (lf 7379454317793767399558) (lf 14161182740) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040386703) (lf 129757942218856) (lf 16040386703) (lf 16040386703)) (lf 729161) (lf 3227943)) (node (node (lf 88520417992845) (lf 129751499767816) (lf 88520417992845) (lf 88520417992845)) (lf 106115288604825) (lf 7852597349) (lf 3449251)) (node (node (lf 101715631349897) (lf 97866467393556) (lf 101715631349897) (lf 101715631349897)) (lf 15503843527) (lf 130307833233612) (lf 102264782405656))) (node (node (node (lf 11074117765) (lf 1572928) (lf 11074117765) (lf 11074117765)) (node (lf 57728185999399) (lf 11409162282) (lf 57728185999399) (lf 57728185999399)) (lf 101553901350691461298454544) (lf 17114816759)) (node (node (lf 1140957189) (lf 122606686961702) (lf 1140957189) (lf 1140957189)) (lf 1378133375302656018) (lf 104576584825608356753915930) (lf 3408193)) (node (node (lf 5704425491) (lf 91268860657676) (lf 5704425491) (lf 5704425491)) (lf 1126004372998078618) (lf 7047274535) (lf 86871082516496)) (node (node (lf 12550627475) (lf 1044925284241702948) (lf 12550627475) (lf 12550627475)) (lf 110514274869385) (lf 17114718443) (lf 8855193846986918133790))) (node (node (node (lf 11208417415) (lf 112163071557696) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402121) (lf 15570108464) (lf 128104447402121) (lf 128104447402121)) (lf 9003002018649834406036) (lf 3326211)) (node (node (lf 9961593097067841052682) (lf 1826896) (lf 9961593097067841052682) (lf 9961593097067841052682)) (lf 64324987412517) (lf 6241820749) (lf 3342673)) (node (node (lf 954846693886673028) (lf 129751768203276) (lf 954846693886673028) (lf 954846693886673028)) (lf 140200551866527) (lf 108807456308923179341512744) (lf 116557896908816)) (node (node (lf 8191210140627843104918) (lf 13154648132) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 59928820162573) (lf 13577312605488242360368) (lf 9371783745845017919518))) (node (node (node (lf 92919001325703) (lf 131955086458956) (lf 92919001325703) (lf 92919001325703)) (node (lf 2885984269) (lf 127555697705016) (lf 2885984269) (lf 2885984269)) (lf 1728663) (lf 3408153)) (node (node (lf 1187857) (lf 1044923083607834632) (lf 1187857) (lf 1187857)) (lf 828761849185206420) (lf 12986944728738600517712) (lf 3342691)) (node (node (lf 1253401) (lf 10738630676) (lf 1253401) (lf 1253401)) (lf 11953940565910847266820) (lf 16846266603) (lf 8855446040869469945872)) (node (node (lf 1008911880453079192) (lf 882795691481890852) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 1062970472097415308) (lf 134706483601589) (lf 139649252048936)))) (node (node (node (node (lf 1409359877) (lf 112162266251316) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774343) (lf 1062940778772693030) (lf 127004935774343) (lf 127004935774343)) (lf 62127843434513) (lf 8523833403)) (node (node (lf 9597722763) (lf 14966587440) (lf 9597722763) (lf 9597722763)) (node (lf 130854635782286) (lf 1062957271447371844) (lf 130854635782286) (lf 130854635782286)) (lf 14564368585) (lf 3178801)) (node (node (lf 79724123619464) (lf 6567707499954620760076) (lf 79724123619464) (lf 79724123619464)) (lf 1531963) (lf 6778560549) (lf 3416479)) (node (node (lf 7969714099905612644488) (lf 8707691946493453205524) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1646665) (lf 69826438324303) (lf 102264782405656))) (node (node (node (lf 13221798021) (lf 1671244) (lf 13221798021) (lf 13221798021)) (node (lf 57727649128485) (lf 828760191729549360) (lf 57727649128485) (lf 57727649128485)) (lf 1990867) (lf 17114734817)) (node (node (lf 112709673787531) (lf 14966669354) (lf 112709673787531) (lf 112709673787531)) (lf 133602810945683) (lf 1810587) (lf 3547567)) (node (node (lf 46732801155093) (lf 9395634188) (lf 46732801155093) (lf 46732801155093)) (lf 69823350956091) (lf 15638257863) (lf 7379454313390888255504)) (node (node (lf 1279072873453092876) (lf 1071947981517602854) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 1044953874296258696) (lf 9372026984762366017742) (lf 7600869293167915466782))) (node (node (node (lf 22541666230281) (lf 7600977402648716738632) (lf 22541666230281) (lf 22541666230281)) (node (lf 828755251310133384) (lf 1062957271447273520) (lf 828755251310133384) (lf 828755251310133384)) (lf 729111) (lf 3211529)) (node (node (lf 87420906365063) (lf 15973736558) (lf 87420906365063) (lf 87420906365063)) (lf 64325255864341) (lf 15101305037) (lf 3359063)) (node (node (lf 1237015) (lf 8707908114877520871436) (lf 1237015) (lf 1237015)) (lf 35738356228145) (lf 132506789388489) (lf 8264979093723850162192)) (node (node (lf 88521357598865) (lf 15973220462) (lf 88521357598865) (lf 88521357598865)) (lf 130305886871749) (lf 16175194345) (lf 123155906297886))) (node (node (node (lf 92918464454789) (lf 139653010145376) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315267621) (lf 1062950674377605176) (lf 7315267621) (lf 7315267621)) (lf 2023623) (lf 3375389)) (node (node (lf 26939175854089) (lf 8560027915313891016712) (lf 26939175854089) (lf 26939175854089)) (lf 1098979476296204436) (lf 15101304993) (lf 3342697)) (node (node (lf 10330573011789929414664) (lf 9002749779680795328532) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 117111478853765) (lf 16040943819) (lf 7379409281792660979736)) (node (node (lf 3557105701) (lf 6789203550022498926628) (lf 3557105701) (lf 3557105701)) (lf 100949364644900102929465358) (lf 134706416484532) (lf 8855337967672552390696)))) (node (node (node (node (lf 4630618117) (lf 105565599039546) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663461) (lf 8707908129171172032550) (lf 26940786663461) (lf 26940786663461)) (lf 62128917192781) (lf 16846315707)) (node (node (lf 10403045515) (lf 127558315409512) (lf 10403045515) (lf 10403045515)) (node (lf 7583703081) (lf 9003074085033454960744) (lf 7583703081) (lf 7583703081)) (lf 14564270233) (lf 3309875)) (node (node (lf 3422724115) (lf 738678309214519308) (lf 3422724115) (lf 3422724115)) (lf 105015911276699) (lf 15638241445) (lf 3473791)) (node (node (lf 7969822190145161560200) (lf 8560172037099036901396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 44535120437257) (lf 13503584177088541540430) (lf 113259898847256))) (node (node (node (lf 2617368583) (lf 139653010145376) (lf 2617368583) (lf 2617368583)) (node (lf 31339370061833) (lf 12348489776) (lf 31339370061833) (lf 31339370061833)) (lf 102762974726248130400632900) (lf 17047617760)) (node (node (lf 112159649513604) (lf 122608700391472) (lf 112159649513604) (lf 112159649513604)) (lf 133052988022930) (lf 2056395) (lf 3342661)) (node (node (lf 99516071190675) (lf 97865930522636) (lf 99516071190675) (lf 99516071190675)) (lf 12953575611) (lf 16577781927) (lf 9371702673355143708688)) (node (node (lf 1302559) (lf 10738073648) (lf 1302559) (lf 1302559)) (lf 5302214667) (lf 62129856946225) (lf 102265185058846))) (node (node (node (lf 79790579942186610048679940) (lf 8855365006862502707272) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1044936279962452104) (lf 101167015591986) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 581655) (lf 3162383)) (node (node (lf 10671480971) (lf 630578717843881992) (lf 10671480971) (lf 10671480971)) (lf 134702591025331) (lf 1040479) (lf 3318163)) (node (node (lf 2080563219) (lf 87970460336142) (lf 2080563219) (lf 2080563219)) (lf 175926222979120) (lf 1080992019110461640) (lf 8265042144118633463824)) (node (node (lf 123705863954577) (lf 1071986464424575084) (lf 123705863954577) (lf 123705863954577)) (lf 121509793800333) (lf 16846332147) (lf 7379508369780556333096))) (node (node (node (lf 92919001391241) (lf 1004393985495842824) (lf 92919001391241) (lf 92919001391241)) (node (lf 12819194023) (lf 129755123646526) (lf 12819194023) (lf 12819194023)) (lf 1777753) (lf 3522845)) (node (node (lf 44531361882121) (lf 828737101985349640) (lf 44531361882121) (lf 44531361882121)) (lf 3825639449) (lf 1594336947366314084) (lf 3375473)) (node (node (lf 88520954929301) (lf 9002776801278559600660) (lf 88520954929301) (lf 88520954929301)) (lf 1026932878649892996) (lf 9224444023324234301610) (lf 86871619387416)) (node (node (lf 125906229436549) (lf 8560118002699601379364) (lf 125906229436549) (lf 125906229436549)) (lf 1071978770998050958) (lf 2023543) (lf 123156577386536))))))
set_option maxRecDepth 524288 in
private def p19138 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x12dc1a881ce9793042411f8106956f13a455b4bc78172004a55bc0eb156d11062188440978b05940eb84e90666036c0e94ba7974e0d7a5e1c05b02152e262708b888d0313841ae86ad0d621c6c38786810e1a070c5e0c4610c252efe59586ae977b0e1c1d54bbb827606e25dcc2f1175a0bca2d2c13b0b491a1e26681a309c21a1a5dbc15b02f12ed619c83589767020408d4bb18156045a5d7c05702f519e637187170cf206ea5d6c03304092eae24f8081023a046c04b80bf006200b41d98479032d199e35b86668d971c6c365417d804a02ea0bac17d08ae05d258fc4e303b62c7a5d4c4ad094606e25d3c179174b2d843584ba38862121409d85ed09a2110a225c43508952c7621a8b1c968700c405d470589b62de45a18aae8e071c143814ba1825606840dc4b7d890e2df2342ca15048a1a125cfc6e90dd61acc1af42a7854e0d7a59cc13503712c962708b24889f10d42274b23866a056c1ac8b2316712e76336817897370cec0cfc4df033d19ce249867297331c2c3084b3d89be2cf25cbc14b0286004a5b6c1a516d92e561e084c4972716ac3224b2989162a9c2f68b288ce705e43398610972304ec26885ed0b49067e0cf81c2971f12d425b832e971b036408d4b8b8c020cdc59e4b8983862c8c1ae4b2196420d6a5c3c12b03712e160408aca8e171b443854b8380ea01a400946a58e2e1a925c0c3870daf1c6c36b84628e3f180c302850c8d6b1adc35a46cd8e3e1c143664b7f85560d7a5bec13502f12dee185819496f3122c26684f0889f05242274b77891e2dd62a3861289db122421284ec96e710dc2624b719546004a5b7c45d07552db609981b896d7147c1014aad89d22ab25b4c489084e13ba239c47308f62ab61a08aac96cf133459f41f381b607ca597c6ad0d661c6c37586810dd22cbc0e14b13886a2c4a343cb3f02b61bb40e186b70d0d2d9626b84fa96c713342468b3f02f21b945b0c70f0ce12d7e35686b30e361bac34086e9038612942784b25964a070a590cb210e312d76274834b15592c7e1a58b1e8c37186c30c850c96b700b40a68b59802202fa5abc4370c3217925aac4e70c3a0d3c31a4b53886a13642274b51886a113a225c37108952d3e28c8588969b10d42254b4b8dd61ba25a4c1a5037119be0dc866d965619ba048c66d02f1023e047800701212d1e340871b0d5a0d6a581c5330a322c0a597c45709e116be2d785b10a1916962188b2e8b4316842d2850c9663137c27886e10e361a0438c8b30968b0d645a1c6e90dd61aca5a0c71b0e312cfe24684f0967b18a438c871b0d5a0d6259dc389076d2ce62708335034e070a59bc6e3154d1b4e38786d2966b10c4240844316672b245534b31838611843144b2f88861b4c387867b03712cb656181b896571c5c33c4b298c222c9e37486eb0e212c961ac8b238d022c8638d86ac963f0594556459189c6164258ec4d906e21132345c0610a831a2c38986548a7f150429f847c960315045804b1b805a02fa339c7110dd619ca58cc09b01752c5e2b980c18136099a052c0a5098902f605e800901812c5629385f48583049417282c09627135422743d9898a2a8c1ec80be8d7b1b7c35e4b11817e2c3e1ed83e309892c360928b0b805a0532584c38d00252c1e24b847c960b14642b04b038ba6158a580c05104352bfe2b6858895fb06c40d7801295f70cfc19546478c8e001257cc1af065d2bde292858895e72bcc1564af587c20e0a34ec3dd07ae131233ac7130d39194e0bd86530ce90136026847c8ddf00bc100468f8e261a2a103c0370a56081a328c5330ac1192e325868e89ff13fc32886ee8ae315bc2b884c495e71a2c389869695e317842fa4aef8bc214a41048aed80160afa157c11f055d1a8634e87130d4119ae01b852b06fd193601b852b070104f609e864d0cd50fbe2b9858a87d30fbc25983e895d7127c1db42c18bc20b02574c0370a560812573c57d014e099a2c8c4d5092a13ea2c6c58d0a061642572c71b0d012b8e299855e95bf14742af4add8bc20b8c2fc475d8eba2b7c56e841b080a1db23aecae315ba1d84204875c95c72b8c42d840b10bd2b8e211841710ad1e0e18083030f052b86182879095bf10a420e841110d52b763b18767081e1d6a56dc03d07712b6605384c495af178428d85f28147028c2624ad58c02184c3e9c35d0e1a1c3c35845698ad21eb42a487d28d8b1c1436247af89c6126c27d45698a9a151c3d745678ad214042b348f78456087c47b4abb89c62aea53cc4e5156d291652285cd0b9629e2522ca430b8e2912569c5770b6d1886310861f0a192b4655981d5159f06ac00943b98a5e08421dac3b908d20ed22bbc5770aea1312566c49f03352b2e24f819c95931b8c368c7170da12b1e369870f0cf52b1626681b709de2b0e33c87170dc52b061e38402957f0c340a4819a88b7118422d8628957b13941c48abb87820ff255cc4e3156f0e242004ab58712138c1fe472187820f92342c8f911fe08bc481466d8d021c6c336432d89c2069c30b81c5033f18a434286eb0e4106560cf846d03290cae19684c306552ace0b481a903a92ac628d855e955f0bf41ac4aad835a073a555c425083e0db22dec5c10b7a2a3a554c197033201fc1884aa789b6120426484f0954b132c26d8421091a13b2551c099013a1312550c125057d) (ReplayFast.packedGroup 6 0x3252657c9c712de0b344d54ca7835205a40e74bef89922fba5b2c1a916c902b605780ac992f325c187830906ca329c2fb87a313b132b62a780610deb196c37a4cab8dc6035a5cec133099a2e745b64b91890a2e42654c1af057d329e099896e994b04d44b74ca38bc60afa5f6c16b17d9328606d81d0993f0d1464ec0db03a52e061a281d289bb13745c04c9b8166134c0dd4c998612202264bc30f0612054264ac55d0769324e3008842991f323c64a8c931441325613482751265324e1378936991f27b464789e8992309a413b8a3284e309c45284c8f84d624aa646c033191714a41044c898bda201a3d0c48b0f4102460ad809117ad321e25184f08f43121424987a08a6b14dc29a847c98f331e44ec4c7198e213ba642c5250411320e1b58440990317b43a34c7f8c2231f659384ee98f7124c36d8b610c2611840bc4c79938e0b3c4d547a38bda1e8a63bc42b09e51ba626686e898cb133463286f698eb04cc3894c73834a06ea638c7190dc12b265648ba2966f0c1402b817482ab2cac59b415182aa002c0a846fd884202cc37e4c6f826a1c4a636c4d118ca2a9a635c13305fe1c4a056c0b3015a0db435f800498d300bc05d4c678ae62bda596c13509a22cb2561cac301ad31963718b2b0dd12cb659680d698c717842fc4baf860a2eba630c4c909dd317e23d81d498bb149462dc02f04113166300861098af01cc03e80128ab715542ad850c98ab084c12b43738ab60dcc1d84c538c3a0cba255c5790a190fde06284ab07ed070606281c081c306ac07081cc98a30e5423e4c4f8e161832626c67715ca1b2c1fac3f503812aee1c880e91575312e28485f4989315741db4c47958613c2622c5df0be9310e04b80ba9883187431a4c3f88ee0eda61ec38907f52b1626c8b53089a179c1b48ac498771b6c3618ac4987311ac23d819686fb00c41be4c3788f6066261ac4c107d52fbe5f784429867075406fc0df01ca004a5f9c3c117e530c603f8194985f01fc0ce4c2d88d211e40cd43838a560e0a615c2ef15ae0bda1fac45f07e912ae25581c09853011412c4c2786d2179c5a64c258666070a5cccb990885189e2c9862686ff00c41bf46cd87e61b343134c0b86d204ac22643ad8922179c2298369075a302c1d34c1f8c02307a611c00f029930862308610983f1654313402b805600941f44b4387ca025c5a143d389560f4a60ec02d0175306e2548626983312b43144c1784c60cc260ac6010c4d304e0d681d49823009c0444c0f80220532606c5090be5302e22f860b02f530260068088980f185c602c6010c51300e1c483fc98030f141f34bff8e2e02225fec46d03a92fee290858897f3025c05f4bf781ba046a5fac15b034607025f9c5ad07fd2fc626684f103461b8457281c097df1b4437184f096d313242f68b6897d32fa431a4bed82d2004a5f5c4c108052fa62c983f89783149c1bf45fd87820fea2fbc5fd0a0a17da5bcc4ab07e92da62778ac908852d960b4812896c70ccc0ea4b5f88a619ac17b4b3596c21b6c2498bc116f91c1e08880770e0d2cbe04d80be958b2b143064abf8a8e0eb247bc6db11ee2afc1b485e708a52b862bc826695b700dc295820895a32c9c27a4ac588ba0e9255fc5470c2923de36186db0a8e0e9422e86128e3700d41bf4717804e00ac226471589322d922d2c4d10b491c4e26d8b628e1f136c5af470d89b62cba383c4e915a11bf626d8ac48df7132459a432d86760cb237cc4db16d11bde26d8b788dd70c0457046df845223da36ec23115b5138624c8abe838b13840e244f589b613d21fac4dd07e9110e2188442887f10c421f44f389b613ca314c4df0c51070627081c0838f13840e3462b89be18aa313c4df0c4d0fe626e83f887e713741f943f789ba0fda33ec6eb0cf9192638386488cb31c1c32c46bb8e2a1aea231c70f08c51b6e387870c8c9f1c5c32741218e2e0482363c7170d8d12be38d84ae8d571aac37e46d98d561bda367c6ab0d9d1afe35586be8cb71b7c32d46a98df61aa2351c6fb0d45191e38986468cd31c4c37c465f8e26197a257c6db095d193e36e84ae88c71b6423141218cd20482002c64f0009192632480049737185c0d38b9a89db136c2764be78a3617d20e1c4e103852f9624684ef89b613ba225c49709b2112a316c4df0c592b762948adc95df0b8c5774ac189ca2b022f2c4370bc904a621c812889f7138c27d4453886a114a226c4350899114621a845087fb13941fe43ff89ca0ffa1fdc4e507f51006272840088071394201463589ce18d20e9c4e903a5073627481cc839f13a40e741d189d207425f1c49b167d2d5e3018b56956713a45594be181ba2aea0eac4e903a92f7e1e083ea8ca7194c3764bdd804a021a5e8c5090ac12d9e16b82d913f92d960cc819d02822e0a59fc4e316c91b2637586c88dd3068c0dc467189b62cfc37486e50dd61c3c388867117a1035e26d8b6681a7034c06b801297a3124c182805d0a9a2f42278c4db09e12f6e1e08bd989ae0f925ebc4e102b6070a5eac4d1026a2d225e9c40d17791a0619a8b2508ae1a02361c70f0d851ade3768b490cff1adc33f4bd1978205ea55bc5ad156d2f3e06d811a9717137c30b8b8a8e331c6c26f87190c512cc65938612833f133430b81a506762cc422b8455033d2f360b284e9096e036c0e64bcb89d2)) (q (ReplayFast.packedGroup 6 0x11ac61b4c6d82ce014a47cca4b14aa10f44c2476b866a23e2045c041004a022a033c34d17263102032c423083e10243b5400180ca0004033460f8c1e115430a4c498b5a30f2601c30d18612ebe17b82ef0bc20b0a560c0e315812da60b38071032d2c1e1a58cb29557037460146cd8c02185c2ca86cc948b074c0e8846d096e13ea4eec0dd0b6a10024bbc4cf190523e619b87ca91e329144ee48db89262eba46bc48b16d1169e42b85a690bf104c42f48d18a3619422e9c57319fd10ce16b8d0484e309a4138412188660482293c5270ba5233e0b28ce6919b026c47c48a582ca2292344c4950d1123161768c8c9187185c19b8c04917f0ad45ab48af827631b2455cb4703890f1e20083ff07220f1a452c1d915590fce21a8b06875f10341c383f2872b11e42368c48808f011c1d78394914729c454a82d51415225e03f85629127125426a8b4c8dbf25c44cc82c712ed088e47882230dbe279c11a88fc91030cec314c62910f711840e14323864613123f5c0810fcb127c1d9422391e2240c4f8822314291af613b8a3e82f30c0c0bc468989aa11322e9c449070115d629985750a1912e62eb863e88e30bdc29082ef0bc217ca127c87f1162026c695824f10f6346443e83671a42347c1418213162e12e425d832f056a0acc2b98d1511b5093e695824f058a174c23887eb0b1a229469588b109ca138c1e583e1119e22fc28b802303f21a2435e8aab06da103c3fe4471849e34ac458887f10f6174c2b9809b08e2119c2ec88c3118a22041f083b10fca22fa440c58f0a422c6c17b45d3916234ac43f85730ba61764467889311a211c423383b10fca23322e9cd2b0fd6220446b85d311a2173446748938a4622ba3f2c39d0fc922063f585c5119d21fe45e88ab116d21f619f8b1690f734641b2889a849f346412788a3110221fa127c24f1a3221f41b2889310f6225a127cd19049e22061b288809a2b12ec25c80251a2a0a5c04d801304ce0acc197424f849e2322697c51b0ac92bd6018852315e9236e12f82570a72084c28680130a3600b417b45a38b52168c28648919122236c21e88cc9a5b0b8419748af87c2163a43dc23510f522064408896910b221445748ab84d222aa695c8d5117a09dc4554d29805e33aa692c51f117300bc10248ad8a3e22b2458c889115609d445e48ad84aa229e0148204913f176c127c24f1a512256030865b0d11162e283858a910b225444282351159225611b8d24910714f410d4881843a224c10f8237112a34a444f487d910621f44528239110121f611f823310f9220e45c88a7046a220a10cc219002522be4528881047a2312418c53904351f063e088310676207a451c8a31172229411088ae914734ac4518233116134ae113821f114d34a629c8d27808a086a692c24310f921fe43f88af1102088c452487f90fe087c114887c90ff21fc11a88a29167349469388a3046e22ca693c22b043e22b2692c8a5118a08944574d2181423482691c0f10076017a690c4e509d20a0412b81111a05347e12c85d30531347610a82589a370ce419b87be9a33139c27186429a1b00f46864d1589ca13a404b8d149a2f1a3c1074d15821a340a689c5c30a5a153a688c03f1a19083601f820c9a1f1a3c10645d38a661394273856d0ba616da686c5310421342e04b80ec877300fc1dc4d09834613340db4c618902318233cc67909e5341e32c86989a07010407648c99a06232445c8237114d34161698a0c9a07340c462823b1149340e119824111593406178844905dd33fe292858e8d7f1afc32e4ca1868a328267ec49d03ca2cfa650c1dd194133ee0f183668b4f169c42d840d10d5215e20f885690bf1024207885890af104c21288568b4f101c20c885e871f169c1c783fa98e3048c04f8012973b122427a4a77899a2d142784a758912109463849df926e27b413d8a5093bb29dc52085c914e927164ef89c50b92277247cc02f017d1f8608782908fbf1f842a387de91e323e411b822b048623c247ccb9d047a089447c4b9d973a23ca67cca31141209a45274cf79412253413a8a4e99eb009c0464cf385ee04941614cf1801200440a74cef800e003c0a74ced844a08ac4f64a039492280c13b8a7e99d714941024ce98cce1bb2673c1d9039d3396059810a99c714a4101474d816a02c43a64315992e0c524fbc26904da09ac4fb8a6118ba24f2670caa3183931f663e8612973b08c44f04b318916152459884f094c72b0c5b649fb891a2e724c9c01102a526365518cc1017525c64c6899313f60b5c4b8499385aa0b4c4c9498d94c6263416c89f699bf149410141bd805a054a0dac1b5094a06f266ec0350025336e1a480d299b3179c2254cd78066114a66ac033006e11325bac37119292b46245842515a22dd2669c583102d05e62498178895312a41f94ccb892a135466485e11542332a668c5e1199f14842fa4cc7892a13545a68cc716a133360d681ec999717d4293844c99932d445a68125198f00d40a64cc5896a12dc19843c7878e004a661c40107fe11e426081d4963b125c58e4cc1805a00c422640d3994e034a65fc2130521034e0698acf994e074c0e8816b159d32f606a80d9002532ee03b806b0025325e64b8c98997312342784c9f83ba327a65bc4bf07c932d61a081ad065d32ce0d681d09963056c6374c958106) (ReplayFast.packedGroup 6 0x30162458c049aff127c0a38038970f2e1c5a84c058d5a1acc5a08b4b18092ea63578b2b17511f3e19c87ce964b068c5924d778bce2c4a686c2291a191b1636286e69a7b0a9c4174ce780aa04ac0ca4c838dc631be59586e881ab035408d4c378a4614845a64bbf82561ba25dbc02d029d1c663368bb68d07148c2c446778a0e1622265c37107cd0d7603b8114854f132c153833906ba30dc33b871915aa20dc0d184d30d061d4c0598b2186b62efc0dd468395aa20dc24e830d0b22300c03f883b02560674242815708f2070c34186d11906110441a836907651c6669e87188cef30dc1ae82a70672132c590867705421d4a33bc1a3093a300c03f812b0236047427d80c30156131c68c8677036d2c8615386011a7a2c8468f47198e322c860ad879295ab127459f48c381e606ea327cb2111850d7649487ed186e0a9c19c860105360d7456a86ad0a9a2d0468c88350c5a193c41c83f1137d30166438c04986f0a9c613c62506aa190a5f3c1af19cd24a618087ec854f0a9c6138d3d10862f9c31b849d186e2cfc49444a1894206ea494c7530162210441b858d017a24a261bc84119fa20dc2c685831385309e1538843184e2f9c0d1849d06be1abc5958687167e20da613cbe70f26056c1af86b116c22df42c8883a97cf18dc151884097272efc343c4d31aed0a9e41e884309161a1c15381a7066a133437b8a770e1a1b84371835b18ca0be41808ae5165604ac3f681c5037630c40798752854f1a1c41482a705f20d543cb8066854f20a43438355054e019a3cbc797186d0a9e2ff86f70dda1ad437286db0916132c3098797186e30e418687ed0a9a20d404082a70ea51a1e2458d3d14ee34f424583550346133437b86e30dca2cac36d87931052056c63786870e26187441d833302562e4c23585ff0c22179c5a98d77106d29de19a8a76973b1b6c2f38c20827b09d44d5411f855e047c09e4b478be20de61bc845295a304ac63d469f93aa249413d89aa827b04f434f4aa985420d6a4e5cb2b109302c40dd437785460d7a01cc3770e2e330466a8038908f2d1c0e144cb9012132c1aa89cb0c8501b61b88497161201b41d944cb89962022422c30301211e5e0958c648e230aac06288aa8b430de444944cb9396132c382883c8997168438885e7066a272c42484cb108a17b44238c65025604cc5a984990f2d1c462d08c27105116864e582fd09961c442f385ed155220f430e8355106e20ec03384d908d617fc3018605169a2b441bc88410b422ca628685850aff0f0c132857e955317b42f388371076112c41a471193960bf42658b29091e20f441b8aa908ee17fc568861110821c442d58b4b173a10342fe8838965335fc30185ff08ee11ac2658d8105fa2ca441b883517ce20ea6c0c9cb107935fe4e58aa89afb17dc25f84b5188a0de429083e497cf112c1b88be7076131fe2458c7e9397272c24e8b3f1af9272e17e83550b2217dc18989cb0bda20ea6bec4cb106d308622b8c208997132c4044d7186062eda265cd71099620f46bdc7051af30cd44144b15889a2c545a84d77816a06ea6b8c5911ae1313606283bd189a06ea554c35500cd132e4048d770996122c27886e3165613ac1aa81a30e0a31940dd8339025604cc05988430f261d4c55480669aef35c42c8883c9aeb134c05982ab03762efc1af4d738a8e123c36d861508ba2dda2d2c4850bda16926b8c83b1ada202424285a5834616926b7c2fd06061e226b6c5ed101134f618187929713175462046818d02115c5c44681866a1a023e9cd3d09891a065c484610fa5133e154854906021a021d2c48f099e0dac21f860b0749309e17e81a7066a309c22b8b24984f0cd40d382fd155e2c9461386b08c9f18045a08d190c9e18b2494c58312511f4e3e986109a7b187456c8331079315f41e44c278db63082589c495162521d643a881c95730bfc40246158db61b0c30a8c2707491c2618184930c020ce43844389871234f2327c0c30b262ae222cc4590c9d35ae2ae85da8abf14642af4d698dba00f43454b93972618d26b3c3930a85343e68786549acb01740bd4c4b8a02312a591c3031645358e4fe8a5f059a265243ac5ed10e9358629f821a8b1714042c54b99890a2e621c1c0370705357e14f89c29abb140c28385608e1318443848ae5168230645eb4d5b80663212679ccf305e1356628185050c452f0624a8b1317821a226abc57304cd20fe12f855b1aa9209e413833b107d355612f82570a722ac26a9c5b90a921f7a6a8c12505ba0afa6a7c125065d35362ef86228beb140c28585f48ce7056c17f86010ce5352e3aa833b0e91021e02080869a9318043f74d478a06142c2f94d4588ce13126a1c5210a46114a1c6c38d076d350629085f29a37180468d4d3f81420a6269ecac1080234ee07480128113022412f4c29906a01643a940899852022269cc33b180d34de184836695b3139c30e8ad906612d7e5a8849716bd34d620c87609a67151412e4d3183fa0bda690c717032d346e0ad8b9a8f9f0cd4415476b9a361dac3e74ad586721c6422b8ad48d03069c3404d1f86722c942568b3c9713069c19a8b888e33180419c835d17121ab425687189a332b945a081c5095a301268ac80f0bda214a682cb050a32162a673c2b302512aa6235847b1551323628185070ac904a60b18128986f))) (q (q (ReplayFast.packedGroup 6 0x2c22254c387081e16542548c14975703ac5f942218442290a5acc60105fa2cf2536c4c107c919ee33d8a6c8e3b052422846cd97c62eaa327c16501b6073222cc6cd08b21c7219bc3370c9d129e0168b59029d118e2538462991733546454c3b860630ea5b4c5e116d1337604283b496fb02045c28dbb032a058c66e466d8cda2df2617c1e3185d37a650c8237142130ee0d184871875379e28485649837338c60d8200989b134c6264de58cb2017a1ecc03107b1378e28e837e80c705cc00b80629bc3064c6b04ddf89322d326eec5051541376e4dd826d1379376626c8c1a9baf147c62d4727816a02c439349a7817a248633289bc923f269c4908269123d269e13a826b134d1996492826b1375198e285858e894303140d180b105420424331866507ea2cac2504cd783ca34f233cc4cd034a02c433c4c1b806e335a1d7cc1b075d13ce26680b109e5375609a84409ba700ec0ae81769ba307741b34c59835a13125d2c4d118b105e61818c2102f119ee09982fb174a06d433d8b2b16c21abc0ba810306bd2e9608080ff06be2e940ba4039829600e26e7c0b1036937362688135036d372e1508b2097870a745e1407980f2066a6e4c4eb0c7d2e7e37b8301173d31c60d2884889e70a8463884f29797059424e81db179613ea6e3c5b5172931360d180b3081631326e2c1f1054d2c1e03f819a8997036c583406d9b8a130425b8b1d099605040918c87016e01b45cb4dc5898212dc1ba80b907cd362628f8d889b8706b430e834f0661100e1a880eb0c6a12fc261840308f207526e0c0851595351e06f8285194d32465738573014a099a640c25f04ba07ec1098c16968b2d1406b4c0581e205da3eac12b16251eee3ea87ba9373151c41a4923854e1cba3eac5ed0fa909be13789a88cef140433b426f937209bc4914b719a8e2fea548cc810e9d2a360b18b7093d330141ad45bd93d216f454485bb151527a65468a910b8e2a4a138c9e9192209c451049e993da282c13689e89b7f002c1614dbd86820b0a5b3cb671329297e52f82cb05aa27e252fc9fd059e297a5b3cb6714e52eee2688bba985718042764c1980f205140fd8c2a88b70d944de44558d5a116c3868b4108aa30626ddc16700e22b2a62fcc5f0c6936e61818b8a9b6f026c6344bc18b0e143238bc4d50e2e2f020f9c1cf03e607526dac33f04cd36ce6a1845316a20f8424b837e9b6325bc4ec82d7139136be28e838086db0f341cf836c9b5b0c9c5874dab9602086c027847c94cf26ac4de821f13690b6616c8975141a0b444fc42d985b2263c167899c85b30b641668a6681eb03d44914da9893e2c2400980710765369e0d481cc8283020424f84d906e22c746bf83b302822c2405b8c0096d30b9455047618b9a0e8c3b04153800e003c0a98b689aa7048c0d94c7d891631f2277c48b09dd2dee0f1808116f531c66748108964f14441d080010d7e0db2409c601101513b6245854709da2c9c306419d833a0664020802718e11f7e6a987df0a9a204a5c0c16503b22e02690c499028e348269fc165193d26b605c811c8fa700ec00a80f100c11a361b686bb0d1909ee13d89ac89230d3c0d6861d09ce1f4a1d5cd3f04cd05c6248845f02e20eaa227c499089d00e624b80389b4b15ec1334da394ce28341638a729b4307dc4d54d9f89260c0c3084d77825635da4efc5730ade0cc24d8c9eb13fe08ac4f1497392e60b44500427b84f6277c13a894e84f709ec13b8936935b282c6cf89de92db26c44b6843d13590fd63658ae507e9321e091814c98d716b46c84c3b826a02424bbc15b18d51f3e26684f0875b04ac0b983ac834f069c19a81c4862b0c54189476b8f9e1daa21fc481087d120e2418976811704340454b69893e2da2468c5d711a12b162478ac4931b10d44c64b4b891e30ea341c68307cd189e1c2845d0c4e100a440c1a716822b9430b8880838f10540e3487b8bb20fa2316c16d18a118ae1a68c40895b2b945a0862b0c5a12b443d470f8b2636422fdc5290bf5116e19c86ad0d661c3c5a08b4b190e116a6cfc2791255367601982089b37085412e49658ae616221bccc8b06f20822489c91301fa25926ccc439086e0afa698c3091a612de665e8116838f1b2c57280c5038e071422f8b789b2f1ac41bb4ab995721e42646cc8d0bb5362e1868d8a8a7714ec303455790620a622a8c5570aa12afe1b58abe985730ac12f45518aa21432054c3c50151365654a8a3504da29526c9c0711599364606e8b94899335b441d443f899210fa6c7c439086e0b0a636c21318d9363603386429b1702145664c4980aa066a5cac3c107fd13962728b9495a30dec22648f787823122390c4e507820e3c39085870b0a2dca27ac48b0a8e13d421286e515a223da69dc0e31a751bce2a7836d0d761bca1fbc0c507ed0fe61828b3087ef0fdc22f83f89a1316d4641c3c118792dce286862116e50fd606283f497471fb42a488408e1717b45d1870b0c1d13be2668c8309dd0c6e18d871c989f13346238d088887313c2214b7188de059c5b84ac995922a9a6c4c5350ac1305e57e8c170025361e0b1813f032d36166778cf498b304d42214ba9954602fa352c5e718b10c6e352831a967b2cf45d483589b07015412e4527806a149a27ac42509e91aae3558692874b10641d24d81806608025f3c13f17cd) (ReplayFast.packedGroup 6 0x328e15280b11275116660f83bd08b1139626b84e498b313a415f82bb1b32178c62c4c9b857e0b62645c11b004a046263accbb023531862d68cc29307260c52382d1146d317e5068a5504ea254a5d4c43519822ea2517ca2f140d314e2ee8606986314146f34c2383c60c3c6184c0f9a520c2462e4c0d84560ee25f7c007001a02fa5f5c03d0a5e32b21dccaf307712fa62d18292945f28bc1348a4c95f326ac567c9bb04d226f2514c2531a49288e51f894304f229c2413c2b315f11f1e41387c69273026c511493181420462496c09b1b69238e4fe8a2704d228fa353ca0f04d2284a325c64b0d4d083e579820e8cdb068c0ad866d1b99237e52a895304d628d246ec8dd045608a447148dd91ba090c49848bd91be24b41188938916f14e414c4889917a22dc1358888944b004400580be8997037c567435d8996036c1ae4a23804a02fa4bfc26b1302262c165898292f700a4124820092f325e44bd8a2905a2288a4bcc97912fe0b24512497985ae0b2c4bc4bd199162d32588c00b024e2c4229ac53f0a6a087a5e1c011001602ea4c9c00913252eee04d8b1a974b009c0a64b8d8a52316a5b6c02904011c6617f813309261c625b3cc9904bd244e08180f712252d8e2808c0c96770ba4671460586861584328860518812c9e28f85608b6316c4302862a960f05240ca4ad98656328c1984a4383c601d40ca49ff82ce364a2f2c2b50bc927c64ff8239047e27c24ffca43046a27fa568c0b1178513ce2668849155213cc0d08ad089131b9436d86e30da2122421f83a10c192b460618b62957f335463048198aba206247fcce711fd1b260f4859087a702cc33e86c907a6326a35bc4cd0d6e2a9a531c151123e0bc2510caa3163501e6186807888bb17fc22e8be88e37224c38d8b1294332b1c24149c3869e270a472ca1901f6040c4724a1991d603e44ad47e386ca16423c1c7830fc50eb621283ad09e928460038c228c330024607413785fe04dc2f6899885f7130c17d8619119e284230cca190c321f22422c51d0a362d3230cc2fb1012186459586e30ded186630c84b503461ba45dd812b108a20ea50cca110c7620f217dc2fb105e1e4c31d8809107a18742668cab16562db44144a15907210543a94a1185f620ba4fdc4cd14c5279e420842b0ea50bee17d8808908b126458a46bd93fa1af453846838c6e210233dc15718e90bee17d867b0f9218746bc467b85f61f240d186830f261c1441e85a51076211424e82fd0c3212d458a81870cf5211631889cc8d0704cc422467b8c6229aa33cc6830b190bee1a889e706aa284433c83130f26130c4fd883d03be1d4c17d867a93f70d5427589fb03e519e60ed81d7107a1d4c0db86791071284630e882893cf187441484c313ce27ec31881ce93f7055c0b2879305f627ea4f3c4c3096a20f431881cf08da13ea4f1c437086a17ca4f0c27911a5276e11583b8938b15b45fd485b8d1e3432043c111010d1aae01d80f700c1166e2328d448a6314c468886ab0b3509ce139885b129e09b4499485b84e609e41358a3284e7294449b827314412166213842b10b5206624f8085167510ce2198423083e1d7a219c75b0856216216acb67086625d416a899c864b20641b5881486470c94191491f824a053a137c91f04dd270e0d68c5282130a9408449b187420dba22ac33908a91d860818760923b077466d491980362c9a47fc41b11fd245e00a8d22920f12045f7471780de31b2243c4871ba9145624a871686db14541b64615890e2e921e4c0a70791123e247861491ff121455f484589262112221c48508850de626c837891fb06c456c48fb80d62e320c7c259031e096a461c02518851e3609a878c8d0b00cc1738200846713645684221844208cc3428241047e23f2119c22111f628441218a188443088411982290456241a119c22111fe08c45214221844e08bc1168902843f088410f89b1044e08bc4f84221844237a4119823b142908864f189e10482279a10fc21f044a08823b6c4e9098a11bc0e745c3880e1db2101c2030402140c00482668b7f246448e82cb122d16ee4e285bb0b7e170c4ed45bb938616ec4e0470d8a0a2f42317c3350e1a1bdc1ad86e10dc62b9459588c3034d100e1a885b501d6100c3178c5e836f16d40b2835101d6100c0ea847717d504e60ef8a44815f13440578139036d0a6e14d8b9e8c930c34583412d825a1922084c0b102110bb65a682ed089937b617082e308a52fbe09a8bee985f0c3c6174deb857e2e3a6ddc21b0531368e0d181c491e7090411d88f299ab1bb43338106989304ac62443af8b2a0eba650c30b19f5327621e899a9673133459c4713860a1c4a60fc617183d233e1a488ce97ab075c0b28c9c8cf3105433c4ac395862f5264ec35119391a1e3718b2b034a1a1a64fc35101b60a5a4b9c1df0b2125c634488c511250b36166897105960b3c4b94bd384360a4252fca5f1b4528061a288ce82f3179c0bc42a783de0a9a38ec49908991b7e24c871c859b25c436f82c9059a28022cfc48917a5167632486a689fb167427e859e8e331c640da4b318ae22d3a389c4cd166211843894bf3885619e229ec3450997077427480db0996328464f8bf3097a06ac236847b1b56141c29e8267052d2fce0ee80db09963284148829903562b821dbc1df09950dd61db83b506ea)) (q (ReplayFast.packedGroup 6 0xbe40ea80c301d6041424f8860876f01c441e4105816204140da43758a9a218a19ac26904d626ac62e89248557182c52742a7817a13644c641878dee1bb435a8b9f11b61f720aecb530cd502ce1aa81bf054d02b62078547095101e62b389d30a92151c3fd407180f202b419c807106aa057466b80b282bb01e40568339034601c441d84d119ce1d4a059c83b18761e4a056c7c9015a02cc24881db02ca1274038883b02ba0be449481990ea620dc6e0812b0b2e20d20aec079015a2c7c5c588288167076c56a40ad8f9202b41db80790f2636e441440ad80e220ec3a982a10159024610a8be880f30d5404880b300f1024628a84d100f2068c04840798f9201e452288428167335c03c40918f2604d43378485026a35c203cc75300f20aac421407982ba145426880791086068c4148d79066a22ac05980c3018a20dc6e3883880f3057428a884306ea02b431b8841030e202424e8be7094220e42da862b08ee11ec560807901210dd60d187ed060218dc42084d108062dfa0aec51510861f240ae82ab85561a0a0aecbcb015905662ad8c5706e902b63c98303026a13442428ba706be11840ac815d0d5e1ac45cc8b2b0da22d8459a85eb036a0db40ba83a101590c4e2d2883a830f0c4c17e82c500e217dc28a813b0bda26744ec818714e51456038883a86270bf4162807106aa054441d813b0bda17dc1898998899f1b5433f8dce895316542e786ff0d962d04254449183ae2862247c10f1885121e28889b088af0c2c521444f8c3e17921d3c10d11850e2629089e286ef17544e2436d89a2121a19bc01b06d9051e24c8146865b0c3460c41eb88ea2a320f2c1e90d9903de05e837680e301c42c84091802601bc0748c6c80e301c40488abb0ea501c604881e502921a241b481eb071201c424783010c0220a43f6833717362204196815708ae117c36080f701f6362c1d3883480e301c404881e509aa113c2f885ef091e168c18087ed17ce07ac1c483390346125415088ab108e030c0628157107201e41e3448f8712123c0f541e583d60e240f2880887130e24048c793060607ac04887c903be07ac30087930ea60a84181835f0d5e1ac459586db1b9e35dc6cf41eb83d6210a247c3390c02347c59e835902561ac45ce8b12884718842d18b28835f06bc57e8cbd04260a62201c9cb0d5d0f4e2a985da8123124c0d187090672179c3ea809086970d2c21143c987e214c21c3c1b1078a2dca0f5c63700e1079619c82fd16b22abc592812b0d62115c58986db0d4901c6420835500e219020bcc2fd0f6501c60bc81db03ca135424a8387089e05242f385f10bde1d4c15580710f92068c6bc88290d02133c423871111560be43f681571072030c0cd85af1b162e5428a4071829201c430e82ab02921a241b484d5089e17bc2f885e7092a20d42a3842916961c042e785d10b26160462481eb0e3e15fc28a4071963a01c21c3c1e509aa12543a982ab0712068c40482fd11b60f4c35686b1106e2b941e488391a1216d42fe8835070a0e1a1e4c6db0922070441a8cd918410e260ed87c8870f135424a85470852123a038c34d09aa35fc0a4844f0bde17c45f3861d092a07ac2d7807107122bf41e441eb8b620d34624850d08f609940cd82df065505e6420879308060c0c0f58d7516fe1ac436d8b61070e151c41b8835163a112c095817883d707ac41444038806077c3a944038f2607ac4148b230f910e1e36d8c7b1aee183a0f5c35503d619021bbc27b04672b6c4b841eb86aa0ddc0f5823308050dde0ef8841070e1f2441b879303460c0c1bb449189aa12542078d72870f210430e84d5092a0d344ee86b30f2620e441a83030a8e103c1c3848f1b2d0f2626a843509c613141e48330880706b426a843508061242119c34b163e06b426a8495086a138c30e8b69098a08cc1e28bed1866050c1598b6496d3332c2694abb83ca1642359cb1d08962da4036832e89a718741a6832e8467052c119442381d631821e9c0b30846134c5bf86af0d662cac1e98c0b0369047e2d58c9e803b007408f44e595762bf42724147828e08ca654c32b19520cc23dcc7b913f61df2628c8bf189316bc3154b5796ae16ba5c3c4b703422e1a327c1d70c9d2f362b885889433127450c41059892041250ccbcd09f5200e65e811a8cf719ec0f94599915e200a1d4c43d0751165e0598a19036913fe2cb859909fd155e2eb85568f1b04ec3c64b93876e1f620f9c1ad069607ca324c46b08f6192203cc14500f1128620b84a096ab135c5ef44cb994e132a590c96f139e10f44ec434f96aa0d3c23d8c12936726cc4e0823111d51f16007816318a108e611c89ec81cf104c3e240e181c2039c009433583460cd4590437797260dda6bac1a51ae9116630b84df08b127761a685b513ba11dc6204a4583be0d4406d8a449be30c2c6f7c33f19f5290e0a28a4297ef02045fb4de9897e13041974de78b460a5a6eac49d03ce2cfa6e5c63d1081366624e81e709f5364e1b18a489a8b0d141b34d23994e037c0e94c77899a31da673c0b11b95338e25a84bf07cd18be0d284cd0c5d336e144811699ab2cac63848978102225a1fcc60107f1330e0ee8cad81a6036c64549cd86ca27325e0c5851781236e17e835e8263236c23083f8825b04c40964bc7816e2f1a655c1dd1a6d2b46376866715a1) (q (ReplayFast.packedGroup 6 0x34d2192c767084a1d6a189c52306fd0c0e42f885d083621a202cc78700b21fd2180c05d0ebd016e394805b0f310bfe3bc8d390f290b3e282850b0b1108ce2bd8622829b05346438d4e837b376c4ea417987862b9c6da8de8827b26f409e8924826f009460480ba81ef03dc09b8179100d0226012808882f306f418080f7026e08cc43b82ff06060ccc0bc89bd062605bc099814d01a604943eb89c70ce61c6416782791356356c4ea4313805a009c08e417985fe0d940ee87d70e3202ac0bc8d5b144508ce0de80f7026608ca180c1bd01ee04cc09b816f0ee202c41198619183a24941b282ff128508ce4b7836505fe26520dec0f7030e04de0b78313026e07a43648151194a20ea09bc3130c7a04dc0b781bd02a220ec2fb8135133a1d1c1808874837b0c4c31e816f09aa125411983250c3230741f7816f06260c9430c8c1d0466125431e84e3037a09ec64785a112c90c96119849509aa18f42718b13162a17d42ef8bfb131a09ea189c13703750c061528984826f05bc1808151107617dc18a8136860305bc11982a10c7a1b24180858d08050a86038882e85372db410080330329051e282866281ef20f4421814701ee0a6c1898dd506b60a840f2863d0b1a20746698817102a02d4192841b12aa0df454b42a1817a0a842dc8cd30b1a328c05e85f70e8a2a4405a895886270c4c6ea835b83ce1b24119863d017a163434f429b8f120d6c1b8883b02a217dc31e829a86e30d6c36480bd0e4e18f42c681db129d0d6e0d18301172220ea180c495167e125431e82330d92135c2718365037a332452f41bd8bea35f45fd82a704f503de07b81bd10110a8631e881c837b37541ad883b0bee0a8407780b10bda02f44a940f781ee06f20edc1db0f4d0a6e2c6813b0f461e9c4d181db8b061e720dec78b107617dc0a8813b0f46267207bc6c9037a18f42c680f6837b12543bf81e1167d051e0a381da831f282c1638a64828f02cc66b8071028e063c68a85f70885063e0a380bd08121904059807104660a6c495894b101e01c40fb884f0fe2313420e8851103221320a3c6410166068c03881471a2a17dc0c7830117221d3a0c7c0710162254c5e181bd133a203c09d8852828f02cc24e8b3f09ae138c11981470536063c15380bb013635f444983e104e1063e05880711256252c0c7880f03ee1fc20c7c18f10a21044426855d06e233720c7cbdf078217642ea8c8f031e0a041ff41db83b602ca204c071081d076e20480711a2a17dc0ed89d8888701c405e8953081f02c405a87588813076c2c843ef84f6323c61b83ee83b7076c0d34403817a09ea1dbcbc303790676690819c86b7079c2c8430386b60c0a1afc8ff09050d6e1b089cc86b3364c4de430393920d8c535430199ae1d0a14dc07105350a8631e813b09a218042f687531082110c0f289b885371e4466b874a83e7102422c41bb80e220120d3c0710fa106761a28d22830f01c4416410597461c2a075c499033902ce038879080ef0d8451f407180ee01c4075816f016501de3e4810501d6124c18183b7099a1bdc5a286e30dca1bb41998b2b16c21ad41af829b054220a43f6875318e601dc06d8bb082f7250c0bcca3f04ea27f2082c0eb06aa05bc03881f308f6363203bc05500ee01ac0bd80d302ae1c1a075c79301d6041403f83b70dee1b8c59584cd037631cc05586e115ca061c20781a6820b0edc0dd848b02f224a453b40eb876e03ac0388105060218bc2014301876e1bdc3718b2b099a04140758c710e5d041608283b70dee1b8c59584cd0602068c4248748860303ac08287be85fb067c3aa41bb90520416038879301d60414180830d076e0d540c38c65025606ec033835905f906ee0dd81870672210a1acc64903e10c061db829b0fd905e61db80eb02f106ee1ac83b70dee1bb435a86e316561b8457284cd01d61e4c038835b030e068c6d181bb018602ac079830108050d661db86f70dda1ad449483588623182c37d42fd876e1e5c3c94105901204141db8d7b030d041608283b70dee1b8c59586e1099a1e4c0c381a3037602ac17e83391a321c144f480c301e61d04180c07f022d0bf640483b7030e319409586f70dc62cac26681a303761b9436d848b00e20d5417e884300ce11ac2ff86110bce13245a982a9816a20da0c3c0eb0f9105e614d87aa820b0edc0c3810510820aa43f64105876e0d540bc807101d61bdc0828d3d06020ccc3718b2b099a068c0dd80ab18ca04ac188848b0f26190c03385b10b5611ac23b811100d236ea180c6f70dda1ad4382835906021f7223bc19b02ae2fc4207c0c3022d100e1aa81f1124505e620183b70dee1bb435a80eb02f20d64199835506221b9436d86e316561334245879300e2190c03385b1139211ac23d85ff0c0618cc30885e70f762e1c26982bf1542003c0cd821b02220a62201c3b701d605e437b86ed0d6a0d7c150829b0e5506de08782950496176a082c3551b8903ae0758071184d03c648080f112c503ae3c983b701d604145ea8752820b0d440db86f70dda199c35a86e3165613340b284f30542212420a842706be068417c81d50186041424f883281d71bdc3718b2b0536133407584030fde1d540eb864f1742300a201c75510162f1438240eb8dee1bb433386b50dc62cac266816509e60a844248aa9082a109c1af81a10666) (ReplayFast.packedGroup 6 0x1f2c42080dd00fa05940d0807d03c62fdc3d9813b01ce235a0b2c07d099a1f0c61585ed0f65037606e8aa7033e1b8c3c68c6e81bb0694218807d099a136c0b28175033a185c06e8109154e1b845a084af183e0eec55587b681bb180403e81090eea05c43da407981ba06e40cf8755033e21040f1815518462dec03c41b980fa1f2c06e807d0e5e01f4266845703c6185c1858cfb066621043008a750f86127c0408d871005037606e883b0353067c56187a881bb069441d807d01ba2cb43c040dd834a20ec03e80dd165a1c8a06ec83b00fa2a9c3718b2b01ba19243be40dd834a133430b84db107610c455386e1095e0eec37286c30db61b8c3688b2b168201f432486170c02307c60a877b0b262aac6c880dd0eee0bfc31383a516ed0686084872c833b01f439689fb0e4506660cf8109101505d603e81090f79059603e87b8826701f43df41318cde212a03ec07d054104160a2813081d70e4438b40e18c9a149c17840d786160d9a03ec1330c72035c03e81d902ca04cc1a481d301d60c2c404830f05f2030c46781a9098612dc2668841020a20ec690875318ee10ac3708ba30d96038463e845d107105ae266842715a21be2099c13300fa2294414413380fa07640b28a01096e04cc084819d107504ce37b86e50db6122c099807d01d60be44098611140212dc0ec8165033a1322075c13300fa22940ec8165099a03ac50081a10dee1b8c59581b90256066424c883b02762032075c13300fa28045c081a503b2059426686f70dc62cac0dc80eb107604ec404413380fa07641858d4482170d1426540d79a7e01f2059c36504bd01f63c980d700fa04cc3718b2b0166373c3a9407d80fa2022084c13b0d6d02ce083807d09d601c4059810913f6207c202867a8167041c059410980fa06ec083c1dd068a32b203ec071105e042431c884302160c2408483451ba213343c9848d01ae19443a986e10dc61bb405886c70cce20a40d6860100fa02f441b8421020e2adc2ae83bd1071041e6148835020e030c609834b02ae0dcc41c407d8212042c1848345035a035c37686670dca37443a984cd1756285441c807d185220d408381750946030c41d854518261364211846d02d62ffa1dec3bd07aa160413d827303f6098c25480c30502360c08343739116137203ec1ad068a1574211805500fa01cc08380c31566304c2548c1708da11e4131861f06e6379a211c309058a2d9c12e81fd042a108c31085948b9f18e4421410b868a330c3c980d70dca2d843a984cd0fda19c414e8057166e20d4085812b026a20dc58e883a8b5f0c143f6410b954a33a4085434f95d237b2098c1fb05ed042e2108ce4821321046e485af085631dc37286ed0dce2d8433387030d4a1e4c05882a50212042c061805502620c244148dc30b9e0d3a098c4cd0261173e2c982831a66173a352cbf30b5f37241a48753195614f20c1c30f03050f1604c85ae82f30f140bc44059ade2ae2181c303080910a6077842886fb090c1be431387c20c4a1aec34506b91a7e0088b108d1310e43e2423184622faa341c8dd11791a0635389e482e3035c3728b610d861b6c37186d10dc2123426d84250a8e2ddc0b88398826304c43f6467f991e355c13d467387822af45a18bde873310c409a836d0dae0e640bb445586721152337c19f1051198e68d87c88ca3133406b86e319aa1d4a314cc4718e1167e24983051ac90f661ef83d8894b086c10f44a3881a167c3628be488ab1ab422a8ae51682129425186288c9f262452b843d14b919260d28b3882ab04ac0a486e902aa20ea31bc4d9168d0eb61d6817316de13b21b5c36b10c918be3b587c082eb04d424986c316c21b4c5de81750c1618520c0c0450119011e02381808c1f01c43a546038b061da22f8c2810445179647589c1047a26a218dc6170635174637587828b2f056c2468bf08017002c0168c9a85a70b4c2cb45a78a02169a2e1c35b0edd169e283858e890f006c24344058b4e218c436840510e516be5e181b28b4b28b44be843d1469168666782d88b2f2a2448583a115050c0e42b83028b2b0ad4197416982d2369a2bfc4790a8515ee6a88b8e84eb22a445d8275110d11de48d8949087a254a07fc227045629ba07ec0fd120224dc07f8a4c830701140c18de08837106c5278a3f048a2402207c40f13da240411e8a4e83df07bc4ea400d800e003405d40f188ee03c22adcaf31a1914c608989d4825304a45c14515896e29b2242c03d090913ce590883a845b24bc4a1822d11c110ce25b8c34885310a421944d599e60af2241c3a30fea1fcc20a873685a70b4c54283a312110b4e1ce839f12190b1e6a88196832306444fc82c912e9064616382d3131d03c60788936830306440c0847c81fb03f424144d38a3e1942254cbed03a9128664b830906f103f608180fd1295125619485e305850226044825e892300bc01b83ec809b03b422c804c890b0054030448391c2040448544779226238407988e688b3012407644438206274220fc8d9119610f4447441b8836243411f8a6e8837090c1208904882309dc547440f881e23d41218a08881f08dc11a890c881326ac13b89d486fb0e841be44038c42369207cc03b01f203321f7c5c510810ee62e683b886fb006c28886ab0dea344a192c32506e3108442c435b8b861d9a192c325083e))))) (q (q (q (ReplayFast.packedGroup 6 0x87431c83610a7a0af4501832d80f61f1a15ec1e3057a2c5c4988d56857b17542ec828b06c2323c14b810d081d0a2e10e81e305360d9c0c6c1e3057a06340f1828b04e2078c166c28502350a2e2ec821f0516046a15ecc8f04f615cc11dc9311b690636040806903c60ea4008843902c61c540c682711b6a15e4646418d81160c4c2ea85d910fa33e410f88c911c628bc11d82411602086c6b089ef13ea258420085010a122d8c19f818d073a0fc419682bd059a20421d4c06917062f1c04d82710bb2169c25243a588f211b41d940a3858a04c2024c47508de012457e80a300250e662908c6286b725e41ad8372871b1364667845286b70b5c168835a86e725fc2df436d86da0dcc53082d114f50dce1b682d7059229a21b8c97b050204521b6c9a313220b2c4cb436b9082160c41b435b93ee28da032c06506b60dac205841510d90dae2e1806580ca0dac20984170ec90dae0328763085621a21adc87306b6108443540df96ca037a1afc63d0b110d2e25a8cb68677337c100802f04e50cd60cb819502c60d846f5432d99e62ee46df8204864b272416589d88637376c4ea89bb066a26f217fc3c30ae20f9217ec45517690ac619d831b180d0a761368a31146a182c51341f3916234ac43f831d162d074e6a98b0e838f2db41008cdf16d600bc0e341bb86ca06ea0e3c273022a0a044d9868304f227520e2c48b189d070e2ea81c1997a0a5a0ddc40908b506e613d8b1904e1030e17180c28353147c57141a595b62f420d0c4d91bbd06761b5886e81bb25dc06e412f833a04ba0cfc07d0ea106761b8842910c61074436419980f620f20bbc01f103505d64ba8a05087a2832039c073071905c617b812505e105ae392873f0e56346c39a416580f61ffa0b0c3470c7d057e30e8afd0661057600f87d682af17c408a415593a217344e941418502299a09dc1a509a207a43d78be309662aac4208843106e07cc41c41318c7604c2099c01f01ed04c627580f68243179409088e9048626ba097c3250ea1009e013814c8243179411b823511dd041600f87e881d70d944da40e7856a168a071c61d104e305a062c48d02b6194c65c40c385c2057422840af8bde22fa03dc07b106e20a434386f680f720a4057801f00f6126406e80c3099a031458e812b16922cac3718c771081031607786f70dca210441a89e70db61b0c2a380c509dd030e41480c301ba067c3a985cf09161f3c37286c30db61b8c595801f093213340a08841106a151c2128b49018b04ac56240c380fa01ec06187cd0cde18e442540c380f602be06e819f0b9d01ee245801f01ba1f3c37186e516561b0c5b08793108201ec41a8bbf163901ee26c84cd0dd210942a384f509160eb203cc2791499007e41d8ac91012001431c801f107603740d18481099a13c43718b2b015e1b840738079000a18741a1862517ce0c2c18b80ef00e221044f38121107216d4620847b0bfe030c41a8d09106e1bf40958acd13fe01ec60b40c397ce0c2c26684ed02d6179c3f6810501d6305a002c01f1076120426680790616039c6e484f10dc62cac06e81a3015e0cfc5f388431926030c3f6832d010a02c441a8c4f025e001441c85ad01d6038c0094005884e1b843658ae507ee0fd406281c1077e2afc0b08489000a17ac2f484fe818701e46e4830b003e20ec24084cd09e203743768667026616b40b5883511ee29e441b80c3084204c2099c0ef10722854062813181622f2409840e384c6038c14b408597ce02142ae825d04be320410a81fd0c4104c614e8a4082432b940e383f503820efc19e816102be1672073c829107612042668629003d01e606e883b154e120400f87930dca2d843718b2b0dc22b940d1813502b62fd46028dcc803f01e441d88af003e202203cc83b003e2b2403e87b2803f1d4c00f80790c7237c4421883b01ba2a9c3728b610dc61b44370848109b618043c98cb106da039c2d78369192a20d200fc01f0ea503ae07480ea803f01e46f8884100f2037441d8aa70dca0b1418b801f0f250426014802705ed01ae19f82f31a620bdc15a82b303f6305c65e806b0426320414c8291012714cc2554079812618e403c4093812604c409940938212024c41d410980f218e408480dd05fa0c2c0d2883b03c60d9c1998aa7033e1b8457281c3038a055c22f846101862e144338aa70dca1b0c36d84810232046c055805500fe313c400854d07521832084c0dd00f220ec31c81a881bb01f43e4407980f220a200fc121003d01e641d807901270424404407980f2024c3a981e302aa308c5bd85671746274a03cc09300f201f439983471941024e41d8ac30f2501e641d807901ba166403c80931055007e55386e516c21b8c3688b2b0dc22b940d18481026a241c0ad8bf51b9a0db4389801e8243151c48381710c122cd2049c0931081039e0ad8398812720ec03c80dd154e1b8457281a301260c2c07387490102078c5658157184a33ea073c83b154e1b8437286c30dc61b443a4830b0c022d0436581e310420ebc1af8cfb06662094411870f0959024e41d807901ba0b14073839709022a9c3728b610dc61b4459586e115ca068c266878f026a241c0ad8bf507f237341b6801f8bd205dc6e980930fa6007c32a86750c8e0ac409040e7907601e4300878f02e2208206ec13300f320ec03c819900fa) (ReplayFast.packedGroup 6 0x94e0d182b084a318f4150423d921e240413b88f483b7006c0ed423b807a1a2c686422f8aa6366a0fcc25116d907de144811883d31c7c5c441df8bc6188a0e6c9f1039a08f44f541cd848627c2079c9bf124e03cc4af41ab8e3e18aa0c3c5710a46163a0b4ca7f145609b4524413994ba29642e38a5a81b7149457f40c987d20f9c29283c30b1102a605481dd068a042c064835c81531904021c0db015207740b481190236010c0e640a983ee01f406d80a9050e04e40c340a980fa036c0fb820301522fb40d58186839b036c10181e9039a2ba467585148357036c0ef897317c6135c0e685d50c9a29b2054c0b7035602a2021c043178d07de06d820303f207a40ee81f683d3046405b81e883ef036c10181f703f1080e0178029022d07de03e807101b607dc05b811903be21520fccceb040a147c2ed41f781b607a40ef807d030d07a60b48c7483cb2b6c1f241e39492251c1358a2a83b714441ce852d0de5071e28883a104610696599843e833b32f414a4193897a12ec261809919c2060e0be819482c30eac14940dd88a203720a9c00d01762bf404d8330828322d445d8269115104ee47c85a504da3274543413585da0692075c25304a2091c1848c9715b60d944e9836511da0d9421d89cf090e1ae434786dd01d504b629c8b2682530abc3508306822b007c3a840d381a6365414e8a710c162a3a07fc00d18862f4a07bc8df11f211dc135897d087a28b206ec0ad1075034e6ca82ab147d032605c80d2818f01f439d40c5824e0c9c5d782ba815b23e423b827913362a1c21e8a9481472a2c50382771499022e44a81f880ef27544d58277137901d65088cf480d301a402e883c80d301f40028793106e037424588430c0201741aa80ef0dee007c37086e31656202403483050b5e1f240ad85970c7e16e45ba8c6b106a20e420680c709ba032446082ad0dd204b434c40698f92007c37b86e50db6122c30086110bce112c3098b610dc2133426f815b018a20d42cf83a307361fb436b8309118d0176034805d0d92325c3f6405d83d2001402e80750c7a16343d381db1abd01d6364883b026a01740348c9705f2001431e858d00ee01d441b80b50b062624253893a80eb0be43648c970c7a04d403a886f016a04ec3368b93105101de14f886f0a7a02d433687d880eb16342b3807702ae01d45748685053e06744cf40778a9215344324075930e1a140ab405d80ba01a4364883b00ee04d403a407783d22cfc234863d17c600143d3879b053e02b45f0879e80eb07a41b086c9192e18f45f1856705f220ec00280750116028c04680d3008201dc08c40a383d202e464580290282323a045cbe30ace26b408e80d300ef02ac33687d90ad20a7c4c3407583d21b2464b863d17c6159c002868519de33d4090405d8d9201a464b883b03d200143d4813500ea2f8c31e88670ace21e42a5805d053e261c6c2890280eb1b2441d80050f5201a464b82f910e202d4336853d0fb501a642181e906ce0d14034833f0cc620a2034c793000b01a431e883d000a0c3c6f7807a80d30014034849d185e058c18781e300fe13ac1b3834701ee115c4014069800a0c3c0b04005800a1fb2005c54906e90016002821d03c601a42b38081001603fc08e400b811601dc185821d00d22dac13d809b000a357413381e3000a01dc034830b043a159c0f280810c7e127c3868343001615ec19a400b80d2001410e81e300ee0c2c5b5856703ca020431f86050a36147430e834304f6127c38688451076054c0058afd03d60b1c197400b84f6002c05c802d10820a7c669864e80d3022c03b830b000a08740f180691b022db4101820119be30e40178371067e04543418289188218fc0f28075149e09e45474075843a028c3ef4069811601dc1858005043a01d404d80691a5604a40408b830872060c0ab87df03ee33b44f2415794121044527412983c6048203ac08b00ee0c2c00281e319ee055c10e80811b421f7a034c08b00ee078c58b809b045e01a403a8b8315fa10e409483290572064c459869e83270204189819303160c2c10e81c71a4e12c4280844d0bf2224441d422f84460a0408d408b80ee0c2c002821d067621fc647827101fe022c20781c7800a087403481831a4e10e45e3858a8117087403b830b067600146478271011603fe5828d050ace0e2c1f087ea8117087403b830b06761a046768cf880ef08740f18367038e0a6c22b82050a06149428f823b011624b407f8a4f142608bc03b40ff81fe0a2c50f824114350a2e1368a0e8477071c10e81e30536115c10285010a3e349c20d41c783c60d9c00281c704e209ec04d8db50a06141c04d821d04fe087c2b18897170a2df41d241c7800a163467e816183c605841b3418d851a176a045c23b04e5001604581e301ae0c2c31c821d031a115c102852915d21b7c31e80051079022e04581e3038e0a2c647827106c217642ea8297021a04820e3c08b043a0cea045c21d03c6071c0f1808b02820462045c1e30c72022c1408bb3057a08742fb8c4b18a634bc21a84991a4e22146d542bd851606ec0f18bb30c720c4c08d818b03261144099408b857a0a2c19f8639011617640dd408b8136087411188b3032601a4040807501162e0c57e812905720a6429d85ad0b521a22094c18b02510af610e82bd04060cea15ec28b0c7a)) (q (ReplayFast.packedGroup 6 0x3560ad836304120354122822304d203ac2c681e30bb2051c2c7856f04de0a4c499893f063220a2149c94d12862bbc30588de81fb03f43a8426f865633146548aef05c22d7c41d838301ed09a60ad82090446091410285a7000e086c1b18292848b1494111c20901aa323a104c5d30b1a15cc0ad80d50bb2163c29081cb98be33dc305836502f5056e06a815b0ae6163c292813c82b7072c0ad80eb0a4a229c06a811d134d072e1b3833301aa05fe332835882db0824184820482b709bc06ac58d01aa0e9c49c85d502b634a4124829482b702f406a8113004a24e4085800a81ab056c67f856d017a00bc05f8bf9119a03540b2c363052d056e0ad85a7028e05942b98b2f0a1a00b429081c282cb02f40ad8a2510fe050400581dd01aa0d9c08d8b1b0682072c0e18baf02fd056e0ad8c0f06ca2be20adc5a717de056c10d8147181e15cc286851904461fb20adc147181e02f40028a25061232645ad82bf0b4100e617a82d91011002e1388c8f0016059431c815b0072169c62583cb07c60f840a4806902d905260a4871c82db056c01c816504e2323c00585a707b60e3c1f08c4b0bb228bc31e814110fe07b40b64237848a23ca0b6c00d178605b40448bdd02420652044c30904b2022424b853e832b342c3f48bdd076a239439c840d0e6d056e13881650c72002c2908141191e21fc2fb85f30662177c2f083e3161e0eb4670847106c20cac1e2403984e2059431c800b0282323c43f803902fe06541d681650c7a20f4138800b02ca18e443f8c8f028200e40bf81950a42163c5128bef0ae211140028c5302da11f41c282370c02122c26d84c709e201ec3c986e10dca3314572833302b61f2211bc5cf02c906560c180bc82ff14846678c45161e051a01cc27102ca18f40058141191e21fc25b84c3007233840bf83e10e3a060c0f6831a830717bc5e0417f817a323a01cc27102ca28bc2ec800b0a420ddc647887f02fe163c2fa88370306106420382c50132130c26084b7017e2fbc5d48025007211a45b383fb0436088c3f9418384e2002c0b285210b1e17d41628c8f0132176431e80bf17de00945b3821b04461fa20bfc1650c720eb20b2c271001614840a08c8f10fe163433b831102fe0594558806d16e10596138800b145e0ddc0b2417f991e09c4005858d145e2fec2b7867707360ddc0a0887f19c22dc458e8ab102cb33e41d58840801709c40a0800b10fe08dc0c1817f191e05940ca833b0a320d8c5e180bb01320e6c551826905ee0614059850101fd09a617d8ad91ab10656647839b005a09a20c1c23702ca09c4647817f0016050443f81950676323c11b816504e205fc005814110fe0e6c18f8ce11546060a18fc3670c620cfc6ac423782ca09c4647817f0736002c0a0887f063e0d9c11b8ce1098618c41888d5906420bc418d431f8016074c0f6431187362f3211bc2f70635074e138817f0016323c1cd858d1b320f844498bc3176e09a20b2c00b191e0dd4185800d06122f741388bc306c205fc1cd81410cee086c582822303121f8c6d98b970c7e23f40b24189991e05d65db817482ff05fc1b2831b02fe0d941b08271191e002c05e83e3001a176431e830b06122f7409081650fd20cac00f82dd1b6505fe138800b191e02f42c2858707c20f8c2ec8cf90c7218f40a0887f11c6074c17b82f1025633840ef862106420d9c0f6818502fe06240d080b30a6a20ec18887e883a702f4404837105aa06841db41c385ee0b54404400b991e09c400583a50016323c13881c307c609a20e1c2710bb233e41d4800b05ee0e4464c836506c20bd415d8c8f0b4e051c5f78a250586086c66286811b662bd4082883b044a25b2005c3a90282323c43f827100160d8417881c30c72074c0a3833f19e5074e05b8585046e074a0e1c3a900160d841788c8f028221fc138858d038608de190831f161d070e005836104e20ea41678cf28017323c01683a90576050443f827100160d9c69b82dd0656070c1cd858d016e354c33b8165166233e44de8121046e08ac69389a4838709c431c85d503860eb61e580688387323c51281c08017323c01683a904e20d940b881c30015074e0ef81d2875717042e68a528017323c002802d06ca298c089812b04e2323c1cd8391057602ac2c6867707c2112c5a6855f08fe2d9c67c8569189e002c3f443a9872220221d2c26907370f8c2c64269991e36cc0bacc8f10762bd447c85a504d205d21c8c005191e0b141b8837586ca0c6a1b8c2c514be2c3416a41db8b82076a1aec43902461a720d3ca81034e29aa1a7c89d111a10f445040e9872203a41fe43439b4a1312029c46908da014a19dc0bd01760f8c04c8bcc866b14945d64331828e3502189c5731b690656012802d03290c3e6ee8d9c860b026c0be42ed850609c20d3c60b14f905760ae81a681c70d3407142c784560ee20e3c01b038d036606c8cbe857b0d3c60d42778bc609da15dc63b00b90ae62f0850c8563209c640415989360562157c4390d3d021e45a88bb04da234a015c02b010d0aae5748ceb07d10a8601782a0812314242808090854300a407e429d9a2e1bc214dc07110990a2e1708d5a850f0b5452f8151024a331a103c2070dde337c1f44277865208ca07ac8a911a609dc45d40f381e603d4488810112b503d607d80f482b7056c249846317ad) (q (ReplayFast.packedGroup 6 0xb7c66840538b8e1734528402b80ee008602283650042035405e8a2504e2044c051809b047a02fc018802b00a6015c0ab83b5074607343fc4057808a0d8c1b2802101aa2fbc51280bd022600ac029810f0aad014e13885e104be154c2ac80530a1900ae01080d504e2026c05f8031017a044c0878a2506ca0d8c02285e100ae146c049802b107e014e13282c2805722dc2b0402186ca0d8c02285e10796014c1388d2b01ea026c0628329064e0f6405181370056008428d80930572210429b85390bfa0a6408783a7001a307411e825701da159c0f08b1d003e08e406384170ff90086051827101360d940ab8057183a05f411e80b3076a0e8c0e687610fee292c288802080af055c051836501560aec00281dd022608f405983b5074607343fb87f50f0a1eb4478848d02e6313a015c05304e2011469580f5018a0ca419383d907960d9431c863d00560a0c2d681450bae09640348157014609c404d817d047a0ed4241402b8c7a014c13880450bc234ac07a80c506520c9c09b83d906c6176c28d8ad70aa22bc415c84d90aa614e40a482990056043c11e81ed00fa016402d8057060104de1e18136818b014c138809b01ea34ac1b280450bc22b9c06082c11b4a031409b405980b2031a09bc503098a13642f94053808a14841f183e100a62c5c43f8141026e2c3c5e682ff0c72353209bcb1700160ddc1b1808983920a5a029c05303a606b4005405387c20f8c022852106ca0d8c4ef8bfb0572176431e8b6318960e240a4824f05ca014c58e844d0016238c67c846d03ba04dc044823700fa1fa20a2c21d11a2087a029cb1706522c3a022c05301aa05d421a84d902ee0d8c02284e903ba051464783e11b6600b46708b4d1886130c5fe414582ee01140ee836506c6014c06a8175089613640a281d3034202342298b4d024a11b40ea80a1050203946088b9704ae062415f404582ea014c0058045011b074c2b980d509b210d41f083d71162131419485e302b619e2022c053001603540ba84d908a6049424a817500a6035426c8b4d08ce114c092800b03a605140b8817703da0d941b1844b086a2c3c64881bb032e052c08b8027021232ec046804505322c0c0e5414b824a32f40a58aa0832f04940a2817102ee07b4005836500a603540ba844b056a2e9408b828104ae062661881ca82ef014c06a817509b210d40a281770016066c5a6818908ce0d9c0cb831d0bc632420cdc3e10279062626c8453024a0b74585813c82ef035426c817703a60d140e881cf1a8e11b41bd8b4c82ef035426c8c8f1b6600b40854175828a05c4029817504de06241b3837110fa002c0cd8177056e2edc17b418980a6035413783e107b60f8c0ba883b028a06240058b170652074c44d82af098a2edc1a7418986c2014c06a826f07b60f8c0ba8145194e06240e98b1706521db2137c13d02eb05140b8805301aa0d940ba857304de0a1c17b8a63006a064c0e5428782a20b540bb426f81aa0dc40d081ed0172298c1ad41a181aa074c58b832901360f6c1f184e903ba13141578c1d086e06820bac14500a6002c64781dd178605d20d0c2f7057d066e1a084d4832f0d9c18e84d4828b014c06a814507c60f7464785730326072c09e419390f62d3a0a2c197191e05141948da5002212520a2c05301aa064c0cb8c8f116209d40b8869d192206ec0d0831d027a0d940cd8be705ee06140a28c171b5231540e5887b0acd066e41d8c5f003e32220cbc053032603541ed826f162e026c194859b03362c3c23a8196833711bc0cbc00502fa30740cb8365033509be06a83e1032621fc005814105fe229446781df161d064e00284b70982049c0e9800b191e07640c9830b18b1074e26184bb097a12dc0e9417180a6035426b8d9902e1074e1938c9082e305c40e983650b220c520e9c171050e20220ddc09b180105c6029863d0cee0b3c06a84d70c76138c0dd82f702e209bc0f084f903a615cc2c48b4f186e148c5318cef176e042413a83e7076a0f04303862c84df06ec0b882f700a618f416783670b2236f4678831303a506ee1b2813d00a618f416780d509ae0aec31d84e3178613ec161846508da2ab413781d280a706ec02941c38c3a3692029c27106b20c741b38327065209ec04d80f51a56070c092802d183a2c6c00980050226043c1e583d914c613645a6846b00a60a0c620806884731af411f823886b70bdc404435984e209ec060850b09a90d3630c81a1132507de0fb85da86770eb45dd43318502045a0c3c69d030d0c7e03f8b6c85a3006c1d08d68844b17646334015802a017a096c24b025908461b6821104f20c7c4c1421185a216fa010c39d0b7a171c14482831312259c4f98a170042089401f852f0d1a08420e6c23703990c865f68c32863f0c7c16b82c914790c7e4c582cb13010b46168894105922512168c2d705a224f218cc5210e3e139c5fd8c91069a2e2217dc521162e0ddc0d542d98ade188a0d1c1a30c2a2b1c6e642a9947e0b2c51c429583220bbc404429384ca06aa137c2771b5909ae178880884d300bc0b641918322358a122c5790ada09c2119c0410025088e44389e11175082645a888704d622ea0adc435192218e4119414785ae246a075c35b12f20dcc075826b147a0b2452340eb86b603ac4a240d5855216342ea80d481d70d6c2df82c91281) (ReplayFast.packedGroup 6 0x14842c783db02820f8c43f850d0bbe13146708aa30bba09443218067023e354a063c5a707c60f8428485070baa176446280c5028221fc6a08c4b0292050c17588e31a3a033c04b80c7052e0cfc2e840cf805a307410c819c818f025c55182970c62188a062c5210ae602642c782fb0136307412883ad0c8503066eb8adb150a3174547802f040208745278a89018a0304087811312d20b4c486801b066e1afc35540c598ba375c5478a4f04da36dc51840c1805e080410e8adb1bae2e3462e831b0136274c4e789d51012274447d83cd002603040fc8db1064a04944e340c193a203bc08d88ed05120a0416881db136d02ee52f826a81670d9400440a9893233040f540a5804a025c11940a388d630fa04fc2671a9a2b9c05240998a422592048c1b9198209ea046c25d042a097c0fe8621056102260b38163178e233401781d7000a02241a985ab036d02260b4862f0b56070203bc2f30422202203ac3c30921016657383428007033c00180d080af295413c8952808b154c31f40419bd22b9a01cc26905ce18da013c63900d100264de8009008a026c013803901aa00ac1f083e3162e21f42b9805706ce0be40208089195e326440482f501ae0ddc5fd82fb0c7a17640908059196a32cc5ae847308060a042bf40598bce03541e583db07c21fa46a48069003e133463f800d03060e3c0ca4041808a002401c80d5113600b404d8c1d004e046c65e812308722c3c1e581c300d100e60138009008a026c03b8c690072010404d8c69000a23341738151161a13640bc81e4807300240228077119a00bc01c84a104d22ba41008b3b0c6e13ca020c2cd06cd00e60048077008a026c1b38c69059a009e022800900b201dc43e83670072062c58b80410a420bac6228026808300240128045013602ec02c807710fa0d9c01c818b162e03541e5802118f2326403a804119de038c034404180b201dc06a8039008a002443e83670316008463c8c9900ea009404d83a7162e0f8c1f0844b172e2d340c0846b0532113c0208b0302aa210203ac151089601d201cc0450012016403b8021060a00e402280090ae6035417d83ac811314846a184f280b30114004805700b20d8413481f905b6140c29580c11bd22e3c030c3e51199016604d83671b6a140c45c8249043a22b402b85790b7615ac4eb89b5050a25741e489d080af21f46078366808b00240de80d507c20f2c4de8acf135627444e78d29181e08741b3804511da095412489d3136a14441ce85cd0a5e0a742a74045843a2744221801b073e01144da803d009b343c0304045843a092c4e981db051a275a004c9211132226c0268045005604f429280d502f20024633863d00ae2e3c26c8313014203cc08a405786460f9c1b3803702d90026022813d0a4a355c0048205190a34dc1a3810b014209840268c670c7a03cc03d87310eae094c3b9404d808a04f44908525023a046401488a7014232141898d36808b27544de8279124901062ec85d51ace2f02015c041024e0084008802f0132004c26180d500560a2c62e8d29181e0034022806b0365011648e80a88083004401080d500560a2c1f18db307c2149441d841f008a0c4431c863d0081011627184e70083008406a802b00220a2c1f18db3107600bc0208c43021e0112020c02101aa00ac008804118ba34a4607828b162e0ca40358db6808318fc2ea8040808b03541f08b208083004401080d500560a2c1f18db307c20594279401180820d8c02c80d507ba01140088437056a178c026889b192100460208011009b0d8c199817e80230c7400840418042011416d836700b22ba401b80d507ba0b84015804115ee036c167867718ce15bc4448209030e049c16181b115fa06b4026863b188211ac5a9864d13fe03640f6404d841222241b3863f0c0e0aec27284f9009a0a5a020c021008a016406a83dd005618e42ec863d0baa1614020808903be363c02b8889030e027c14b40579b1e0b6c64884e900ad0226010804500b218e42ec863d0baa010406a82b517822ba41318090808303542c282db06ce2ba401b8089056a0acc5e080130726085c2a1825d08f601bc65d8041182607b2044c0d503be355c6c788890d3a049c04481b280b3008406a804500b60b8416d802b0796149441d80f7044a15cc0e98c6700b2143431c863d0baa09dc008808d05660c7439081bb01450236010804505c20354015805b107603dc02c8011063a011401082e101aa00ac02d883b01ee016400882b30a4a15cc2868c6709660e3c31c82770baa18f40e9822505b60f2c04680a381460a0403480b3064204240fd82210542031a059cd0301da0ac400382aa81470a6410c8109040603c408a408d9076098c07b4011858600446ab405b89b237b202cc045056a008417080d50056355c0dd84d900b20d8c27940598042011406a82b51aae0b3c0048ceb0142175431e86390a16064c15b82db005605841248b7901e2067c02bc32d034d011601080d5005632146ec8045059e18e4099404580422bb4642402b918a178417185fb15b60e32010c0450042323c13d857303a603541bb852100ae2fec15c83cb0c72176431e8b631896023426c814905ca06ec226831308d211ac23683670a860a040ea806903d9008602285e1004200ac02b836703e621f40058349068236f416c82ae80af)))) (q (q (ReplayFast.packedGroup 6 0x42dc80ef002e243c0018a8f007a091c02a8a1c8007005c487800304e6253c528821d000203bc2ae824b0cd628745438a8b022e0e7c14484851526216c32a403d802e000c13985450662097200bc00304e629442dc80ef0492095450e8a8f00e230344b582890bb5000e0018531121d000e01e8a8f0b7203bc0018a87038e017450e400380b200f400085b901de19ac1cb85db002e000c4b54017951e294410e8c0d143a091c1418025002e027a02ec01b007a2a3c1d0805914a208742dc80ef0bb60094147896a80b300f452880010b7203bc02a8a1d048e29c41ab818d14fd015602a8a8f043a082c29781c70dba097454386930cd62b6c36c839705d2153c2878a94807b294410e800101de1574456824b1bc6243c50e8a87007a006c2eb8a93151634341cf868a8087175c5494025855a341c35540038002000c1398271005e2fe2001ca51043a00042dc80ef05122a4c1408a1d0ab6243c49c811104f609540fb400181de094454580011416010c487801900b20174012816f14a209c411a80530bae000c02fc10f13a9000e54985b912d600ec1f8805f0caa196c347865f0cd21a6c688800309fa0ab450e833900c709fc53f405d800209ea02cc00104f606fc0008a0b0086243c54583cb0b7203bc1388bcf021e25ac02985d715260fc400186610d9e01f4216405380322a2c2dc8a8f0bb60e8c289823100c5010e00080298a6209ea000c04304a20f2c0778029121e00045748a8707d234940128a8f02de24641218a50800300a44878043151609441e580ef043a294402c8015004a05bc029805d150e0e7c48c8001151e19542eb824b0d1e2a4c6868a1c80bb02e405b807b07be017432684e100ea02a203dc55d072a2bac6c5813f161101d612884e10c861874044405d861a300c5838b7d05c2038202cc02904a2234c46a827307d210cc66d8117006e14ac2ed8d6b014236bc26c805905260054321402980860944014807f004900a601485310555014e0b783cb01de2b6c18f8207150e0fa4487821d12320302012c1ef002b00945498a51002a2104013c5c515150096012862500120d8c53f80b314e229441aa8027143a089c029805d01360a24570896b062e0834325833c80bb014c0048363004e09c402e87e118d1017604b829080a702cc538800906c629fc0138a1d14a2089c012863b0c4a0d54139828912d6083434886a9067a20f418b807a804f0054420801505062a2c1388053025a2a3a012c025002a18fa012c0151082294400488d311aa13dc02e81e1151617140298a93151e14cc012802700ea2f6c3398ade80eb003456985b7078a2bf403a8244804f2d542198ad2804b00544208a8b00a62a3c52885c515260a9402e829f017a253c139827b05120a0c0d488ad12d628741cb890f041a150424240158b720d54059800914a229c41b18027002a243c040802504f622b454782410e7a092450e852f041d009652883a702fa009404d81b9115a2a3c148824104921cf2040c015121e2944058894f074e25ac07d8a8a802b294400a8103151500560598a7114a208fc02a8027001216e46e588d50e7a00544a780bd0ee2007c03e807b09b207b4117849901220a9c09a852b0c41005601385b91b961d440558273016629c4528823f004e00242dc8dcb06aa01f40f6816f055a1a6432c8917002a25ac01e82811439018e1418a1c804f02042dc800914a202cc53881f500c60984062894f016a009a062c0ef06aa02ac087811304fa25ac4878695007608fc33e82ad036a1a6400b81731bc9018e0778009016629c452885b906aa28cc139810f022625ac545890f012a00ec11f82ad0d321a5c32c865f019a0fc454985d7151e0e8c031809f81a623144cd4081816618e4010827104f60cec14a4067805a0eb405f405780ae2a52023c25118cd00d601a832b0ae6149463381e904a2190a01ac32b001602cc1788c670baa15cc292835f066a089400480d5025620ec01a87a1011a092414c83a7022201b40f68369033e13442678440806b0614046400b8a4223140058c8f116209d42b98bfb0b1e019c040809f018e05e406283230bee0bac1b38b630be617642ea806d0c420e1c2ee8527006a0d746418b09029e011c57540c785ca0e62062c00b00ce027c008c01100120d8c5c7409f8102019c462800b191e15cc5fd82510bce04ac33f80a11076264c67882eb000a05ec2ec800919ee061437d825f046e03c439d4081918a002c64785730a42163c0338449088e01b6008817907cd019e462800b191e15cc290858f17f6094413a8067072e149c671806d088e031a036c067072e149c462800b191e15cc5fd85d50bb21484128806d0cfe33c416981850279019e462800b191e15cc5fd85d50a42163c13a88b1018a19fc05080cf19e2027c25a82510c861c7c31a835100ce0a6c0408116813f15cc2908c91013e2d8c30d40cf8892111c0dd40c78632190a062c8c50016323c2b98bfb0baa1484128806d8526190a033c1f10279002e03388c5018a16345fd887f02820f841f1856f05fe3384036800b0c8901b609188c5057633f45858bb705d601b42c888e3022635542e84067918a031443f8141019e031c03340cf8a42142c2b785851442111c2f940678a42163c1f188c5018a050443f850d0bbe3384033800b820e002a033c0c5118a) (ReplayFast.packedGroup 6 0xf4059800915d207b40a48c2d16c6041410d82210fca159200dc0130c7a00f400780b30332006c01984b5171e054c01440338c7a02cc009803d0036003c0cc800915d200cc22986df169a050c66681ed08da30ca01ec6ef002100ce41d800f016618f40098ae9003608142808525006600f40568db701fd00f6004851f030a004c01ac41b020900ce004803b03d9006e017803300520bca009c00f01660024009802f0036066431e81e109ee123c6db8c69078a066431d84e305220a5c12580db010e2a8c2bb8d4d01a500ae32785cd153e2a6421e89a08037006c0fe8013005e00242478db702a6188410a82908037004c0178adb18ba2e346db8c69017a36541a6801a804b04e454d85c91539004e00480130c7618e4014819900220cac5c78de9138618740fd8c6703da0cbc41381b115fa00f40b384e107d6000c1c18da9025d004e00480130c7a13dc012802b15ce011c1f5801586d60052015c025002618f4420803503c600fc01582a5126d00fe058802b9a961cba012c02504e600ac19540258026002427b84f9008e009401f83eb00331d3400c403f826212fc2be8041014e209c15a82e301ba2d44326815907050066023800909ee18f442083eb00320a9401f4019808e002427b83eb0c7a210413280190c0624ea00cc047000618f442085c50b96173400c8957051214cc0d48ab50b6d00960048013008e000c09881fb03fa13dc27c81e70c7a210446282e11bd20fac3a68025065e209c57e814f0e3601cc2aa803f0b8a006413280e90b6d009630f803f0b8a172c2e680190aea255a009c01103fa066400f862100520cac0fd8035001202cc31f81ed17ce098c117803d0025007605983551446010c0248025147600744c44049926a04a448a4025804a24dc00e898480870d5400a8279004a04a448d4035801207840cc80110052007c0fe81fb06562e3c31080430512028406f80e5172e00d41e9863e808700240f0819900520cac00881fb03b2333413184a8807f0dac49d401f833200441848029065e06c41b38cb5104e07ec57e803d007e2e3c10981af053207b402484e1003e03f201fc4b9011900f665d806f03d9006600c8a92807701f441e4037867e0662014c0370052003c00882e305b6066401d86df09322ba404280c28077004416d8199005609cc1948a2300120b8c170883d00fa07b43c9806b0b5d00de014802b00220b840188ae90a5600dc1c0819901ce35aa014c63f005218cc015801105c60b840cc8c510b6a14ac06e803100b6125c01d40298c7e066401582730652003c00882e305c218d42358265035614ac06e401994a609e44a84011901200a441d8199007a006401e8adb1ab6337c64b85f701aa03ac008806c807b2b6c56e830f005602b2014c03d002a00fc0598a2315de0c3c404805705ae00a413c8984807f00f400cc0b314460054012880900320b24462898504f2246a01ecadb033203546ad84d908a62bbc007806d065500ee1818002806320ec56e80ac8053051c02b402780ca000e00180791295009649f82791471008e14c812d0b79006e09d837910750066511805705520b2c13c893e802f06440058a5e801f0d8c0044003802a000c000860e800729445458101129e03ec4b58103121e02945e1800194a200045498027002d00060008003143a003c0968a8f151629442e68016801f000c1768a1c8007275400780030002006408b827b04aa134a00cca8b0036044c4878a0b00322944114800f0a66000c4b5803f000203bc0268397073e2b7c543401b94a2044c00a800f000625ac0008dd71452147c5388017054619041628a51121e08a410686910d460c1c0b9899b118a0b845ab401780022102007ca8f14a2000c4b580ef151601c4163400393aa043c1398a8b14a2000414483ef152500065288023121e00045438a8b073e006c00b800301de003c4b581170052243c01d8a8715160e7c00d85b9151e0ed42ed82430d560a3414185ab0caa29fc51987fb0cbe02540128339019500a601d85b90bae2a4c1f880430d56195432e865b0cbe19a4367869b01a203e427e842f055a025417e835700c628ca007c023002e017c01e40018046243c00780170006000407788d50052014402780311416014c13840318cd60e0c05183f28053220c2ed400f802e000c4188029006229442eb8a931516008c48780170006003c02583c712d60fc43f38043847e08d45388a29141500f619882728047008c44f80168047005c141853104e5005e50e8017121e14c40118a870053000c574827a804728740118a8f002e243c528802912d6043408881f704e500a611585110a5e16e44ed86930db2153c1ce8a8a8047287400b890f0002008c138893904f5008e50e8017115a243a00bc0170452294200bc0030046005c1cb8029150e00f454783a3151500f6000866b1bc609ea014c39f1515008e00d8019150e2ba4505401781de005c6b48a8e802f03bc528823b0085000e00080ef043a29440018a0b04f6005c54785590aba0dfc5458a870a2e008c014890f073e2754087896b00761aac04586550cae1a3c35d836f087600f41268a1d1a1a010a01ec2c514e2228c631818e8053000c0144017800609ec2988545002e25ac001827b04e2026c5288001121e096c1418a9306fa2a1c01880be802f000c02f827a8007)) (q (ReplayFast.packedGroup 5 0x2400588c500260664002802901aa02cc5118011058a0c5c21d80070b5e0072003c009001614a41028007114e02cc00188310835000e0058005001a002429488a7106e02cc06a800300020f3c1164009800a004c005801106120664014832b04ca002404680190c3e007c31c80d500290066009800b000a00440fe81990a1a16c4022400980260664005800500520cac131801103fa003469b80d5049232ec08880830532000c413861f0806168c2d98302800b002c0098199067e002462d8505000a233451282bf06550016005800915b6006c41d8019004200340098199067e00bc002834b029a0de2004c01b1076002c00c8021001a004c0cc833f0012044c011808d15d222e401288cd0a2a0d2c6968636804b004c0cc832b198a0af2011c01b1076004c0cc833f001600e416d88cd0655006e00580190042004c0cc833f0036008c13482db0a562e3c1958de900c1008e00c800d0026066419f80090226006c046843b0069006e6b6800b003200840118b8d0035008e00580190042006c006801303320cfc00481130a520ba404688b8804300340098199067e00240898d29181e023462e401b801a004c0cc833f0032006c1b4843b001600bc0028d95119a0eb428a834b0c720cbc48f8841004a04e42e5802a8037069421d800d0026005c05580050f4a068c0ae4019802600340cc833f0012043c0058d2504960a6414885790a66175c46681a9157a16dc28f80931bae02bc41d82b516ae179c5c78de901320f941b481a51079002e005801385760032005c037001a002c138827b0136004c31c80b30042019c14a4013801609ec1388013013606640068005016600845c78de905de00b458d83e51a0233bc071863e801702cc0108295001602ea00bc1070019004e0cc833f033220240068005016600845c78de9002e297c0c8827b02a211241f28b5a801b003401080b3052a02ec005827b005a06e2006c01315d2003400c8d2918d202f404e8bd8803300340098ae912e220ec00d801915d209cc19a8b7101ed0066009800d008e2ba44b88033001e006425f84c115ce010469680308033004c574801b001a138c31d800903c22104023800f09f2088c00184f70192008c05981e7004e0a0c2698289156a023c11080f1003205aa013c5bd187a159a011c75d004e16f40118d8901421162013c4d30af20ec41c585b6801b006c009803315d2066400680290076319c007863f171e37a430e83ed104e009c2da829307fe07fc69d403b95f60662006c199003600bc6db800d001e057c31f4033826200f200dc63d0076004c00d8529040a001c31e8199001e2bbc5c788a7118a) (q (ReplayFast.packedGroup 2 0xa41958de9171e00341f585250ae607a403440018026002c0028011005203540048ae9002e02cc41b8a23000601dc5dc812b0a3e000405a87ff038a1ec2000c00d000e00041e882791495001e4a68241126d000e006800500260664005800900520cac2948205000e00540018281040500560098104800f) (ReplayFast.packedGroup 1 0x71105e003c0028013001600a40cc832b0006319c5c78de907d60002001c013033200041e5800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19138 : (runProg 6 (evenMask 217) (s19138,get4 s19138 0) p19138).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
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
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h60 h62 h64 h78 h87 h88 h91 h94 h104 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4505 u27 27) u62 62) u91 91) u126 126)
  have u81 := (R (R (R (R Z4506 u27 27) u62 62) u91 91) u126 126)
  have u33 := (R (R (R (R Z4507 u27 27) u62 62) u91 91) u126 126)
  have u97 := (R (R (R (R Z4508 u27 27) u62 62) u91 91) u126 126)
  have u14 := (R (R (R (R (R Z5136 u27 27) u62 62) u78 78) u91 91) u126 126)
  have good : Claims4 f s19138 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5417 u62 62) u126 126),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z930 u81 81) u86 86),Z7451,(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,(R Z2047 u104 104),(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨Z185,(R Z5984 u88 88),Z185,Z185⟩,⟨(R u87 Z1186 87),(R (R Z7774 u30 30) u94 94),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2243 43),Z3460⟩,⟨⟨Z369,(R (R (R Z6820 u30 30) u88 88) u94 94),Z369,Z369⟩,(R u60 Z1431 60),(R u113 Z2506 113),Z3828⟩,⟨⟨Z596,(R Z7227 u88 88),Z596,Z596⟩,(R Z1781 u97 97),Z2734,Z4936⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5654 u27 27) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z991,(R (R (R Z7569 u30 30) u88 88) u94 94),Z991,Z991⟩,Z2064,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z232 65),(R Z6286 u16 16),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u22 Z1215 22),(R u45 Z2299 45),Z3581⟩,⟨⟨Z429,(R Z6919 u16 16),Z429,Z429⟩,Z1505,(R u113 Z2553 113),Z3885⟩,⟨⟨Z618,Z7283,Z618,Z618⟩,Z1853,Z2815,Z5042⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5703 u27 27) u62 62) u91 91) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1007,(R (R Z7646 u88 88) u104 104),Z1007,Z1007⟩,Z2177,(R u128 (R (R Z3312 u124 124) u126 126) 128)⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z6469 u88 88) u104 104),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,(R Z1305 u81 81),(R u109 Z2326 109),Z3652⟩,⟨⟨Z489,Z6990,Z489,Z489⟩,Z1601,(R u113 Z2617 113),(R (R Z4826 u27 27) u91 91)⟩,⟨⟨(R Z746 u16 16),(R (R Z7338 u16 16) u88 88),(R Z746 u16 16),(R Z746 u16 16)⟩,(R u109 Z1918 109),Z2846,(R (R Z5248 u27 27) u91 91)⟩⟩,⟨⟨⟨Z164,Z5801,Z164,Z164⟩,⟨Z1042,Z7693,Z1042,Z1042⟩,(R u43 Z2224 43),Z3390⟩,⟨⟨Z341,(R (R Z6722 u30 30) u94 94),Z341,Z341⟩,Z1341,(R u45 (R u43 Z2395 43) 45),Z3758⟩,⟨⟨(R u43 Z530 43),(R Z7070 u88 88),(R u43 Z530 43),(R u43 Z530 43)⟩,(R u128 Z1658 128),(R Z2676 u124 124),Z4872⟩,⟨⟨Z813,(R Z7399 u88 88),Z813,Z813⟩,Z1988,(R u113 Z2928 113),Z5348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R (R Z5596 u27 27) u62 62) u91 91) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z934 u81 81) u86 86),(R (R Z7456 u30 30) u94 94),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,Z2052,(R u60 Z3056 60)⟩,⟨⟨Z189,(R (R Z6068 u30 30) u94 94),Z189,Z189⟩,⟨(R u87 Z1190 87),(R (R (R Z7782 u30 30) u94 94) u104 104),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2247 43),Z3495⟩,⟨⟨(R Z377 u16 16),(R (R Z6849 u30 30) u94 94),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1450,(R u113 Z2512 113),Z3858⟩,⟨⟨Z604,(R Z7234 u88 88),Z604,Z604⟩,(R u107 Z1815 107),(R (R Z2782 u86 86) u126 126),(R (R Z4979 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z5661 u27 27) u62 62) u91 91) u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z995,Z7595,Z995,Z995⟩,Z2068,(R Z3234 u64 64)⟩,⟨⟨Z244,(R (R Z6314 u30 30) u94 94),Z244,Z244⟩,Z1219,(R u45 Z2309 45),Z3610⟩,⟨⟨Z455,(R Z6928 u16 16),Z455,Z455⟩,Z1510,(R u113 Z2557 113),Z4746⟩,⟨⟨(R u109 Z657 109),(R (R Z7295 u16 16) u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1861,(R u87 Z2820 87),(R (R Z5056 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5745 u62 62) u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1018,(R (R (R Z7652 u30 30) u88 88) u94 94),Z1018,Z1018⟩,Z2201,Z3321⟩,⟨⟨Z318,Z6552,Z318,Z318⟩,Z1310,(R u45 Z2330 45),Z3677⟩,⟨⟨Z501,(R (R Z7002 u30 30) u94 94),Z501,Z501⟩,Z1608,(R u60 Z2646 60),(R (R Z4838 u27 27) u91 91)⟩,⟨⟨Z752,(R (R (R Z7353 u16 16) u30 30) u94 94),Z752,Z752⟩,(R Z1939 u97 97),Z2853,(R (R (R (R Z5256 u27 27) u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨Z172,Z5818,Z172,Z172⟩,⟨(R u22 Z1096 22),Z7728,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u107 Z2228 107),Z3403⟩,⟨⟨(R u87 Z345 87),(R Z6764 u16 16),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1348,(R u109 (R u107 Z2421 107) 109),Z3762⟩,⟨⟨(R u107 Z551 107),(R (R Z7140 u30 30) u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1731,(R Z2680 u124 124),(R (R Z4881 u62 62) u126 126)⟩,⟨⟨Z823,(R (R Z7414 u30 30) u94 94),Z823,Z823⟩,(R Z1992 u104 104),(R u60 Z2949 60),(R (R Z5358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5618,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z960 u17 17) u27 27),(R Z7502 u88 88),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,Z2056,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z193,(R (R Z6200 u30 30) u94 94),Z193,Z193⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R Z7788 u30 30) u94 94),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,(R u43 Z2251 43),Z3503⟩,⟨⟨Z384,(R Z6885 u16 16),Z384,Z384⟩,(R (R Z1461 u91 91) u124 124),(R u49 Z2525 49),Z3863⟩,⟨⟨Z609,Z7244,Z609,Z609⟩,(R u107 Z1828 107),(R (R Z2786 u86 86) u126 126),(R (R Z4992 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5671 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z999,(R (R Z7600 u30 30) u94 94),Z999,Z999⟩,(R u45 (R u43 Z2103 43) 45),(R u128 Z3241 128)⟩,⟨⟨(R u22 (R u14 Z261 14) 22),Z6364,(R u22 (R u14 Z261 14) 22),(R u22 (R u14 Z261 14) 22)⟩,(R (R Z1276 u17 17) u27 27),(R u109 Z2313 109),Z3616⟩,⟨⟨(R u14 Z470 14),Z6954,(R u14 Z470 14),(R u14 Z470 14)⟩,(R Z1516 u94 94),(R u49 Z2588 49),Z4779⟩,⟨⟨(R u109 Z664 109),(R Z7305 u16 16),(R u109 Z664 109),(R u109 Z664 109)⟩,(R Z1884 u104 104),(R u87 Z2831 87),(R (R Z5206 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5772 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1029,(R (R (R Z7656 u30 30) u88 88) u94 94),Z1029,Z1029⟩,Z2205,Z3328⟩,⟨⟨(R Z325 u23 23),(R (R Z6584 u30 30) u94 94),(R Z325 u23 23),(R Z325 u23 23)⟩,Z1317,(R u45 (R u14 Z2336 14) 45),Z3708⟩,⟨⟨(R Z508 u78 78),(R (R Z7006 u30 30) u94 94),(R Z508 u78 78),(R Z508 u78 78)⟩,(R u87 Z1618 87),Z2660,(R (R Z4844 u27 27) u91 91)⟩,⟨⟨Z774,(R (R (R (R Z7364 u16 16) u30 30) u94 94) u104 104),Z774,Z774⟩,Z1962,(R Z2866 u64 64),(R (R Z5275 u62 62) u126 126)⟩⟩,⟨⟨⟨Z176,(R (R Z5837 u62 62) u126 126),Z176,Z176⟩,⟨(R u22 Z1102 22),(R (R Z7737 u30 30) u94 94),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2235 107),Z3434⟩,⟨⟨Z354,Z6779,Z354,Z354⟩,(R Z1355 u94 94),(R (R Z2458 u16 16) u64 64),Z3793⟩,⟨⟨Z573,Z7191,Z573,Z573⟩,Z1768,(R u113 Z2713 113),(R (R Z4896 u62 62) u126 126)⟩,⟨⟨(R Z827 u78 78),(R Z7429 u88 88),(R Z827 u78 78),(R Z827 u78 78)⟩,Z2006,Z2992,(R (R Z5380 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5641 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z981 87),Z7526,(R u87 Z981 87),(R u87 Z981 87)⟩,Z2060,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z225 65),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z7823,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,(R u107 Z2272 107),Z3547⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z6907,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,Z1477,(R u113 Z2549 113),Z3880⟩,⟨⟨Z614,Z7255,Z614,Z614⟩,Z1841,Z2804,Z5024⟩⟩,⟨⟨⟨Z87,(R (R (R (R Z5691 u27 27) u62 62) u91 91) u126 126),Z87,Z87⟩,⟨Z1003,(R (R (R Z7634 u30 30) u88 88) u94 94),Z1003,Z1003⟩,(R u109 (R u107 Z2141 107) 109),(R u128 Z3299 128)⟩,⟨⟨Z286,(R Z6456 u88 88),Z286,Z286⟩,Z1299,(R u109 Z2320 109),Z3632⟩,⟨⟨(R u14 Z477 14),(R Z6977 u88 88),(R u14 Z477 14),(R u14 Z477 14)⟩,Z1582,(R u113 Z2605 113),Z4792⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z7320 u16 16) u88 88),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,(R Z1889 u104 104),Z2840,Z5243⟩⟩,⟨⟨⟨Z159,Z5791,Z159,Z159⟩,⟨(R Z1037 u88 88),(R (R Z7676 u88 88) u104 104),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u43 Z2216 43),Z3353⟩,⟨⟨(R u87 Z332 87),(R (R Z6594 u30 30) u94 94),(R u87 Z332 87),(R u87 Z332 87)⟩,Z1327,(R u109 Z2360 109),Z3719⟩,⟨⟨(R u43 Z516 43),Z7032,(R u43 Z516 43),(R u43 Z516 43)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),Z2667,Z4860⟩,⟨⟨Z809,(R (R (R Z7368 u16 16) u30 30) u94 94),Z809,Z809⟩,Z1976,(R u128 Z2877 128),(R (R Z5308 u62 62) u126 126)⟩⟩,⟨⟨⟨Z181,(R (R Z5871 u62 62) u126 126),Z181,Z181⟩,⟨(R u22 Z1111 22),Z7759,(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u107 Z2239 107),Z3452⟩,⟨⟨Z360,(R Z6794 u88 88),Z360,Z360⟩,Z1413,(R u128 Z2480 128),Z3818⟩,⟨⟨(R Z588 u16 16),Z7216,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1774,(R u113 Z2720 113),Z4929⟩,⟨⟨(R Z907 u17 17),(R (R Z7435 u30 30) u94 94),(R Z907 u17 17),(R Z907 u17 17)⟩,Z2021,(R Z2996 u124 124),(R (R Z5388 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5587 u27 27) u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z931 u81 81) u86 86),(R (R Z7453 u30 30) u94 94),(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,Z2048,(R u107 Z3037 107)⟩,⟨⟨Z186,Z5992,Z186,Z186⟩,⟨(R u87 Z1187 87),(R (R (R Z7776 u30 30) u94 94) u104 104),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u43 Z2244 43),Z3462⟩,⟨⟨Z372,(R Z6824 u88 88),Z372,Z372⟩,(R u60 Z1432 60),(R u113 Z2507 113),Z3829⟩,⟨⟨Z599,(R Z7228 u88 88),Z599,Z599⟩,(R Z1782 u97 97),(R u22 Z2750 22),(R (R Z4940 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5655 u27 27) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z992,Z7578,Z992,Z992⟩,Z2065,(R Z3153 u126 126)⟩,⟨⟨(R u65 Z233 65),Z6296,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u22 Z1216 22),(R u45 Z2300 45),Z3585⟩,⟨⟨(R u65 Z437 65),(R (R Z6920 u16 16) u88 88),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1506,(R u113 Z2554 113),Z4734⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z7288,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1856,(R u87 Z2817 87),(R (R Z5045 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5707 u27 27) u62 62) u91 91) u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1008,(R Z7647 u88 88),Z1008,Z1008⟩,Z2178,(R u128 (R (R Z3313 u124 124) u126 126) 128)⟩,⟨⟨Z300,(R (R Z6472 u88 88) u104 104),Z300,Z300⟩,(R (R Z1306 u81 81) u91 91),(R u109 Z2327 109),Z3654⟩,⟨⟨Z495,(R (R Z6992 u30 30) u94 94),Z495,Z495⟩,Z1602,Z2626,Z4828⟩,⟨⟨(R Z747 u16 16),(R (R Z7339 u16 16) u88 88),(R Z747 u16 16),(R Z747 u16 16)⟩,(R u109 Z1924 109),Z2847,(R (R Z5249 u27 27) u91 91)⟩⟩,⟨⟨⟨Z165,Z5807,Z165,Z165⟩,⟨(R u87 Z1082 87),Z7695,(R u87 Z1082 87),(R u87 Z1082 87)⟩,(R u43 Z2225 43),Z3392⟩,⟨⟨(R u87 Z342 87),Z6726,(R u87 Z342 87),(R u87 Z342 87)⟩,Z1342,(R u109 (R u107 Z2409 107) 109),Z3759⟩,⟨⟨(R u107 Z542 107),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u128 Z1661 128),Z2677,Z4876⟩,⟨⟨Z820,Z7401,Z820,Z820⟩,Z1989,(R u113 Z2937 113),(R (R Z5353 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5597 u27 27) u91 91),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R (R Z7457 u30 30) u94 94),Z936,Z936⟩,Z2053,(R u60 Z3067 60)⟩,⟨⟨Z190,(R Z6077 u104 104),Z190,Z190⟩,⟨(R u87 Z1191 87),(R (R (R Z7783 u30 30) u94 94) u104 104),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u60 (R u43 Z2248 43) 60),Z3498⟩,⟨⟨(R Z379 u16 16),(R (R (R Z6850 u30 30) u94 94) u104 104),(R Z379 u16 16),(R Z379 u16 16)⟩,Z1451,(R u113 Z2515 113),Z3859⟩,⟨⟨Z605,(R Z7236 u88 88),Z605,Z605⟩,(R u107 Z1818 107),(R Z2783 u86 86),(R (R Z4989 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5662 u27 27) u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z996,(R (R Z7597 u30 30) u94 94),Z996,Z996⟩,Z2069,(R Z3235 u64 64)⟩,⟨⟨Z247,(R (R Z6316 u30 30) u94 94),Z247,Z247⟩,Z1221,(R u45 Z2310 45),Z3613⟩,⟨⟨Z459,(R (R Z6937 u30 30) u94 94),Z459,Z459⟩,(R Z1513 u94 94),(R u113 Z2558 113),Z4768⟩,⟨⟨(R u109 Z659 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1862,(R u87 Z2822 87),(R (R Z5196 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5752 u62 62) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1019,(R (R (R Z7653 u30 30) u88 88) u94 94),Z1019,Z1019⟩,Z2202,Z3322⟩,⟨⟨(R Z321 u23 23),(R (R Z6574 u30 30) u94 94),(R Z321 u23 23),(R Z321 u23 23)⟩,Z1311,(R u45 Z2331 45),Z3680⟩,⟨⟨Z505,(R (R (R Z7003 u30 30) u94 94) u104 104),Z505,Z505⟩,(R u87 Z1612 87),Z2647,(R (R Z4839 u27 27) u91 91)⟩,⟨⟨Z764,(R Z7360 u16 16),Z764,Z764⟩,Z1943,Z2856,(R (R Z5257 u27 27) u91 91)⟩⟩,⟨⟨⟨Z173,Z5819,Z173,Z173⟩,⟨(R u22 Z1098 22),(R (R Z7733 u30 30) u94 94),(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u107 Z2229 107),Z3418⟩,⟨⟨(R u87 Z346 87),(R (R Z6767 u16 16) u88 88),(R u87 Z346 87),(R u87 Z346 87)⟩,Z1349,Z2435,Z3763⟩,⟨⟨(R u107 Z556 107),(R (R Z7141 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1742,Z2681,Z4884⟩,⟨⟨(R Z824 u78 78),(R Z7424 u88 88),(R Z824 u78 78),(R Z824 u78 78)⟩,(R Z1993 u104 104),(R u60 Z2960 60),(R (R Z5359 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z5621,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u87 Z968 87),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2057,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u1 Z195 1),(R Z6236 u16 16),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z7791 u30 30) u94 94),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,(R u60 (R u43 Z2252 43) 60),Z3506⟩,⟨⟨Z390,(R Z6895 u104 104),Z390,Z390⟩,(R (R Z1462 u91 91) u124 124),(R u49 Z2526 49),Z3866⟩,⟨⟨Z611,Z7246,Z611,Z611⟩,(R u107 Z1830 107),Z2787,(R (R (R (R Z5000 u27 27) u62 62) u91 91) u126 126)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5673 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1000,(R (R Z7601 u30 30) u94 94),Z1000,Z1000⟩,(R u45 (R u43 Z2115 43) 45),(R u128 Z3242 128)⟩,⟨⟨(R u14 Z262 14),Z6384,(R u14 Z262 14),(R u14 Z262 14)⟩,Z1286,(R u109 Z2315 109),Z3618⟩,⟨⟨(R u14 Z471 14),(R (R Z6962 u30 30) u94 94),(R u14 Z471 14),(R u14 Z471 14)⟩,Z1572,(R u113 Z2602 113),(R (R Z4782 u62 62) u126 126)⟩,⟨⟨(R Z665 u78 78),(R (R Z7308 u16 16) u88 88),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1885 u104 104),(R u87 Z2832 87),(R (R Z5235 u27 27) u91 91)⟩⟩,⟨⟨⟨Z139,(R (R Z5777 u62 62) u126 126),Z139,Z139⟩,⟨Z1030,(R (R (R Z7657 u30 30) u88 88) u94 94),Z1030,Z1030⟩,Z2206,Z3339⟩,⟨⟨Z328,(R (R Z6586 u30 30) u94 94),Z328,Z328⟩,Z1321,(R u45 (R u14 Z2338 14) 45),Z3710⟩,⟨⟨(R Z510 u78 78),(R (R Z7007 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1621 u91 91),Z2661,(R (R (R (R Z4847 u27 27) u62 62) u91 91) u126 126)⟩,⟨⟨Z775,(R (R (R Z7365 u16 16) u30 30) u94 94),Z775,Z775⟩,Z1965,Z2867,Z5281⟩⟩,⟨⟨⟨Z177,Z5843,Z177,Z177⟩,⟨(R u22 Z1105 22),(R (R Z7739 u30 30) u94 94),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u107 Z2236 107),Z3437⟩,⟨⟨Z356,(R Z6781 u88 88),Z356,Z356⟩,(R Z1356 u94 94),(R (R Z2459 u16 16) u64 64),Z3794⟩,⟨⟨Z579,Z7192,Z579,Z579⟩,Z1769,(R u113 Z2714 113),Z4897⟩,⟨⟨(R Z829 u78 78),(R Z7430 u88 88),(R Z829 u78 78),(R Z829 u78 78)⟩,Z2017,(R (R Z2993 u124 124) u126 126),Z5383⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5645 u62 62) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z986 u81 81) u91 91),Z7527,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2061,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z226 65),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u22 Z1212 22),(R Z7835 u104 104),(R u22 Z1212 22),(R u22 Z1212 22)⟩,(R u107 Z2273 107),Z3550⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z6908 u30 30) u94 94),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,(R Z1490 u30 30),(R u113 Z2550 113),Z3881⟩,⟨⟨Z615,(R (R Z7261 u30 30) u94 94),Z615,Z615⟩,Z1847,(R Z2810 u23 23),(R (R Z5027 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z5696 u27 27) u62 62) u91 91) u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1004,(R Z7639 u88 88),Z1004,Z1004⟩,Z2155,(R u128 Z3300 128)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R (R Z6458 u30 30) u88 88) u94 94),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R (R Z1301 u81 81) u91 91),(R u109 Z2321 109),Z3633⟩,⟨⟨(R u14 Z478 14),(R Z6978 u88 88),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1588,(R u113 Z2612 113),Z4794⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R Z7323 u16 16) u30 30) u94 94),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1890,Z2841,(R (R Z5245 u62 62) u126 126)⟩⟩,⟨⟨⟨Z160,Z5792,Z160,Z160⟩,⟨(R Z1038 u88 88),(R Z7680 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2221 43),Z3357⟩,⟨⟨(R u87 Z334 87),(R (R Z6596 u30 30) u94 94),(R u87 Z334 87),(R u87 Z334 87)⟩,Z1335,(R u45 (R u43 Z2383 43) 45),Z3733⟩,⟨⟨(R u43 Z519 43),(R (R Z7056 u16 16) u88 88),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2670,Z4868⟩,⟨⟨Z810,(R Z7388 u16 16),Z810,Z810⟩,Z1979,(R (R Z2889 u88 88) u104 104),(R (R Z5312 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,(R Z5968 u16 16),Z182,Z182⟩,⟨(R u22 Z1114 22),Z7764,(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u107 Z2240 107),Z3454⟩,⟨⟨Z363,Z6796,Z363,Z363⟩,Z1425,(R Z2483 u104 104),Z3823⟩,⟨⟨(R Z590 u16 16),Z7217,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1775,(R u113 Z2725 113),Z4930⟩,⟨⟨Z923,Z7442,Z923,Z923⟩,(R Z2043 u104 104),(R Z2997 u126 126),Z5389⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5588 u27 27) u91 91),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z932 u81 81) u86 86),(R (R Z7454 u30 30) u94 94),(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,Z2050,(R u107 Z3042 107)⟩,⟨⟨Z187,Z6012,Z187,Z187⟩,⟨(R u87 Z1188 87),(R (R Z7777 u30 30) u94 94),(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u60 (R u43 Z2245 43) 60),Z3465⟩,⟨⟨(R Z374 u16 16),(R (R Z6839 u30 30) u94 94),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u60 Z1433 60),(R u113 Z2508 113),Z3830⟩,⟨⟨Z602,(R (R (R Z7229 u30 30) u88 88) u94 94),Z602,Z602⟩,Z1784,Z2763,Z4943⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5656 u27 27) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z993,Z7586,Z993,Z993⟩,Z2066,Z3211⟩,⟨⟨(R u65 Z237 65),(R Z6304 u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u22 Z1217 22),(R u45 Z2301 45),Z3591⟩,⟨⟨(R u65 Z440 65),(R (R (R Z6923 u16 16) u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1507,(R u113 Z2555 113),Z4735⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z7293 u16 16),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,Z1858,Z2818,(R (R Z5049 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5730 u62 62) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1009,(R Z7648 u88 88),Z1009,Z1009⟩,Z2193,(R u128 (R (R Z3316 u124 124) u126 126) 128)⟩,⟨⟨Z309,(R Z6476 u88 88),Z309,Z309⟩,Z1307,(R u109 Z2328 109),Z3656⟩,⟨⟨Z499,Z6999,Z499,Z499⟩,(R u87 Z1606 87),Z2628,Z4830⟩,⟨⟨(R Z748 u16 16),(R (R Z7340 u16 16) u88 88),(R Z748 u16 16),(R Z748 u16 16)⟩,(R u109 Z1925 109),Z2850,(R (R Z5251 u27 27) u91 91)⟩⟩,⟨⟨⟨Z166,(R (R Z5812 u62 62) u126 126),Z166,Z166⟩,⟨(R u87 Z1083 87),(R (R Z7701 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,(R u107 Z2226 107),Z3393⟩,⟨⟨(R u87 Z343 87),(R Z6732 u16 16),(R u87 Z343 87),(R u87 Z343 87)⟩,Z1343,(R u109 (R u107 Z2419 107) 109),Z3760⟩,⟨⟨(R u107 Z545 107),(R (R Z7112 u88 88) u104 104),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u128 Z1670 128),(R Z2678 u124 124),Z4878⟩,⟨⟨Z821,(R (R Z7402 u30 30) u94 94),Z821,Z821⟩,(R Z1990 u104 104),Z2942,(R (R Z5354 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5606 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z7459 u30 30) u94 94),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,Z2054,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z191,(R Z6170 u16 16),Z191,Z191⟩,⟨(R u87 Z1192 87),(R (R (R Z7784 u30 30) u94 94) u104 104),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2249 43),Z3500⟩,⟨⟨Z380,(R (R Z6851 u30 30) u94 94),Z380,Z380⟩,Z1453,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3860⟩,⟨⟨Z606,Z7238,Z606,Z606⟩,(R u107 Z1819 107),(R (R Z2784 u86 86) u126 126),Z4990⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5667 u27 27) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z997,(R (R Z7598 u30 30) u94 94),Z997,Z997⟩,Z2073,(R Z3236 u64 64)⟩,⟨⟨(R u14 Z249 14),Z6332,(R u14 Z249 14),(R u14 Z249 14)⟩,(R Z1226 u23 23),(R u45 Z2311 45),Z3614⟩,⟨⟨(R u14 Z460 14),(R Z6947 u88 88),(R u14 Z460 14),(R u14 Z460 14)⟩,(R Z1514 u94 94),(R u49 Z2576 49),Z4771⟩,⟨⟨(R u109 Z660 109),(R Z7300 u16 16),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1863,(R u87 Z2823 87),Z5199⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5759 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1024,(R (R (R (R Z7654 u30 30) u88 88) u94 94) u104 104),Z1024,Z1024⟩,Z2203,Z3326⟩,⟨⟨(R Z323 u23 23),(R (R Z6576 u30 30) u94 94),(R Z323 u23 23),(R Z323 u23 23)⟩,Z1315,(R u45 (R u14 Z2333 14) 45),Z3684⟩,⟨⟨(R Z506 u78 78),(R (R Z7004 u30 30) u94 94),(R Z506 u78 78),(R Z506 u78 78)⟩,(R u87 Z1613 87),(R u60 Z2648 60),(R (R Z4841 u27 27) u91 91)⟩,⟨⟨Z772,(R (R (R Z7362 u16 16) u30 30) u94 94),Z772,Z772⟩,Z1955,Z2859,(R (R Z5266 u62 62) u126 126)⟩⟩,⟨⟨⟨Z174,Z5828,Z174,Z174⟩,⟨(R u22 Z1099 22),(R (R (R Z7735 u30 30) u94 94) u104 104),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2230 107),Z3432⟩,⟨⟨Z348,(R (R (R Z6770 u16 16) u30 30) u94 94),Z348,Z348⟩,Z1353,(R Z2456 u64 64),Z3764⟩,⟨⟨(R Z559 u91 91),(R Z7173 u16 16),(R Z559 u91 91),(R Z559 u91 91)⟩,(R Z1754 u33 33),(R u113 Z2708 113),Z4885⟩,⟨⟨(R Z825 u78 78),(R (R (R Z7425 u30 30) u88 88) u94 94),(R Z825 u78 78),(R Z825 u78 78)⟩,Z1994,(R u60 Z2962 60),(R (R (R (R Z5361 u27 27) u62 62) u91 91) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5623 u62 62) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z969 87),(R Z7507 u88 88),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2058,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u1 Z206 1),(R Z6240 u16 16),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R Z7792 u30 30) u94 94),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,(R u107 Z2269 107),Z3533⟩,⟨⟨(R Z400 u88 88),(R Z6905 u88 88),(R Z400 u88 88),(R Z400 u88 88)⟩,(R (R Z1463 u91 91) u124 124),(R u49 Z2528 49),Z3868⟩,⟨⟨Z612,(R (R Z7248 u30 30) u94 94),Z612,Z612⟩,(R Z1833 u97 97),Z2795,Z5004⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5678 u27 27) u62 62) u91 91) u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1001,(R (R Z7603 u30 30) u94 94),Z1001,Z1001⟩,(R u109 (R u107 Z2129 107) 109),Z3263⟩,⟨⟨(R u22 (R u14 Z267 14) 22),(R (R Z6414 u30 30) u94 94),(R u22 (R u14 Z267 14) 22),(R u22 (R u14 Z267 14) 22)⟩,Z1287,(R u109 Z2316 109),Z3619⟩,⟨⟨(R u14 Z472 14),(R Z6971 u88 88),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1575,(R u113 Z2603 113),Z4788⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R Z7311 u16 16) u30 30) u94 94),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,(R Z1886 u104 104),(R u87 Z2833 87),Z5238⟩⟩,⟨⟨⟨Z141,(R (R Z5781 u62 62) u126 126),Z141,Z141⟩,⟨Z1031,(R (R (R Z7658 u30 30) u88 88) u94 94),Z1031,Z1031⟩,(R u43 Z2213 43),Z3351⟩,⟨⟨(R u87 Z329 87),(R (R Z6588 u30 30) u94 94),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1322,(R u109 Z2356 109),Z3715⟩,⟨⟨(R Z511 u78 78),(R Z7023 u104 104),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1625,Z2664,(R (R Z4848 u27 27) u91 91)⟩,⟨⟨Z776,(R (R (R Z7366 u16 16) u30 30) u94 94),Z776,Z776⟩,Z1967,(R u128 Z2868 128),(R (R Z5301 u62 62) u126 126)⟩⟩,⟨⟨⟨Z178,(R (R Z5858 u62 62) u126 126),Z178,Z178⟩,⟨(R u22 Z1107 22),(R Z7754 u104 104),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u107 Z2237 107),Z3439⟩,⟨⟨Z357,(R (R Z6784 u30 30) u94 94),Z357,Z357⟩,(R Z1358 u94 94),(R (R Z2460 u16 16) u64 64),Z3799⟩,⟨⟨(R Z586 u16 16),(R (R Z7193 u30 30) u94 94),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1770,(R u113 Z2718 113),Z4924⟩,⟨⟨Z883,(R Z7431 u88 88),Z883,Z883⟩,Z2018,(R (R Z2994 u124 124) u126 126),Z5385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5648 u62 62) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z7535 u30 30) u94 94),Z989,Z989⟩,Z2062,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z227 65),(R Z6266 u16 16),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u22 Z1213 22),(R Z7838 u104 104),(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u107 Z2275 107),Z3553⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z6915,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,Z1503,(R u113 Z2551 113),Z3882⟩,⟨⟨Z616,(R (R Z7263 u30 30) u94 94),Z616,Z616⟩,Z1849,(R Z2811 u23 23),(R (R Z5034 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R (R Z5700 u27 27) u62 62) u91 91) u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,(R Z7641 u88 88),Z1005,Z1005⟩,Z2175,(R u128 Z3310 128)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R (R Z6460 u30 30) u88 88) u94 94),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,(R (R Z1302 u81 81) u91 91),(R u109 Z2324 109),Z3639⟩,⟨⟨Z483,Z6982,Z483,Z483⟩,(R (R Z1594 u23 23) u27 27),(R u113 Z2614 113),(R (R Z4797 u62 62) u126 126)⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,(R u45 Z1892 45),Z2843,Z5246⟩⟩,⟨⟨⟨Z161,Z5797,Z161,Z161⟩,⟨(R Z1040 u88 88),(R Z7683 u88 88),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u43 Z2222 43),Z3359⟩,⟨⟨(R u87 Z336 87),Z6717,(R u87 Z336 87),(R u87 Z336 87)⟩,Z1336,(R u45 (R u43 Z2393 43) 45),Z3735⟩,⟨⟨(R u43 Z521 43),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u43 Z521 43),(R u43 Z521 43)⟩,(R (R Z1650 u16 16) u64 64),Z2673,Z4869⟩,⟨⟨Z811,(R Z7389 u16 16),Z811,Z811⟩,Z1986,(R u113 Z2921 113),(R (R Z5340 u27 27) u91 91)⟩⟩,⟨⟨⟨Z183,Z5972,Z183,Z183⟩,⟨(R (R u22 Z1120 22) u30 30),(R (R Z7771 u30 30) u94 94),(R (R u22 Z1120 22) u30 30),(R (R u22 Z1120 22) u30 30)⟩,(R u107 Z2241 107),Z3456⟩,⟨⟨Z365,Z6801,Z365,Z365⟩,(R u60 Z1426 60),(R u49 Z2495 49),Z3825⟩,⟨⟨(R Z591 u16 16),(R (R Z7218 u30 30) u94 94),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1779 u97 97),(R u113 Z2726 113),Z4933⟩,⟨⟨Z924,(R (R Z7444 u30 30) u94 94),Z924,Z924⟩,(R Z2044 u104 104),(R (R Z2998 u124 124) u126 126),Z5398⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5593 u27 27) u91 91),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u81 81),(R (R (R Z7455 u30 30) u94 94) u104 104),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2051,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z188,(R (R Z6066 u30 30) u94 94),Z188,Z188⟩,⟨(R u87 Z1189 87),(R (R Z7778 u30 30) u94 94),(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2246 43),Z3467⟩,⟨⟨(R Z375 u16 16),Z6843,(R Z375 u16 16),(R Z375 u16 16)⟩,(R Z1434 u27 27),(R u113 Z2511 113),Z3854⟩,⟨⟨Z603,(R Z7233 u88 88),Z603,Z603⟩,(R u43 Z1789 43),Z2772,Z4947⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5658 u27 27) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z994,(R (R Z7588 u30 30) u94 94),Z994,Z994⟩,Z2067,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z239 65),Z6312,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,(R u45 Z2308 45),Z3609⟩,⟨⟨(R u65 Z449 65),(R (R Z6926 u16 16) u104 104),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1509,(R u113 Z2556 113),Z4743⟩,⟨⟨(R u45 Z634 45),(R Z7294 u16 16),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1859,Z2819,(R (R Z5052 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5741 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1017,(R Z7650 u88 88),Z1017,Z1017⟩,Z2200,Z3317⟩,⟨⟨Z315,(R Z6545 u104 104),Z315,Z315⟩,Z1309,Z2329,Z3672⟩,⟨⟨Z500,(R (R Z7001 u30 30) u94 94),Z500,Z500⟩,(R u87 Z1607 87),(R u60 Z2645 60),(R (R Z4836 u62 62) u126 126)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,(R u109 Z1931 109),Z2852,(R (R Z5253 u27 27) u91 91)⟩⟩,⟨⟨⟨Z167,(R (R Z5816 u62 62) u126 126),Z167,Z167⟩,⟨(R (R Z1093 u81 81) u86 86),(R (R Z7703 u30 30) u94 94),(R (R Z1093 u81 81) u86 86),(R (R Z1093 u81 81) u86 86)⟩,(R u107 Z2227 107),Z3399⟩,⟨⟨Z344,(R (R Z6739 u30 30) u94 94),Z344,Z344⟩,Z1347,(R u109 (R u107 Z2420 107) 109),Z3761⟩,⟨⟨(R u107 Z547 107),(R Z7114 u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,(R (R Z1672 u88 88) u94 94),(R Z2679 u124 124),Z4879⟩,⟨⟨Z822,Z7406,Z822,Z822⟩,(R Z1991 u104 104),Z2946,(R (R Z5356 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5615 u62 62) u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R (R Z7492 u30 30) u94 94),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,Z2055,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨Z192,(R (R Z6198 u30 30) u94 94),Z192,Z192⟩,⟨(R u87 Z1193 87),(R (R Z7787 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u60 (R u43 Z2250 43) 60),Z3501⟩,⟨⟨Z381,(R (R Z6852 u30 30) u94 94),Z381,Z381⟩,Z1456,(R u49 Z2524 49),Z3861⟩,⟨⟨Z608,(R (R Z7239 u30 30) u94 94),Z608,Z608⟩,(R u107 Z1827 107),(R (R Z2785 u86 86) u126 126),(R (R Z4991 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5670 u27 27) u62 62) u91 91) u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z998,(R (R (R Z7599 u30 30) u94 94) u104 104),Z998,Z998⟩,Z2074,(R u128 Z3238 128)⟩,⟨⟨(R u14 Z258 14),(R Z6356 u88 88),(R u14 Z258 14),(R u14 Z258 14)⟩,(R (R Z1275 u17 17) u27 27),(R u45 Z2312 45),Z3615⟩,⟨⟨(R u14 Z466 14),(R (R Z6950 u30 30) u94 94),(R u14 Z466 14),(R u14 Z466 14)⟩,(R Z1515 u94 94),(R u49 Z2579 49),(R (R Z4772 u27 27) u91 91)⟩,⟨⟨(R u109 Z663 109),(R Z7302 u16 16),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1867,(R u87 Z2828 87),Z5204⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5766 u62 62) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1025,(R (R (R Z7655 u30 30) u88 88) u94 94),Z1025,Z1025⟩,Z2204,Z3327⟩,⟨⟨(R Z324 u23 23),(R (R (R Z6580 u30 30) u94 94) u104 104),(R Z324 u23 23),(R Z324 u23 23)⟩,Z1316,(R u45 Z2334 45),Z3696⟩,⟨⟨(R Z507 u78 78),(R (R Z7005 u30 30) u94 94),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1614,Z2651,(R (R Z4843 u27 27) u91 91)⟩,⟨⟨Z773,(R (R (R Z7363 u16 16) u30 30) u94 94),Z773,Z773⟩,Z1959,(R Z2865 u64 64),Z5267⟩⟩,⟨⟨⟨Z175,(R (R Z5833 u62 62) u126 126),Z175,Z175⟩,⟨(R u22 Z1101 22),(R (R Z7736 u30 30) u94 94),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2234 107),Z3433⟩,⟨⟨Z353,(R Z6774 u16 16),Z353,Z353⟩,(R Z1354 u94 94),(R Z2457 u16 16),Z3774⟩,⟨⟨Z565,(R (R (R Z7179 u16 16) u30 30) u94 94),Z565,Z565⟩,(R Z1755 u33 33),(R u113 Z2712 113),Z4894⟩,⟨⟨(R Z826 u78 78),(R Z7427 u88 88),(R Z826 u78 78),(R Z826 u78 78)⟩,(R Z1995 u104 104),Z2982,(R (R Z5362 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5630 u62 62) u126 126),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z972,(R Z7508 u88 88),Z972,Z972⟩,Z2059,(R u45 Z3121 45)⟩,⟨⟨(R u65 Z221 65),(R (R Z6248 u16 16) u88 88),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z7819 u104 104),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,(R u107 Z2270 107),Z3545⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z6906,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1466,(R u49 Z2532 49),Z3875⟩,⟨⟨Z613,Z7253,Z613,Z613⟩,Z1837,Z2801,(R (R Z5010 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5685 u27 27) u62 62) u91 91) u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1002,(R Z7633 u88 88),Z1002,Z1002⟩,(R u109 (R u107 Z2140 107) 109),(R u128 Z3298 128)⟩,⟨⟨Z277,(R (R Z6416 u30 30) u94 94),Z277,Z277⟩,Z1290,(R u109 Z2317 109),Z3620⟩,⟨⟨Z475,(R (R (R Z6973 u30 30) u88 88) u94 94),Z475,Z475⟩,Z1576,(R u113 Z2604 113),Z4790⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R Z7317 u16 16),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,(R Z1888 u104 104),Z2834,Z5240⟩⟩,⟨⟨⟨Z158,Z5789,Z158,Z158⟩,⟨(R Z1036 u88 88),(R Z7669 u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u43 Z2214 43),Z3352⟩,⟨⟨Z331,(R (R Z6592 u30 30) u94 94),Z331,Z331⟩,Z1323,(R u109 Z2357 109),Z3716⟩,⟨⟨Z512,Z7027,Z512,Z512⟩,Z1630,Z2666,Z4854⟩,⟨⟨Z808,(R (R (R Z7367 u16 16) u30 30) u94 94),Z808,Z808⟩,Z1975,(R u128 Z2871 128),(R (R Z5305 u62 62) u126 126)⟩⟩,⟨⟨⟨Z179,(R (R Z5868 u62 62) u126 126),Z179,Z179⟩,⟨(R u22 Z1108 22),(R Z7755 u104 104),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u107 Z2238 107),Z3451⟩,⟨⟨Z359,Z6788,Z359,Z359⟩,(R Z1359 u94 94),(R u128 Z2477 128),Z3800⟩,⟨⟨(R Z587 u16 16),Z7200,(R Z587 u16 16),(R Z587 u16 16)⟩,Z1772,(R u113 Z2719 113),Z4928⟩,⟨⟨(R u22 Z894 22),Z7434,(R u22 Z894 22),(R u22 Z894 22)⟩,Z2020,(R (R Z2995 u124 124) u126 126),Z5386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z5653 u27 27) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,Z7557,Z990,Z990⟩,Z2063,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z231 65),(R Z6276 u16 16),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u22 Z1214 22),Z7844,(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u107 Z2277 107),Z3560⟩,⟨⟨(R u1 Z414 1),(R Z6917 u16 16),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1504,(R u113 Z2552 113),Z3884⟩,⟨⟨Z617,Z7273,Z617,Z617⟩,Z1850,(R Z2812 u23 23),(R (R Z5040 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5701 u27 27) u91 91),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1006,(R (R (R Z7643 u30 30) u88 88) u94 94),Z1006,Z1006⟩,Z2176,(R u128 (R (R Z3311 u124 124) u126 126) 128)⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z6468 u88 88),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,(R (R Z1304 u81 81) u91 91),(R u109 Z2325 109),Z3641⟩,⟨⟨Z488,(R (R Z6983 u30 30) u94 94),Z488,Z488⟩,(R u87 Z1600 87),(R u113 Z2616 113),Z4798⟩,⟨⟨Z724,(R (R (R Z7337 u16 16) u88 88) u104 104),Z724,Z724⟩,(R u45 Z1905 45),Z2844,(R (R Z5247 u27 27) u91 91)⟩⟩,⟨⟨⟨Z162,Z5798,Z162,Z162⟩,⟨(R Z1041 u88 88),(R (R Z7688 u30 30) u94 94),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u43 Z2223 43),Z3382⟩,⟨⟨(R u87 Z340 87),(R Z6719 u88 88),(R u87 Z340 87),(R u87 Z340 87)⟩,Z1337,(R u45 (R u43 Z2394 43) 45),Z3756⟩,⟨⟨(R u43 Z525 43),(R (R Z7062 u16 16) u104 104),(R u43 Z525 43),(R u43 Z525 43)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z2675 u124 124),Z4871⟩,⟨⟨Z812,(R Z7392 u16 16),Z812,Z812⟩,Z1987,(R u113 Z2924 113),Z5343⟩⟩,⟨⟨⟨Z184,Z5976,Z184,Z184⟩,⟨(R u87 Z1185 87),(R (R Z7772 u30 30) u94 94),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2242,Z3458⟩,⟨⟨Z366,(R Z6819 u88 88),Z366,Z366⟩,(R u60 Z1429 60),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3826⟩,⟨⟨Z592,Z7225,Z592,Z592⟩,(R Z1780 u97 97),Z2731,(R (R Z4935 u62 62) u126 126)⟩,⟨⟨Z929,Z7448,Z929,Z929⟩,(R Z2046 u104 104),Z2999,(R (R Z5410 u62 62) u126 126)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19138 ok19138)
