import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s39719 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 57349) (lf 57349)) (node (lf 1008911880453079184) (lf 9297969744653746339864) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 175926223028272) (lf 138551887888456) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401457348688) (lf 1044949473497514064) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 84122371432581) (lf 3391869) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402121) (lf 1008906378532012060) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443753096) (lf 14161313828) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257833) (lf 130849266139184) (lf 15638257833) (lf 15638257833))) (node (node (lf 1225023082331250696) (lf 1135014320561684532) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 92487031319406406334308386) (lf 94569274638376) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573265) (lf 6125057697579801018376) (lf 123709085573265) (lf 123709085573265)) (lf 8389566549)) (node (node (lf 84628054252196339615170568) (lf 7379454313390888255504) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 31339772813353) (lf 105565196386356) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510288969) (lf 127552879132686) (lf 6510288969) (lf 6510288969)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692598437) (lf 7822320290746845429784) (lf 125905692598437) (lf 125905692598437)) (node (lf 117111747322053) (lf 116007603929096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892515) (lf 936838887815708708) (lf 1892515) (lf 1892515))) (node (node (lf 1269899) (lf 878294296514854936) (lf 1269899) (lf 1269899)) (node (lf 1053936882281627786) (lf 954875276826345500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12249124504285802504266) (lf 14966669354) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 16846250155) (lf 11945836594) (lf 16846250155) (lf 16846250155))) (node (node (lf 7748434236364146507923) (lf 954870336271843392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1482805) (lf 9297996775047603634216) (lf 1482805) (lf 1482805)) (node (lf 1728707) (lf 7010528434717234380808) (lf 1728707) (lf 1728707)) (lf 1103514964915290292)) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 138550545711156) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 9002776801278559600660) (lf 680011) (lf 680011)) (lf 3408153))) (node (node (node (lf 13221798021) (lf 3440993) (lf 13221798021) (lf 13221798021)) (node (lf 127005875314855) (lf 864777994168942620) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503794375) (lf 14161133582) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 855775192826708006) (lf 15906709733) (lf 15906709733))) (node (node (lf 112159850840196) (lf 98966985670684) (lf 112159850840196) (lf 112159850840196)) (node (lf 7449485355) (lf 94568603549726) (lf 7449485355) (lf 7449485355)) (node (lf 100949364644900102929465358) (lf 1728568) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484301) (lf 1071971067906097208) (lf 16980484301) (lf 16980484301))) (node (node (lf 117108257235077) (lf 13826023502) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702322458773) (lf 8265096200508301541416) (lf 134702322458773) (lf 134702322458773)) (node (lf 9002984002601856041108) (lf 130851011411976) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 156136825397274) (lf 810731499300290584) (lf 156136825397274) (lf 156136825397274)) (node (lf 855786745484361882) (lf 9298077847537477845046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056395) (lf 91270202916902) (lf 2056395) (lf 2056395)) (lf 3522847))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 810742494416699420) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 10738098232) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040927463) (lf 11408965674) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (node (lf 7449600015) (lf 102265185058846) (lf 7449600015) (lf 7449600015)) (node (lf 44535523123217) (lf 1004417078864248894) (lf 44535523123217) (lf 44535523123217)) (node (lf 1941737) (lf 130857453863016) (lf 1941737) (lf 1941737))) (node (node (lf 10671562903) (lf 9297843639466133225488) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407757334) (lf 123156845821996) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777815) (lf 90169483231246) (lf 1777815) (lf 1777815)) (lf 1711436585663037532)) (node (node (lf 8191075032088930599054) (lf 6641584554839210524696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4228309023) (lf 138550948364346) (lf 4228309023) (lf 4228309023)) (node (lf 15101305037) (lf 130852622024752) (lf 15101305037) (lf 15101305037)) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 7822239225953552613400) (lf 417827) (lf 417827)) (node (lf 12953567392) (lf 123158993305676) (lf 12953567392) (lf 12953567392)) (node (lf 15101272225) (lf 91270471270436) (lf 15101272225) (lf 15101272225))) (node (node (lf 92919001391241) (lf 3539325) (lf 92919001391241) (lf 92919001391241)) (node (lf 1044928033423917192) (lf 900822184887795740) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302214667) (lf 1004417077119418404) (lf 5302214667) (lf 5302214667)) (node (lf 1049465172316979368) (lf 13959299120) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 88520417992841) (lf 13087703092) (lf 88520417992841) (lf 88520417992841)) (node (lf 133602945179827) (lf 7527082322370501181480) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912724066449) (lf 7010501413119470108680) (lf 114912724066449) (lf 114912724066449)) (lf 68727329169461)) (node (node (lf 84122774184073) (lf 94567664025616) (lf 84122774184073) (lf 84122774184073)) (node (lf 35737953558553) (lf 109963242962996) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7674701296663068655630) (lf 5973286937) (lf 5973286937)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3473749) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 112160387203096) (lf 125906229502117) (lf 125906229502117)) (node (lf 117111478853765) (lf 950363984107126792) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990851) (lf 107763145932836) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 878301993096364056) (lf 11476787339) (lf 11476787339)) (node (lf 26941055131685) (lf 1008922871206674460) (lf 26941055131685) (lf 26941055131685)) (node (lf 15906480331) (lf 1728560) (lf 15906480331) (lf 15906480331)) (node (lf 68726792233005) (lf 129754318340146) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 15944596496389) (lf 12885426211) (lf 15944596496389) (lf 15944596496389)) (node (lf 29140480991253) (lf 7822284270745919422504) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 855758700152225800) (lf 64327135043605) (lf 64327135043605)) (lf 974951)) (node (node (lf 2080595987) (lf 9298059812248247402512) (lf 2080595987) (lf 2080595987)) (node (lf 1531963) (lf 7822257256844736544822) (lf 1531963) (lf 1531963)) (node (lf 104576584825608356753915930) (lf 1098959680723943444) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3522841))) (node (node (node (lf 4764803079) (lf 3539297) (lf 4764803079) (lf 4764803079)) (node (lf 1035927981128999074) (lf 954849988058529820) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 15503777927) (lf 1004417075643023374) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 107763280150566) (lf 16443613413) (lf 16443613413))) (node (node (lf 112161729937540) (lf 116559171977244) (lf 112161729937540) (lf 112161729937540)) (node (lf 4228259855) (lf 7822230222052832739358) (lf 4228259855) (lf 4228259855)) (node (lf 113813078204559) (lf 127558314950712) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 127556100358206) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 954846693886673028) (lf 14228676692) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1098977826827436180) (lf 138549740404776) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 729111) (lf 8781505937789120135176) (lf 729111) (lf 729111)) (lf 8255266875)) (node (node (lf 10551960965571011592206) (lf 927825091356753944) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1126002723126591642) (lf 9298113876334496874550) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810525) (lf 936839992696242214) (lf 1810525) (lf 1810525)) (lf 3326245))) (node (node (node (lf 40134926082057) (lf 3309941) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786647049) (lf 837768490630152220) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 116011228725310) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 114360618450986) (lf 16577847527) (lf 16577847527))) (node (node (lf 927828394321764490) (lf 878307491728326696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288702993) (lf 8265006123018195828766) (lf 3288702993) (lf 3288702993)) (node (lf 53331750395921) (lf 1071972722542493758) (lf 53331750395921) (lf 53331750395921)) (node (lf 7852679219) (lf 7674728344649111994430) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 837748699420655632) (lf 12282159251) (lf 12282159251)) (node (lf 135802505322675) (lf 7822239241346715402292) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 78069084061710) (lf 1827015) (lf 1827015)) (lf 16980549869)) (node (node (lf 8191210140077751713934) (lf 7527028270378879615000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911309471) (lf 7822338327135587500096) (lf 105015911309471) (lf 105015911309471)) (node (lf 16980353229) (lf 127554087092280) (lf 16980353229) (lf 16980353229)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 1466531) (lf 7379535382582227583000) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 138552290541646) (lf 1663171) (lf 1663171)) (node (lf 1892581) (lf 93469494558756) (lf 1892581) (lf 1892581))) (node (node (lf 6198790635083801870468) (lf 878294295977984016) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3959791659) (lf 927847081589604380) (lf 3959791659) (lf 3959791659)) (node (lf 15772278987) (lf 122606686961702) (lf 15772278987) (lf 15772278987)) (node (lf 7181262891) (lf 16375513136) (lf 7181262891) (lf 7181262891))) (node (node (lf 14027071633) (lf 954870335600754742) (lf 14027071633) (lf 14027071633)) (node (lf 102816619585683) (lf 6863008542915004121128) (lf 102816619585683) (lf 102816619585683)) (node (lf 15101206729) (lf 747672308692598792) (lf 15101206729) (lf 15101206729)) (lf 134706483601589)) (node (node (lf 119307280490633) (lf 98965710602256) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825655833) (lf 112162266251316) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 87970862727188) (lf 14564368537) (lf 14564368537)) (lf 3408145))) (node (node (node (lf 10000343173) (lf 3424599) (lf 10000343173) (lf 10000343173)) (node (lf 8412526037914533249156) (lf 116558433779736) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 1062972116733624328) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 134151425392676) (lf 7852597349) (lf 7852597349))) (node (node (lf 11611021451) (lf 1135014318682636312) (lf 11611021451) (lf 11611021451)) (node (lf 11611234469) (lf 15033171996) (lf 11611234469) (lf 11611234469)) (node (lf 14832738501) (lf 127557509644336) (lf 14832738501) (lf 14832738501)) (node (lf 16980484331) (lf 13959299128) (lf 16980484331) (lf 16980484331))) (node (node (lf 46731190509573) (lf 918844288233209928) (lf 46731190509573) (lf 46731190509573)) (node (lf 64325255864357) (lf 7527172394363048755240) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007239381) (lf 1071931485487235080) (lf 134705007239381) (lf 134705007239381)) (lf 135805928259766)) (node (node (lf 10671579275) (lf 9298086833846011674640) (lf 10671579275) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 7527136373262611120182) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 2056413) (lf 134150351650836) (lf 2056413) (lf 2056413)) (lf 3473693))) (node (node (node (lf 11208302727) (lf 3309923) (lf 11208302727) (lf 11208302727)) (node (lf 1384489) (lf 810740295393411100) (lf 1384489) (lf 1384489)) (node (lf 57729259986953) (lf 1062972117538930708) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443547813) (lf 130853024677926) (lf 16443547813) (lf 16443547813))) (node (node (lf 5301739535) (lf 1335324) (lf 5301739535) (lf 5301739535)) (node (lf 2886000655) (lf 7822239229252087496734) (lf 2886000655) (lf 2886000655)) (node (lf 8781650092566125297806) (lf 14161674320) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 127556503011396) (lf 16040943823) (lf 16040943823))) (node (node (lf 1237015) (lf 15033172035) (lf 1237015) (lf 1237015)) (node (lf 34638441930803) (lf 98967589650476) (lf 34638441930803) (lf 34638441930803)) (node (lf 974919) (lf 765699907113009166) (lf 974919) (lf 974919)) (lf 16846315707)) (node (node (lf 86441664369572064459407374) (lf 6198817661073102192664) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592315) (lf 138550679928886) (lf 4362592315) (lf 4362592315)) (node (lf 6510321693) (lf 11409817642) (lf 6510321693) (lf 6510321693)) (lf 3211569))) (node (node (node (lf 79791760605869320014209030) (lf 3424633) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 954862082686615580) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 116012436684880) (lf 128107668906181) (lf 128107668906181)) (node (lf 15503777959) (lf 134151828045866) (lf 15503777959) (lf 15503777959))) (node (node (lf 26939175854089) (lf 1008898681950724136) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416605737) (lf 109961766567966) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912858317001) (lf 1099008066416705644) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 9003083069142965534782) (lf 16443662515) (lf 16443662515))) (node (node (lf 6715326495144419672198) (lf 9663905808) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 7084387492795500675124) (lf 135802505322663) (lf 135802505322663)) (node (lf 1630359) (lf 1098956382188994574) (lf 1630359) (lf 1630359)) (lf 2072801)) (node (node (lf 106113677910161) (lf 6641602569237720039448) (lf 106113677910161) (lf 106113677910161)) (node (lf 105565935583390) (lf 8265096213702441074752) (lf 105565935583390) (lf 105565935583390)) (node (lf 778271) (lf 13959954512) (lf 778271) (lf 778271)) (lf 3375425)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 88255274378863047984037892) (lf 7822284261949826400280) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 46734412128261) (lf 138553498501216) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876131) (lf 936838887815643172) (lf 1876131) (lf 1876131))) (node (node (lf 7379454317793767399558) (lf 1135014318145765392) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129205167038635) (lf 12885426204) (lf 129205167038635) (lf 129205167038635)) (node (lf 1679437) (lf 950363986120392742) (lf 1679437) (lf 1679437)) (node (lf 15906726059) (lf 936856480001851440) (lf 15906726059) (lf 15906726059))) (node (node (lf 10403094675) (lf 12483584058) (lf 10403094675) (lf 10403094675)) (node (lf 8929061901273753084066) (lf 9297978760649094119464) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8265082710607389065360) (lf 8781397851398063046664) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 134705544077493)) (node (node (lf 972865490711134356) (lf 8264961079325340647440) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 31339638497305) (lf 9298113875234985246772) (lf 31339638497305) (lf 31339638497305)) (node (lf 1008925627771322520) (lf 90169885884436) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 3522833))) (node (node (node (lf 1351813) (lf 3490139) (lf 1351813) (lf 1351813)) (node (lf 3691307015) (lf 774706000279355420) (lf 3691307015) (lf 3691307015)) (node (lf 8412670172895966150788) (lf 1004393985898496014) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 855775192826642470) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758505093) (lf 13087473688) (lf 13758505093) (lf 13758505093)) (node (lf 129753983303844) (lf 9297915704756752678942) (lf 129753983303844) (lf 129753983303844)) (node (lf 1695823) (lf 134154579509296) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 16375513144) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 99516071190675) (lf 13690830883) (lf 99516071190675) (lf 99516071190675)) (node (lf 11363716797751741415444) (lf 7600977385056530694184) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134704470204565) (lf 107761266884616) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338862694456)) (node (node (lf 837756402512576650) (lf 123154966773776) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911211163) (lf 105565330604086) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826971) (lf 11007164452) (lf 1826971) (lf 1826971)) (lf 3408159))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241189) (lf 927833887449874460) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 122606956314666) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449944167) (lf 1071950177184907306) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365063) (lf 954870333990141982) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449436175) (lf 7084387480700872769566) (lf 7449436175) (lf 7449436175)) (node (lf 44535523156041) (lf 15839518828) (lf 44535523156041) (lf 44535523156041)) (node (lf 1958125) (lf 129756331606096) (lf 1958125) (lf 1958125))) (node (node (lf 2080563207) (lf 684626310076760080) (lf 2080563207) (lf 2080563207)) (node (lf 93694038668630720082395158) (lf 105564659515436) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777875) (lf 882793497424855054) (lf 1777875) (lf 1777875)) (lf 14020088513050675347548)) (node (node (lf 88521357582479) (lf 6862900447727854010392) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 112162668904506) (lf 4362592287) (lf 4362592287)) (node (lf 8389369933) (lf 107762877497392) (lf 8389369933) (lf 8389369933)) (lf 3326259))) (node (node (node (lf 110510650499207) (lf 3539321) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999369) (lf 837769590141796380) (lf 57728185999369) (lf 57728185999369)) (node (lf 7969930299079227113608) (lf 1004396186398179364) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7047258185) (lf 458800) (lf 7047258185) (lf 7047258185))) (node (node (lf 1225005488064806920) (lf 13087637548) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11215908654132547092496) (lf 116558836432926) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 123709085573321) (lf 87970057420808) (lf 123709085573321) (lf 123709085573321)) (lf 9224480056519836713138)) (node (node (lf 31337759285257) (lf 8264852992934283558928) (lf 31337759285257) (lf 31337759285257)) (node (lf 1107986125593821334) (lf 7527136372163099492404) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510288981) (lf 1044913185855307790) (lf 6510288981) (lf 6510288981)) (lf 3260675)) (node (node (lf 123705863905425) (lf 7084360455804573614104) (lf 123705863905425) (lf 123705863905425)) (node (lf 35738356228145) (lf 138551351017536) (lf 35738356228145) (lf 35738356228145)) (node (lf 1843297) (lf 16375873652) (lf 1843297) (lf 1843297)) (lf 3506497))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1008911880453030032) (lf 98966247473176) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1441187619047669808) (lf 9298086866831360507980) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1098992669026058320) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 92918464454789) (lf 3416479) (lf 92918464454789) (lf 92918464454789)) (node (lf 128104447385737) (lf 1135007169977434140) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 14966620196) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 134148203675696) (lf 15638241481) (lf 15638241481))) (node (node (lf 9731956873) (lf 12080021539) (lf 9731956873) (lf 9731956873)) (node (lf 92487031319405306755432466) (lf 6715425583125804515368) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027448465) (lf 738665108900970504) (lf 14027448465) (lf 14027448465)) (lf 8389566517)) (node (node (lf 10330573028832560988168) (lf 7600815242275805528080) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 31339772813337) (lf 7822320306140008218676) (lf 31339772813337) (lf 31339772813337)) (node (lf 794713) (lf 129751902421006) (lf 794713) (lf 794713)) (lf 3547567))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063557) (lf 8265042148516679974936) (lf 99517145063557) (lf 99517145063557)) (node (lf 125907840344261) (lf 122604673695752) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990891) (lf 1044925280483213348) (lf 1990891) (lf 1990891))) (node (node (lf 1400971) (lf 878296495538143256) (lf 1400971) (lf 1400971)) (node (lf 8633913990596238000266) (lf 13690830876) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124504285601153092) (lf 1071979318270083114) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15772246187) (lf 936846584397103154) (lf 15772246187) (lf 15772246187))) (node (node (lf 1220629) (lf 1008911880586788928) (lf 1220629) (lf 1220629)) (node (lf 31339638579237) (lf 102265856147496) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 8781415865796572561416) (lf 1990867) (lf 1990867)) (lf 9298262528114529304756)) (node (node (lf 2080612379) (lf 7379562399781945344016) (lf 2080612379) (lf 2080612379)) (node (lf 4362543129) (lf 7084387493895012302902) (lf 4362543129) (lf 4362543129)) (node (lf 1007691) (lf 9932505108) (lf 1007691) (lf 1007691)) (lf 3424537))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 127004935774343) (lf 900806791724777500) (lf 127004935774343) (lf 127004935774343)) (node (lf 13490512007) (lf 14966439950) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 936839987327336486) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891648376964) (lf 100066497314844) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 4228259879) (lf 6715425577628246376478) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929432590) (lf 1826872) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484269) (lf 1098992666072973368) (lf 16980484269) (lf 16980484269))) (node (node (lf 117110136316053) (lf 1008922877850550356) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517749035156) (lf 116559507521576) (lf 99517749035156) (lf 99517749035156)) (node (lf 9003002017000365523092) (lf 7231979435594699227144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 8389615731)) (node (node (lf 1279072873654468628) (lf 864774695634042904) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1126004372998078634) (lf 112162400469046) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663131) (lf 91270202982438) (lf 1663131) (lf 1663131)) (lf 3195173))) (node (node (node (lf 22541666230281) (lf 3482023) (lf 22541666230281) (lf 22541666230281)) (node (lf 57728185999399) (lf 837764092583575580) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 14966587448) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16577798375) (lf 1098971775351849002) (lf 16577798375) (lf 16577798375))) (node (node (lf 711647915559436422) (lf 13087522846) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 7527136360068471586846) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 53331750412305) (lf 1044957721847988286) (lf 53331750412305) (lf 53331750412305)) (node (lf 1941713) (lf 130857722298476) (lf 1941713) (lf 1941713))) (node (node (lf 10268893319) (lf 83572547584016) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730988573316399126) (lf 138550008840236) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1728711) (lf 91268994875406) (lf 1728711) (lf 1728711)) (lf 16980599029)) (node (node (lf 8191210140627843104918) (lf 6715371531134182948888) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691405495) (lf 7600959383852160712768) (lf 106115691405495) (lf 106115691405495)) (node (lf 16980386013) (lf 11946688562) (lf 16980386013) (lf 16980386013)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3539273) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 8264961083723387158552) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 138552156323916) (lf 565315) (lf 565315)) (node (lf 15101206689) (lf 7010510435711887654948) (lf 15101206689) (lf 15101206689))) (node (node (lf 110511187435657) (lf 3383707) (lf 110511187435657) (lf 110511187435657)) (node (lf 127554691580040) (lf 927843783054671900) (lf 127554691580040) (lf 127554691580040)) (node (lf 13893214411) (lf 1044957720103157796) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 15570108464) (lf 1925227) (lf 1925227))) (node (node (lf 114909770817679) (lf 864791194952532022) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816485367955) (lf 8264952085320225423400) (lf 102816485367955) (lf 102816485367955)) (node (lf 15101206733) (lf 8560027915313891016712) (lf 15101206733) (lf 15101206733)) (lf 112434676543674628493180980)) (node (node (lf 88520954929289) (lf 6715425569931664982032) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543159) (lf 7822338320538517733428) (lf 4362543159) (lf 4362543159)) (node (lf 729113) (lf 9002866869972572291086) (lf 729113) (lf 729113)) (lf 3293449))) (node (node (node (lf 4630683653) (lf 3490133) (lf 4630683653) (lf 4630683653)) (node (lf 6641602578041397330052) (lf 113259898847256) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125908377247941) (lf 1004407179635572744) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 114360215797796) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 878307490654584856) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416811) (lf 1135023662652096540) (lf 59926672416811) (lf 59926672416811)) (node (lf 14027432133) (lf 1826864) (lf 14027432133) (lf 14027432133)) (node (lf 13429788191944845590572) (lf 134152364916786) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 29139004497941) (lf 12886237248) (lf 29139004497941) (lf 29139004497941)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762974726248130400632900) (lf 882780298319101960) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974903)) (node (node (lf 2080595979) (lf 109960827043856) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 9297996782744185028662) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 104463537258516) (lf 1827037) (lf 1827037)) (lf 3375389))) (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (node (lf 1035920284480454790) (lf 1008893184392282140) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486430125394151096454) (lf 1071979316391034894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 114360350015526) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 116561319460892) (lf 1171471) (lf 1171471)) (node (lf 7449600049) (lf 9297969747952281223198) (lf 7449600049) (lf 7449600049)) (node (lf 131405532684431) (lf 14966833214) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 129755123646526) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 954862087250813074) (lf 1135030264486920288) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098977826827436180) (lf 7379508371979579588652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 680007) (lf 9002866866674037407752) (lf 680007) (lf 680007)) (lf 16980599027)) (node (node (lf 10551960982613777399830) (lf 954846689523630104) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227823600260169882) (lf 116560447045686) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6510321749) (lf 1044926383753330726) (lf 6510321749) (lf 6510321749)) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3252619) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 864790088797028380) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 122608298491966) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 127554758180906) (lf 16040911047) (lf 16040911047))) (node (node (lf 927828394321764486) (lf 900827139132686376) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477609) (lf 9298023791147809767454) (lf 4362477609) (lf 4362477609)) (node (lf 53331750363153) (lf 1071979319612260414) (lf 53331750363153) (lf 53331750363153)) (node (lf 111830139851395719213236274) (lf 8560172060188781084734) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10671546503) (lf 864770297587531792) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 8264961099116549947444) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 9529851918) (lf 2023647) (lf 2023647)) (lf 16980549853)) (node (node (lf 88521357598865) (lf 8264898033328603856920) (lf 88521357598865) (lf 88521357598865)) (node (lf 864796144299327646) (lf 112163071557696) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1135030266232471756) (lf 134151156957240) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 29140078370853) (lf 9297996766251510611992) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9298167936022699835476) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 90163711967268) (lf 1925349) (lf 1925349))) (node (node (lf 7379382255801213173892) (lf 878301992559493136) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3959775243) (lf 954868679756480540) (lf 3959775243) (lf 3959775243)) (node (lf 13893197963) (lf 122606687027238) (lf 13893197963) (lf 13893197963)) (node (lf 16040960235) (lf 936853181466918960) (lf 16040960235) (lf 16040960235))) (node (node (lf 936836693155233928) (lf 1135014320695902262) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 133603213631667) (lf 7084369471799921393704) (lf 133603213631667) (lf 133603213631667)) (node (lf 123709085524113) (lf 91268592222216) (lf 123709085524113) (lf 123709085524113)) (lf 139104664461525)) (node (node (lf 119307817394313) (lf 6863008529720864587792) (lf 119307817394313) (lf 119307817394313)) (node (lf 35737953542185) (lf 9298086853637220974644) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 87970862792724) (lf 15101272265) (lf 15101272265)) (lf 3440913))) (node (node (node (lf 11074084997) (lf 3490135) (lf 11074084997) (lf 11074084997)) (node (lf 8412526040113556504708) (lf 123155503644696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 116009215311886) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 93469628776486) (lf 7047258181) (lf 7047258181))) (node (node (lf 13758505099) (lf 10200834072) (lf 13758505099) (lf 13758505099)) (node (lf 130303739125925) (lf 16912449564) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906480325) (lf 127558314950704) (lf 15906480325) (lf 15906480325)) (node (lf 15906726093) (lf 15570108472) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801187861) (lf 927851487487967304) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864341) (lf 7600959370658021179432) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704738771141) (lf 9127264264) (lf 134704738771141) (lf 134704738771141)) (lf 7852597305)) (node (node (lf 12550660251) (lf 113259361976336) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276715) (lf 7600923349557583544374) (lf 105015911276715) (lf 105015911276715)) (node (lf 1810587) (lf 747687708834709540) (lf 1810587) (lf 1810587)) (lf 3490077))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663461) (lf 837761893560287260) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874309) (lf 122606553661476) (lf 57729796874309) (lf 57729796874309)) (node (lf 15369543845) (lf 7674701309857208188966) (lf 15369543845) (lf 15369543845))) (node (node (lf 5301854223) (lf 1597468) (lf 5301854223) (lf 5301854223)) (node (lf 7449436199) (lf 8264961087021922041886) (lf 7449436199) (lf 7449436199)) (node (lf 8781650092566125265038) (lf 14966980688) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 129755526299716) (lf 16040911055) (lf 16040911055))) (node (node (lf 2080579607) (lf 15033983072) (lf 2080579607) (lf 2080579607)) (node (lf 31339772796967) (lf 7822239236948668891180) (lf 31339772796967) (lf 31339772796967)) (node (lf 581655) (lf 87970460073998) (lf 581655) (lf 581655)) (lf 16846250171)) (node (node (lf 88521357615255) (lf 6346391613663047041048) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356244511) (lf 8265006138411358617658) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 1071950180540858410) (lf 6241820749) (lf 6241820749)) (lf 3244337))) (node (node (node (lf 79791760605869320014209028) (lf 3449251) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061833) (lf 1008905279020367900) (lf 31339370061833) (lf 31339370061833)) (node (lf 119310502109321) (lf 129756533358700) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 9002866885365735079978) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 44531361898505) (lf 13087604776) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941055115281) (lf 112160789856286) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573325) (lf 720654014831771656) (lf 123709085573325) (lf 123709085573325)) (lf 16846348531)) (node (node (lf 1253401) (lf 6641539514444890226704) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 7527109350565335220276) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023575) (lf 9529917454) (lf 2023575) (lf 2023575)) (lf 2072769)) (node (node (lf 123705863954577) (lf 7379472332187444281368) (lf 123705863954577) (lf 123705863954577)) (node (lf 105565935550622) (lf 9298113881832055013440) (lf 105565935550622) (lf 105565935550622)) (node (lf 1843423) (lf 15570567272) (lf 1843423) (lf 1843423)) (lf 3408193)))) (node (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 88255274414891845003001860) (lf 8265006119719660945432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 97926681079912863791333380) (lf 1004392885984198664) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925351) (lf 1044925280483147812) (lf 1925351) (lf 1925351))) (node (node (lf 7379454317793767399556) (lf 10939924496) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129205167022219) (lf 1008916274136809500) (lf 129205167022219) (lf 129205167022219)) (node (lf 59928820162629) (lf 1004407181648838694) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 1044942872669356080) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013707411) (lf 13087752250) (lf 12013707411) (lf 12013707411)) (node (lf 8929043885775664726162) (lf 100066832859176) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 696403) (lf 765686706665242632) (lf 696403) (lf 696403)) (lf 1135041812513980628)) (node (node (lf 972861642219094152) (lf 9297978747454954586128) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3825639465) (lf 116560312827956) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 6567806583544469602324) (lf 761931) (lf 761931)) (lf 3277077))) (node (node (node (lf 1613957) (lf 3318163) (lf 1613957) (lf 1613957)) (node (lf 6912663591) (lf 810734797835190300) (lf 6912663591) (lf 6912663591)) (node (lf 1630279) (lf 1004396184921784334) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 936839987327270950) (lf 7315693605) (lf 7315693605))) (node (node (lf 13758734481) (lf 107212987154460) (lf 13758734481) (lf 13758734481)) (node (lf 3288686631) (lf 92369580261406) (lf 3288686631) (lf 3288686631)) (node (lf 61028331806735) (lf 14161428530) (lf 61028331806735) (lf 61028331806735)) (node (lf 16980484325) (lf 882809985133166648) (lf 16980484325) (lf 16980484325))) (node (node (lf 117108257235091) (lf 13691543628) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 112161460944936) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834406084) (lf 114358336749576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872483031964266987576)) (node (node (lf 156132597514260) (lf 138548129792016) (lf 156132597514260) (lf 156132597514260)) (node (lf 138001528610987) (lf 9298059833138968330294) (lf 138001528610987) (lf 138001528610987)) (node (lf 1728715) (lf 936838893184614436) (lf 1728715) (lf 1728715)) (lf 3440927))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 31339370061863) (lf 1008898681950502940) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 14161281072) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047274567) (lf 1098971775351783466) (lf 7047274567) (lf 7047274567))) (node (node (lf 113809185431687) (lf 1135014319085289502) (lf 113809185431687) (lf 113809185431687)) (node (lf 4228177935) (lf 7379535385880762466334) (lf 4228177935) (lf 4228177935)) (node (lf 53331750412365) (lf 15973736558) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958121) (lf 130855843250256) (lf 1958121) (lf 1958121))) (node (node (lf 3691241495) (lf 6715299469142098378768) (lf 3691241495) (lf 3691241495)) (node (lf 93696104730989123407855654) (lf 112161729380396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1827033) (lf 936836692953399310) (lf 1827033) (lf 1827033)) (lf 1711436586065756268)) (node (node (lf 105014166282391) (lf 7084261376612771282968) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341815) (lf 113262180548666) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 114359947362352) (lf 6241755165) (lf 6241755165)) (lf 3506485))) (node (node (node (lf 92919001325703) (lf 3187075) (lf 92919001325703) (lf 92919001325703)) (node (lf 89464347826477860678582280) (lf 864791188308672540) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 8560226109437932765320) (lf 116009482977316) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047028777) (lf 104457765847088) (lf 7047028777) (lf 7047028777))) (node (node (lf 1225023080250851336) (lf 819754099167117364) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1466419) (lf 9298167906335885885470) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 87970057486344) (lf 14027448521) (lf 14027448521)) (lf 2007157)) (node (node (lf 10330428896601853558792) (lf 9297870661063897497616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974220062870) (lf 7822284277342989189172) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 5973385289) (lf 104463134605326) (lf 5973385289) (lf 5973385289)) (lf 3285391)) (node (node (lf 864779649745617040) (lf 7379508360984463310872) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1441187619047669808) (lf 112163608428616) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 1044939577892864062) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522881))))) (node (node (node (node (node (lf 1106053) (lf 3408201) (lf 1106053) (lf 1106053)) (node (lf 303139) (lf 7084369463003828371480) (lf 303139) (lf 303139)) (node (lf 175926222979120) (lf 113263388508236) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101304993) (lf 747687701318516772) (lf 15101304993) (lf 15101304993))) (node (node (lf 92919001325701) (lf 3441021) (lf 92919001325701) (lf 92919001325701)) (node (lf 92919873962120) (lf 12214255644) (lf 92919873962120) (lf 92919873962120)) (node (lf 5302231115) (lf 950363985986175012) (lf 5302231115) (lf 5302231115)) (node (lf 15638241449) (lf 12751192112) (lf 15638241449) (lf 15638241449))) (node (node (lf 10805715087) (lf 12080930868) (lf 10805715087) (lf 10805715087)) (node (lf 102816619602099) (lf 7084360464600666636328) (lf 102816619602099) (lf 102816619602099)) (node (lf 123709085556937) (lf 738665109437841416) (lf 123709085556937) (lf 123709085556937)) (lf 7852564565)) (node (node (lf 10330573028832560971784) (lf 8264898028930557345808) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 3825655861) (lf 8265042163909842763828) (lf 3825655861) (lf 3825655861)) (node (lf 6510288921) (lf 130851414065166) (lf 6510288921) (lf 6510288921)) (lf 3178761))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 125906229469349) (lf 9298059816646293913624) (lf 125906229469349) (lf 125906229469349)) (node (lf 112713432342661) (lf 122604673761288) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925315) (lf 1098968476816965668) (lf 1925315) (lf 1925315))) (node (node (lf 1663115) (lf 810737553325326360) (lf 1663115) (lf 1663115)) (node (lf 1053944578863022218) (lf 1008919572671741980) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14027432139) (lf 14160429104) (lf 14027432139) (lf 14027432139)) (node (lf 9224444023324234301610) (lf 104465550524466) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 15944596496403) (lf 1008913531800387648) (lf 15944596496403) (lf 15944596496403)) (node (lf 31339638579221) (lf 7379562412976084877352) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 74770549178376) (lf 1728659) (lf 1728659)) (lf 1135041811574325428)) (node (node (lf 1946378251) (lf 7600923328666862616592) (lf 1946378251) (lf 1946378251)) (node (lf 3825541145) (lf 7379535399074901999670) (lf 3825541145) (lf 3825541145)) (node (lf 614427) (lf 97866467393556) (lf 614427) (lf 614427)) (lf 3473689))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 127005875298439) (lf 918821190502694940) (lf 127005875298439) (lf 127005875298439)) (node (lf 15503843527) (lf 1004407180038225934) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 1044926379994841126) (lf 15638241477) (lf 15638241477))) (node (node (lf 112161729937546) (lf 107214597963804) (lf 112161729937546) (lf 112161729937546)) (node (lf 3288653839) (lf 7379508364282998194206) (lf 3288653839) (lf 3288653839)) (node (lf 100949364644899552838074382) (lf 122608297689144) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906480301) (lf 1099005860212703288) (lf 15906480301) (lf 15906480301))) (node (node (lf 117110136283269) (lf 1135023667417153620) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152566751396) (lf 9298167911833444024360) (lf 134152566751396) (lf 134152566751396)) (node (lf 729159) (lf 7674701293364533772296) (lf 729159) (lf 729159)) (lf 8389615723)) (node (node (lf 156136825397268) (lf 900803493189877784) (lf 156136825397268) (lf 156136825397268)) (node (lf 1126004372998078618) (lf 7822347328837284118582) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056347) (lf 11141382182) (lf 2056347) (lf 2056347)) (lf 3227941))) (node (node (node (lf 40133852274697) (lf 3391859) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112241161) (lf 11543085084) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 1728672) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 104465013653546) (lf 15638257863) (lf 15638257863))) (node (node (lf 7600770206283894702214) (lf 810740302842593320) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288703017) (lf 7600923336363444011038) (lf 3288703017) (lf 3288703017)) (node (lf 53331750395977) (lf 1062965523287736382) (lf 53331750395977) (lf 53331750395977)) (node (lf 1908945) (lf 134156257230956) (lf 1908945) (lf 1908945))) (node (node (lf 12282175639) (lf 756683904920027152) (lf 12282175639) (lf 12282175639)) (node (lf 105015642841255) (lf 6863008549512073887796) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 7674593210272011567118) (lf 2023635) (lf 2023635)) (lf 16980599021)) (node (node (lf 8191210140627843104910) (lf 7084306412609045069848) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691405471) (lf 8265042170506912530496) (lf 106115691405471) (lf 106115691405471)) (node (lf 14832804045) (lf 1310776) (lf 14832804045) (lf 14832804045)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 1368227) (lf 9297978751853001097240) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 116562057658446) (lf 1614019) (lf 1614019)) (node (lf 8302034753247350751392) (lf 7674593222366639472676) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 110512261177481) (lf 878285499884830736) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691563656) (lf 12482723868) (lf 127554691563656) (lf 127554691563656)) (node (lf 15772262603) (lf 1071979317867429924) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 15838576688) (lf 7449976939) (lf 7449976939))) (node (node (lf 10805715081) (lf 878307492667850806) (lf 10805715081) (lf 10805715081)) (node (lf 133603213615283) (lf 9297969753449839362088) (lf 133603213615283) (lf 133603213615283)) (node (lf 123709085556881) (lf 6272640657369000624136) (lf 123709085556881) (lf 123709085556881)) (lf 139104664576213)) (node (node (lf 88520954912905) (lf 8264952072126085890064) (lf 88520954912905) (lf 88520954912905)) (node (lf 31339772715033) (lf 8265060178308352278580) (lf 31339772715033) (lf 31339772715033)) (node (lf 15101272277) (lf 8781587005880947834894) (lf 15101272277) (lf 15101272277)) (lf 3326217))) (node (node (node (lf 4630814725) (lf 3539285) (lf 4630814725) (lf 4630814725)) (node (lf 8412526040113757855906) (lf 8265096191712208519192) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 1004410478170505224) (lf 117111747289221) (lf 117111747289221)) (node (lf 8929278100447367282850) (lf 127554355527716) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 11476885643) (lf 918841536568459288) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 14227767324) (lf 59926403964965) (lf 59926403964965)) (node (lf 14832771277) (lf 116011227922480) (lf 14832771277) (lf 14832771277)) (node (lf 13429720636300764741676) (lf 12751192120) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 46731190542357) (lf 12885450816) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987412501) (lf 9298023796645367906344) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762089264516544363790356) (lf 936823494652854280) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16577880247)) (node (node (lf 3959676955) (lf 9298077826646756917264) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 102266795671606) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1810643) (lf 114359142055956) (lf 1810643) (lf 1810643)) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3195235) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 1134993975837704220) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 14161182740) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 127554489745446) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080514063) (lf 123158389325852) (lf 2080514063) (lf 2080514063)) (node (lf 7449485327) (lf 98966650126366) (lf 7449485327) (lf 7449485327)) (node (lf 8781650092566125297862) (lf 14161576004) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 134153170223166) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 954862087049461892) (lf 15033172003) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134152566636692) (lf 7527082324569524437036) (lf 134152566636692) (lf 134152566636692)) (node (lf 974931) (lf 81373390077966) (lf 974931) (lf 974931)) (lf 16980599019)) (node (node (lf 10551960982613777399822) (lf 1134990677302804504) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564735) (lf 9298167919530025418806) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 1071947981517602854) (lf 6510321741) (lf 6510321741)) (lf 3457321))) (node (node (node (lf 79791760605864921497911300) (lf 3375481) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 900818886352863260) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147913) (lf 116011631378500) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 129753781469226) (lf 16040911015) (lf 16040911015))) (node (node (lf 927828394254614662) (lf 954870334661230632) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288670225) (lf 105563719991326) (lf 3288670225) (lf 3288670225)) (node (lf 12396576851988690042896) (lf 1062972120760156228) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16577896691) (lf 8560226103384309628990) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282224791) (lf 900799095143366672) (lf 12282224791) (lf 12282224791)) (node (lf 135801968418983) (lf 9297978767246163886132) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 855761998687109134) (lf 1826967) (lf 1826967)) (lf 16980484317)) (node (node (lf 106113677910169) (lf 9297915701458217795608) (lf 106113677910169) (lf 106113677910169)) (node (lf 105565935583414) (lf 8265069192104676802624) (lf 105565935583414) (lf 105565935583414)) (node (lf 794719) (lf 12751994942) (lf 794719) (lf 794719)) (lf 3522875)))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 102264782405656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 46734412161093) (lf 123159530176596) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990885) (lf 11006246948) (lf 1990885) (lf 1990885))) (node (node (lf 7379454313395251101828) (lf 878307490117713936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7181131819) (lf 1008911876090232860) (lf 7181131819) (lf 7181131819)) (node (lf 15772246155) (lf 14161330214) (lf 15772246155) (lf 15772246155)) (node (lf 16846266603) (lf 1071961172301299760) (lf 16846266603) (lf 16846266603))) (node (node (lf 3422724115) (lf 12215148598) (lf 3422724115) (lf 3422724115)) (node (lf 133603213598867) (lf 7527091329569755938856) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027399313) (lf 7010510420318724866056) (lf 14027399313) (lf 14027399313)) (lf 139104664461493)) (node (node (lf 720660063086346376) (lf 7084369458605781860368) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953542169) (lf 113261777895476) (lf 35737953542169) (lf 35737953542169)) (node (lf 15101272217) (lf 10738630676) (lf 15101272217) (lf 15101272217)) (lf 3457297))) (node (node (node (lf 13221568645) (lf 3359067) (lf 13221568645) (lf 13221568645)) (node (lf 1368103) (lf 138548666662936) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 122606285078542) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 91263223595046) (lf 7047258149) (lf 7047258149))) (node (node (lf 13758734475) (lf 10939990040) (lf 13758734475) (lf 13758734475)) (node (lf 15906218155) (lf 6862945487022662680606) (lf 15906218155) (lf 15906218155)) (node (lf 15906611405) (lf 130856044576816) (lf 15906611405) (lf 15906611405)) (node (lf 15906726061) (lf 15838576696) (lf 15906726061) (lf 15906726061))) (node (node (lf 83417800140907063963435012) (lf 13423370312) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 8265042157312772997160) (lf 64324987297813) (lf 64324987297813)) (node (lf 134705007206597) (lf 855758700152291336) (lf 134705007206597) (lf 134705007206597)) (lf 1693418338862825560)) (node (node (lf 12550627475) (lf 116557896908816) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276699) (lf 7822284278442500816950) (lf 105015911276699) (lf 105015911276699)) (node (lf 1827019) (lf 90170691289124) (lf 1827019) (lf 1827019)) (lf 3522845))) (node (node (node (lf 10134610055) (lf 3309929) (lf 10134610055) (lf 10134610055)) (node (lf 31338833174565) (lf 864783491727163420) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120437257) (lf 116009618112550) (lf 44535120437257) (lf 44535120437257)) (node (lf 9003074085041038983332) (lf 11408900138) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 87420906365067) (lf 810737553727979550) (lf 87420906365067) (lf 87420906365067)) (node (lf 4228210703) (lf 9297978755151535980574) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092016033906830) (lf 15571083368) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131407344877774) (lf 130855037943876) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 3691192343) (lf 16912769148) (lf 3691192343) (lf 3691192343)) (node (lf 31339772796951) (lf 100067101294636) (lf 31339772796951) (lf 31339772796951)) (node (lf 974871) (lf 10738581518) (lf 974871) (lf 974871)) (lf 1135045111048913082)) (node (node (lf 88521357615247) (lf 6641539518842936737816) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592311) (lf 105565599039546) (lf 4362592311) (lf 4362592311)) (node (lf 8389369941) (lf 10737877040) (lf 8389369941) (lf 8389369941)) (lf 3277107))) (node (node (node (lf 84122371432583) (lf 3473785) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728186064937) (lf 1135006070465789980) (lf 57728186064937) (lf 57728186064937)) (node (lf 128106595131529) (lf 130856850292846) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 9003083058147849257002) (lf 1908841) (lf 1908841))) (node (node (lf 44533509398543) (lf 1008913530458210348) (lf 44533509398543) (lf 44533509398543)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448525) (lf 78074452492296) (lf 14027448525) (lf 14027448525)) (lf 16577880243)) (node (node (lf 13745439023113) (lf 6715326490739862650896) (lf 13745439023113) (lf 13745439023113)) (node (lf 1107989974220161190) (lf 102266661453876) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9076798002143725928598) (lf 855761998687174670) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1843393)) (node (node (lf 123708011454623) (lf 94568200896536) (lf 123708011454623) (lf 123708011454623)) (node (lf 105015844192414) (lf 116561118134336) (lf 105015844192414) (lf 105015844192414)) (node (lf 1827023) (lf 15839002732) (lf 1827023) (lf 1827023)) (lf 3440961)))) (node (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 9298023787849274884120) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681115941660810297348) (lf 1004393985495842824) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990887) (lf 97867541135396) (lf 1990887) (lf 1990887))) (node (node (lf 5033287691) (lf 13087408144) (lf 5033287691) (lf 5033287691)) (node (lf 837764100167843978) (lf 1135017065582231580) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939109294114947140) (lf 1044957720237375526) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 1044949469739221040) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 900827140743299136) (lf 12013723795) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 7084387486198430908456) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942163) (lf 765686707202113544) (lf 942163) (lf 942163)) (lf 1135041812513980596)) (node (node (lf 972865490711134344) (lf 100065222246416) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 3825639449) (lf 9298167918430513791028) (lf 3825639449) (lf 3825639449)) (node (lf 1007709) (lf 765693304271880212) (lf 1007709) (lf 1007709)) (lf 3293461))) (node (node (node (lf 11074183301) (lf 3375457) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 819741997224149020) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302198343) (lf 122605076348942) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 1044926379994775590) (lf 7852564517) (lf 7852564517))) (node (node (lf 13758734469) (lf 92369915805724) (lf 13758734469) (lf 13758734469)) (node (lf 4228259883) (lf 6641602572536254922782) (lf 4228259883) (lf 4228259883)) (node (lf 100949364644900102929465414) (lf 14966734898) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676941) (lf 936853181466918968) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 13690830915) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 8265069178910537269288) (lf 134702322573477) (lf 134702322573477)) (node (lf 8117540287063797563540) (lf 127552476479496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1693418338057388088)) (node (node (lf 1279072873654468628) (lf 756688302966538264) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 102816351084699) (lf 109963377180726) (lf 102816351084699) (lf 102816351084699)) (node (lf 2056403) (lf 1044925284241702948) (lf 2056403) (lf 2056403)) (lf 3473695))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663433) (lf 1134999473395925020) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 14966587440) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 801734195918815274) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124972175) (lf 10603487262) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600039) (lf 7527109338470707314718) (lf 7449600039) (lf 7449600039)) (node (lf 44535523155985) (lf 16376291444) (lf 44535523155985) (lf 44535523155985)) (node (lf 16040927441) (lf 134154378182736) (lf 16040927441) (lf 16040927441))) (node (node (lf 3691175943) (lf 6862873421732043227152) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855638) (lf 113261241024556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777863) (lf 1044923084010487822) (lf 1777863) (lf 1777863)) (lf 1711436586065756252)) (node (node (lf 105014166282383) (lf 9297870665461944008728) (lf 105014166282383) (lf 105014166282383)) (node (lf 34638576148511) (lf 116560715481146) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369885) (lf 127554087092272) (lf 8389369885) (lf 8389369885)) (lf 3522869))) (node (node (node (lf 110511187370119) (lf 3219847) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 918834384642424860) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 122606552743972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 114354578456624) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1225023082331250702) (lf 954870335466537012) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 32439284441139) (lf 123155906297886) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858284177) (lf 10738532360) (lf 114912858284177) (lf 114912858284177)) (lf 7852679253)) (node (node (lf 10330573011789929414664) (lf 86871082516496) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 9076653868811560468630) (lf 8265006135112823734324) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729173) (lf 107761669537806) (lf 729173) (lf 729173)) (lf 3293443)) (node (node (lf 1008894837821472912) (lf 7822230218754297856024) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1441187619047669808) (lf 116561655005256) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 12986944728738600517712) (lf 936856485370658884) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3547567))))) (node (node (node (node (node (lf 1138821) (lf 3424585) (lf 1138821) (lf 1138821)) (node (lf 319523) (lf 7379517368183718068248) (lf 319523) (lf 319523)) (node (lf 12953575585) (lf 116561923440716) (lf 12953575585) (lf 12953575585)) (node (lf 15101272273) (lf 747687701855387684) (lf 15101272273) (lf 15101272273))) (node (node (lf 110511187370117) (lf 3506557) (lf 110511187370117) (lf 110511187370117)) (node (lf 127554691580068) (lf 864793387331960860) (lf 127554691580068) (lf 127554691580068)) (node (lf 7181295691) (lf 1004407181514620964) (lf 7181295691) (lf 7181295691)) (node (lf 15638012073) (lf 13153894448) (lf 15638012073) (lf 15638012073))) (node (node (lf 14026940559) (lf 12080144436) (lf 14026940559) (lf 14026940559)) (node (lf 100617462112403) (lf 7379508369780556333096) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 90169080578056) (lf 14027432137) (lf 14027432137)) (lf 7852433461)) (node (node (lf 88520954929301) (lf 92368640737296) (lf 88520954929301) (lf 88520954929301)) (node (lf 35737953558569) (lf 9298059832039456702516) (lf 35737953558569) (lf 35737953558569)) (node (lf 729161) (lf 134149948997646) (lf 729161) (lf 729161)) (lf 3211529))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 14966390792) (lf 125908377215173) (lf 125908377215173)) (node (lf 1925283) (lf 104464611000356) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 878300893584719896) (lf 10403045515) (lf 10403045515)) (node (lf 1417261) (lf 13825064988) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 14965735472) (lf 13758980293) (lf 13758980293)) (node (lf 1941613) (lf 114361155321906) (lf 1941613) (lf 1941613))) (node (node (lf 46731190509587) (lf 1135014321366990912) (lf 46731190509587) (lf 46731190509587)) (node (lf 64325255864371) (lf 7600923341861002149928) (lf 64325255864371) (lf 64325255864371)) (node (lf 1744981) (lf 9127198728) (lf 1744981) (lf 1744981)) (lf 2023543)) (node (node (lf 3959660571) (lf 105562780467216) (lf 3959660571) (lf 3959660571)) (node (lf 94298575369917379513745432) (lf 7527109351664846848054) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1007643) (lf 9932570644) (lf 1007643) (lf 1007643)) (lf 3490073))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 819747502366670982) (lf 927828389891653660) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 13893165191) (lf 936826793389326350) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 104464745218086) (lf 15638241445) (lf 15638241445))) (node (node (lf 112161729888388) (lf 107215269134364) (lf 112161729888388) (lf 112161729888388)) (node (lf 7449485351) (lf 7527082316872943042590) (lf 7449485351) (lf 7449485351)) (node (lf 131405532717255) (lf 116012436029496) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 114361960628286) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 810731505810817156) (lf 14228414548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134152566751380) (lf 123156577386536) (lf 134152566751380) (lf 134152566751380)) (node (lf 974937) (lf 8560145008904202862600) (lf 974937) (lf 974937)) (lf 8389615675)) (node (node (lf 1302559) (lf 918817891967795224) (lf 1302559) (lf 1302559)) (node (lf 1126004372998013082) (lf 113261912113206) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956932425629850) (lf 855775199403425830) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3309861))) (node (node (node (lf 40134926016521) (lf 3228021) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339370061861) (lf 819754091852234780) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147973) (lf 1826976) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 107763548586026) (lf 15638257831) (lf 15638257831))) (node (node (lf 927820697673220230) (lf 864783498371137576) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477613) (lf 7822284265248361283614) (lf 4362477613) (lf 4362477613)) (node (lf 44535388905489) (lf 1062972120357503038) (lf 44535388905489) (lf 44535388905489)) (node (lf 130857723298000) (lf 134156391448686) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10671546515) (lf 810727101253779472) (lf 10671546515) (lf 10671546515)) (node (lf 105015642841239) (lf 7084369478396991160372) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 93468018163726) (lf 1728663) (lf 1728663)) (lf 139105067245805)) (node (node (lf 8191210140627843072142) (lf 7379454317788934766616) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372703) (lf 109964048269376) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353237) (lf 107762877497400) (lf 16980353237) (lf 16980353237)) (lf 3211577)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 1400995) (lf 100065759117336) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 123159127523406) (lf 1630403) (lf 1630403)) (node (lf 106994141370981130044981282) (lf 8560036937906308562980) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110512261243017) (lf 107212047613968) (lf 110512261243017) (lf 110512261243017)) (node (lf 1400875) (lf 918839882200645660) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1004396186532397094) (lf 13758980235) (lf 13758980235)) (node (lf 7315742763) (lf 15972810800) (lf 7315742763) (lf 7315742763))) (node (node (lf 14026940553) (lf 918841538581725238) (lf 14026940553) (lf 14026940553)) (node (lf 133602810945683) (lf 98967321215016) (lf 133602810945683) (lf 133602810945683)) (node (lf 14027432081) (lf 747672308155727880) (lf 14027432081) (lf 14027432081)) (lf 139104664576181)) (node (node (lf 119307817394325) (lf 9297969740255699828752) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825655849) (lf 9298077846437966217268) (lf 3825655849) (lf 3825655849)) (node (lf 14564368585) (lf 9002947934765865107470) (lf 14564368585) (lf 14564368585)) (lf 3375377))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 9298113859841822457880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 1044957718224109576) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624500363) (lf 954870333587488792) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416805) (lf 1135030259721961500) (lf 59926672416805) (lf 59926672416805)) (node (lf 15906513101) (lf 122608297689136) (lf 15906513101) (lf 15906513101)) (node (lf 13429788191944442740780) (lf 13153894456) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 105564391079976) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632852) (lf 1044909887320358920) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16577781943)) (node (node (lf 10671579283) (lf 112159850332176) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 7379562420672666271798) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810635) (lf 129752305074196) (lf 1810635) (lf 1810635)) (lf 3440925))) (node (node (node (lf 10134560903) (lf 3260771) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981061849222) (lf 10603446300) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 14966489108) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 129753513033766) (lf 16443547845) (lf 16443547845))) (node (node (lf 43432789811215) (lf 138551552344092) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228210727) (lf 7084369466302363254814) (lf 4228210727) (lf 4228210727)) (node (lf 8191291231262545068174) (lf 14966882372) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 114362363281476) (lf 1957999) (lf 1957999))) (node (node (lf 954862087250813060) (lf 15033720928) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1499191) (lf 7822230229749414133804) (lf 1499191) (lf 1499191)) (node (lf 679959) (lf 747685508603494414) (lf 679959) (lf 679959)) (lf 16980598971)) (node (node (lf 10551960982613777367054) (lf 10200776728) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 35738356244535) (lf 123157516910646) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389402717) (lf 93469226172458) (lf 8389402717) (lf 8389402717)) (lf 3457327))) (node (node (node (lf 79791760605869319544422404) (lf 3408249) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999397) (lf 918833285130780700) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 114359947386960) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577781927) (lf 130853293113386) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 1008898681950502947) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 8265042151815214858270) (lf 4362477585) (lf 4362477585)) (node (lf 12396644407632368042000) (lf 1062977070374420584) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16846332147) (lf 8781587032269226901566) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159239) (lf 1134986279256293392) (lf 12282159239) (lf 12282159239)) (node (lf 105015642742935) (lf 100067638165556) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023623) (lf 936826793187737614) (lf 2023623) (lf 2023623)) (lf 1139548161054703836)) (node (node (lf 123705863954585) (lf 92369177608216) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144299327646) (lf 113262583201856) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 778319) (lf 13154648132) (lf 778319) (lf 778319)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 88255274414894044227608610) (lf 7379562404179991855128) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 46734143692805) (lf 138552693194836) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876163) (lf 855774093315014692) (lf 1876163) (lf 1876163))) (node (node (lf 7379454317793297612932) (lf 918841536031588368) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 102815948431499) (lf 1135012667535654940) (lf 102815948431499) (lf 102815948431499)) (node (lf 8634004080183119200394) (lf 14966636582) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726091) (lf 1098982770468175920) (lf 15906726091) (lf 15906726091))) (node (node (lf 10134659219) (lf 13087719478) (lf 10134659219) (lf 10134659219)) (node (lf 6863008549520194945170) (lf 8264961092519480180776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 15101206673) (lf 8560036922513145774088) (lf 15101206673) (lf 15101206673)) (lf 139104664330421)) (node (node (lf 7969714099905612644488) (lf 7822239221555506102288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 4362543157) (lf 8265096207105371308084) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 1098966279941685268) (lf 14564270233) (lf 14564270233)) (lf 3490065))) (node (node (node (lf 1220741) (lf 3391835) (lf 1220741) (lf 1220741)) (node (lf 3691323431) (lf 756691601501437980) (lf 3691323431) (lf 3691323431)) (node (lf 8412670170696942895236) (lf 1004392886386851854) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 11140464678) (lf 7852630117) (lf 7852630117))) (node (node (lf 11611021445) (lf 10201096216) (lf 11611021445) (lf 11611021445)) (node (lf 15906218149) (lf 8264898036627138740254) (lf 15906218149) (lf 15906218149)) (node (lf 8707854109071898132676) (lf 130856849883184) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 15972810808) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 83418980840616371454885892) (lf 927853686511222860) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11363716797751741530132) (lf 109962437656616) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 134705007206549) (lf 1044909887320424456) (lf 134705007206549) (lf 134705007206549)) (lf 1693418338862825528)) (node (node (lf 12550627467) (lf 9298167898639304491024) (lf 12550627467) (lf 12550627467)) (node (lf 138001528610995) (lf 8265006136212335362102) (lf 138001528610995) (lf 138001528610995)) (node (lf 2056415) (lf 90170691354660) (lf 2056415) (lf 2056415)) (lf 3359007))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 22542605918217) (lf 900812289282998300) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 122606687879206) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 855777391849898026) (lf 1892455) (lf 1892455))) (node (node (lf 113809185431691) (lf 918841536971112478) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449600043) (lf 100066161770526) (lf 7449600043) (lf 7449600043)) (node (lf 1712209) (lf 15839420524) (lf 1712209) (lf 1712209)) (node (lf 16040960233) (lf 127557308317776) (lf 16040960233) (lf 16040960233))) (node (node (lf 2080563219) (lf 16913031292) (lf 2080563219) (lf 2080563219)) (node (lf 34638441930791) (lf 102266124582956) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 855771899660582926) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2072701)) (node (node (lf 105014166282395) (lf 6715326495137909162008) (lf 105014166282395) (lf 105014166282395)) (node (lf 35738356211743) (lf 109963645616186) (lf 35738356211743) (lf 35738356211743)) (node (lf 6241820701) (lf 1310768) (lf 6241820701) (lf 6241820701)) (lf 3309875))) (node (node (node (lf 92918464454791) (lf 3506553) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128457) (lf 12080021532) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769540) (lf 1004393987374891044) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274569) (lf 11945787440) (lf 7047274569) (lf 7047274569))) (node (node (lf 44533509398537) (lf 11544059948) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416572945) (lf 9298113863140357341214) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858316945) (lf 738678308946083848) (lf 114912858316945) (lf 114912858316945)) (lf 16846315699)) (node (node (lf 31337759301641) (lf 7084261372214724771856) (lf 31337759301641) (lf 31337759301641)) (node (lf 1107989974220161174) (lf 7379562419573154644020) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1777753) (lf 936826793187803150) (lf 1777753) (lf 1777753)) (lf 16913268928)) (node (node (lf 106113677861009) (lf 6715425574329711493144) (lf 106113677861009) (lf 106113677861009)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 15973220462) (lf 1826975) (lf 1826975)) (lf 3473729)))) (node (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 105563317338136) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115943859833552900) (lf 1004396184519131144) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892547) (lf 11006312484) (lf 1892547) (lf 1892547))) (node (node (lf 1171595) (lf 107212584484888) (lf 1171595) (lf 1171595)) (node (lf 1053944578930204834) (lf 13422362652) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12249052440094493458500) (lf 14161362986) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16040943787) (lf 1099009158747635760) (lf 16040943787) (lf 16040943787))) (node (node (lf 12013756563) (lf 918841539252813888) (lf 12013756563) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 8264979106917989695528) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1745107) (lf 93467615510536) (lf 1745107) (lf 1745107)) (lf 1135041812513849524)) (node (node (lf 972865490711117960) (lf 9297996761853464100880) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35737953443865) (lf 123157382692916) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 93468420816916) (lf 761883) (lf 761883)) (lf 3375385))) (node (node (node (lf 13221666949) (lf 3408225) (lf 13221666949) (lf 13221666949)) (node (lf 100616656707719) (lf 837756396002066460) (lf 100616656707719) (lf 100616656707719)) (node (lf 13893181639) (lf 116008006647822) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 11140530214) (lf 6778560549) (lf 6778560549))) (node (node (lf 94567664795780) (lf 94568939094044) (lf 94567664795780) (lf 94567664795780)) (node (lf 3288686607) (lf 6862963501421172195358) (lf 3288686607) (lf 3288686607)) (node (lf 100948774286038799349235726) (lf 679992) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906676909) (lf 1062953972912341048) (lf 15906676909) (lf 15906676909))) (node (node (lf 99516071190661) (lf 13691805772) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 113260972589096) (lf 134702322573461) (lf 134702322573461)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1693417238545760312)) (node (node (lf 1279072873654468628) (lf 774702701744455704) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001260109995) (lf 7822338321638029361206) (lf 138001260109995) (lf 138001260109995)) (node (lf 1728667) (lf 765703206855852070) (lf 1728667) (lf 1728667)) (lf 3490079))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 11274616860) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 122607493185586) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449927751) (lf 9002812842170206535722) (lf 7449927751) (lf 7449927751))) (node (node (lf 113810124955787) (lf 10940039198) (lf 113810124955787) (lf 113810124955787)) (node (lf 7449403407) (lf 9297996769550045495326) (lf 7449403407) (lf 7449403407)) (node (lf 53331750412361) (lf 16376389748) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958097) (lf 129757942218856) (lf 1958097) (lf 1958097))) (node (node (lf 10268893331) (lf 7084234350616960499728) (lf 10268893331) (lf 10268893331)) (node (lf 93696104703966975552176150) (lf 116559775957036) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023641) (lf 1071944681774759950) (lf 2023641) (lf 2023641)) (lf 1711436586065690716)) (node (node (lf 105014032031887) (lf 86871619387416) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341791) (lf 123157785346106) (lf 4228341791) (lf 4228341791)) (node (lf 15101305045) (lf 129753110380592) (lf 15101305045) (lf 15101305045)) (lf 3359031))) (node (node (node (lf 110512261111943) (lf 3375485) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402149) (lf 954863182198259740) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 122606552809508) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638257865) (lf 127550328602672) (lf 15638257865) (lf 15638257865))) (node (node (lf 10035389090457605750792) (lf 1008905283517022260) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 63225878470707) (lf 138549069316126) (lf 63225878470707) (lf 63225878470707)) (node (lf 15101206735) (lf 1044923083607834632) (lf 15101206735) (lf 15101206735)) (lf 8389566565)) (node (node (lf 10330573028832560988180) (lf 7084306408210998558736) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953558581) (lf 9298023803242437673012) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385241) (lf 114358739402766) (lf 5973385241) (lf 5973385241)) (lf 3318163)) (node (node (lf 1008911880453079192) (lf 8264952076524132401176) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926223028280) (lf 123158724870216) (lf 175926223028280) (lf 175926223028280)) (node (lf 1585320401457348696) (lf 1098986071956291652) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p39719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x424e80b84028a7f164429f47fb8ffa1fea40ec8631039424609687011ff110be2178020a11f01940c1508d87aa0ffa844c1a30be24222845c12d02fd42262e885ff107a222c3db8f0187c23c02843c7030e713c2e39583851e1542161c58fe2a107160c2e885fea1030f3c1ff507f8a2e3d9a83ec2fd1e2941ee0a1853ea0f3148c2e350779df6008283ac50309a541ce2a88460a0e304ac0df506f8c8e08b2836c5f707ca3c32835c5d1201d40b63f887f91116211c3db8845205a072a834c13900413ede28f8fb6a0cf403c0a9884903961f063fe87c0a0cb37946fc83311b71418e2f0850d0c19418643987e2a0bf17442c2900f02fe4176420905b90e61e8a82ccfe10395415e44188810ebd41563f887f91116211c3db88450396167c2ff486790d6219a811d0230f6d414e01b8147002e031a80ac5ed09ca17f23dfc7bf202a1002828c2d91d1d413e06e84cea09b147c2f2853ea097147c29f5049884214ea823cde11b9e0b4c6e0504582b6401a821c7f91fda0732820c51f0a7540fe4238844862f046c18b503d834e06fa81dc1bf20733fa43d04fdd8346054c7ee81caa06f3c5c0bf409b82d6110c2ba40998132001404d503585de1002819c389080540c617783faa05f17c406681cea05b15242ff502b825a3ce628d8f38a0530c141e050278e8e1d72812c3050789408e445883ca04317dc1f3901f82da078a80ec1b101aa07827fcc57f0a363fe280dcf0320330ffc80bc845202b211c3fc5013860a0dda7ffc1331ffd40461f4816d1e19403e2c285fea01b1d1c2f8815b05fa0f741d687eb11061ee40e5500b887e11fa804c8831101401e2f883d3035a072a802c885104e14ba801c83f1e0540064158847110e1d72402c82511062012413c873104d3ffe2eb8ffd8a3615e42978ffb9e7e3c0a7fcc52f02fe3fde41288830f413ce679c852e9feb1d742ff8f319e6222027f9c16503313fc62d3875c9fdf1bec3ae4fed908e1efa7f5c3cd03953fa644187ac9fcf1ce47f2c845108e21da7f1c3d71e1e3f861ff8fdf8f6e222c3f84fdd837e3f6e3db888b0f553f660b08f0c892b12542e34f678be63d9a7ebc1b103c5086601682189fab1794210853c9fa70e8c2c581829fa3124c7914fcf81463da23e5c06d0f9621ec3c246718ce219bc2ba4f99841a19c47cc4fcd8c46189c08f831c9f9700dc0634fc990ee3f1e42387a69f8b028c05f44678c8a119c3444fc38d32028c15a82a29f0f3e1c3e14f958cce3e52064c0ad0b8d0316062800701913f0634c829e9f7f198c37a83690e613ee61088fb89f7b193c38e4fbb81c6015602a85749f73046c19f8f6e8fcf1f0c43e87e69f6f177c29f4fb586da15d27d9c0a905413ec62e38efb094e031a7d7c00501c53eb60638fab895212d42e34fa9888211fa7d3c11b1f4b00dc0a34fa38962171a7d0c6630c593e7e22180209f3b163c2ba4f9b8d6a18b27ccc05d04993d1e01f8f469f2f06dc0da80209f2b015c1274f93911621b27c8c1b507893e3e35085c690d321ac42e4439881a12cc21c47838b1e14fa3bfc1830f061ea209bc70b026e1dfc43448598d1a1964355860f10b221ec4254f8d881a10e27c5c05d0ae93e2602b824a9f0f21f43e8485f848e0924007861b05491e063c0885e9f0b082c020865304613e0e2078059099619ac22546978d2a1a5c2e34f818c5a0084122862d00421cbc7bfc16f06f53df610586510de208cc004831a9ef71bc438e4f79800a001c125861b05411f5634c82a08ef71dec3ea4f77881a010432984348f3b10340208653086d1dfe3bf879c9eeb15841bd4f738b2e11fa7b8c8590d593dbe378831c9edb082c0208653045d1f1642e886b0f893dae35180af05453da634f82a09ecf177c2c6860c81d7222c3db40e981d2003c0754f658de20cf43904d2387420e2c1d189e29a430e3c1d28a049a37346c6908d2905ae34c2690c2c1057a352268dcd1b1a460b2c6904d0d9eca343468d82c31a413d967b28d15057a343a7b2c2cf057634a27b1c6f10c861c6a7b0c66d0d261b527afc40310e221cc3fa4f5d90ea3d6e43188089eb317cc2c985130c193d5e2f9851f0b1a15d2685c25f04a6342a792c5f309e6122c26744718bea3c92233c47108ce15d27aac6a105413d4e2ba85c71ea31bcc3984f4f87923d363a987510c593d2e78981e91e9306c401044818882110c127447b8902157423d4f47881a14e432784389e8b1a7434d85c69e87165c0cd4f418b2e067279fc83f1e7b220c4124f3b8bae14b479cc1bd1e6f209c43987ae9e6b17440de85fd1e671eb4798c883107d3cbe242849e9e5b124c26a4f2b8d0e11fa794c14303353c9e2fa843f091613c42674f25887e134a791c43f0be613e42674f218e9e1dba78fc48b096d3c766878d2504c634ba78dc69f05493c662f8858b02a60e8c0e781831e2f1edc445879e9e2b069c1d6419f8d46171a0cac19f0ac20652410c455083613bc1e1c7ff10fa20821e0c3c30b8a0f02789c167035e07a2788c39707fd3c3e2f881a31e091ade35b86c70c593c360d981e29e170bf41ae4f09811e11f2783c58b07221ce2782c3d71e013c0e2f685790b9617fa780c15b03953bfe2e684e9093d3bf62e685ed09d217ee2c285fa9df7028405285c69df30b741658d0e9def046c18d4ef5840a0862779c0370181) (q (ReplayFast.packedGroup 6 0x3cb62fa8f2c9e37083c78d4233841608ca118c20b046110c62068430886f103421b46f98a461be2090c525024108b6105822c845f082c117422b841608aa126c20d0499093e106824e853b083c14e460d8be61832125c20d049509261068248848f083412345438a3e150a29ec51f0a79150628f8540892f104424b4433881a10ca21ac40d0869133e2fa84ce8897103c22542a5841e0a9214fc20f053d0a8e10782a28543083c15044d18bea1342266c5f50999134e2fa84d289ab17d426a431d84220c7218fc211063d0c6e108831a8633084418c4ef784223bda0f3c5f703cd07862fb81e09e1b17dc78641e38bee078a0f2c5f703c914162c98504a1a30fa48684fc3841e3f0a7b5c20f1ed53c4e2fb8f12a343057c0cb519f806a02420f4c5f703d146762208574a33707242d284be89fb10fc27e847e8bf705542c285ed030641742fd51998b0a3c0c3bfc77f1091465e8078020a32b00bc048519382aa0d82880c51f0e2644028a1c12f228514ee33d853aa323198c344518b8bea10fc2ba517f86660cd470f506b8fd61ee280ec199033a04ec84d500f8bee4072802c061082611e2434c3e902da0dda3d3c7090f4d14162f985e10a0a1832400c6ad10d22002422c5dd20792096384918a902b211c40a47a78a3617743d348099056221a3d3c75d026640123d1c5ed201e2114420884710e621dc3d191548f4b17b4835418180d219ec0c0453b8a3e01a42c583a522fe15542a881830f4a1e9c4318847101221dc22f873f08261bec29d41818b1604b4857918f104a155444187a10301463e2c58701215e427439d518d81aa036401050af8b16177485751558b160e94034867b22a91ede44587b71e01462e2ee91308bff17b42ff518983463c028c3c57108fd45de2c19176a30b0e3c3958738a3071d1c7fa5181a07605ea8bfc51f0b160e9433d917f0e7a154c43a887710c6211c40487a708be05ec20981230a7945fe2c583a500d219ec0c18fc90e7945f62e186a4a2f707bc80851798be607bc7ec51778e7221bc440c88311021d728bac86f0e6945ce2fc8776a2e3050c85b516f8be2054c0e5516d8bae04b481e516b89be44ea837c20b20dd45a61e88400a2cf048c8255165824606627c9c5870cf61cf240bcf93102d458e3a6874b0c59458627b84b6a2bf16cc2e2876e900f21cc403452d8a3604b481e8f370a59457682e817a8d631aec358515b8f4621cc8acc7f507fd3c6689e83fa9017034c78c47a98f5211743fe880a8f6b1ff43da51578bae04b40bd90392079455689f81828d631ac431651078116065a1c3c387220d454e7f2873ca2a306bc7a4514f822212da827c5f7087e13f4827514d871e452e395873ca0f7164483d5149817200828a3c51b0a5945160959113a22610128a1c7071ff142ae2f890aaa28317c420187f10fea222c43987b710e2072c89fc5550e7944f67f487f28fc71eec43987e321ed44ee21e8460a273446c3c751378bb606f279cc5d71e7144d61058344a2671fe4202513182663ce2890c34522420d1a3bec00310761df2897c5d10346419e2f89066a0f71c5c83d4f69841e3da2896c15302fd14fe28f85e70a7d3fae2f88feaa257022c28a81129fd71c9c2aa8feb06ed44a60318182a24f0c141a251258a36048c2975123907e1eb644187ad0381428e8518196a24300f41174f018be23c0288fc5970116044c04f80c7007600dc23c911d8ae2065a87dc77121f520ae423882a8f331ff43cc511b9116205a88cc74f20491f5601780be830b083c3ea417b830a15240bd51178fbe1fc288ac5a70b3a06fa889c17f20b61fd2888c5490a8e0d82887c51b0afa04cc38385d70a5d412628f90489fab147c7ea510d8cf6161c033843d09c21182885c84922131fec202510785d60f541fd50178bda420c80b8f10a20b0bac879c5ed21e5440e12b8d24a203109c29d47838a3e179c38b8782a1ff34a471c82571c2d422e2bf908aa0f7147c2f3907aa1fb05842fb81eb03c206740cc80d521f93c7671e82791e3943f609c909aa1f72c045ac8b6121f30e842f69083108a211c3fc82eb080943c61d090f0a1ef08dc1b050f589f611c2879d093210543c617584028f9f218c3e750ef82aa0d7c1328182a1db1b042f4876ea1d7054c82c50e9825a06fa873c15321cb0f6482cc5f120b1438e28f907aa1c31ce41bac3751101437e1e9815307fe3f7c80350438be20bbc06690430801437678890bb21b740243f950d98bba04ac838903902fd43062c590c0a1af162c2ee851b025a1c0429790d5a13a1ce2857c51b025a42ba869c145027a0082868c5f702da06cc0f450cf8e063fd2866c1a720e1432e2b8856f06ed43262f3876ea18f122c2e350c582760082861c13f004143060bf8fc90e7142fe09985d70e0e3ce21bac88310dd0dce1b9857306e942f63d98847110d42ee3a390b98e061d72839d0730e6942de0b290b58b220662859c5b10b660f12858c51b215f1c0429750118bee4042856c5dd0b161c0481550ab839642a67ef8402a14f0f441ff50a585de1012851c123037d407e2d985ab203d42861ec83fea13f022c7a0509d9e7a21ba84dc08100ea00827fac5ed0b06173c7fa47e186ba0eb43f087eb91061faa3efc88b0fbd42664378738a12f3e4c3ef5095887a20be445882f0aad41161eb8fe12089) (ReplayFast.packedGroup 6 0x4af6349862ca4ab033c92a84c0a577169425052b9819e072295bc84120b620f43ef815502fe060c0918061068e0a2c95ac2fb046a0d7a959c1ad07be45ba2fdc0630bf54ac640187c8a55f192c21a52ad8362037c0f052aba3ae21ba954c1a303954a9e2858f66a54b112c2ba52a3819e47f28f1c5d31e5e478c29552a18a56427684e8734a53f1d1c419529d8bc2142c306529b8aaa1cd294cc709026636c23bcc77910ed4a5e3d580eb22364a5692c81c8a52703340e652918c3a1c72218c64f08614a3e343851108fd1fb61d687ed11114a3693c8f330bfd4a2e81f85fea5131bbc38e5287813e02fa942c3850e714a0e2b7847ea50301840ce527f887e133293ec07b02c6065a8ebcfe92012475a93dc5a3094146d641d8807236949e60d181bea4ef12144195275807610ca2b9c573033149ce01d864f086d46b621e91aca3bf172c2bc84e5082a477a8f2d1e50a5d49c602b824ea4df19ec8a6526d81a212fa78fc4f51e3d3dc641c8f70a4d7114c22b8d3aa4d3408c2fe526781120652932c0890339498e18986f8a4c315742b8819aa4bf194c7c6525d86863d8c1a64843903a210a92dc161033949662a984bea4af0f740d691a8a4ab16940e4525380a20a1a928c06101f148ee0d1923aa49f05541c8908aa49b0e7439c524b8b821dba924d0d50a5d491e01d84348eb320243ac5245a05a0a3240dd05b1035480e27d9202a487201c22e5241819a03ea91fc5d5025e1c2429752058b121bec2a1841308c6481422e467384821cbc339523d819607a291dc0cd039148e640987b0a46f01340495235812648ce0088146a46320743de522fa2c6171a916c4af0185449637d9124a4570e740bf92298aaa1ce2913c4b7007610da912c5db1fd2203c0de92238b4a127a910c037017d487e7fb817aa43b443c38390d4a437123425b52198e5a0c2437c52178c5a485624886d10999484e0d9830521a20f141e087531f65212e356884b10a548461df85c6a41f47fc7e4914aa41b06cc0f4520b802e051a904c61d0e352016402852aa3a705a48e94f4b81523da240dc7bb10363d2a903d1ff1f923c1a902c5530e66060a8b3c6fb22cd452e1c8914aa40710fc2675201882a47b28ffc1550722060a8fec43d097d20d641a8852a3f700d421951f98ac207a28fbc48d0b8d47d60468687022611ec01d91f3813e031a7e0c16f1f8147c60a981a3039147be075883d0bfd47b62e587011e0647ae79f852aa3d317442ff81a3107a03ac0e451e79fb607228f2cf3d107e17fa8f1c8131051478611a8288a3bf451c79e91dd907e17f28edc167004147660f081b307d9475e88a875ca3ab22143ae51d3860e04828e8c64f0869473e84e852a8e4b122c266471f8e4a185438f50998afe1c042ea852f1ff23cf42aa9098889f1cac2bf851b0e021754783886d10de20bc79e844f0a553e1e77a8f8705f1473624284bea397169425f51c98b961c042fe8f3f0a5d471e0b38120a38b19b412751c3879a07a28e0c5431eee0d32877c5db025a422c20a90ee906f1df441b445188a220ba89fd05b1076162c89f908aa37f177481351bd8b1604b48578ff702f93dfe11f8f7ea377028c06351b5a36a1cd28dcc7011e0d46ce8d98182a36f01043298232a367416c8d951b58aa2116a8d9c8410c0546c6075883d0c0546be2c58602a35b121425e51ab88a21cf28cdcfe910c145de1828372a28b00fc21a51318916133a877cff7228d420e11282231f1941d621f8476a0bf048c82645fb871a17ea82ac6fb0eb140b601880350a7940ae0298574a03b1bec7fec1230a813f7601e85409f8305a40104f79871a43ba7a5c5ef23353cee2c8901c9e6b0e548a2482188162082690c5cf22ed342e2eb9130911717b482f48838bda415243ec5f11fb921ee2eb902a90e717b481648718bee3d2a435c51b1e7521962f68f3490c7172c7fe48618bba41c242fc5f520e9086631f821890b717b4841409b8bee026a42bc20f10bd21461078fc0909f0e84690484d84ba342a423c20f1ef11ff62c88f28839b17c40e646038bda180a180c20906010c0e10483028837102c20d441d8816107220fc40b083d085e1028216897f17bc25f452f8a3614ba295c51b0a5518062f6860083a317c40e841c98be207220e7c5f1039d13162f784c4898717bc26144bd8bde12f2260c5ef0981086e102821a842b081410a47ed8ffa1fb23eec7fd0fb916a642385a88ef3211c3bc4797908e1e5a3d9c8470f651e264358788906b21f441a47ff90fa1ffa3e1c87d0f85212e43e885a9027218c409479590c61e523e6c8630f99155e4398556907721cc43846eb91061baa418c8831061203e441880e9067222c41947e991161fa23f7c7ef10ad200e3f788028f1720ec3c5479b90c21e6a41cc87b10711bae43286ea8c1f213c30748399096183a41bc8510c1d20d6426860e8b5320e42d44833906a16a2418c8370b51155e41885568ef320cc2ab40038ef2000a11ec207047946a60ad81cb8be2072a8d3c5850bfb17b42fe51a5802e0c72824c58f0bca41228d1c16103c53c1e3958f069e0b17c478251018bce4402831c5f320c53f5e2fb8fd6862f084418b4fd98bee3f627cac20d1f293ece1078fb29f1308347c44fcf841e3f3a7b2c6511ec93dbe1088f6e9efb0cf47be4481841a12027aac20f1ea9))) (q (ReplayFast.packedGroup 6 0xd6c77882c11ce50d6e15e82cb1ce90d661ad855506b1511e1a28539068551160128ef4a887017402b84cea8833ddc21a8035051950fe2378f769007200c3c650638b2a07e483151b1819e138c8d881cca87b10f426f84bea8771bc418d5439805e040c9f054378da6111426654358bca122c27a86bd286710ac25b522f8bd248ba89bc4750c8a00d421b4f378a5e3cdc89b54318b02137c2fe40a78232029c01053cb8b024f2aa17c5810c0521663178858a85b140c373542b8a8a154c2fe9023039550a60b683e703e2079a39dc72b0cf61ceaa13c591010205040cb54258ba2508e80c85fea843028c152541f806a191423a8434a83b0ac401c80c6a8370e6c1c2839d13c54fe62f385e91f19343e0058019017d3406687826b04be09dc6804d0fa7f209c412c8d0ea7f34fe46814faf9f5e0302a0cc0090181505e7358e2d05523a2aa0ac34d2827046c18f5411800a00440a4540f80360034063540d9d0a389c1578ecaa817193411754098f322122116c65104590ce63838338a80f00e41155405a4d20722a01cefb244150063d091dd9fd206ea3eecfe923b90ce68878133105a1f7419c53ff8d3e0a7a9fec08527f701ec01053f984ca3812866d2e92199371e1ed82371b8d4fde11b8dc2a7eb005c0a653f39df64e9405f50bf8afa42fa9f8c64d045949c601b814c838b19b493841bb8376167c0e253ef8b0617fa9f6c59b0bf94fae3439312a7d317342fe53e78ec6171a9f2c0e101be00829f1c03b27c3027c06053df8df641229eec0a301814f6e2c284eb00ca180c82e91fe906b20d433e53d9841a082c14453d7807a150a9eac03d008214f28a9d1530bf94f4e30c800b0c56051c38e904aa7a31bec9c753cf8fde19f29e3c42126b14c6641d905b278d3f562c790491faa1bec0919318840f081c104835ea6834d0441f53cd8b1e4c4a9e5c5cf0bf916863de881d0f7617c4067843d0aae168425f53c98b1605fa9e3c58b1e0e459c0bf53c58b1a177c9de86f11dee4efa98cc72b26314f0e324871ca78316342ef93bba0824eec82553bf8e3a193c29e53bda096410408d93bb807e051a9dcc5b10b660f1a795c5151e554ede00280c0a76b19c412753b39e264ec40f488710b86111c26753b18ae205ac26793af892600829d6c4d309a215c42e181e8a757163c7ea53a98b1e11fa9d3c2c51b994e9601b803b0a7946369c2918d1e934e140f381e502d63d229d1c08300ee008299fc039267d4e8604f80e6a73f16142ff539d811a044a9cdc67d0fde1f229ccc5c1096d4e5e1f281b307894e560d981e4a72703ac8c453918ac215c423e52cfa59e46a29c7cf071fca1e929c6c44701b6133a8f0c67523c14e2e327847ca713188c3905359811a4d629c3cde31b2a0ca46dc5385835e059c0f153838e12218a8f2c5cb23c94ac6958841aa38f06bc8e3500d835a40329c0c15326114dfe33e806d26fb1e2c42a537b82aa4c229bcc1af0b8d4dde0aa888aa6eb028c9b9c02f01814dc626d84850981430637d90c0a43b15f490e4f0b9e163fb492b528f8b264a3a8edc16b23b54dbe032817a944315f42c38a20a6db1cac542536b8b26144c23f50958bde425286ac70121a9463e395918ea6d3144c046859308fd4d9e0d1916ea6cb162c03291fea6c7018423c50d5a1aa14aa785c15b1e153fb67f687e4a6c31c0c8c14f0b87ba3c2a9afc5cf21c14d762ea8701200214ba3edc72b26350cde29787db066d4d6e354875ea6b31a1c28a847aa6af1cac5e850e18e0643829aac7030e022e5a9a9c2a9055e39b29a8c2ad1d194d3e30e8720a69b00f49a5c65104654d261f083db15c14d0e2c19342a68f1b0c15c503782a640dc8b75345807e3e329a1c57d0b1628b2332c6650cc615d29a0c80f09414c869908df8a67f193415b8232a67b17dc1fa533b8e56267299cc15502fd4cde82e85fea66b1c1c2e99248a66710548a353318e0e263a997c72b17954cb639c8fe50bf94cae3958a0ea6531cac5e753278b1620ec82d873d0aaa05fa992c3c51eaa0f02991c0070541478e20a91e2a643378c1958db8a63f0ad40c2531d853218b298dc57d0e021754924531982aa43023edc82b0fb5438687090baa62f069c98ac5dd03814c4e21f84fb08fd4c461eb815b11060ffa987c5d110b63ccc93c530d811e05947a0530b86e60cec142477d8efa2d7a96dd2db08ed4c26095888aa5cb04ac97253078d823c7a982c3e3060a42ca817c15b205d1df65ac87750ef94c0e81d817c9e7f3cfc8875301874a018c0bd50039fd2400a0a7c5e90d8212da0a5c14f0012052a97fc12d11154bf63808738a5f7199c127477d96b21dcc3be8a64a5db1c043ae477d93ea2d8c9768b60834b06943be52f9a37e40243dc52f79d8e03d4742487b8afe21ea97ac12b073a222a979c039017d4bc60548020a5df0f9c90952eb825a4baa976cf03107e3cf485747b78f6e20f2975c39121314ba679987a4a5cf1bc439052e5870605fa894c3a522514b8e37d92e190763c1a96fc7df0f3d4b7627a84d0a5b700d47c652d98822171a926c70324994b5e328871aa5ab034c0e451b9a3724b4e7f28f02a5a3172c2fe52cfa0463c0a966c701240d4b2e06680fea05f0f8481752c98d4602bc15050138ac2157c1f19012a58f06b4962c3df03994b0e0d99118a583193495fc0390465) (q (ReplayFast.packedGroup 6 0x2ce423f86e1075630dc08681110ad2156c6698105188631e466d84bb07ee0d6c59c847f28de51cc5804b398bea17cc59e8b01166630b42728f6d167212cca39435b983651bc1ad4c2d8bea16d42f985ab167a2ccc2728c2d167212dc3708cd498f330dc66583f70756332436d86d906b6323c580833d28e530de61b8c790c4a332c1d585b90b6e32f415083c8997b312c66583f70bee32ca61bcc4b07ee028c61b4c7998f2312c665948507ee17cc2b685f70ab651d40868105290e008401b8cbca90f15a42b685f700be08fc1f94c7999960fdc2dc85f30ada17dc1858c79024152162dc85b72907084410783c8a903028c98f547f8d4a18b262ccc5d186a0afc62c547d821e1b9aa3dd1190eed30b622c84531859332e1fb85f707e2332aa3cc2a9190551de00580c6a8eb0fdc762547399b232ac1578c8286b70d6ca05c039045e19343288c8ea3a700e4a054ccb87ee474c665547181460a72a37c64728db00e4117546b821a0802a34c66704910c0e37483028caf195c6655467801e0a82a32c6430d11518e0d6916e992717cc2fb8c930401517e323945ea8c317cc2b685f70ab632f2a2fc28328bb00cc11754558db60a1a664c5b70b720f24a2a8ce099670c141f94c4b9896332a649c08903fd31fe036878b0f8d31f63728112984b17cc2fb810d03f9306e6128c1b18fa09b46114c1b84e6099c60d4c25994e31fc1348c249923324c6538c9104c632ca64ec33b06f1324e64e8c9304be332264ec25b04ea3272a2dc66704995166361876e8caf17dc32b4c7798ee329c63e8255192131dea2c8c7704ce324aa2cc25b04a631fa613c0510499195e9a4865717710eae61383aa98d731ac8e9c5f70cae30c4a2c4cc38cda092264bc13923a5309e6558c27192e330aa29c057048d30bea2d9453185d516e13b82731991516632b8bd4a8a709d413b8c24a8a316e42db9024a89f0d6ca299451194e0954136944ea8a70d6c1288c7d18fe096c1398c772736306aa28c25104a6099c1348c9327363092a27c25106b632449cd8c22a89b0144125544980a2091a64bc25b192d309e1288cab198609cc13a8c2719aa4e6e02891378cce092a035c04500d533be55d83e1163532de07781fc989733bc6554c398bee0ecc1f842dd989630e416582dc987330e46574c4b989633ac1648cb69d8b17cc2fb82009ceb17dc1f94ce78ede1dda670c5b90b6e15ac2b685f7078a0de41f94c9b849600543164c8f8b6e16ac3b79448991b09141bc4c79827207fa62bc3f106ed30e616682c7188a39d464d4c3187be2bb260fc051183b19b4125463d840a086410a8217005218d431e8c30966317dc1f846578bee0f641e88ae0875732ac63c8c1d0bea17dc1d580ef01e2323407486df18950eae1538cab18f230741908b31004a08543e187d10756307c0308c3928aa514414482f907ee315c34f85f50daa195ca2880a31e36515415a8321054e009410a87c90fde1b7c6478ce719c6338431d8ca388b219f2647c56b0ada17dc1f983b306f1315e2fb8c3b87b22aea61ccc7919b5307e15c85f50bee30e404f80ed01d2015c0828c570576316260ecc7919560eac2fa85f7191e0ae461c809f187a03b460f80570576307261cc5f519463d847628c3b057630e2762c2bf1d89328e65182bf189530f62fa85f7187933c607780e8991f31e465580a30bea17dc66d8c2728aa325c1628c43009a03b263cccab191e31e2618c63b186133be1fc8cc2991f0b1c1668c8e99db03bc17c4c8f988617d42fb80e9020a39d462b4c8d8bea17dc07780f7289931e663c8caa991718d432c939b042d322632c867c98f317d42fb82c1058e0b346478c3b00ae027c0764c5181de0302618cc3119dd30de2fb8c3707e530f608180e885bb0b746488e7505c230f2618cc3118a233c46768539226d2cc61d59453166231e463e86db0582323261bd44f07e12cc61d5945318f217d42fb8b31191630dc0748c88986f15b42ad81f7033a31f40818c36991731e42f985f718a608040828c8998fa30de15f8c369663314c2f985f7166207f459ac10d05191ae635c862c9663322c2fa85690be617dc2ad8c5303fa02ec088810d191211fc60d8459166a2ccc26d8b30a8af027c0725453875631f4a298e75186e51541668c8ca8ab17d477854538bea17dca298c3701d20414629545398ee0b1463e4ef18d3e3bc2a28c5f50d3e198436a544b81523c6a1d5c2b1075551262f987769d3f068c2e881bc997b066c0ff43ab99563a7c10e94490756512c65e544f8b7216dca27544d81d23122a25c5f5167e261c08880bb020a2cec26d8c48997b08742f98b4687575124650821d289651340d685f50be615b42ad8b47167e138ca28883d109203ac3cc81cd039203ec1d5815300c232f44f7833b033551462f98b470b06180a968c57925a1513610e85f50b7216dc2f985ab0ab62d1c59f8b2309c60f241e3830506760cf41e68b1b2096056ca268b42a89f0c141e4544d8af24b4481181cea89708742fb8abaa8930afc6504ef18cda1b52762c2c5191d3a7e10e82b118b231741608c7518ba0afc15d8c3518ae3a5e3368f889ceb17d42fb80a91ce7015c076435b86b63324653826b18fd396e1978e3086b70d6c659826f18f90d6e133827519150b5e1ad8e971cb60b5c74f4e259c4a3b141358e8286b7) (ReplayFast.packedGroup 6 0x53e614b94e0a7d3136c9f454f78c9a08ca061c0a3018553d614b83c6a9e7194411854f187be2f7a970d2e1110953be28184d0a9db03ac81754eb8c921c6aa74c3910e5620ec8308f0706ba1beca73c2fb068d53962fa843f1a01538e273843d2959473e33d85d3082a473aa70c23f0041537e1fa8408a4a7494c14654dd8b06173438391eaa9b73cc481354d98e8e4d6a7bac55f1ee9535e622821d24a7494c04954d5843a0a1aa69c611049d53462c185ff108220ec82d922aa50b1cac94251eb89ca10548f585fca99f194438e54cd8d521d6a8a1c39d22854706825858f2381532e028824ea9934a2438e83130789531e27493e8a713184c9c454c584160d0aa61c7070a5d530614883aea97f17349cf54bd8ca21dbaa5dd12d20ba4e7aa5cd02d032d27ee1cb83a313f552de1eb83d317594d369a68ae0a66b0ffc82c87f30b4e402485c50dba1b61d6a8a1d3350aaa450aa5ad0db080152ce002800701c552c62c984f9201552be06683d92152073aa56c485019e0724a55d231097d445e201911706b9528ea518de4a9530bd4202527b8b3a49ea8a1c5d32285529e39784451ead3c5e1e9815328c63c5c7e954a58b160e8c39e54a38c163ac25f9c72b17712dfe5bf87030e022dea5bfcb7f0e0e2fcaa50c21d0509527e15186130465527620785210ae9526e05880b7004146862c8813b2341420e841828ca39f15f48e7549986165252740ce7d1ad212ec74054978c26186c344549582be04822b9c55f0ae5524e0b1805ea9231b8499f828ca91f08441068378a91b3a1c74885291b4544762ae911c99b7110c02f4caf8116336c657534d87a64d32a45c47f08f252263228f8ca90f01340178094a90b144430648c98a36174c41848c39192232c0104805918a230c0104073900a116a038c14324cd0006038800100e51cde0b2819c8a8f1cdc2a3873ea39f473c39f529f835a4a7aa3cc16524c951d61a683430de20c7aa30c59309f21832a0ec5d9082a435299ac58b025e4cd2a05c55d0c194ebe28a939ca6bb1404306855d0ac2133c9a8c5c303c14cce2e99332a69b0f3c56b4c9b841a326a39dc38f0e754d062ed81c0a5cb055497251298b1644a2903c58b240d48062c09200a41f162c907504387b2410a72dc3331cb547fe1549350a3db15e48f6514b8b16452a375c58b23fd147628e86ea8efb193c3be531f81465072510c58b14414b0e054829ca47f0fa496142198afe48fa102c20504313c260b08f088f8f16343e351c986824d32880c58f220142462ee9090a0eb15f43d347bf8f7e07327cec4d309a2111c9d74c25860a08941118c249e1307b48364d018a3e3e72419c0eb0be21d1c80381ad0a9e20ca676c5710ac21a1c36f847e8ffb059404787fc99d7014c234844a98f331e41a647a7904a169c3d34ce3836617dc3a785e90b8d33860d981e099bf07ac0b0819d201e426a66ac4852879240675a8ee5066238ba47eccd511fa1c044804cdb8c3e185c62e868899ab1c1c3818944999f092c1bc4ccb8af24d72664c58d0bbe410265ec40d0822178428684b6990f103431486170b2214f482081430e391d663808758831306242ba4c5d8a2a321a426cd0118ba213470782691a2d32be206840f0b2e11f2650c50f029d0ee61dc85c69927508415c4c8f8b2e103420786871e1124de3a785c6926713d40a749319262136c2728932926324dc26f8930829f1034208814e9917173426d848526824b42643c40d081e022c63ac59708f131766808d2f1c36095c71e4c45843a0a3261ac93f126a10544a44c2b87464f22612c373047e09047cb8f4d0789306e10e83448fcf035c24984ce8eb317543ac852e8fa313ec83a47c78bbe14f23bec539086d1d8600281468eb71d6c2ce87608c7b160c8e443a78be617dc0fe42158c02408c0e6406b8756513c6278b010bea17dc0358c3d013e39cc142406b80d60eac10a8fcf18ba30d41668c74842b3164035c06b080e195a035d44f189e195c20483a7006e309460d835b07560c842f985f7195e30ac6438025042a1f1c3e1878b0fa233b494381fd188a05cc078806a874f322c32b84090756513c6278b0106b616dc2da85ab0ab60d0c1a682110de20e9c08681f7020a0a34142877d0c86199c29e840d0db618b416e86a4874f0d341a186f11916195c20483ab289e313c1ad83210b7216dc2f9856d0bee156c0fe81730336018401780bf002e028c1e3831f069e306c6628c87074e1f9c31e4c8b8cae1dcc32b84090756513c6278b0119163094370828c984b06346124c8ba89e313c19085ab0ab60d343248c830a7a4e9425986e10db210d42268c1b190e33ac6458ce299070d343248c7986861bc438d4c4f985a028c98f9472985b32aca3c8ca0887300ec32584388caf32ac32b8c8307560d6c5ac8657055251cca408ca08caf30b463386571926518237cc6250541195e19d86f90b7216dc2b5856d07922cc432b46f986820eac37c8851191d1be62b585b706760d0437c8c2d044a082c2dc85f7078a323c34c8c4f003618b4670824107e5313e1d581848caf0ddc32b4c37989e337c2948cce985b0eaca054b2996521c045964c1b875617dc56083ab07be0f845ab945116a92cf61ef8ac096730cec1e2435b98ce0fdc7628c7919b630dc1fb83ab0ad2156c0868111020a334c62184bb06b6)))) (q (q (ReplayFast.packedGroup 6 0x12daaf4c5dd037d579e2e785feabcb173c996c5832659577e41d8546abbb1c1c2a345a1819e161c39583d702b616840e7481b82a6206a99ac3d9266944268848878aafb04bc84c53358e060e5c1ff87f5107648a499a859f20b148a62a492288f371e6c82c4fbd8a7a3ef48254ba984d637ca5ccd57d175257745cc95df14ed578e354927b26b5577e2ec81a32bbe57862c191230bfd577e821898c97335774abe8ba917323d9c2c685df290a13fc53b85d9034626445c495cb172957761fb8b992bb741fc3bb51cd8e560e2c8e655d985de375aaebc3d9039912762ec875f0b461272aead0bd03814a5e0678485252e0702abecba907b21c0c1cb957d07fe1e6e3fa85490f3557461ec901697532ea45cc8c192ba22acaae9d13d080957462ed81a30bbe16347b3907f290a13fc60089bb1822572e95181c10f6a207aae3c1a3208557161e98747039a1004adfc2bf075d441e3808df8a1df1b6c2684e038346365e1ec81ca97332e645cd871f1b2e0e5c3818dea9bff1eb44374d97982e2e665cc871f1bfe052c2be8e030e02365c87787a72b9543beae38a769c0715f45599107170e28041d1815321dd37fe2be8b990e3e56fc3808e0303461e9c8428f39024657042ca849917122dbc20a81651bfe47ec0cb4e038e3e56fc53b8701072e37aa685c57d0e0e342a5ccce032b8a2e6453889fd2adb068c1d190e69733380cae28b9902961c7c3818d972ada573e0958a30aadb0e5c2ec89cb07b255b25ccca2f17322aacae4c1530256068c2ed95c2ab8b380c0a595c50e021c7c6cb95c92b9b29dcae5c12d140557262be87a72b8f450c4e755c58ba6441c53a8a01025a068c0a995c3a07630aa883c57d22861c1c68589cc9c07380c5cd91070e3e1c0c6fc5107982e380eadf8e03220e29dc8428b6ea20f0594380857d0b2e29dc0d18f392086048c88389909c0756fc38f95c10e02144470183d9072e1c042e9857d2afa436e86d855509364352ae0c3f70eed56feadf8707174156fe5d0857d1566342e0d18d0aab030e2c1cb83a313ed47361eb815b2b012f1626d91cc97530fdc8b949978b060e2c988454b97922f144cb854b175156f61c28bb8ab772e041cd8b2eab7310542be85d30a5556de43c87fb07fd331e0b1952e987f331c65280f5187d4d5604793ea9827304c9aa8b9cab6b1cbc8ce55b3982a41ec5cf55b18562030a9c5c597011e08749308c79069a49749c555afa05a066aad6c3610a8e097c1fe55ab8e02473a8d5c1650335155e2ab883b235556a688e84ccab4f0594ad2c08f1e854d6e2ec935aab4717648134c1386424d543838c12ab431c54387862c88b7161c2e984150a561ccc22d52a18afa4a82acfc6750df61cd2854d0a9039956367bb958d086956767af8738ab371a8c24b559989ba3cba791c1ad07a6409c43f80eb1e4620caacbcf4d0b8d3c8e2418f230399153e1828c1a8a97033c24285d90be206b41e98747039a152c3dc854f10611e6e41d922889471e6c25152a389ce121495152cd889e4b327dbc58d1f6d13e62c9843f09f211e2acac3a302a655faac9c22905713e7e2078f9eab230f64ac7c2e70805563632582b8a00b0e741c88b668ef3146c2c590050e7210ec3bc558b8b1a4e94a9b52db89f210fc2c992db296140162c5873910de21dc79e8fc70a5640140c154ad8fea100a40dc065019e10f440d8fd29f931cfc7e48fd28a9717c424280cf09ba52b40e4854b10621ee2ac4c50127193c8e0658f228f37104c37d8cc883571a1c37341a98a023d9a09ac04b035206ac001c0030f3604d2ac3c72b07161ce2ac2c21d2a59232624288c8a9b31764a6c558387ae2f3a86dd0db07fd415e2ec86a907fe41643f985a720ad55deabb802099670f2465983c6ab03073c1b082c5080555fe17794aeaafb176499a46c78e261b1c3b7557b8e261aec3b755798e56162c3f887f50fbe20ec82d835d1e0e0cb40bf55779f8208fc03b80db2aeb111c02f55738c3218ac38e557180d2060aab7c03929e54a463089290aadb054c99a556b8746437aab4ce1f1d420ca46d347ed8fda409aab3c6170c521c72ab2c66d0515527630f86290e6252727cac2851f2a0a32ab1c61f049549262be9248aac3135436f84ceaabf027caaa555d87c22f3aaadc2b10791556663c83430d7e549aaabc16506f5555602680e2aaa70dec1b9872d0639497e020925eaaa30e741c88b6caa9f00f4118554d888e0082aa5c03d29ed552610e834ca82b50541a25547813e038aaa2c6130c2a1d52aa1c11b06395506929807f051954fe3978378aa7b1bb438e86110e6154ee37a8730aa73091c124805b0ce154de2c68fb723a21f1aa9ac24b00b60ddaa99c46f205a10d2a98c0af054954be2218d00aa5b01dc11f8284aa5708441888f80aa533c2c5e751c18e2e4702a93c3b305710ec617d83b0aa4b046c1e255238afa42c2a90d52114060e445b75521873a0e14507551f874a27c2a8ec64d0461546e2af856106ed53862b0855f06f2523ca7055198dde1d52a8bc6130c461c72a8ac0cf097d544e0268090aa2328c420a8a26aa1f184c311871aaa1b0a1ca65828caa17193c1b4c03b1f190d9e1b483670ae954263a38bdeaa0f156c2e355058de2533aa81c6490c96150a94fc5f1253d5406221847ea9ff163c9f554fd8e065342a7dc0610225) (q (ReplayFast.packedGroup 6 0xc3808bf4aa471f9ca1b856f04960de41bd830507e14a8e00192a3143d542e209882f087611e2a7dd1a1004143de0ad83e121ed538e3258649208152ee85b94af82463a7aa4cc70325091f8e0ad83e10fc63c02951d2a3290b000c5fc541d806e052298dc81f0f820722986c845207244b297ec21d018d4ba6a9c93f6a59b17942e352a3a546068c00192cd0a2e3d9c8568bf4a59b000c8b98bf6a547000c54c513189ee44c2937c6fb0a8147d69749316a2df45bc43b51cd873658128b7d03f2c1545963809182a1070234343908326b1015602c8054a1cb1c4490c50678b9e419a850c5cf297541160268020a00f15f497e4feb8b0e50727f1c51508f13f262c3926e9f27580c2004f23882a21aa782c1a310d537fe37d8c1a951706d4a4c48b3a27a0ffa001c00311660e2c5458bd09b2f02240ce828d050a058c97d4bbf810a2e6609f8194951722cc1d183a12b82000c55981a3169228d42ca9479208626ea459c00311662a2c7f18bd0951757040018a8b0b2a375417782eb137651e45a44a8b9166068cae0800307b228d40a9858b22de40dc3dd812d20b6305c7e9858d0bbe41fca4289bb00ca3002286c50d1ecd28860a88d96916f0f4ca1248b380062aca419c07529351e6e2ea8701204d1de63cd83fe8b4320f43ef80eb2399152e30b8020886313ac080441787b244ba103c8490ff6428209ac1c90306032ca7d402b8856150a001d5c1000616540158207026a10c45464135840e000c5cc854b0ef2142c0018b990056081c2a5877909fe145c20b90450269105e53c84d70a2e13fc28884168a9745c455644318e021754813887f110e03ac415900722ca548a20bca8b12d2168454442078056000c2ca81a3210a105c2be87011e72048c7f98bad0bba081a20bc02b210a000c5cc841708621de4285854a8ef33d9c791454ba10a000c5cc84ff026b04d42a58bbe8863145c7b38bca882f16548b88ff3024657a45ee8fe90fe61eac3f480eb03465712103c3d3204e21fc44380eb0f6657da09ac595082d00ae001859502e62e641908779106600ac542929d0e0217542ca87371fe62a8c091952310463cf488d886f026a081c986808b14be25c41d082f7245252ba103cff3027e2a8c2938431153e10cc1d0841514be37f4a3c84e712e104d628b84ff0a2225c455392a3153d00ae38085d50afa146c2f8872b07160f5c0ad958721aa4c6c436840b005603ac3ef882f1e0a073c10381349067000c2ca929d000616543bc857d0e02068c79c81231fe642142ea8833178607043d787b5104e2224295875b093637c2419c5951fe6068c28b84ff0a2206640a88bc3133a2f1ca718bbc8ef31de455680030b2a4a7441947799ece142c3bc48338ef2000c2ca8b99034642145e5873702ca0c140cc81232bd21eac3d780eb10763fac41995c7136920cea3c808b16862ff41d08f928ef3000c2ca8b990e7f3d9c20bc5df02861f1c825864f2a6606520acc2970791055e17a840080072e6419087790a0a142c7b3873f00060e8c0a990df17ba42445464003944222dc4598a31144e28542ea8701035a0f4c813887f110e03ac41987b31056401c0e6809d0382548c295815702b2105c001473f8ef21784285860d0ac2157c2828f67144217c439f83a302a637fc7919091153e4b345424f23979642145564dff82a60e8c5cc83051e461c0484c909102462a7c7e48a5f1baa0ddc1738dff14c93f261d180690cf63f22791c1530746436c556473f97321de42f0850b0c1a15842af855d0a0a3d9c5108a31144e273c38081a3210a3ce45078123060a37c439f83a106ee27bc1e68dff13ea0b9c3df80cb01a63c945154dff843a556239fc1a30e02175439f84530a56435441180eb1fd51cfe38085d51bfe1cfa40dc1cf0196044a3bcc77914520e8c0a9881b1ece41fc26b84ff0a22581a40dcc0721222a8a3bccb990be2176440d8f230746054c86f956d155a1c0421885930a221de439590e52afe25c2872ca8d150a439452f82eb1ba9439618291f488632ab43808a9f082a37ac2188de6a1b7068c8724f238bb2273c51881a30e02583428890db142a568c791887f1456121441950db939e421450781a314620c1486d83a113de47d48218962a3eb47d49ac950b1835436e4e781a30e0215f42ec83d91be2436c82c560d94621c042be85d92a2214acae5c82d0f6a070240dcf6720fe135c27f85112b9658344b88aa710362a7ab06c3a32c19572e2ec89cf12c628ac51381a32b95584e77d8496ac23015c071560fa74a0302873c1a321cd46b626c91aca473121491c849eac1b0f642ee81a307fe580e3d687f29733580c5cc8ba0ac17160caf355e9834657a2b04c1232b2b1754a914b9987ee1ddcb01960913222e645c885e10a1618342ca9595140558261fb87771732580c5c89063254e280c5cd83a302a6424453b560387ee580c3bb56058cf6151ab01d603254e5812b03c9af17f6206c6025605a66a305c6858ab2ac074cd45cc8c0aac03158c2e355ff8842163c7cf807908f157f62ea9026abf70e8c81b55f982464c3a822c38b208952d63a394b50eb9502e2f084f328161c92afbc1a3039606fc8b2c15122c957d62898f66abe7165430655f19f2e171aaf7c42b1991490e9218840ab6f56dcac355ed8b3e17faaf5c71f0b8216c4944842b0c92) (ReplayFast.packedGroup 6 0x37f45fb5559a1360c1c4418c569bfb581409a8beb2b8a23a483d844d2c0e0204219808900c2161c09a84e50b9a17f442088071bfa10545fa4dfd8b0e118caac8dfd0cf6140c5935607826a2fac2c385cd09ca17f441f8fe92b8a23a483d8135032a048c74f9606ac1b01840ca560782462a3c8ef8a92ac0b04d45fb85570346160c2e885ff107a03ac78095f9026a571404585970e6e2ee2b01c5830ba217fc41e80eb1772495c5ea55f9826a2f9aafbc15f0272065aaf4c73d0e6a0ccc0df55c5826a287c47487712b89576e096852eab8b04d45fb85572b7717440d191230f49568e1ef8ba2aa530f7c897530f801600740a34dff9df6031a510c12d23bd272682585430b1e3dda4a1c42d0a8523d62e5812f0e0e5342466c8cd13ca0e6c4fc48cd873a0e945824557826a2a62156c2ad1ba1081e1c88b12826b04d410388cd139223a447a8771210a155c4a183ff0ff240fc42d93109287068c9b5958291eb04d44e48207119a51e493385950b22048c9878a208aaf0e5c93395f916d504d609a88cd1392081c044855724ce048c4748587261e23d43b8930f179d23d6a3c859524ce048c83d81a3038e0f64add8c610e9e0c14a94894305ce3ce46ff88f498c3568c6f245578b0e17c40ad872b07163c3c67d8c610aae1eeaaddc40123bb47743f9420791d21dc4103557f87160e8c5074207840e0e8cabf8a32842f18ec10b557fa75e2332875c83f1fd217440e04207919a081c1ec8a33034643aa103c20710b51df601f877c94fb0e5c1d189c0919b37941cb8a7711d227246f2838b2afe1dc40e395bb0e9e29f44669529150129f64e48de511d256ec3a7957f20f604d41c592670246071c469952914fe477c4318a7d0df6279e2f489e6ab7737940e395a394220fc46f6559185160a143428232aaff3794a99c3a3139d54a64418bbf28f20c14a7081b7014632caa5fcbdf2a522e7aa42c1232079470629e91d120952726474877113922d1c8e093af83464dae2e895e088b7139422d51c194be27264e481a3074204d433d85872381272647481350ee22ac41ec83a10cf6161c17591411392100a945d28b0ff147061ec82eb2281279e3608f2087af0e5c1d083a313c104d64748771026a47041eb89e6a62342145e74a8b81161a1c9ec859701164ebc795809f1f3d28865cf8d0b1829281e3f9840493cf165c04581c70e6e560c1f98dec910704e454543d7a38204d451083d70b4229dc5038a848b43059484f43d78116165c39b88e920f62a142c1815b07ae220c2d089e69443216c41e80eb107e3fa404594af0346165c5108196a547165c9d251c197fe04d48e080891bca0e8459b51c1826a0654091930f153d43263f98fe922292a6e811885a93931fe42cf928a90e721cc1ff413591d21dc409a481b8e2e3eda20bc6fb1f6d04d620b8a33082e162c1d189c9082e0e8c0a9813507b22a6c40d90aa95370e8c2c5815311d20bac5a393af0196073c3dd905b225a048c3c18ab121163052511c70d24c527265cf8ab10256271ea00912c9037068c5584417826a105c40d83d91392271c1cb83a11382216c41e90c9153527263f887f914462a6c81f80cb01a6216c79389c8938f100cac882eb138e26f480b89e0938f160c9d780cb153620f442d85ff137e173405d89c69447160c3fc903f0bfe1734514481b882e04d4474881b107a21243fd83d91536288c1d090c981964ebc4f74a2381964ebc5114a9b81d607340d189ce94470f6420182eb13dd28461fc8dd6940f0e5c2c19310939708fc66d481b8b06216c78185ff1396173438b9049138d105e2c1813502a60e8c20b83d91036220c20194bf13ce0bac55193c714bd206e1ec8153107a2104075905b0306018428a881a93f729dc0978aac93e7084410783c093cf216c7818aac916f1c5c8644135a38204d445b8a2315360e8c0d1812d07b240da45bca271e06210482d81530746422c54f4135826a2ffc54f89fb144e054c9848b88826b2ffc5fe91c111d204d44f38a9f17ae27cc45b49e78bce1c5c3718f20826b23a438b91c113ce2a7c42d883d108203ac82d813513e70e8c51341359e1e068c45b8135140e28441828c1b1baa0b9c4f9413582a604d28e0c5830b16288a4f3cbfd13ce47045ff49e787420e8c4f351c191d2179c38b91c10d823c8454f88b7082e28428e0c8e9153e57e42f391c09c07054c70150b18e5642c47e448e991d25212851c5d10346022c85148e991d24dac951552380ae0082a85c7470baa22029b5d0630eed4bf62c187b72bcd42c6436838f216123a600188e917d54a8610e8d96a4f3453443690b18fbe43da474c77725461764aed80030a2e23a45f98bf50e0242c45f38415254219d433d8b2f01120a2c089828d013e071493c94910dcd49e65df92fca16315f43808bf30b2a1764045936b10de3cf4858812324ce49e29b5c08b0e6a19d484f857126d549e62be87010a362fcc2f88b2f177246141c7815b10da542c86a48e98eee4a8c2ca85170c1a16bcaed800302ca51e4a9988e924f22f9c5fa95bb239e2cba93cc5d90116065c0918bf50afa42c441687b524f22a62474d47902ca17640e387371fe6018404080750116048c09c8be70b0e2fd4858841510523d6caac8bef2a4655fc33d88e911ce0082abfc5872542154422f5559887a136422e5533abb6))) (q (ReplayFast.packedGroup 6 0x3aac71883231d710d4e75a83531d515a362c583a30e715a2e2ee8fe920122114b439026ad131eac43f8845237e5a1e0918416a77f16442f293bf20995a167818f31237d0b8e11b82e2ad071a6434a83c6ad031334268844701c559fe7098e2304be381ab3ecdb51b6e09d46de567b975237741378dd4a54b19c495256798d420a7ab3bc16103da3d02b3ac5cd09d21802a88d511145159ce08c8146ace307bc0b091d92cd14a36275928cacdf0fdc09a566d87a25092b35c4e924d240ba9aec507084a12dc370802f08f54c6e06e935d03e616bc2d984cf24ab15c40f044c189c6495441e931b098159a60b081ef03cd599e097841caccb0ecc78d50fda1fa06bc66f535f8b064d7ab31c12d206d59860fb9478acbf054c97a565da4ae596e811960aa5af4b5c1a356598ba217faa9ac3730c3a1cb4a9a5657835a0f4c0e6564f86fe0fea5f4c1cf039a15245f45255a23603ac92a44c18c02180c2cd84c0a463138c8e5883d246152de1ca90dea69b52dc9a6535d83e64d72b0bc1b52c2d57a62bc95e8a4c71cb493153338af64ccaa43c103290d54c63519530a6330e4498c4c258416309279bc5d71e6d4fce28f93f2a7a700749e9522b8b1648aa227c155089d3f561c88fd4a763059c9d851b58b0e46d2410c0271041545624686a4a9b7173ca6d95e68e4b122c3a794830d8213d439293ed0ede193c93c5231819e138cb2786030b3e166c2a281cd24625452b2ac0a92c2113062a484c0a637167c30044c1819e4c6c26056538246218ab28c4eb285d593e2718601239620f2b26c5b50ae922062d388810fe51c8e3288722ac97191cb24c03d0465591e8e4954b0edd00ae9a5802b046554ae189952aac8b1d043ae56438a4a148c18d563781a658dab20d03f2bcd58fe42184be871b018c1c650a18b0a42821c6c38d03051c963a986d10e49472e88d80eb019e073c0e68553239558060a981ce8e4b17d424584f52c021c92a61c5832985401680289f9070a2812b1ec3970746280ab1dd4970dcd58e63348730a723023c3439390ac571a0cb1555b1807256c29c8c5972722066ab1bc3d9039d58d62b0837cac6708741a1563187b243c2b17c5cd23df47bc491562d85de03346b6562b8cfe18b296cc52125b158a61738400ac4f063414552d7a5ae0d0ab12cbd72b4e2c8a5f1c4e317c53a467728e7105563a42b11c16518ad588622b80faac3f185c3148720ac3b01ec8d5561b8d82141c25b56198a461c82b0bc3112929147628e8836a98b0844a624f4380fa3d0ab0ac48b09a15836365876ea987172ca61560782a630aab01cf310ebd57e61cb910aabd3172c2955087872e421aacbc0610335556628386e6a9db1a1c23b52dd89164b7283cc51f0bea122c27a943720f1431e2fa90c6a95f10b429e5431a05e2eb29f6c5f5091613d4a1b8f1f0d7a1acc60149b181a626c28d9c4eb00ca46ca860c12321814b1633e841b0ffe214a95bc48d0541495606792550aa6130a94ac675256d248e0d6892289e3122c278927ea51b019407f52818f7a03ac40e883d27da12fa93cc5f5286e300a921d4ed1079428e27185cd0bfa20f4075911b162941e6a1a95969bfb13d424594370bea10fc90a8c030d7a108c78f4c038c5a3d3483c4be98b3e17f258ac485019e4a524d6c9ad09c6300a491c0cd2589242e222885e8aaf0e941c88b1488c7137c9219430826b118cae29063026a155c5fb47b78f6e17f2474c70725a23f948e6473b9bfa161cae2846320c604d449190a301121cec5db8b2b0e5619ec1c792788e775714851892311d2118c6fe81350a1e053c36080890b0e17a40598a990ba217fc420883b2c06220c790909b0df6239c39d890a924757142319063026a071c8518557124a248c0b28be90166157caac45579bfa161c2ab85d10bfe20fc7f4918783460702851c5572b8a06540918dfd0b0e118c831813517ee42762e8928c8a5f42742974dfdab8a57e46fe88e908c6143c3609063026a155c5fb813517e657142cb808b11d2118c2f485830ba2580c2ff8f2110821bec41d87350cea461c84f4dfdab8a059484f95f897d31cdc7f9808100ea04e40598020951f159c0b19076951711142ba446391d204d423185518ee22fda231c5510bf22a2c6fe95c5026a118c8518be9151e3cfe79f8f02a14704d4ae285f91bfa2a2c2a8846329ba2fd25b3c67b07361cf2231c58316f22dec27285cd23be10542fe81231082499c4038b050cf658342314551826a2fac2a885f91516160c09a84e50b9a17f441f88411fd220ec5b38a9911d204d4ae285910b06428c37d92851771428e2f394ae96cf04d42fc8dfd0aa220f40758b67231229aa2a8c13517d604d4ae285f9151605942c894791bfa4a042c185cd09ca17f4420883b107e3fa454c8b2f034619ecaf4855121454a0609a8b80a147160c27285cd0bfa2104403859125021182545c13517ee57e4ae28a8b011614542cb8195033a15c4a45803f08f12a2e09a8beb2146571447485e72546022c8d08a8b2b8a317428a85cd11d2179c951808b2342147c2cb8583026a06742b6857102c611fc33a85572c0617fc3a7884120ee20ec473914d1215428eae285970b0604d40b29607151e17442ff883f1fd2428ab03c5cd2b8a022c2cb8165032e048c2c1928d0aad52bea57904aac0b210c2fe4dfd826a) (q (ReplayFast.packedGroup 6 0x5672761c5df2ebe3edc0918aa30bba4aac761877517d53b0e2ef975f24522a8c7db8ec315e607bc6f54ec38bba048c3ab8003034607e40df89af0f563fa430580eb0fe63b0c0e480f508095d7e37d870321c62e42baec1431f6d410e3ab90db1452068c00195c103f2410c4d750db82a60e8c86d8aa29037301c091812b10362e42badc15526315d662c78098a7af01049eb575780ca138407d51ffa3b615d2261c43d09c2130a66ac4db23fe335290cc74b24315d561748100aea7174417a972caea30e2c1ea974f85de43ca8a3c12d228d57160ff95c4ae9b0b9c202574b8e024792251c7b10f6a204c444875f0eb6168c251574983e210229add3410b4e4d6aa7ec5dd025653f2ba3c3a32cd948461de9210abb7175caed5745874648a461551d5904e169c8ea574382560e540dd87af1fd2416c3f9817b01ee1012ba0c86f1fd25cfe09581ba8f53048c20987a8ae7b00bc049973b801e0302874c5d721d15ce627091fc8f531ea40bd52058bb656620bec5c503c105de902812302f605f43998176ae6f179c2e35735836605840f581e2acdf07e4b37573382c207ac67051e38b0e1c048f15731810a066ab97c85b0742442ab96d6b30c01565eacb80feae570f3420045a98e8e146c38085a9110e57f294bc1a309ba4a5ab94c9232e4f3f6c98b5725924613a493455ff82a20662949c3d9252510c60328430a95b416ca5647978f2e1fe2835d06b2ddd4a8e0d690668a1302e428493ab25460464b3980b32bfe434ab91c65107820cf47bd56e382c25b8ab33c6512ccd5c86108820d06e55c7e2f28421096d5c761d28e78a5774aec4324f41811e3d02171c2ed05c55c6e1cf921f825a01a490f571987a258a28aed15d0bfd5c5e1f18408ae2b3dac34c80c905455c4e80c87a4ae23048c7db5613802600640734af795ee584ab87c211041e0f2ab86c52306393d767ae910cae1705840f04975800625d2b09d61315955c2605580e695ef1c0c3838af6ac271c04564560582c640aa9a9d6130b8d4cc699889b488d711ac029844a951f057c54753318e024cc28ffc5cd2c093846708935323fe3952708ce151c5e0aac708542981ba50a2b83c701237e2024aca570583620782b81c009063d5c061f283e7063d5bfe6d3917f1d710cae195832706623872195ce1f06563a82b7ec11b1dee0f8c18e56fb80423e5ca7a56f98da249fab7bc16103de33823f1c38f0fc55bd614b802087030e0487b56f187be4acc83596f0ade71fa4b7756f1834e5302b77c74729813c563a38f14addb0dfc1ff528ba5161002b75d1bf02460bec37d8348add303ac3f49657ab7e595ab73c38b211947de8fb862cadc707bc2ca96e32cd15b9602e824aadc7029c0f1508187164202b63c5cf0b0a4a2cb63535f8e564d7a3f6c7470fd95b860b1807d1e8105fe0aa839102fd5b7e05192f2adbb1af431644638b0210f423156dba05a4702b6cc0b5017a0082a81d5030a86412c259858f248d5b5e3338f88a8ff148429185bb0b7a51fab6acd951bf20ccc6f256d38c8a10dab68c49b08aa106a1b4c64506d15b3e0d187e2ad8311d4b6051d9a3b20fca9d3d6cf1bc24e9c6af56cfad9e0b3416f8dc0ad9f354c1638d4e97cb2f942708becad9b003c00380949d5736e46eb82531b8938c619a8d991c620cb470e4335866a36941958db0866b0cd41948eaaad97003c0038090ad934f8ca1c8478ad8f0e24840533987124ce2b62c1f711aa447ab60c6450d11423e2c4908ead47165c7cf802100fa11e2b3bc0dd0a065a8aafac04d274152ae0d781e0996b32d42e3531b860a45dc1bb866f1f11487e90f9332962b446c07581a3162948e62ed8fb71992048c209923903751406280931aa857034c1ec81cd285652aa990c16303d603640f052a38116165c2f28421275614249518479027602cc7cf4049809201ba950c64f248d479e19f8ef6a257190c38e4fe38022005c0734caf823206e246ac8d503ee022c2cb8caf2cc23d040ca815f016e4a840a64caf9fc632bc895816302be526a550c5cb0b9a1744550512b83ee427a7f1c8d503ee02ec30c800b1f1a022c2cb8f410ae23f8a46ac1f701165b0489580cb2bea3d040ca967702a2048c0a1932111aa479c46053218c56083c105861904220ae4361871d264157d60fb96c12bea253ab61c20b041a0a12b60cc5d03ee022c8d0949b02c6427ab5fc2b90ede3c843a682a4a2a7160c8a951e78346479c74f56bd9fd220fc30056bb9f0a08c4323847ca80b068c2c185d12809579638195e48fbb160c2e887dd1d3d5ae62c191e8842b068c10a56b783ee022c0ca4f5983e63d62b5ad6752d67502407e567d9fde3edab3dd67b2cf95ac631984570002200c20d56af9e662112053c19d0332013401880a68a97082c2a58230ad5b00ccb55c64704615aa65b7838f161d5a9e292851f02995a96314800d063a05342b98376a97316440a094b8ad47058480781e1022606bc84d41d1835a056c1ee81d0accf0d04aa74ca38c5e197465147c38c7e1f0c3ff966704355a8605482a4ad3f434c7db569da21e04ccb4dc82d0f6a06eab4cc04d01265a5e00380e688c315242a9846082ef16242a9817708c1438e2c890e2ad2b163c9d2429b87c65a4c18283c106e60d0c1a28241047e434c38c8711053618b2b49c3e318495a4635082a2ad1f) (ReplayFast.packedGroup 6 0x39f472182531c41383671d8e1904b6383271dc25504ce38ea682cd251a22094c6824cfb99f651246e1566b8c3a1cbc18e8376a46b00c491a5663813e3bcaafdc5cd2cd51ede2e881a30f6d40e61c4815522da40e4845526583ee4992af0c0890401574e722826b1c6956de71b8d6b05a2395201fc03f086555e60d1857f2cc54c66a298112a52f161497250f78b0a0e360aa838ca0f3179483c4feda1ee3fb4817527f8a2a5b128d9c24928a6091c30f80051e91441600d801f03724b6286dc4fb24fd20960d18824a1b313a42fd5043825e530a81bc063230140c62ed9296a033068c0a990d89f63068c81b4c05ad0203a25fdc4cf0da926be01d8fb08c8b1914923431f87520c7a42ac5912081214e6e882ab1bad08f6023865d04ca08f23e1c0930f17003c05f4303822a0c0a156c2ad1be901be42988550f861e2c037493992ce1c0c4b7473b8c461b321fec2a701890d262268092826f0454374832d026d05d6551834915e6068c0ba8c070bae0ff4af08c0882eb1cec514817507ee0d24579881b2b8e26ba40dc1f9026905d639d8a2906922bcc0ba8c0b20f62e44ae88c088e770d2457981a30b1610bc49c8bfb06922bcc0a9858b074605cc0ba8c0b07ee04ac40d8b91181207fc8d9873b135d24e60ba8c0b1272048c095812d206124e62c5834915e6068c217c3d92bf50d2655183fd1812216c41f8fe903760fdc49c8a2907fa30246028aa3025604b45c88c07085e0d24adb4ec3aba606ea602c175181630143b88c08980b24e45148aa307465c4a40dc12d103524f60aa957892732a8c1fe8c0910b621243fd8939135e40d449e8b91127226bc1fe8c0902ea302cba883d120322f0a49ec939135e0ff4604885b10921fec49dc397214924e61fe8c0910b620fc7f485d1127e24ec49e8b91127243e459d493d83d60ff4604885b107e3cf40b08175181624fc49d9017221e0f34603918d0bce52e249cc16103d6403c5df9267024604e40df802103424c823d4c1eb201e4c845df802087fb05d43b88c0a82eb2a8c3ab83f707fa28a41d18729180e05d43bb4729825a42620bac3fd1452162c1d181751ece135c28b851109fe26bc5fd8c0500ca10f439486fb1f6e1ea4664472987fa28a41d1875702ea000c57992071786404439443fd8eae0ff45c883970e064414394c93917b10ff63ab83f70eee1d5c0ba800315e616543948bc307163b0c1fe4729a02245c47f98bd9180e048cb83417582ea410c51441758bba05d45c8872902563fa48049115217105d60ba8c09074624f45e181552122301c2c685df26323dc63fa96e682eb0fdca7e817517222f6449e96c7178524f61fb893d1812216c0ba883f17b23fa48b68c07069210ba49ecf7121b62bcc0b683a31fd23cf48578c072d162f641f48305127a0ddc3fa872710765a34b03d68703753b0e37d87011d86301a821c75707ee410c57981ef22e630227b8c7b90fe620fc42d8c091ee228a40f781f915e626bc0d192929ee30e8c86d83ff1ee22bca394c7a110de0e5c3818729245228a40958c2a9fdf087418283c5068a1d047f7417597d62a8c0b983a302ea5c4a882cc0b0e060e5c39483fd00064412394c3970e061ca20bacbeb02ea56de1ea8bc282eb28a45f58aa307b22bcc2fc90d12022080c08480dd180a0e8c5f583d915e6434406587a510921fec41f8fe9107a446c2e88405059656dc2a984c50b4a06fc0ba8d32ab6f1e94420905b0b0a060c8459309180e0d245c855ad9eda1502818cb910f06301a1a4c5f92b5a40c41a455ad97d6216c420905b107e3fa42e891730f06048cb03903d15e6406691f8bd886932fac42d83a31082416c2c185f920324f2409183490e2e1dda1a4c5431eee0d24182966d17b1406642d883f1fd217442fc815302ea2bcc81e8bd908c748fc3bb442f97d62a8c42d9019135e0e8c420905b100e20ec2e88583127e24ec375818302f62f0c2a985552452048c09594a50df62e4433a95ad2096150c2ae858f08263ddc5fd846322aa11746028b3b09ae1f9c1a494412a5a0c1c21755ad8bf240c62f38776a03321243fd884120b6201c41d8beb0bf2162c1d1817301de080cad68c0720622fec9ed806509d6423c5e1815324522bcc0bb9019203d56b6420905b107e3fa45f585f902e62a8c101916d025a493c5ec9607220b2f0c8088af2a06303bc420905b10762fac2fc83a302e62a8c10190310df648a4ba2930902462e443c18776a06340c486d8af2a06317442c783a320625d445e1503190921fec41f8fe92032404480f8bd9290a412a80cc3cd20613f660f990109ee30f3449e83d117b124f60b684051e1a07cc17789ae927346fc44487fb214d0ff63ab872900062bcc1a783fd167624e449e8bd918123f6442d83cd20310ff63ab872900062bcc7b88bd91fb20ff41e6910518113dc639591bf079e21fc44288890fbe20ec3fd92292b590ff63959179079a0bac11b83fd0fe21fd43ef883b24520d8249ecbc30eae1ca40018af312722f648bc83cd127a2fec2c395b6927b1d5c394800315e605847a049398e561d5c394800315e605848df888510761ce47a0858717f51ca639481ef20862bca394c939127a3024821858310b63fd4579883f108221243a2874303d6402441d87fb135e1d6c2a38739295218bc3948f70a17b42f442252ab85de))))) (q (q (q (ReplayFast.packedGroup 6 0x160c4a0840d081e223c61a858f2f6a5ee444f85d12f76223478b84e31152180c395884110924cb441d8799071e1cd4450867508fa018430f8015049e5d54a6a88a2af770f94ba457b987ca10240f88f172f6f234c9c78916921f5dac48757b5881a003400f81472ace1502447d2d912825ed444781f1118a3c5c46557b382565342462c58323ca3c0c4208f1710763c1c462488f8b06404446585cb23ca5ecc462888f0e560e44271932c919724449c788caaf6741b42b083e5272a40442c1840d081e172c8f288c50e560e4499684d72f655ed696c88a72f515ece0818478914f104429097b319c622c430b889f115e003400f81490b06006c0f88f030f4e2104453883b1e2e22a48c288a118f2087405f57b3801a006cbd481f101815ec63b988b0af530f9420452d98a5a246a8f2c12d23c924fe471852d123617e449f8777186b179c96c493f927e4b648b9493f8bf21ddcbd485c9128210442908ce30b06252449f88d3090a136c9f4883f1082203c79e905b221e242491f8917249e22e42cb8c35093d5ea62c185f90bee2504bd48949127e4fa441f88411e7a416c2f588d3221e242491f949d122e058492788b8af5724bc4a4895711a61ca445c57a9882214846719172af3f212480ec7fb2dcd24de783901d02fd23ae18292d6912323ac44845e38be6104429085e3126d5e760d181cc9a0709d41378d02a277018433a913aaf37068c430568f8b0246b488d968eae8f21243cc80faa9db0f1449a831aa0670f5481952d5825a4ce28cdd19b107d4a060a981a325a9472e1c483d52e2546c62948dae9e2f006c00a893581ce434245dc1230df642f2296cf1712a622ec29688d30ee624d44589157ac163176bc5883e926b1e94479c5d111b720fc46ccfe911af069c0e048cf8ee6233a45dc8d311ae22ec4a088d918ba069c2c188e3126a10f426f83df01a64a040e648d98a5a22ec0fb83a90c4a18a400d861f0c2e0a9436a88d907ce407c3b98c870e36323c16b48d982c217dca4e8591128222ec62e852d11ae24d400a861f049e07dc62e84df1292236493381230c7a1dcc4ab48d98c3e185c344891711e608dc1c7867b1c89235e78b895291773c5c4a991570a5a250444e94ed11b2235c1ef88ba91af138c2c185d10bfa20f407589230ee6235a46cc4e30b0623642e885fd107a472c47148d9af3a160c8d888ba91af235c46d97ab22ca2362a76c89d29da14b40f683a91282189400d861f002a0f9c068824f054a039c36a8d4f1aa20b4c6af54edaf3e14b28abc00d00365e6a78bc7750a59323e4a4870112ad16a61c584028a5b14b449789410b52323c46985832e8e22e2647c8d3081a0034207801512a6164ca7685112f521454206840f0b2611e445c80610746455c78b894911c6177c7ac45a991a6069c6478c5d2f6217bc4a987712f425d9c4ab81750b522522bd8c8d3113a23cc17b972eaf5b0874144510583d6058484f50bda17a46fa65ec0cf113914b649789412f5a24d429688d28b53174c24285a88a5b5ec42968629075218943b887550a2e17cc206893f0bc232f488286e103e616266f78df308a637c2296d7b10a2e5ecc2c4852d2ad63d9c0f988e2af671dc42ed8485034e17bc45c9767129216a44ab452d9292176c20a852caf635e8449f97a1113a176c0d3840d26821ec44099205186a1f1c09197af11721dc4bb357af874601948c057a1881a0034208801b2f415eb6bd6893491d723ac45057ad9282254c26f88d3034e17442c091230c055eae2f28c86a4db1364242843d24d95ea60488478af4f141c362971e86eb0e3c380900706ea46fa86bc1f30a2e1dc47b3892721ae2482bd2c12d2e0d14360f9850caf47145c0f98f66a2eb1d748049174af43178428597a1096d53b6206840f0b261444a7657a18d8a02fa475c06500c623aa8f5c57923d55a3e41e93e886570cacb47579f803600540f6816101ce079a934d26925515e760d681a711755e6e24c80c0af33068c81d912ca5b31d3c96c579783fe000aa85d0070e02542c43757958b2214f296cc5f703664b62ba5c58302465d2abc9c5832e955d9e2ef8c86ad5b1644bb3544585065ab2156c2ad1b7145ae2de85b70ae91f162c0916a8d571a3431d86ab0f8a5112b59d6b30bf95e461e88bdea47b068491e50198b160e7480c578f8bce41026b8c2cb05c235c27cdc6bf1f354ede0a193aaa743027c9db93a0ad2f0014b4b578d9026127a435c12d10d54fbe0aa8391279241749f750b5828642d2bc5cfe9262d448689a9120af13341c12e8e08af0f0e3c8a952fb850a4bec14657858bd2431abc1c88300415e063b98b58aeff07842e1904eaefb05540328589071252b40c1577b874655e2bbcc47f08f610947cf577784aa39fa90cc70f24315dd62e184b688a30554395914b08a21baabb9c2ef22d15dc6396976f86260ddabb6ce3b2ce95daeb3a8f339e6606eabb4c3d52dd95d9e0a18540aecb16540f7929caec7160c0ad9761819a47a2bafc77516b1203640684a0ad8f05841f681e28e530e8c394557987b255e29a5d3d526955b16106820b050d4de61d19578a54b3e2c95240738af6105426c843d00e53f6e0d18e9f1fb6072a983c52526f1479e05c96d29c773ccc9a0419f833e0f2a710c09f2d0138662f493069b971bc48f34db39b9609bc6d94e0d9c1a) (q (ReplayFast.packedGroup 6 0xa927fec28711522c027d0c27d2899325615d8c949f03141c23f4f2b8db6199ca3f4f1d8212544a33ec51f0ac6156423e847f0956497a330c63504b219f2290c6610a4119f632e867c8a43148c290864125793c5e02280f100d93a8e01785210a4a027c8224e5b8a3e1494a0e44ed8ab2541a20dc41b078613b2722cf772cce4102180c3011d4538f611483449c1f05d45f54e0d802a006c0714e05a046248a3dfc1a30f7d374eae38acc899317d42b184c90b8d373605480e29b7f20ec82d915486635bfc72d8d99066236c21ddc011002e038a1dcc3bb0771365e3968fa09abb046c0a449b1819a26c26acc7012b7134de01396b08e4b17a439249278baa249a102c02d0409174e2bc91e482ff162c0bf40738ba601ca68bc5cd21b134462bf91469a0b18e4b684cbd870a4d7a650c5cd23d5107e31f841e86070cb41814c8f8206557a61ac57f2bb52d9e24896f896731bb489548cd8ea22332489c16f1225000e3ab800294470adc8e940af815e566a499c93301c9272e17782e916b125167c4861b1f6525060aa94e8927f5c847c0493da8f2365a392c9330e4914be2be852e926b0e1449e4931800a5502493c57d21a900ae2f2802a924b161c5b349218b16493248fc585225924760468f2a919b1cb451143d787ae2332489c07f139524462ef958a921f179cabd441f805a107a486d2f924ad23f62e8926891db0f7c83548cf89d25ad2465c5d91fd240249a081bb0b4e048cb3e48c7a84e4632462c02f250d230e3a89262916300bc051810f017d081631f92b1040922be01d843909664ea495748ad84ba096c68248ab8bca52ba130c26111563c7413a82731a2d22ae1308d111c6a09dc722426184c222ac12e825f1a6d22ae1308d2504ca39fa130c25b04c6098469748a9915622a4b3f825b04c6386a455c8ab2ba6099c1378e3c9157381c70282751c1d22a612982592eed229e2cb8087032d228e0b69552914322846e682c11b7d228616382bb1ba5227e226844a913337146eb82c71bed225e575870115cd08562e8821491230f9406e93948c4b40fcb28414f829a00840b18f3a81cb25040a788d30c4a039442d883d01d624bc0d1888f81a6575a217c2f12e5d03960a780e511a618940d1888f1122225c49388b1074610bcabc8944885f22c42c5840d0f8e048c2174897912e1894497489781ca189444797ab029e234c2ee80e50c4a223c44881a3081a1f1c66481230df606fc3d7883b20b65d1445c4891838e5e5c492488f92a6053c312881b2f42225a312c8d301ca1dd44478625112122560b2859124c922464ab89532ace242442d883f1fd2103479f90cf222a22444a446258eea053c4698941112a056c3128953197a5ae2312d2d901ca223c314814f038e189400d861f002a07dc07686d5049e4e9a44ad2d901ca223c48b86298c4a18a400d861f0c2e0f8c8bb9305060a321c1e0871b1936224e1828c1b054122462c88ffc911f25040a788d30eea22e42f189528a5b056c29645fb843a4972072c5fb111e1dc42fd814f128203943b98ca1124a247c2c1848509b64fa441e911b01a64964a0240e5829e068c3b885fb038e25042068411003600540728773124a225410088910b06174406784e31ab2356c2f4961b0bfa1b9448e88491aba1e64b104891924a247c44a85832145223e3b988c68bf71dc40a7894112a6160c46981a32cb220f407585fb02ea3284949889c8bf717440d1848509b650aa2f1c1530a5b034cb5c414f8a5a246c0a788e3003600542f19011112243422f1c5e311c617ec4478775115624344638bf30722435a447c8e30bf6223c2b08893253a225e006801b0181178e47185fb111e05440d985e307ee225a449c1510366178c0fa8893112f22e420683a32f56245c3e38cc90e564302449c1f50366178c20688ab124e2434463872b0722424449087c721823322448c1f301cd223e47181b30bc617ec2fb949d0b261634447889120da24ba448c1f303ea22544558927121a248448e88c700ca05548de488f91c617dca4e858d0bf60fdc0d985e32f5517ee47185f702c24b640a7859522f652720a7c95311c624fc296814f1e12246a0a7c52d029e246a28cc72b02aa20ba0a7c01b002a5ea40f8814f01ce43442fd814f2f5207c445388c51195053ebd481f10036005449a8c352f5207c41f281b3029e103400d801501ce48342b097b5111e146482086fb2f6e22e228cc00d002a024c2fc85e51262146469d80150c3e093c00680931c1a4bec448488f911a16c48598b39067a1502446d041068214f2402c33b067a150a301c1470a85053e96c83e52e92053a2fdc773191d053e30192d907ca06cc314801f003600540a785fb11fa1d3ca7645fb986a163cbda414f911a180c37d92d90b062504206800d003e006c00a8f17029e163c82485412082048c2e485fb0bfa210441d905b111e24dc4878804911f160c0bf88928bf7138c26d8896829f180c4a085fb09ae138c26d89b5112e053c38088988bf7180c006801f003600542fd88c30e02233a2fdd2d91e2e223430187a51082416c2fd89b5249e224a2fdc7a51082416c41d85d11e2e003400d8773111e24442fd914b0dd623b433a8061188a02fa447c701249e244a446c603111a223c45787012f61223e37d840d0b1e41242a0889f115a048cbb54603a5b2) (ReplayFast.packedGroup 6 0x286658789e315420e7c50149e394d627e45bc8b7d16ee28845bd48e58026152ca1686d1117e082c06e966b0a064344b7e810d170522fe06e966b0a060ae4649810d041e4344b7e8b828a97043428196f90dce1b4c7e7824b280e21347088b00825f286409789c283cb1394a17401381ba140c4f1808101ba59ac2819351002615c40b6911f0b82170c0f2948307da1dcc0a386190c561c7410582111c622412009c50301ba59ac9a89255010207842e1904f04160834a2a8013012e044a040c0dd2cd6140c28081eb02c25ccc92a81e103ce170c88f855d01024d4410886190c56152c106820b0ee6499436d871d11520cac472454b8a06170c88f80810aba4e3478d91d928f2152c45f93470eed22fe3bb86d91c2243ec45f40818102509c938911c93c700bc0894383acd64e8c089437f87060e541bf89e287072c4c1c189e49707037405b949b276255d2550caa1172e2e145c68a73243e27fa550c3ff0ff240fc550901b0c022e0c2728b8aadfb330c7cc885eadf34e3424596b4a2bb16148ae525581ba140c268885f0b8649529a8c0dd00424ec49a8938ca2a71cac8a956f3846e0d62584c51f274a37fa583cb0b160e13945845621ac4238aab68c6ed0e615af60fb9266ad6b001400780c6a6ff011c32e937ead6339bc1668d66a9e30f242e194f11f2d59fe3a783c8acd71044a7856219cd20aa4744561f9b72586e6e882a91bad58362078411099a03927c8c30b1f21576e207841101ca140cae955d78d3e1b5294fc0a3253d574e26695cf9e964b242675323a64608baae1ce1f1cc20aa473c554f9c660aa471b54f1881e447c07254efa0a6540aa3bc01928ed5066a788afc919317bc46448fd89ca23f29fac651046209fc105961f27123d947e08d9706f139de73c8da3064a39da97ec0170012031a94fc02f018d48261628e329c17147cb9b4d099a12097470551a587b62f3a88fc503099d0076005801d02993dae28a911e83130644b538188996b0044002814c855b028c15642ddae422452056cf6b25860a749ff82dd015a32d26cec5911b39398e06e94ee9cbf0a749618e5d815a07826d0c48b286d36762f391b726965e3a6cdc5e70a850cce09995ce865b05940cd855f06ed0c9e1938d9d1cc60cb472e4327864e36841928e5e864f0ccc1938d9aa2eb4d2c820507d823e06e27d6c009023e3eb2832c6710cca22a2806c017001202fa7a1c00727e90a8e8d282a29c2f09b470b4e7f8ca24afa6f4c5670aca0dda6e1c0330455271e1ce812b0b16271a6dbc611241136ceb0591d7107d09662948a7084ab09546d98dc284ab09646f482551b79096612c82631b6d388e03189c49bc7050c0ca4b418ce25132590cb411bc62c84b6a80092875386e00b94189bc72d04b7e8dcb0c2a553c8324b419bca378c1918327064a37e46dc96671b292c86b6a94f31bca36e41978d94963f1d3c55bc5e92c19294e2c19284946f1854118490d834e1fb2451d38502da079c451966b1f1123c65878abb13de40645a448ef8bce3c8241bc1f701020652348c1631e85196e39594a48be317c413682731c3517c673f82691c45012e0258ab7156a455c51b409d879e41f409b96ec80972c6c0258b1f14a6068c97e404b96361d5c0e3900d14b62c842ee88ef11e20f740258b410be221f44f58143013917c61ee8123013b243437d809d0f564c5a0e8c0470cba20da04ec7e929ce3c52025c72b0bba0f740d6874702b617c428d857d0e025c1c8df91750fda04c4093887f110e0bfc07587e9253e20bc41581d1075e1a4404e804b0cb614ac3198836a01b597458d4b21961e2c845918b1b201a2aea590cb2115723c2c58c44fd8b2e13f2ad1c3e32b3707dc2045161891645829fed3fd0329470e2e881c102ae5d4c0d091c2ab17210441d883f1e7a1604af484570e69470e06591c2a5a35d1c96852238bba570a40ac7b3102a488c9a0511785de0f5488b557ba0b62504091817eaaf33c640e05567829635741a2555f85424b2414f81b70b8d4d369a6955f07b60f8456c555fab462b3aaa0cefb1f95489e1e7922690e706b41e98872aa27434c9d551d78bba475aa83ccc9228a3edaa76c33d29e553a605480e69a4733cc69d8d5b01e2376a679cd2301ea03dc6794d2399f203cc6a94207840e348c4f242079a46081aa57c3d915e13bd631a82711de950ce2f290c6a8571744b5e81baa84b1c6482554058b8216c4a1953a9870a3ae29cac1a70bba57548df535f8662550c195532d8b1a4eea919d697250d40de0029232873304ac1cc9036a5f35bcc43f52d984820dea50cc13302562862905c00724154af60b292b1a54a0df28cbd321232d49a6338837ca4c70344a1e4b659e022d928b7c5830e0645bc942525d9c0a582a860c383218104be0978a92a19b17448665259801202522d0c1f70b4149361d18a00a44f0e2c2c19424a3d7426c0cb51e58e0642e444388851f8e20ec91551d38b1a3ef28dec5911f79459e0b081ef03c545562ee87410b623fa480481bf22ce1d728a3c2b91c222d8a896c64d0c920cc2895c22105721b2406050d98fe6100209bc7e90fe1008e0118136a1af1494b8650d587a652d2279c4f30916489a860c2fd1d412cf659e8b56a14707740858200a0d7148c28f906a993333a41638c98a123148c28f871aa0d71da438d5045800e))) (q (ReplayFast.packedGroup 6 0x1022199ca2f145a0ccc60a4a2f9462305c4fe8c07182a1e9441f8ec1145a28bc70297bb136a2d7c5e58d170f4a210482d883b22961bac33a8061188a2d0a516c9fd1c0a28bc5838aab13fa38145178a2d160f40440f8816d21a20f949778305263608745838342945f28c45178c150f4a406e41e80eb15f246245e54a2f982a1e9441f8fe9145e2be470283e3060a3e648658c150f4a20f4075858502a647a40659561250230327ccc5c10b860f12760d0091fd24d6a702ce050ee6305a721c1f119cd38165568bdd182a47d451848db91b61e926e0ceb5055e387a4fec775093227f460a4ce787ce1022609c675074a1cf25cbc4071d0928b65548a2d02961c7c6098b97025636c24fec9fd155904de09b94c0999f0bd47c94bc99fd22ed63f9977293fb27f45c6c5d11717236c42d4b859c0a216a5bbc3d117e92aae5558a3093fb27f45564ac983d640424fecbdd13fa301c5bb93af15912e0e35996dc95a302141424ac9959217e45688776969f0e5c2024ad197ea2b4491f8af895a32be480881eb136a0bbc5cd95f910b52b265648bf522e62be4568874f0366520c0b08933110607ac990900f22912b265fa8ac915a326d4ba88bca95932b241e683d52e6a2b42564cac901762d3c1738b82969f405c5a74ac9a02e2b225c1c1eb1bad2dee36085e90a1e479c25b4b798d3e19ac36a47ad8b4e1eb226ac4d501c92dde4fe93af1e122be25a9c0cd2d7106ae28381aa94e318b4364959293fb2ab45ee8a7113fa17e45a98b69a02243440828202969b1e9441f8fe90ba22d345cd85a520e12d363d288490ff620f488d8b9b181a0e5480b92f5080a154c5a64b5394e228c43d2883d01d62fd47018af8969b0b2c2624a7194e22f725a5c83f2cb129c63b98a3113fa301c1f18a7102da404486881f115560c1498292ef10d20f041b9829926361cb405480571126039c38d864f0c923c7a555cb9b29fa305a538c9fd1462301c3d2883d01d629c457c91f107c60c1486580cb250203346069131136929c651887730f4a20fc7f48a2f982e2be4bcd8b9a94133d9415c49fd969a27f45188a2f180e29c453f87a510921fec5da83a3080a0b9c1778a0916a529c65388aab15261614af388490ff60e248464b1d81664522538d1cb17e928be5ee8bcb155a28c451787a5108220ec2c28a710e562c72538c3e513e61e94420905b1076452c3758b4321ee08dc13b89b503e246cc6e04a2f94621e9441e80eb23122be2504c0bb136922460f8889093fb2d344fe8a71155645bc53f49fd93fa2d345a58bc929fa2da24fecb4d13fa28bc8b78a08969b301c5568a3117962f742f486c127a23c825a5c7a51082416c94b8b9a963b4e3c1c8914b0df64a52199ca3117962ab45cd833328024a5a583d2ef07c640a414b8ef29607417487b4a21af3e216a50cc747013913f604584fc914b278c45249f187ce46321b7c36f06e24a924f1cf771119278695286710e6123ee9ea92449147404445148a5a7aa3914a7989c889931864ab9950686ff16540f78161032d0c9e2f090c6810301642b185c709925c22009c0dd0102004c193837f1f4a4cfc45288fb0db20374281966b25ba13447ce8491016e44b43668769066123ee45f810d00164f6436b92dd2ae61b0c06348a5864e4cfc1bf832701ba59ac452816d11f60a1c14286d72746217c2b7948e91f703741bf83272cd608349d19490914b0dfc06e890b064e0204b3588a5041a4e8c14686d710be111c12748a5850e0a1433a8061274623ec90788a486ff0374193801303e20204b35850313e2278c7d289e10dae330c1c98a1906fe2c3a4f0c50301ba3e940f8966b0a024b7487a885f1f322864370839306fe2c0c58389e1071235dc72182df1d810dfe198837f287655a24f1c08100260c9c0f889e29433082c50c951c92171b4c4854a19a7e200cc5c149e381ba05b428185010dc21b64268885f0b5e15742b78447088a092c4f1839327762c3c0a5877706621b0c9f849f18102004c19381f101ba140437086d910be111c22289f121a2092c1c98b0513ca295459590cd163927c6126839316262c144f28a5516560dfc9bd49e3a1a23dbc667439391520984019951c864f004c0408327072607c406e966b0a06140447b86db25ba134487a885f0b5e1574223844528ca4eec0a5833113c627c4107949b259127c670882b9169e2c044f88a6116965c6c5a648f780725aaa1c9c013021a0e4c2a5c20b041e384415c88f68727037428183270d0a59ac1c9827f17064afa1c9c39301ba140c193801303e2140436d84d10b5e1704673439381ba140c1c982a71c224b247e784d087270c9c06e966b0df6140c0408501072602dc36d8f9c87272d445b089f514ca1744bd94327802607c406e966b0a060c9c37386d30a960e4c59a454b8026043428180dd2cd6004c0f88327051a1404105854b0eed239673282bf1af50e4e06e820b0726194486881b31e9a50ecaad8e7e917f08441058e308a970e4c01c8f21004216bc9c6439381ba082c01c93b32aee0fb2193c01303e2020406e966b0a0614042a5942d0da222fc1058f850176239478d810d016e55bca4d8b8308f64ecc0a3938d2dfa0f342d783651392286473b8327072604bc15f8d4c872728845508395072626f2550c2bf1ae5288651083331b4d28861ca839313dd) (q (ReplayFast.packedGroup 6 0x5f4618591c6a0ff07e483f57cf828a22aa95ec51f275646f437892bcaf9b5bfc3f95139a2725d5abe5c13b2c2d5f2637d9711037d43661e9968b21b15f1e19384471f2d5f1628f848b064e56240da8b1caf870c1443456ff8bba3fa480496ff2cf95f0636097bf8a0e5ef6b51971e97171b4414c8b8a951717d43978a8aaf73176cbdbc2e71f255a8e24793ab0842141c09d96a2aea71214ba951eb82c207ac80791eaaf6741ec3bb57b18576371209bc1a7026e563a26ac40f08221352bd5c16103d60662bcfc7172a915e6e75b8e6105b235ca04ec12b013952dea5b8be0af2f05bc11f8378921b1774486419f9e9a067c316578b93be04ac566577d8bbe3edc99693bd022e0de20d4c1f90351417e37d905eaeef0bac587576b81ca140cb06575389b247f27edc14111551ae62f295150d724d2a5a5ce9f1fb63fa42a48b4a943326844ce8a1913210e665f08a3518162d245d081a70bb60e625dad68b17695bb67f18f129fe33fa48048ff1268156662099598a19301849f5409d879e027486496eca4df59d4bb5976d2ea620fc09185a708264024937875caea759d4bb6883f0b4a203c77f573ba19a2e82a5ac3d1296947de7a691f6a6e3136cb9d9370a2ab147c2d2848322aa171aba3c2ef119d004e3f38012ae6f5cdc010573b90861802b9bc13b29295cc626780e49fbb46dc7ee572587ee0fb4ab98decae372f7c1488b6091774eac45d9048ae1b2dd48df8ba0ae1303942fb820d23b64a925a2cb450c195bfe09181baadfb03640fc8161201e140407296fca4ef17bc93b56fda136008409f837eadd752ac00954598b661714a2c56cd8e9e06cca41948f01ca5b32892d1250689326e182902906e6546c6f482990ce2326a646c299052e18b4010872f19191ac6182902921660dcca8d8de9053219c43584e3d8e2a38f2b72d58529355b763978f88a6ab165c9aa56cd910606cc990949aabf3048caba55e1abc246aaadfc13f044e0d0aac9d33317fd55d604491aa88bf14a422f557387aa0f445d6556faee62dd2384c709140d556e1ea899caa3b0ae41d9935aa9830bbc1738988a95b2f3c11b8b46a267139c0338100902b20548994f199e3240f2a52c4a50189523e06e9732a8ab3294a17d5391c694fc61ec83d515ad4f7696a8378a7b3020c97d53d182463fca9e7c16300ea06729c1d5c715c113ce2f084f2a6b7087460d9125a24a0d0a96ac5750ce25b928ead5c7158121ee2eb887a9e4715fc1c494ac90f721ec8ea8c348e1304cc38447eb87aa40d20acc16f1f823e5c0ac479784820a1a2bfc57f25a91c2638491d68af715ec79146c99fd21fac3cb46b98d921ae299cce5f1ba14cbe30886852a1920e609f97308f0b20e43c25255825a15fc1ea88449fef175c8458ff71a2148666ca8def0a5237e2828cd6b20a239528adc16b19b5203626e880c9cbb00bc62dd6cd0181315678d944b1cb930ce62a8c5b058a30ca873c4a5095a171a812c8f705713fbeab782b898df0f444c94797a0121e5a606c26d1c292ff673c8e8506ae38da5a6c5bf03c12d162d981e09687048c8d54a3180962d12430c133270521161c4915b267120be07587e92b7e5e72358d2192b421ac479047d9a55a038401047979e2a5bac42246ff94624a5c37f83a321ce2be237fca310f2e4a5c9ad86ff07520ccc3ec89b5040608ec8088bca8fb31f6460a8bcb21a248fc06580dd16991f668e58c148f2f4a5c9ad86ff06661dda37fc77107460ea437f89b505de08ec3cb8c07182e10143f990091fd2176c17781b31d8206ec5e58b5f02560fa48688b9b01963fbc92a8b428f2f0ea437f89b504760bbc1d181b30bc25e843ec83cd128e305c5e5840521a21fcc3fb80cb1fd21e543cb47d98dfe26d460b83a305de100c3fb87950fe63fa42f083a9047606cc4a38bcb07d2434406587978fb21e5c6068dfd17fa019407c47d98b4e1d04430902517351e5e3fb8795279e2ff48f28b9b060a1e5c03080631686432c947423b85de162c1d183d502aa1cacbbe8403222e56743f887f50fbe20ec82d8361294a4ce41c6823b0c621f6418146ff81de145c0f985011fb24cbc5e58c1702aa0f542c583a3105e0ffc22687f10fea1f7c41d905b06c2529439c93390dd608dc37f812926fd20be0aa858b07460ffc6068bfd0fe21fd42f7843d105e20ec82d8c6f294a1164375535ba6b64a5a9e7c06509c203fa9adca3107464d449ad971318294d6e3b893510746305c1ff85dd0fe623645ee535187a22f7294bc33317e91f669e787d8a4ab0e7c03184050f2f1e5c07c52458c161b9a8f2c5dd0256479290fc1eb28f21574933808902ca403c5df8139231a53840108365241f036402f51e7af161fca80dc0810ae938160e381fb00052e2e24886a4962b17342c1972486670ccc55649fd84ee4532199c333162a3c2457c89fd180e0ccc58a8b8b23ce26d47028f09203659d28f3cb15066627f46038b8b1c0a49fc5fe858109ca1edc5e54e058346568c702513187c644b618288eb223f1cb41bb4a0994123c8288ec08f25f543ee9ee82b8a11b058c0ce505d813e044a827c13f106d3816bb689b49a2f07b46734b8b8eea305258acbdd0eea27f460385db17163052199c77506652c1e51792fa9557110436a4a2f800a5cea406c5db090a2c544064333955a1dcc1994a2d83fa) (ReplayFast.packedGroup 6 0x455409193ab2e72289a0dbc1b7064e0df451a881503e606dc19383f706fa0d9c51a858d174226ec5f08e0f09de04ac1cc81a70bb61becbd7918110f24324600437d86fa1d848f28b752ad62b323b0d63d14061c0cbf483d3942a0f4c4ef437d83e60df48f28b75176a26421beca1514061c0c9ca4327836e0c9c1be8761102b0fdc5d08aff2b92383a1bec32706ce06dc0f9837d0df6332440a876090f30fdc5d089bb1c1e3044ba19238902b104c1fb8ba11376383cba185db05de20523b0c32714690df60f9832706f913be5d0812b2e825004915437d86ce28d42c58ba1137604acba082ef2452444a193c3272c7a0df437d87031f6e048c20f97ec86fb0c9cb1e97e906fa479420fc3d915990df6193963d2fd20dbe1ec89de864f177c193858d036e07cc905960e864f06cc0db85df1f6e474c37d87510de21bb41b78327079a0f12193c32707fd0dbe4349580864f17741fb87f31fd240243ae8e0f0b4e4d020edc96323ca26420dbc1b703b60c9c5d08a35296e2bfa1b3c39724990c9e0ed81b72c7a0c9c091836f0e06280c5ba8acd0b164c32193c1db2c7a06dc7db86fb06de5fa41ec978a83b706dc2c685df0a3e07cc0ed812306ce0c9c20f93bd265a06bc277816d0a160df220fc1b703b6048c19386fb083e10ae1e88be0883f107c21544ef879a4774215c3ff1e22493220fc7f51076416cba28a34864f16340db81f303b6048c1b3832702da142c2ef851f06de1bec9de932d035e0df6b76837d218d0f0e2b7872d242d0df68658377242a1cb43aa436fa17a475c43787a12e8a2852193c3cd2c7a0c9a1b3c1db206e482c09181f3036e16342ef93d32f6a4f14ac094a306de289486083cd06cd0dbe2c69581294640dc90581230bbe0c9c1e68a1906cf0d9c699902d012248d48ed88710d0e10843e8876086cf03dc761432787fe1fccb4591d70e062dd20edc50b0bbe16349e997b50be6147c3e38fb723a622ac9d595eb0de21bb48e381db02da3d5c193816d06fa0174952802101be21c2193c1d7094e171a0edcfb70bbe474c37886ed0a1657ac94886fb2756163445587c703e606dcac094a303b643049ab84ef10f21fec20280f501ee35cc91b8d3283b756040ed95731d59076ea5181f30a3e0f340ed81dd03ae0ffc7ab8d73064e1fcc675968b1a6603cc4d041b78a1612642fc852707ee267c0fd80ef036e11349d5842120924f1c1eb96671d623abc1e18e1e836f0fdc4cf81fb083e1634bda85df27a654f40db836706de177c2c685f30a3e4ef499688c32bde06d40b4819e86df482c2ef858d27a65ed494895170a7202ec15092b086cf40dc90581fb0b1a5ed42ef93d32a7e17cc28f836f01da0d9c99688c32bde06d48fb872f2ef90d9e28585df0b1a17cc28f92912a2e57ac22580bb06ce0a849d294f0836f177c2c693d32f6a17cc3e38fb708564a44a8b81b7017612cc73f82a1228d54f64cf841f144a0f6457f499f87ee1634bda85df27a654fc0f9899f27565f14a9e499f83e60fdc2c697b50bbe4f4ca9f953d07d2267c868553d836607cc20f83f70b1a5ed42ef93d32a7e142c9e2953d2d1a5bb4996568dabd60f12a9ec3cd144b56041ff8ba1146a24d45e844efad1a1ce42c38a24883f0fdc2c697b50bbe4f4ca9f84990bf2149ca9e844d27561084824970903f603bc9e383d72cce387ca518eaf078713bc1e1841eae130fdc2c697b50bbe4f4ca9f953d275607ccb8497c587d21d84868570987ee1634bda85df27a654fca9e9709275554fe83c85c503665f140fd553daa7e5faca9e9709824607cc1d4858d0bbe5c241e696ed274a051ab84d5810bba0ffc3f98fe92012445485c899116de08ec501553dafd654fcac093c50b1a177c9e997b50be6147c3e38fb71156471c21592912a2e54f40db970923b600847ab86d500b238fc75b82df1ae55faea9f95812fd6048c9f897ed8bba0ffcbf487f30e063fa40df81a315995faea9f95811f6e1bec9f897e987fe1fc43f987f501d6475c41d922925525e2abf3c689115154fe2ef858d27a65ed4a9f81f303660fa48689079133f267c3b0d20b2dda1d84073499f8bbe17cc3e38fb7133e10ac9489517036d54fe2ef858d27a65ed41fb81fb2a7e5f142e29078aa7f0fdc0fd858d0bbe4f4cbda85f30a3e5f9cbf493bd265a230caf781b502d2067c934c36f2a7e47da0cfc19f0e5e49a2bf4c1230b1a142c2ef93d32f6a17cc28f86fb2522545c29c95eb23ae02ec3f9955f25620f34b1e83fea5634ac41e0831317055f9e2c685df27a65ed42f9851f0f8e3edc8e988ab08564a44a8b872d0de206dc4cf8fc106de0de2bedc1a1038106de0db848f18054ac628585df0b1a12dc9d28f990622051a4cfc5df0b1a17cc28f8fb723a622ac39686f11f824ac24b0c96113365f6c4cf57e5903a5d4a860c9611336263c860899eafc7256c4c983a32fb1595eb4587f321014076ac3901d10f143660d387472cae5a22417c82f21b15f864be908513392b0e1c5839715855f7e99a899093170e2c1cb898aafb7177c2c697daafbb0bbc20288cb0fe55f6ebad87f52101595e07587e921b20f4cb2b57d9ad161fcc853532790764c9cb4385469ee3177c2c6975b1ee15f5e9d590492447048c37d91d6a3cb0e8c38191e50256169c8eb922310de48a2beac719084e3322be9c7192bdd)))) (q (q (ReplayFast.packedGroup 6 0x14443df81652972163494e91c1027645c426486e30a2e5d9c1b3819d00f600840d8809f03c10d9e2c685df1c8a1d8406241db833e3d9c28b81db0c1e0d9a512d60d1f3928660829286940f099465149b3804a3bd2462c103118926ae324906a933f190c848498b867a54124bac5d71a2125860138d0492bb0ccc549495b8b223f6a49bc4fb16cd11462c5845082ef161c0bb401f803e5a92470c58b126d01be014806e91bb15b4547487987c64c6a28cc58b0a3120be1c8918e902f08348d944d989b2478a40ac5dd230d1efe0cf8f670a2e1efc307819f12ea42141cc897a8f7f067c7b385170f7e0584307819f102a42d44c5481583b6183c0cf85df0f7e0584a5c8f670b1a4a7428891c1028626ec4d585dd2676161c4d090e113211efe307819f1ece20541c583a30f7d20560cf8f670a2e076c307896103b6183c40a85df0b1a5f8c1ea975b22b120564ae965712b50d9e1b3896283b7067c7b385170ef6067c0ed90110c1e000c4be47bf8a2e256a0edc1db0ef7183c0cf8f670a2e26ea1ccc19f0006183c7b3851712f9076e0cf8f670c1e076c28b97e083b7183c0cf8f670bbe16340ed81612dee52e4065929d0a2e144427f91c12676050c4c88175135626cc2c39753102e421a0edc60f033e4a9c7b3851703b60e644b147618bbe163415c86798146583a307c19f2bb114261c58b6e864f1cbc1e141b79f3e11fa0cfc1b7033e07bc57f907f2b8e26ea0dbc19f03de41fc0db8327134243644be4327833e07bc0db83270bbe438c37d939527050c0637891bc836f067c0f7907f2ece177c2c681b702ca0c9c87181430e321c448d5902d06020e84307889b130e1ff4b0e85092a6d183e0b285df21c61c64388858d028646ac81684ef0ffa5874a9b85092b8e237a284c3050bbe16342f9851f1f2e183c83c926889df571c55d430189de0c044be44ef8bbe438c37d84ef0bba3fa48048678864f067c0f7907f0852374c193893a89473becb074429afbe25f2193c7f320123fa40cf85dd03de374c28490b8836f067c0f7907f0bbe5f8419390e302861bec0db838b2b8e2b5a0dbd7e10ec21cac84283d505de5b9cace87f30b0e232c0db8af0864f0c9c1c5839716dd0c9e0cf907f03de5f843b08dd30e56421438183d505de5b9cace87f30b0e475c4658af1024606de9d58174833f06dc0cf8a3517c20c9cab58afe864f07cc0cf8a3513760e8c1778e78836f067c19381b72ada2bfa0dbc19f036e2f440f989bb064e0ea411d41b7833e07cc4ab81b721a20df438c97d30f7d0c9e51a819f833e0c9c21483a32fb20c04570442983e60d9e1d18367080a429c1e9c2ef13410d9e1d187f30fea5a2c41d905b1342232c0ba83670df63edc824812326de2f5a1b3c3a323ae48a4091908f27562f5a193c19f064e28544ef83d3034e1d1c4179688864f067c0f98a15176a258a0cfc1b707ee0c9c1b381fb0c160e8c2ef858d07ee3dc43b084a3033e383c3bd83cd13e6237443c8815205233244618299052e224c61d853b295e109c214862c91bb0e8c76087f32e9921e61ec8ac0902b1c4438c83cd13e60c142ef858d20520a6414b862d085252bc29d8c3b04820dca214c58d0be6147cb15844108ee56d42148fc08ef70e8c1ff87f31fd24024b0385dd0cf31d74284c5a70381128e471830187b2128a0cfd7d30b1a0e8c7b88761060a177c2f9851f06020f344f986790e2214242e2819f02de05a458e4679879a27ccbe9858d2f9e177c2f9851f2092230ca57860f0a7630ea284c3cd13e65f4c2c697cf060a177c2f9851f0e22183c61d853b295e14241e2460f860a0dcc120823f1f2e47da180c30507460ea41ff87f32dfe0e8c1ff87f5264e416c41d87f31fd2128c46e88e106421d0c3a2911502463edc9d586fb15e248a433c86771fa6183c22c877b06011d8656b93f109450d9e0f981b7064e0d9c1ccc3f71c1e0e648688761113a0df438c87bfa7c633223b0c3a32fb90e661d183992fba2672277c2ef140d0e662ef858d2eb61ebc46581bb10de048c20b8f0686cf07cc0db97d32f420d9c1bec1b30bbe16342f9851f060a05b41f489f3033e0dbe3a890e486cf07ccbd081b3036e0c9c1d183a90bba0d9c1e6955b06de5304202837d0fe61eb41cc437d84762d521b7c50b064e0e8c1d483f70d8a27cca9f823b178e0df45de93ab20925c7c19f8f9886cf07ccbd081b3036e0c9c1d185df0b1a0fdc1ff87f30fea5d6c4ce89152a7e2f1c1be97d717790c9e1fb832703f60d9c1fb8e0f13be22e445a81a3210a283c182836f074227bc1ec97b913ea561410e8343027a526a1b7c9df06de128e0d185dd07fe41643f987f50a9215547f4883b2f921ce21b3c3f7064e17744ef88b9116a068c842953f141e28ac1828367074227bc1ec888f01a61ee43df8fe905ce06fc4fa81232c650d9e4ef81a313be0dbc7f0888e864f07cc19385dd0bbe16342f9851f07ee383c45c88cb0fe613bc1c583a106ce283c4f78719284a0c1460d812313ea06ec35484a289df42944b14399af9a52a2193c1f32f425f4c2c681b30bbe17cc28f83f712c622d4a9f8a2b06ce0c9c37d9049144e0df627085df0b1a17cc17780d1080a1fc43f9911b22aa47f21b3c8b503660e2c507830502da0fa4434872d033d0c9e0d985df0b1a17cc17780d1080a1fc43f9911b23ae) (q (ReplayFast.packedGroup 6 0x67c5e7838b0e891e460ab819f0f222d84a4780e503664c840cf83f7106a5b343bb4835833e2f3c1c5894f265205840f5900f173e487460a8591284e4314bd5474593720bbc73d474395a24fea32ec5dd0fea20ec3f990090fe21f7c38190b929321d6c2a387450e86161c888862f0cba20d244ed04d1eed226e17782eb13091e460cf8bcf13720bbc1c58e78870f143c36086e682af0e1c0ab83f7033e07fc09a89de870f067c1c38a330f22216c42487fb2e3228523c8c19f070e1e4451995c1247e216c42487fb14060b9c5a742398472226a1c3c38713e9055e4b1889d10b621243fd88ef070e27d44ef83d902ad23be477819f1466174442d883f1fd2067c1fb82032022235c50a48ef913a216c42487fb12c61fac50748b38d8623ba1c3c387113a216c41e80eb07ee067c0e381ff026a068c9498962870f22741c38b8d14290e1e44e877913be067c1fb8b6910b621243fd88b30d861d3c0d99483108220ec2e8858311724cac507838b2b0e0e1cba8873d0df627bc4b186751e422c7c10e85af02ea4d1c14b8299016e476c48a8ce1019603740838a2b0dce1b3c9b84915821a044414486e7238a510c12186d49167283cbb48a02913b067c519489b82ba0d82419c1450bca250a3c8c19f146628845074779833e5702394d16f13ad13be09c8307068510ae2eb85db180d0cde2eb8790833f1dc40cf43359066044a0cfc4ef033e0cd444d8336866b0cdc0cf84ef066a16544dd8aff12aa255c87e8ba0866f1ca40cf8337146a2f8421583a3116645b2394c4ef033e1ca43bc889bacde26ea3bcc19f0e521de48bd8afe8ef31ca40cf84ef066a0fdc4dd8aff12aa2e845ee96708e531ca40cf83372ef628d2394c4ef033e1ca44dd8fd915fd1ca60cf8337146a49545e8419f833e0cdc277857d03461c0479c81230bae0fdc394881b0ef24e544d04779a10a0fdc40d899d0b2a068c1ec87790742261cb0e83351322059441c889b113a0c14b0b8f972c660084a608b768e53068c39487010bae0f6448a8a150e8e1e6c86a96e910fd24563948701210a283c19a8a03060a068c3bc83a113de0cd450185d70afa24549ad97b713e924560d195ca833f13bc19b819f122a25242ca8bc903f2328c5498ae0994707e42ca8337066a14040728ca3110e20ac9e8959499471c04afe970d123243f25e4c59512fa26840f78a93a7a25c1a4a4c19f066e1ca427785d70a36258c4a48a150a02069c3a3879b07a228ac43f87e924ee5bbc0ba80bb13e9245638085d70afa0cd41fb8a932ae60fb42ca89150e560e2c5cd92492a160f4c0918ae11232246c0fc938523d524564ce8ad716de24540fc9671270a5bf25cdc38b1735067e19b84ef19d60cd42be87010e522f240cf8d05203a328a688c3cd2e6934164b18a0f26560b9c175838b124e27d44f7841326b202eca884ceb866e1ca438084ef069e33ac2ca917b02ca25f483181f90f7e05d41d091cf213e2bc2675c4ef066e258c7ec894897932f243d98ca3933a2b5c5b789152e662f7644196fc97931ecc5074b9b9ebe561a277d5c709dd2dde0518f9303820f343da83cb111259124a3c3d51e451e4609683a30f2122065c184b68f671cac1c58bb48f233fe42aa924889df1e442778aff066e175c3d98be11792235a3d9d17b2dee2f4406582ef2dce1fcc3fb8fe90f2a06ec07c812300c20dfa277c791066e1c042eb894709de4e5457044ef866a175c3808947159a2ddc56b830502ca220c47188df0b2a17cc1778b9b02ea3fc444087f3079a10148bb83771bd20e84338872d09de20e411f802117964754a6688870f6620ac0dd8d59024656945784bcb9f36087414b82b8973715f42eb8701128e0bbc19a8acd16ee2b5c18281651106238c46f85950be617842858b9b079a45dc1bb8de90ce21c9c3968b83176a0e842778839047e3e5c010848f096e171c2098741200214aa5dad1090e712e6e38085d711012dde380857d2039251e2ca80ef03de4a740ba93951fe21fcc4a3891912365b8c1e9972a928f45e41e682ef11033e4c44084008f230cdc4a483370f222ddc3808729272a28523c8c94702da0cdc1f481b321a2032c3c88b77946a0bbc1d1812d1d851e462eb857d066a1c043948a03060a2ddc3f9886f0f220bbc20283a121960ddc4f787270e6a03f407c845900c24a3c5134b77a0121d743a083c4928f0cdc4a38a93146a2f4481c8be095271ca49958a0f142a0e2ca85494993be1ca457f4947866e0ea44a38a3504762f424a3c57d0e021ca49958a0f07160f549554337866a067c1fb86ff0b2a0cdc4da881b128e252457c90fd17350cdeae3819f0dfe0cdc60385db07ee2be45498bcb22f62f740d38b7716cf0bbc7c94a939526048c0dd8fe90fe65b9a549c19f0dfe2a3e0f781610b2a066219ac19f066a342c1fb86ff103626d4ae383348f7f2aeca3c8ad6866b1dc40cf83350f7e0c8438f8a8f03de37e23dfc7070f7d2a3e0cf8af90bae443c85f88270b4e221485c8afe8f7f1c0c60b43378b2a4a740f78af8866b0e5c0cf86ff0afa175c099870706720cdc17d87710642052c38f83348ef75f943de460f837e44f4788446b8a3e186c31386230e6215d402c846b29f5132698e83c687330bec7cc43678c5a1cbc80d419f8ee2067a0edc06500ce27ba0cfc77b0732076c2ef819f1ece) (ReplayFast.packedGroup 6 0xf6417590a907f6034c3f88c0f01d6072c2a491410cea19ec27e8bfe8a1314242cdc19f01fe2bf2284c19f262110be07f819f2b8e2bf21acc5e90d82386427892730edd0d3e11a828686731b0c790430381ca0374b3542f5843a4d1c051821d0e860d9411f90c306850456362955881ff055c07f811505ea07ac077830310b621243fd842f02c20ce41a7971911f10d3e18182f503d65c9219cc2a71cbe214c99c8df505bb0b746eb42f585ea0c0c42d88490ff60ce4b8c89a08673216c42487fb107e3fa421785d102c2470c46b81bb09d6048cb1242f58606216c42487fb05ea0ce4b1442f590b621243fd883f1fd210bc2e8816123860bd446b81bb09d61014091838b162256945d2433987aa31ba181c85b10921fec1819735079a58a2181c303067217442c182a702c2530494583cd241a0d3c182951b10724a1a1a7c85b10921fec15394c1080a0e2c181883f1fd205843a491c3037613ac09195a517790ce6181885b10921fec41f8fe9054e0584a608b4f0a1226448e181bb09d6048cad38b888607216c42487fb085e0a9c0b0830310b621243fd883f1fd210bc4c391c3206a5d4427484e309d60f3458d8175167e2cdc906917709163a5c86d4303961e53045a742dd854e0aa49608db884731ccc74541a5818a17949f9411581fe067c4a9894f02ae04545ef9791034e06941cb83a107162e7c5a38bcf0f22487cad989b90bae333a0d2c19f022a04debc88bdf2b1e04dc3f9859d11b104560cf8953129e05840d981150472220c3d4819f07ee0b7460a8463033e26e40d982a726522f3c1c583d52b1e1fd441d81a50e9e33044a180d1018a5e1460742dd87ee5eca11cc1b3033e254c11c8ac9264220d211cc19f173e0a9c2fb969d182a16441a7819f173e26e4b4e8c150b22147c08a825103660b9c15385f726522f3c1ea964f0fe61fd47f4883b0376048c11c874f0bce171c82592c90df60e5c914911705f659fa11cc397033e25444a6865d183106968038c18822b0b740cf83a907ee118c0cf82e7168e0e8420287f31fd206ec3f887df12a225341fb9329179e52b41ea823906b25ecc8888115182a1ecc2eb8131060655e40d287d685bb067c5a383a112a6253c0b08b9f04260ce460a82dd06cf07ac8078f3a85bb067c5a383a1173e084c19c8c150b22147c17382a70bee0b741a7c7090e9e179c9f942dda95a50ba07fc2dd01fe055c1a7874502ae0d9c42d883f1fd2174446b89a111f207ac2cd436790b620fc7f485d1118e40f4091893b03d6499c1e883669277160c4c883972cd9231e42d883f1e7a058448d891916ea268480b910f03d60f34463935091f3246448d89a1243e2c8a3a2c85b10921fec0778745298245a45ab474585de1d143bc893b11f109560c682549277216c42487fb2ee617442c1928b10b621243fd84052e5e032c36185f716465d1c10e8175142232a464993470bd212340ea8f8e91f3058447c4743843a1d0ca5048f990b620fc7f485d10b064a2c1e697db03d11d1642d88490ff624ecab7434f87ee0fb4ab9834f0e8a07ac6f647459342489c4ce434faae6216c42487fb20690b7607f81570e8a0b741f48ac921a2216c41f85d10b0605844c4834f132248fc182895506ee5b741b9434f95920fa486881b310b621243fd883f1e7a05842fb819f072e405c8878b4f136a0b0c28f85912b821d3c2f383c51c7e02047da42dda1a2032c1f48ac9069e06cc42d88490f3220fc80485d10b0605842fb8949247e0c14441951b1bd245dc16e867100ae3e2441c8955298223e45b1802101be02a45ae83cb09c61d04acb92ed02862d7a4aac3051e7a153cb19935b0df6048c0a191d7182d25263bc81b321a2032c42d88490ff617442c182ef2e8e2d3c0ba8725172a138cb5949158bca438a3a2c0ff02ae1de43a2885b10921fec48a96cd2dce2d5248ac74510b621243fd81610e920bbc42d88490f321fec2e8858325165cbc20283cd071648345aa8b1b019608749288f948e8b216c42487fb0e891d26b73899c8e8b1424b7382ef16de267468890168a132d3c284840486cf17442c190172eee4a2a07fc1570e8a1d241b3819f16c22f7cbc8819f12a6253c07f83212b6625244dc81eb243e24524a4c5d7034e2d9a4a1cead1bca07746b940ff833e069c5cf90bf182a164478880ff137207aca3c8915968e166e1758dd681ff1fcc7f4819f034e42fc60a85910a3e254c4a781610bee4d040ba895b2f822ffc07f8c0f1516122ca1a84f5245e0f0c05a81af2a9a15d207fc2ef0fee1e543f8911b033e069c85f8c150b220e5c06884e12e7203fc2cd806116863c623a4c1570e8a0d9c3a4879182ae067c4a7895317be5e4460c91e721e25dcc5a3921f13711d260ab874506ce067c5ef9791173e30642ee90dc86cf06cc1f487490e9e5c3c88c8ac921a205842fb819f16c2254c4dc8b9f05de0e5c1e283c7080a0c4c14c87f31e7a443c60a851f0b22179c48783668e93067c38483e921a20584182888316c2253c4a9951b06ee45dc3978f8900ae40a441c96f48e130fa456481b30bee067c4dc8b9f18320bbc1cb87030e1217742028c150fe6147c2c890091fe2475c3ae817502461d042f2904d218e4efc39692bc8e8b055c3a281eb0f225c923a2c7910e890a563a48295075d23be2ee90ba8e8b067c1fb83ed2f22))) (q (q (ReplayFast.packedGroup 6 0x1dd404e80ff15da0fb4b3491670b2a07bc2d9860d02c217cca4e851709fe584c0534337813a2fcc5c08bb917ea06fe1c2921c833f2dfc38f8df881571dd407f80ab026f027457640ab813a2ee404e80ab070a2e02085c09d134d02ae0f781612dee5d940d9809d17e602ac085921d1701042e04e8bf4815716542f9851f1ece02ac27f85110dbe1d444f08898815717cc2ca949d0bbe3d9ca5c85c709fe02ac235849681ff287c04ec0ff2ada04dc42d88490ff603fc085809d07460cdc2024137833e2bf4085c10b026e216c42487fb01fe0e8cba681be83c71cbc96c41bf837e027407f858b074659b45ab41bf837e216c42487fb01fe0e8cba641bf833e0fdc231809d01fe472c5aa4137821603fc1d1819f03c604dc0df41e3833e0fdc0d9846301fe0e8c0df82e7080a067c994835b0fe21fd43ef905b0ef22f3c3a7809d01fe0e8c0b981550afe0f5437f835d1c160bec96483c88217078c085433785ce2b020f1c0ff0746216c42487fb013a0eb4ba68b50837f02740cf8b608217067c57e80ff02e6067c08586ff066e1c1c5cf410b89fa042c3bc874f07d206cc04e85f71c164b241e3409d879e216c41e80eb01fe380c0cf80ff02e60fdc0df81ff18c2078c3bc83cf0b36516442d88410ba206fc04e80ff074605cc214854f22321bfc1e6812d227e43cc8ae827715750f3e1e783d9079e0fdc0cf80ff02e606fc0ff813502a6068c0f187790b160e8c7d893792156048c37f979f11350f3e0df819f15f9078e1fb819f01fe05cc0df81ff079e04d456681e307ee067c07f8173037e07fc1e781350ba21de447a812b219a534437f86fb0bce0ce457043cf83c60eb40f181bf01fe0e8c20f912f2e9e25ca1d6c85b107e3fa4b9f80fe83c7067c07f817307ee06fc0ff81e3026a2bf20f1c19f037e0f3c07f858b0746078c1d6812b1f622bf21e7c3d915f90eb6177898c83c71de408586c3033e03fc0b983f7037e07fc0f186fb1e42179c37f814b025a36420f1c1e301fe162c1d18bb483c703fc2c5819f0aaa3cd45cf41bf875a03fc2c583a32cda1de40df86c3075a166c8af885b10921fec04e923f02da246c48c83cf07a62c8c87883cd03c604140f443d3adca0c1c60d43cf81fe0e8c0b9819f07ee080c1e981e3079a43ca1d6c779013a06fc91f819f2f221de436180ff074605cc0cf8bdf034e0ffc3f887f30fd23fa48b686ff116e1d041d683cf0176235c2ed8174879f1de407f81730dfe1c5c1908757054e067c1fb82031bea37e49a086370d5e1ba442e88670e1506fe04e816d01fe05cc0cf83f716d20f3c07f858b074659b41fd80ff07465c4c1e6885b10921fec202883f1fd220f488d85d116ea4c2409582cb0592154c0df81a10b4a07a426280dd17b50fee42d88490ff603fc1d1840507a624ec866956e879f0fdc0cf80ff02e602745b4810b833e5e4407f83a307fe1fcc7f4973f173d027607f810b0b160e8cb36819f179e042c07f858b0746067c395809d02aa42041e787f10fea1f7c41d905b06c20fec375823504ca19d42ce806105162c2a2cdc0ff02e61bec38b85d30dfd10a638b88b282171de42cd860f08522eb43a7842901fe216c41f8f3d108217441d18173033e0fdc36188b70dfe4bfc096913f12ea05448ae86750826115c030865d079a4fc4786920d177a080c085847a8cbb216c42487fb01fe0e8c87990f105de26745de93591635183e3bc859b033e2f3c0cf8bdf0e9e03fc0aa83a302e6067c361823b116e1bfc096924f066e251c7fb87a10df60bac4dc84131e7a2c7c5a393592b2630222ced6e707aa55ec3fa459b81fe05cc3bc83a309fa216cb8991cb108255cc5b7883b20b623d409597450dfe1bec45944fd81fe067c5e796e707aa24d45cf442f84424cba214c3d501fe216cabd884087f71cac1c5873c85eb0c149ad40ff87f6216c07f81a321d503fe1fd885b11e603fa0abc73310c503fe21780ff15c210a40ab83fb10b621243fd80ff033e0fdc27e8165060a238c46f82f5158258a41e691772a3608fc41c8f9728f50bd60ab842902ca220c1ad83fb10b620fc2e8858312aa0bd435844fd81fe4fc41fd885b10921fec27e838b07fd13f607f8ad6885f0fec07f90f9157510a61fd885b107e3fa42e888d7085e10a45ba442f87f6405c1ec842907f60e5c2c180ff2cda2b82214c3fb02ae10bc21484fd0b36216c41e80eb07b2068c42487fb107e3fa44848905111e4a4cb148b9513222d4405b80b11d3e55dc09196168b37216c42487fb2c622c3a27ec4fd085114262c895e1216d10a621480ff159910a6214842f07f6405c1e6885b10921fec5a7883f1e7a443c1cb874f01fe055c87c82bd05ce0bbc4718af915762b044be85912f962334aba8e61121e050414b8299127d10a607f8acd07f6216c42487fb169e20fc79e910f202e03fc2178fe902ae2bfc57c90cf0b2243e41779115187657e421444fdaba20fea217c3fb085e216c41e80eb1e1e2dbc1fd95d1085f0fec42d88490ff603fc56193f107fd0fee0cf850902ae10bc2cd83fb1372254c4a784fd182a342c5cf859d05ce2d84b72821d09dd16760cf859b09fa30542eb83d903463e4a27ec42f033e26e40ab87790a12166c1fd85270b2256ccaba8397024639e41738b6107b2068c30785db017605d21fdc19f168e0e840cf89b90346) (ReplayFast.packedGroup 6 0xa3249acfc106f124660258a5c921f0aac765490d81ee37c247dccdd199a14a462648f981e233f247ac8f51a7a09cc75948f584ee09d469948efad620b0415f8d8491b30abc76f48d791ae341c13b8e2c91af09ac1348d3c91975e2413482531a25231e9618fb32c2206cc7c748b3889a10d2442c4571109228e07b80f11afd038e07780e2913704446fa489985623f3a447c1dd191d222602b94e8910b009c3198f1726fa322243fc64b248d21ee12896d690d325944de806514ad219eac18bf690bb0344548482b90562a1c1ed8a7a90732a6441ac3d1151920ae1e883d514f1209e35096a0902746945ef47d792be285c03389e48f871f0c06680d313491f0e4bb80d115c91ece5518415153d1ec67e685c68ef31c044ae475d8722128a3a4d5311f1d0f4e35087548387175caca882d104e1ed444281c30b4e4bb21e1c09d07862fe200fc01f07a5033e1538f210ede5a44708401f819e007c1d687490eba05cc0a585e7054e1de43b2876929de00dc25984a92ce613b4bc747a9828e59cca924779875a007c0b9814b0bce482c06782a720a600dcb3987792c8e59243a79405293e04443d0c8531be91de615394731c224adc3e18e0a8ebb033c00f83ad02561e846d1812b02e61bfc3d48daf0eba0abc15585e90ef236623d0c5e71b461ecc15382af1b3246dc73f8d9a8ebb0a9c6d782af055636646cf80391cfe028c790949e8e93007c09583ad02e6033c3b8875d0e92052c3d883328e93033c00f8173075a0a9c3a487a08f871d3cb4847a18bce04ac6d187a10f6736bc3b495028f63368c3d08daf0f531da43838db08f430a9c15782ab1b325b7c6cf446b805e1f0a1d6c01f075a11ac5cf4791805e494a3bcd31f1b3d11ae00f83ad08d51d7615382030e9236521d6c77507591d2690592208e870ccc7a1829d0e924724aa587428e93524470847459b8608ac01e81948e871c1c748422d845a3f74115473ba89e4b52385c1f120211c2630a873a8d6316448db934b10a9166e71783231d510ffe08d9270803f033c00f83ff0b3628ca357c0b31e76057c0b18b1c8b3702745fb8773173e033c60c859b0e0617744a9894f013a2fdc0d181c1217e4e543d787b506662f7c41d8889299a1d6c60486a70c1e2ffc2c392852e2e2f3a2cdcb9f18321c0c2ee8953129e02745fb81a3019e0a9c0fb90bf13720ccc0e093950f561ebc3da8bdf223620ec44494cd0eb61d7460486a70b461d042f2860f17fe161c9428bcf07c6029c0c6859a8c1f256cbdf459b92b6179428f8b9f18321c0c4a9894f0b0e47349428b47179e564411f8f97019a431cb9c8c0e87ff1dd404e8a1f0ee202740d18b81103642fc5fa85950be60a9c5fc85dd0e0620543da88890eba1d040d243d387fe2e7a0e4c7731831033e0e480cf0eea2e7a067c3d3138e033a24fc3e1019a26720e4c0cf07a602744e38b80819f033c0e48b6086b71dcc5b141c986b60f4c06781c90666342c5cf41c986b6033c1e981c914662e7ca5f8bdf0ee6306438188ef10fe03ac60c90bd024642dc0fb8923137107261ad83d3019e072424f4549a12e2492180c591060107263b981c889fb0b3c72a41c989fa0f8cacd84fd07c605945cf8c190e06254c4a781a3137203342bf8b4703c65c5c2cd87b910de07242a485550e6a19d430785b30bca42cc9dc8313052e132432ec22126e60a32307c16503c65f2c2c880a711f60634b13828d047e08842cecf9700423d34a7a459b973e306438185dd23ae3fc40918c090bca029a2bfc39b0aa30bb473c44fd973e2f3c1c284fc86030c0482544fd979e0f84251cde5080e3ab224fc0cf14650d6e1ad80cf8ee2033a19bc51f0945033e1e9877507f602745ac8337013a287c04e8bf90e06033c1e1d39517a9033e04e8bf91036269c83a8bf50e0605942ca85dd125e24ac0d180cf1c1e40c47f8934117de1ee443787b10f6a529c27f881311121d742d1849f17ce02ac34184270fa1033e28f81650b2a24bc49585f30a16256c06794a7286a0f0c7a697c70ae9127e7b3881b134e2fe4381858709ce127c20987c7031a0334935929b0391033e49786c51256142c4ad97bd17ce165494e851f1036269c5fc870302ca17cc0e38bef019e13840748d6f1b1e4a44a8b86d51b1a49141638b39254a359219bc09d2b7a068c04e8bf917720cdc3818bf31e0202743dc87bb23ae232c41d812317d61ce49d5858717cd0f4e1e98773013a15441e94497892e25fc03489a2892f01940318b2487a70f4c3ba8497173d13267a684c8898b001410f93d8892f007c1e9877508d70bf460c44638e0221ea20fc11727750f4e1d6801e879f1cb41898868875b02745c08bf905fb1c0c09591d710de1e84915401f803e1dcc00f877106b5079e7ae91cc815713ec1e194e4814f16440b291bd20961cb43788376803f02ac17e83ad14660d6c57e816503da0f9c8109721203e4e147eb88a303ce029c00f927127f9029e2c88c87014d0eb651983cf06b50bf61d682fd07a60ffe3ba83fb813a2e021e9c775013a2bb404e8bd5013a2fe40f788ef2eca21fc4438beb223620ac8878bf51ece144483f84ff17ce269c9368bee875b0bf43ba917b026d0bf63ba80fe815702ac1d68c1917be2e7c5e782fd07b61c0c48643ad875a02ac51983cf9e122bf21d6c0ab06b702745fb40ab8156)) (q (ReplayFast.packedGroup 6 0x19421886e501f60b241668eee87a7087415c80a303561a1c9b98c4483d308741a683450246046c1848f9b0572028ca0e8e5b006e0f4ca9881bd0182068496641bba0560f9c721816d20321e9441f8fe9262a06ec0d0822303d14076721901d203140e641f960aa06b1874311950d0dc2324a815d02b20321e94420905b206a47d459190f7175940d680c87a5108240ac8fa9035079a5d244d05035aaf62eb2815d01907ce5d2480e91f50f4a20fc42088491e7a20ec82d879916460e941768063225236fc857901f24522f5c19993df17b1407e2748100a03b47d44d0501b9c7e2d9e42b8b66a033455c50a4ff59b2a4b7c87b48658b06087407d886500c2048c622959f069906ee2e881c10376169c0918ff50df60d3280bc7a50b0a1cac9c786fb2001401637d812306994006420883b07224a548a54df98b2237e27efc39d2af9305e0508c169fb710447ef493392663f6a5e4cbc927613fe65e493b29b2b0e446ca4ff7ab024012452c5df1149232e08388ca99130a9c4e5488584ee2212317c62f19112e2e3a98b8a9fe31dd440d4fe1adf21e2a4d1c3331345367683d8d9c90ff12cc43f46b98c361ae2646c20f1919053e0a78146815b59e40564b2186422c827d6c0171f593f7e4ad96a29fb7256cbe0426584ca4dfa0c4c03103113f5e0f596769f7717349b84e0587ee3812040c56901013826aa78e08872709441c94fb58bbe474a456c23511593ece1c796f290f305b443c90d082d70f9410e92fb1f2a05aa7d1d453048e05ae0b5920c8363122c27b938d218e06c40d791489d2f269c2748bea80474f243758f0300452b76526812d13b92a062c583a52ae124565db809d150104de09b8a4e8d53173c74b8ff50d52245456e4f9d813a2a320f4d28703d12bd65788ad715ea1cac33d97869f271b543734af595e2137c57a4f8fa7d202e45514f71a7d202e45144ae995d202745254f5f909e2fe24f8c1f113e13d76807830321353cd60fb91709e475abcaf34f19ad7a2c8a62ec1612169229e62e96588fb3143cb5a47cd82c2471c45387d88527163c78c427b871e3f2433d806710ea1f3413d41d18526074278cc08d123a1a1c24097ac82ef01940bb41d1a2961bac1c881d11b293c3e97091be835b0f7c81381ad25f101ce33d80729deb071cae249158df61c0448a4ecf8246050cb8383329997048c0a18ccb0665245648a83329d871774891960a90671bec380883306653a9e03284eb02ed23b60d688ed25653a5eb01960a9cbf582c760883e9c8f582c8c184eb00ca2104403905b02ed06fe39581be905318449a745a590521694bc64e459c8a21a403389c49c8b05cc0318868825f149c04e812d025d202681388092b7138765c88a2920322bca701c2ed165d37e60c696da9bdb048c9df4ddd835a2a1a575caeb013a29326e9c0531e49301e2ea8c069b6336c40494db581ea26d26d8c04f00a63d5a573c139292929260668d5293472b9c04e8a4892db268c04e896c941b5544506473f8b2a1cfa506ca01070a283256cc1a315b1369653b8d9f873a273a6cdccf91bba09c46da4d9982a6068c2eb812d2076422a6cac72b232536467ef9636893b203c804849c906b027441a40ab884e02aa6c7c6d92c19301e2ec8c069b1b2acc6b3d33514ed213e04e8ab2840f213c1034d658dfe257269dc5d525d908ee688823b1a7302745424d11813a273a682cd0509a5342e04e89709a0b13442ae85af0c1933ae04e8a9e99bb02745324b37813a04d452741db83b62cda667c09d14bd26ce22c8c7f1365333622686889983054c2c291e897f70b6c5fd4c878c22321a651c64d056e1b32643c61b0d9931be34c82b30c9a4c8a630c13d0f0530ee08195f4982f40340dc4c159cce367c2948e7090cf219c5744bfb9dae34ec22b8ece97bb059ca554bc9881e1044b9848518d322f24428429f87c60a7a5e4c74f2abd232e15b809f2459096e12d825f1d65095e12b88cb1c6d2d760828b5c96ef1bb4a674b69856251c25b3d45316bf330c477c8ef20a12d7602b81dd2a8d23d647a8e8b1cf209e469348d791ae385469382711d152c2e4518b0b1a4d2d3e308861328ce092a5a1c1ff1be91e2e002878a940f0a9c150484b821a4dca347c62f140e1a3c4254b1f81460ac497948fd8b0223f24ffc39113fd2c460328cfc961726f474448f991f2375a57cc04f205525264a495b695a304346fa4ac9854e02fa561c5b32ee9095e46582571c2927e67c2871724bd04be09789f89527129c7d14a7992be3eea510d41506312846245944285b70b6c76884591a710b3e1678a10942f136c59942db88a6115469e42cf85b6358c1678d6685b70b6c16a8e32864b285c70e83251b31285e191832f1b4928466bd8e4705a239924f0c249048e1844002822e914b163445249d7aa1e36dc36a49c78bc23c7a12bc2571a4d26f60798d6a934b53cc8228fee931b273c0328a9e8327064c0c5857492ff003c003809692d725ac17782eb12c925ae52a82ed12d51de63bc8a9692ef1d54a8c95450dee0d1c95f4975854e0a7a4b9cea71c560ca46d6495f8bee47fa4aad1db03d1254633486d4929f287c1c88bb8929325246b382bb1ac5253630886d492930afc90449478de645aa4a1d44b0d3e54c45fd48a3914634ec07a8cf492770a1c336950c91f323e46aa47918f22) (ReplayFast.packedGroup 6 0x41e4342865c82cf04cca7e82ff052a04cc3d2884120b620ec41f8f3d101e06ec2e890af066605dc5c88e5f16a2059c5b793db21ee1bac5c48b0f00c2163c9f588e12b322e520b3c4e9120a24241f281b30f4a21243cc816d21a2032c46780fb05da01840328b0f17121a1c0f1828d079e059a0bbc1330f4a20fc79e81bb052a0bfc8578333120a24241f281b3108203fc83c8b952076138c5a8817706c64e3c5b743639082242448281b320f22e54271817701a221243cc90d106c6545c94894c90daa190c08a975717110d8e5ca80d110921e6441e911b20922e24b4c8065251a130c1658d4a82ef179482d88070df641240bb8b8885ff04cc07f81bb29fa264214ac13303760a54b9d8be0852b04cc0dd94fd10a1074628f943282671dcc40b8133146a45bc5074133902e04cc0d980ff21a2032c4b18a3510c2216c8678703066620f441f85a70b461d048eb851f22365db40918a290bca4eac8638a272e7228aa0b3c221099104ce50a8773102e4d8451a41299e7e0cca092c1330ba2400c81e40ff825204940dd80ff0b0a1e94420905b100904a609281bb0bee174404e80ff0f4a20f441f911b1e7a04a40d990d1019603741fd812b02ce1d3c5f792f5208653442a98bf50df62f147058beb09064124a1e8be682cf0274a7e8bf8825303fc09281bb085103fe07f8125837607c40b38125025241b40a892f4825322d43b98362824b06ec0b388b503e21dccbd487a51082416c41d883f201220f43f487df0b0a17445d08b6f16ea241c4818747034e0f6c79191bf1e2a1d7c1d78295024a04a417f863703a122d63d2883f1fd207c42e89021034241c43858773174221468fa8b7482cf205c0dd81f100261dcc181885102ce0f9451a8a0f116a28ac8c6858329323f947b841678ee628d450a8cbd141d004e28188db0ae2059c00948db81ba403cb7548518606205c3b985d10e1650a451a8a15116a28ac4f8858321763cc47b848178376280a402c09d17024b945dc4429813a2e048668bd486c71e94420905b0b0a4b9486694fd175506ee42888050376205c21486ff06c648fc46d4a81813a2f524f7c7a5107e3fa48b6494f8212080a428c817036602740dd85f710f20d8c3d2883d0fbe45cc3a788db0dfe147c2f388b710a259fc1e382fb079a2ee40aa894f17e60d7246dc7a51082416c04e924f177121e61f49212902f0d8c0dd809d0f4a23cc5ea4805837645ca1b1c09d0376287a0f4cb5f129106ee3b98363037607a443c8a3483d320141b181bb0bee17441f3816d2e42390c0f18431146a255c2c287a51f3620fc79e81e905ea0a6c19941e9843a0ae40518a350f4a2104403883b107e3fa42c289bb12ae17440f48f1b0df60f4c3c88c010cea13ac0329072900b1dcc1b181bb100a205c43cd01717a1205e2e892ef11b62f82402c1bb146910c6184911e86c71dcc21881bb06c621e451a839910090d8e0dd8a3506c60f341f38b4917a208dc40b8ff51375205e0aa85d103e236543f2903f1f8e469c92786eb02fe2a0426b833300c2048c60093ab0226302c06e84db18210d8e40b8362900b1e945a489bb16062f421b1c5d1169226ec03183a505da1e8c1b1915d1802302c091812d1009205e0f88e43102e2f445a48dc717c1245e309822911731afc6494805a7560cca218c1bb100a0d6c3b98b49074a10c2402c773146910c61728e7886c73bf4a04901e83b73db440241bb83760f944f981b306c6076cba487a5107e212479e8799086242bc80b833313de05ac48b899d00c222e45e184e901f6032c068920d178e15842b895610b5e124c816895493df0d8c0dd83e503b61e9441f8f3d215e0ccc218821d108220ecba485852f8640a42a7901321a245dc18290190e4e1bec4449447001a1cd433a87d124a522e61f289f3036641e405a80bd18762552218c3e50f4a20fc79e974913e606cc97790af202e0ccc5aa8917133a3b0481d8bc320f22f1a0edc1bb07ca21e47d183630ba2582c41f88411092203c79e883b20b61e64857833308620e644f7914b0dd622e433a8061130e076c7ea858f1676238498984e908263cbc59f49efa0b62c6c6df899d177a0bb498080630246407c9d58bc28863210482d883b07ca21e47d197bb086222e4580898705d22ff245cc6eb00c2452c33a82608863210482d8b1b133a2d54031912902a210c21ccc3e513e607c418180b723190d8e0dd83e513de5d24b05883d107e21243ef87991172258c80c932b141e34ec8228a2909d23b044fa816b00c203ec08080cb01a20b14164920d145605442b8956107320d8a822c3e52e92258c45c89f3036641e451584e301a240ec4fa816b00c203ea81dc0d109c61744174972c9a7734ec2d38ec29a77582c41f9009013a34ec6b2502b843a4cbc63c49ef83760f9443c8fa3265622e450789ef046e0e3c815896305da38d2815c38f046e160c1f289f3036607c4448918d20da28ac0038f7102a220f43ef835f05f602dc992501d89d2160c46789fd01f540660dd83e513e61d5c04e92ef0a9e0a6c1e786fb1aca594c475443190921e6441f8fe9262a0bcc91e80f88377406481591f50376405c5d641bba05640648fa87a510921e6441f8f3d1fd21d5c2fb85d107ce05b4b9081e31c8640740dd821d215e0ccc48d81e90e223e6c15c80a31e360f4c5eb879109d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1242e8815d209e07dc44195a305fe238c57f8ad70e021cac2d180892d7a048c31e865f8a5e135c33a905d0226548c14545a380922b5c380857915764b4c8c2415d866601242d183e302b9168e19980490ba215cc0aec15d0e02174c4ef4573866615e4182901322ee51446f485ff107e3cf424391252a6a23aca08803d049605240b486708a3b17e4024848983fa5c5a1a0cc6f1f423c841a091aa890f0c1489283e320520bd4b49801b0df1120eb5e845f824642720aec04902b91066780899c86cf35741a641bf81d62d92092c1250666049c4d0877317c23c0c420883b107a03ac0d18579037e07dc20483cd259e072c5d685550b421c04bc98bd70e6a048c33d8f18837f3c0c41f8f3d215e28520b3c3cd225e2852093c04915c104963b98127066604940df41278ee60d9c0b38333024e106438089ba824f069c199904f03ee10241e68f03107a20fc42080eb1e7a201c0e581cd02a2154c2aa80cb213e4594600845f0a1e302c219812688bf3c0c4208807107615e40898061011242745a4867b08be1cd21b3c77302ce0ccc1ef836682cf1dcc19980490906059c02481f708120fd40248aff03ee059420483cd034e0ccc2e8874719961c04b5e81950ae61fb403a82fb06f20d1c6db824a89070124781883f20121e6c22dc9ef13b91066b4289ba86cf15e489788a714690d56780899282cf45944bd415d95ba277456a839126ed04c60478c44824f105422d8de681ff3e6c5c581668093027407f81330092049c4f88131291e06cc2c8851f02c217dc497892b102e2e0483c858310b61d3c7058beb1d2e20fc4208491120a20ec37d87130e1a4a143168a8b177104c609880ef13e206cc07f80490b2204cc2fb809d1256205c5f7885b0bce1d3c70584e3107a20fc241911b101e498c5f388a117d64814209853d024650aa098c0e501fe0124099809d12560d9a093c0ff10a201260248133013a2fd479f8b80809302740998b8d102e122442d88490f3220fc79e880f01de160c07f81610ba22f545fa81b300922fbc3928beb1d2e049c065920d02624d5446d8be716b210548ef97551dfe048c030848324c25582098cb8d026602745ea80ff00922fbc0d98725024e032c5f5923f10b621243cc8b2f100a0bb45f38597120d049e099809d01de3a5c5c68bd5247e216c42487990a3a265407d8b2f043a0184583404981a2138c04e8133171a2f5491f8bf3177224b4494885b10921e6441f880f107a446c07f81730a3a2cbc09386fb0dfa1c144f38beb240a3eec5e2975301f6322c20c868d0cbe1e1402441278a360274099892d1252216c420883b107e3cf441e911b0b0603fc0b088630e721cd4af481230262049c31995a517ce425433b815d06aa121a28ec133013a2e345ea923f1772216c4248799108220ec2c19185203a1bec4f38bea8913027407f8133171a0584497892b17aa269c0d9888303d6403c481909b1731121ea1e85a3090e122428e49f1971a04cc54049cb83a2111c8a848db8d86236a4cac5d113965cb2499d62b2015241e27484fb119e0404065806121ea1b6c80549058b2214fcbc7812308264892481c16103d6465a1b3c367134d22869db88a086cf05841b348f38ba249ba470c4e527952016275809d17722cbc402823717d64b7427a8cc31c95236e10e951c916b38eca6348a18b2e24cc28390491fb657acbd381a490a341ec40bc13322e5201617691328cbb02e48c64637842244d2214c1eb2d8d064606e977e82671dcc5c68191026603fc7848428837f45945d041918ee603fc099819103da058485a83331e0606fc4248799108220ec78489a1175a2f8439590072f260e3c0918b23032a3d040308bd709d65d545ab8917043a40d438d954886c70bb41c78dd4837f03fc0f68161216a0ccc4798f02832303fc09987731e1206440df836308532dd45d6916f17c106fe0c880ff011206fa1b1c0ff02661dcc882819103da0c0c0b0900f10b60d8c31b936122ca241479d833286c72dbc9b08bd0832303fc0998773060603bc78481ed02c242d417f8409066643f41e68f03107a1f7c21483630cba3d740c891c705f62eb47d98b22885307b40449267027210a232ec0ff03da058485a83331e0620f43f48773026610241e6830305fe43f488280ef06c63d740c891c705f63c5431b8bd0831301d42c88f3b03321884315844b0e6206220dfc77301fe07b40b08195033a1644099833302463c24402865d2e0e06fa402cbad034e5c1c85f8b6c8ebf40d438d9414885307b45df96c302c2403c181802101b2044c372850f085106fe0df8b748cbb06fc5d0436381fe07b40b0819d0b220654784877305fe19741b189a11d9e26ea1b1c195027e0c0c1b1465d81fe04cc7848b668c6f210441d8b491f923002261c8a1208d053e0028011029d10a662280c686c743f42ae8161201e0654907906885ff084430c820b0c561c6c1a241bb8c3a36dca0a41339a2e03fe0dd813308523fdc17f8363025617e407f809d0406364c9059037029616142e887a5219a4ddc984915d108226545d181510aaa0184032883b0e7a33845d78675279a039a214c1bb026617e407f820306c640442144363813a04cc50f42ff826602740dd8b80852b00e406041338ee604ca0b3c2210c5904ce09987a5107e3fa40dd81672e7e2e820bbc9f30992) (q (ReplayFast.packedGroup 6 0xc141b98197002a558a0cbd02905320a5c182836f02ce0d0c1a28145027a1c6449f4167a0520a5ca2889f3044e08a47e08c9a824b0f8c1828f99205227cc982850f0176576c056829b1eda511a056d481096d012e025857302ce012c05681bf0612116c2c1845d032e0d547858125131d065e056804b02ce0c2422d81bf08ba49fc0cb83dd1e16056c1714197837e07dc056927f0096059c184845b08ba1bf42e885830b222eec1ef84e511fa1f742fe8151024621049328197100e2c6403084618cf6118222ecb8f1e162f0222dc167034e012c05685831816116c45a89ba88b7012c05681670ba2302c2c181bf0dfa205c2d08fe9180220fc80a4309861206fc0b3804b015a160c42d8851107a03ac92b8bc106ab58bc4cd4309837e1bf48b881f702ce012c0568c0b162a26ea0dfc16700961e120b3cbe10097455c025412789d2203c2e8845b0df1012e09391570dfa11742c88167034602b402483092c160d5441e883f10823fa441d81bf22de3a7c091804b11e6264a025c7030bf249fc5d291cd2d7a012a184c6fd08ba1644056960b107e3fa474f8bd90612048c0fb90b688bb059c3e7435596e645bc5d3430991e626820b3d1570612059c0d180ad0ba2160cb058bd9107a03ac22e85d306a9117637e814303ee5adc85a840917ae054428e445ba012203c93d905509390c268ab86fd02ce050c2c891ab00c245c40fb80ad17b2582c4248799134213a49204167a2ae01240b38a1508b644ba0b3c7b710b620fc760883d01d601242fc81672e420c2450a912f23e2178c59e80cb09aa102448b81fd0a06217c48584d10ae2124422e45e38bc62f6a184d721142a246c5ab928117b61b6448b86d10da618b46498309043a54d23dbc0ad17b114761e688fc893b048c2a084130939120e7dc8f6f0a3a066a22ec4310c590b8e47e8b86815b4ebc0248ae100922bfc05687ed0df902b617180ad0dfa179402488bb26c22b1472389d485c70b8c5f0845d170a02b222ec57305c70b8c37e85e521c61bec05685d10906460c3db80ad05c61bf442d8841100e120c2c185910bca050c29e84132356018443084eb08ba154c5a9486185c61bf40a185e521c61bec9d5918317ad120e37e81430bca164429e84132756438c37d804923062b6c42d84eb107e21048da8fe90cea19ec2418ab5157e087436282b9016a12ac402cf1b0dcd0b8e05682e310c21e144028a1290c315cc171c0ad10c20b8c2fc804901de07f40b3840885c747d42c182e290c3049c02491f513bd20162c281532ec11ede2c185d2815b1edc5f088050f6e02b44d085832cb2210441d883f1fd220f40d1885110c206fca4c8bac90c307dca5d86fc90a307dc2c19659107a03ac37e8591028657fc95483cd0811201609387b78dfa02b42c885830ba22014b2c87b7107a20fc0758fe924ae26ec5e8881783ee521485b480580922bfc37e80ad0fdb16442c187b6815b20143f68127134244bc42d883d01d647c437e83cd0bca02ec17082d5059202b472a4805942a1fb63f687a5107a03ac959857323ea1fb68ab8a348f9f2854a7e8b748f6f3c8c82f94da8f0b54a451a4705a3361e9237ec77302511be62e892ba8b470874348911c8a3b004492c445ba6922eb2171c5d108b617fa07cc33310c203e2094c3331e7e03e2092c0cd205e1edc1f095fb0f7a13ac2718b8f0f9e2e1c5c9935509e20b8c58640f982ba2e8419985790ba204942ff851d107a03ac0ae812901f240bc5b740f98af217442ff88490f32210441d80cd2f261c048f481232452155439a80f9161e569c5c484eb2b164b4228ec51d02bb0ccc2bc81250b46057402485d115fe169e2ff883d01d640bc5e8415d8252057418283e302ca10c496b812307c640a409280ef060a0ccc43186fb163e0d122d1c5d10666168c2bc85ff0d5220fa2d1c12902ba04941998579009217442ff8841109220ec3cc85a30b4e5e4c38091ed0e564614091841315764e4457884eb2b165d548158ac08b4f012456b45a38af217fc41f8f3d060a0f8c24395350b450b8e36782e282bb1be45f085a702b91be619985790ba217fc41f815d0d533fa440a40f985da09e407c45d38bfe20f407594308b4f0ccc2bc85d123de04920aec15d0ae7012457f415d82ba0cca241c049262a169c354415d809245945704129866604940948f0302ba120c2b98a010bf2012407781fd0e3e441a241c12906660494781815d08b720f407589231429057641f8fe9034643a2094c12900920ccc0ae89d515ee174a094c3330af201242e885ff107e3cf480481292b2a116c56f412980922b74096879b13b104963b9812509060ccc9988fff09062644092c12906661be4781883d01d6068c24181251e022dba092c7730666120c09283e32b365734bc98ba08df3120c19980490ee62bdc7ff851d80922b32241c333024a120c28e86f903463c0c41e80eb08320f8c0b284310ee623ac091979313751be6241804912f9168eb0488ea8a3b14744ce8f031082416c92789628907049419985a31e06210441d883d01d6068c3b985790df207dcad1848308120f348d492a902a2155484f8b1b17a22ef4380867b0e691be62d187730ae70ccc781884120b620fc79e883d01d6068c2e885730d1a04b4857817f17a11a367808a0e8ae70f8c2b946778a2a4d8a2d1c7730666) (ReplayFast.packedGroup 6 0x51246179538893f101c24f838f0736160c56b881716dd127e42d88411076160c37e85910a3e329ca9c869115ae160c40b849e8d2345348c286750df61a4445443618eea0d844e7897105da5c72483cca7194a4b521b0cab104f607b45278971019a0bb455985cf11a60d8492e960b0b062a3441f88411e7a20ec4538a7707361c0c6538d69239a3a0c39c9547153e1c7c3938cc6914f0f8c2d18015060a059c892833289f70f8c2d180e9013e13ec49b955512650d863ba8a8506c22ac44b88ab30b9e241a1b1cab3150a5974546436184f607b4527836107c22a1213dc36304f65c5c48d427b8eea0d8c67389ad06c609ecb8b804b137228cc4538afc935b26dc4b883a5135926de13d89ce86c71dd41b18b4706c609ec4db804919de27448978aba93a301244e8837313d926de1b18a5e90a3557457e436384f60d8c4db8851141627561d28de4936f0e3c6f2485180962a121b1d7a906c609ec20483cd10a224a65e785d10b06116c2d38ad488b7116c56b48518e560e3c4288dd50b06216c420883b0e7a27f412f8cfa8f9f1cac1c787ce86c709ec20483e5125109ee13d836312371dd42a8427b8eea09ec68b8363136e012c48d89b8936f2acc5468ab112e2497452749699d9e0eb213dc77506c609ec2a8ca5f06eb012c5a3427b86c609ec0258bcf071e0d8c13d804b136e215c2a8897906ea0ccc62e801e90af012c5ef427b950a0d8c4db8969071e25c442b933d05da08dca2a827b0b2e2a7a42bc3db10ad25a61c78969147e0bb411b85f704f62a242cb9454936f0d8c0e394de923328c40258918935b0bb46ea4375933226dc395837486c75c5c7848775135a2aec7848775135a2b5c1b185910a3e0e3c63192e8935b10244d68b2114be2d1c2c18817161d26b620483cd06c22c844d68bcf16de160c40b49ad83461f8a1b0cab10fba20f43ef8a8526da056c1c7891706c11a462d0869086c75c5c3ba83631353297c4d0c129168d0d8e4d0812913720d8c5e749a192e20d8c54247e38e561f8a4cdcfd126e5265657d86fd1499264e245956081f32bfc57e80f9149d263ea93834492f716f48b1866b12bd22e630982211171259e381922892c7012c00f4191954e03745e48190927f4d8453b4939997a29da496c2ed1a5d24a61288971139e229c527485784a2215a00cc0190016082c10780c10d8a0ae248dc2ed1bad245e11b8a84920b24145424907939e161499b90f690af0bb411b8e3910ae330ca298e571d2a0b646b6490587b62a3246dc5c30b6622ee15b84b68f6f366c3db8cf704ee36f2453c06305da033467c88a71aa522d612493a6914f5b2caaa431b8492091c30e8011063522764d684e909ca26a2430c06301f51e5e542916f14ed0e0652f879711aa02ec1c0454993be2b5c9bd8acc87030e0451d8a4d148629149b688608703219453a8a8326ae2a742a4838090cb2a1453b8a9f15461cac430c4e52bc9214657e8847a6525b3c5e748178ba20acc2d347ed93be0bf4566449f90b6210441d883d01d617442c185a70fda1554b5c849f25511fb62c187390e061fb22d3c5a713751fb64c88fed16dd1e5e9b68797149e4db42c187dd108220ec39c89390e063fb454147ddac162aca018c0310f511be600d87dc8d23164437c86908fbb003c003801709391f3e11b835e8f6f366c135826919fd1e5e5338a3b1fda259a3c2ce2706523a923bfcab1150a45bc559472980921ca42c280490ba217fc420883b0e5204ac98493770aaa248456a47298e52277237ccf852cce53cc29e8009287642ca348c5911f0a21542a090b3028228dc77b415993e6088410f898b16ee4a240ac83768d1b0a3434285e28bfb1b843cb8f9a8bc727cc37286db0dc21a04b06862d09923d3414c917c8ba70f845b745a3862654d22b9c6df1de2510c60e445b8346116a28ec31b065513567f490388833050ca628591060a4c1431491ab0686509414d945c86e7068c76142b385c61bf40a194c50096164428f83ab0a3a15cc1599549043a58cc3888373079a0ecc15c86c5145e4bec9b9801b17961a0414393b502a213521b9c6fd0286552437d821d0a3a0eac2c8851f0812160cb05884110760dcc39587350cea5354622950d031619c21b9d60b10921e64420883b107a03ac37e81430b46068c5de841909d60334b5c855510c90ace37e804b05c6050c2b9851d03460acc1e6960b107a03ac1b981cc85671bf402582e3028615cc28f85910a3a10242d087110e32582c41e80eb23120eaca9c960b108220ec41e80eb0df6174c0c5949d05662c6c83288a90e625194236819285670184b0588490f320eaca628883044e5c8c14b82990566008431696050cca19a437384d7133a2c6c17692ca8ba7160c0d1804924c2066c0a896b92552032c67782610cea1b9436d873509a64cec95c8bc68b43220c0a1859121c65ab41a683470b62103411383550d2212722b9c3e3060a58cc00a451d8dfa07dc85a840902a20f3426ad65b25510c261a68309068d0dce066841885c756ec17181a306e512764f996fa88bb16140a9877f273d116e8338373acb61a321aac33b113a1502184c33b2b590b8e02580490bf20f8c516804b2c1620fc37e83e3060a0dcc81489f30812065caed829b108e2d3c117912124460d0a0dfc3a52141065e1f189f3002a0a6c082966a802b))) (q (ReplayFast.packedGroup 6 0x4c410ac04b183104c607c8c1902ce0564098801911063c242a7821d01f21bf40a184110686103c1e68407076642d46f193fd057215c436c86c5191e3cb457f89b1113a08520acc77502b203e424e415982b203e460c41598a5e0564b8b81fd01f2012455941598a5e03e460c8f0902ce5c5c1f180f90a9e04a42078159174114be2a7801f0a9e14bc07c80490ba2160c50685a70e522b2a2a7c0f9156514be07c852f12c62aca297c0f91566007c2e88f0901f22bfc2c185a6893b1274251c04b1565127600f8aae88b729d40948b9c888b1d24152431786560c5c198443193820e4453343b18f3a22ea1d5cf99015a0f021b1c07f2a0106f67a68f9700420f1418a84c881f31dd407c4127a5221c7c4c5812682ef01ec84641279f2e3d3c14b973681f726741f0897c81f303ec0b38177043a03e40258127037a05b41f384312e422f7c1b185fd0dc6363a1b1c747034e087415c828f272a4c5c37d87ab068a1fa41d841bd81f605dc07c804b024e059c1b08813094628cc1c88bce824f03ec07c816702ee012ca0c821d1372215c36487b912462bf207cc17702ce03e478483e5024e45dc8099029079e434411f829701ce05ac30b800d081a0d8a0b5c3e520520a5c8bb823f21a2039c12083052c66153c98289f3036606f432793ed1de5049e0bb816701f203ec099932902d601842178f09036608745e789531466049c0de815507221bac37d86810f3e306c14387df2569049e5e79207146503e60bb816701f20f8cb8b830522ee5c8481481fd2b7e08fc14b840f2f0503e60bb80fb02ce03e40fe8409079a049c0ddcbcf15fa28cc2bf9188824f0b8c2c1885b08b615444ef40f982ce03ec0bb81bb024e087400c842f01f2050caa483430e220ecc15c86a70d8a28bc4dc8953093a4becaa38f9b0da64dcc2228f2c824f08741d586fd06e6147c2c8814306860ecc1da83b705721a9c7d58126893b2bf4604880d181d03e663c812306662f3caca80f92726208a093c58310b620fc4be812715e506ee0bb8167081210440b3817701f604a4199821d085e31e4091818d188a19d40dd441188120eac28f85910b421c6438885e3188a535403d818b276906ee2ee87012b2a14bc41185550e5603ac569923b133105de07d896301f605dc099801e82ef059c0dd971701f607f400f83e30dfa05dc2078583093a2b32207c40f082203947069560893b117c2c897cb2356029cb0e80850b6212720acc5fb0bae056446145d78b225f2c0b281e30bf6088413d85e3047e589cb0e41bb81f6007c07d817716de26440249763159905de2ee885b219e1eb441f40fb956206ec0b380fb02ed0f4e00c821d07c60c142a790132c661bec09188630666050c14d836f288e1c640a280e506c7178c3e894d681f7006410e897111a60d8c54688b924ba293c0b683e71a2e10c40f185fd0c5a582c15c884110921a7c403879907a6263454f879109d619d437280fb0f8a032c9d68aa686c70c1414d96332e960cca0ddcab10bae06ec5584361843a07b462e88b90ebd06ee1b0816702ee2a14395860f06c631740dd460f83da0d8a1b0cab106c2175e0bb81670b3b2a142ce89ce86c32ac47848971149e2a1492187dc82ef2ac4230879706c20f9cb90816702da078c1e790d103663c244698a77139e13247cd8fdf0d0a088419982b912620a5c0bb94e889832a1449c8a8c86c70d8c5274361956213041b04461927e2a321b0c97108c20d82260c5d72e2e07f452781672e2e0f8c4b8816503c600644698a77019a1c0c2fd8159118603fc55380e9098235c46c545fb82ca17ec38f97cb0c1e0a34042807b031a12742d880a68c1f1a1459c976f0bc517ee4618331031a1a322ebc797156104c634381308bab0d3408d83448b3b162cb0585518e562104971900088c34974546427b93e6088410f859c83770ccc2ea821d066606ec380950d0cea11842fd416782ce2d243ba85d702ce1a440b3855102ce183c13d81fd0bae0f8c2d18b47130e2aec37e82b310b61644587883f11e61c0c8eb8ded1675183e3ba81671636059c2eb860f0d2304cc5a3460f82ce175c5a389872ec62aea2ebc16714bd15feabd87ba89f7269464943619496293451d9361147d059e3ba8166837b0f944f98f4d09920c349cb416786c2059c099827b037a5c7409981ed1465127e09c830725ad1186091852e82cf118413d816728322e5c0dec2ed1371059e24f846107c60d840b38015003d059e24f83e304f607f423085a302ca0d8419985d70afa007c1d5830522ee40a431488eb114e326cadf83771f32059c091882d1e7a1afc393857321f60d143da886f0df6190c39a8115037a19ec0d18aee88c3127c13d81fd06c2012c1f186fd002a11844be857f159911861b0885b108220ec37e859108c2160c02583e30dfa0054b90895713762e8406682ed073647a46b4855509f62494600446186c2216c420880700960f8c37e801508c2183c1cd82ed1321183e42d88411076128c2c182ed059226444b391e888c3160c02583e30dfa0054b908e790736264448480cd23d2233c5c886c50c1e2e2403384eb08c1127e1b0827b093e012c348449f86c209ec24f8691a6522f3c428838f2d9e25e417684071cf5127e13d836103fa101c37e885b0b06210441d849f0d220bb44ce46918b22147c8a686910cea) (q (ReplayFast.packedGroup 6 0xe66a388e10871f3db44464381a8e2505a159c98b05650d861899771079615b4aaf43039d3e44548678abc85674f5c3014293a166262c2a08fdd0f51072e8db917483930e6ca8f41979f9e38420c8c04b14c906262c28581138904c65ad88f3131103e60d18b510e0a27d2039c1412b5d004e0988775039203e43ba813100e606240c88e432832004c519877515fa2f7cb939462802701cc07c80130eea04c40c8818903ee23548b880bb066617745ef8c0917fe1c04404419181f2004c0398e43031204c43ba95a32e2e065c37f8a330eea2bf40d190ac80e7072c0398191026203e43ba932900265d241e68189042a2f7c0aa83910e8e069c78787e10df60bec1a2821d295a406a0e5c07302e6062409880130eea06ea039c775039605ac07c80130ee61dd40f88303032204c4882836118ba02ec19982ff1fae2ffc5a38c09181e1c0403941cb832204c43ba80f907ea10240fb8a328323062409880130eea0e640c88afd179e21440ad93670e560e442c587bb1f62211c8308123168e0d7417d9632832304c41cc801301f21dd457e8bcf146607dc46a82b317fe42c45a341898eea2ac4098c773031204cc5598775031203e4009839903e2339c2e781cb032202ec0b58133120a08545518a9f07222384272883d22a61f7c33a867b1b2a04c452f4191870216140c4839901f207c428a845b0026339c3ba82930266241405b82151546234452f89171b2a1f9481f93e903210e060e581890eea05aa0e5c18901f207c40098133220a3174217418983121dcc251801301f206243b981cb03ee0e0409481970c51072e0c487732e2e072c3148380839703e43b9801308120f340c488d505660e3c09481cb21690e3e52e8a4d150642c454e418983120e3c3b9804b07bf0f7c2fd445b817603e21c7c38f01f21dcc0c4804b002607dc46a9171085f02ec19983dd8e022a7c6508aa2871f1dcc0c4804b00260f7407c818903ee537a0c4c5cf00261dd407c81892b465c5c1f18305032e45dc8148f9906664d0c781883f1e7a4d6c2b9976b114d06260c480130eea0e3c1b98ad713be582c3078155271e0e4441e8abb11161bec3ef812329ce1f3a149c0bb0526420a1c7ca4f150a178c4e74189802603e40fb888303120ace10e8089051a3e5463e418981f21dcc00981f711aa173c1c781290566378c55d88e311be426c0c48af4871f297c5278a8521622a7a13dc7751561004e3ba8013003e2ac2009c77300262e84009827b00920dcc566427b94ee004e3b9801300962acc3b98013024f012c2304013824e004c1cc83810ee62bfcb2f8a3480270e64093801306e60bf44ef40138732293c3b987750b9e049c00989cf1b4a2344469877f0e064e7c22e83e31082018441d89210a8e1c9c33a8f7f051a0a2c10f8221048206f400b827a824f03e405d877311aa049c025845a824f03e43b9801303ee10241e68f09024e02ec46a8a77025216449328151159a2e2447e8b90824f03e43b981270096235405d845a824f03e43b9801303ee10241e68f09024e0e04094859124ca072e0a88aff03462a6c0e543818ee62aca093c0f90ee6004c0fb80892b4613142178f092d8609441c08a4f0252164449e93cf0f7e238c093870327510e0607c801303ee10241e696bd02462d2c07c88d50176568c542838510c9062600b850301ae0cd2009c18900261dcc1d64189802603e43b9804b0312568c1c08ba110b6210482d8773009217441cd8049146a2bfc095891e870303e43b9801300960624ad1837300921fb20c4c773002606241c08a350b422e821c0c18900260dcc0248acd0092506c2a4418981f207dc0098773025216449e7824708122c84b548b6f27ee2c3a009c775156206240098a5f0ee62acc53b960b1082416c41d883f1e7a160c2e7839b0e0608644e7922929a2473439c85470666060c0918a9f0e4e19d403082770b1e098473b836b120d06263b987971565004e394838101f207dc46a838f0666164452785f700260584181925b201e0622394c0f903ee10241f180bb11aa1dcc22dcab314ee2a3454f8aa30b9e42ec79888e0871f03e405d88d50ee6149c1c7845b14da4804537438f953e53745514381838e1dcc1c08a5f071e0e6c53341bb95fa55740dd45d7acf62c3a1efca4f07be2a321eec9cf149e2a1454683dd0bad1b260d1912f235227da1ccc39901f11afe9dd93bd02d20dda1eeca8507ba293a348c9ff16d51a362f288548c532f4457f83e10c5108664e7821914ed18a651a912f15fd185e2928169060e4f720b3c167273d183e57e901715ad17f61c88a848bf72a344e792a3149d178e1f085d78b0655ec3dd88412bda46a22e8c9d12cbe2ae22d3c2c71c7d16861ce93810e5115fe3d485428aa303340688a468a9f234c37e89528a5f16f42db866522c5127653b8049173d1046110821f2a550f4e2c88f8527aa53cc42a434f82ca5dc41829029110638f4adf8c8c842b2f3c0998a8482d728cc09989ce81f31dcc07c4167a04658020acd5b9200a477a098c21d069d03e63ba854f01f20854208813102b203e40b3971703fa0f4c4a5816a882303e42a7816702b204c410a888307c60c1481486292e4245dcadf94f88263153c07c813102663062098c0f9183205640b3813103fa10241e6854f01f2160c4948817202e2772098c54f01f2) (ReplayFast.packedGroup 6 0x28d43d2812b1e65020e01880730e1603141f180130bf2020c1829013260a432c07c8f6d024e04a41998995139a29742e581530f460e9454e8677233103e61f183051bd24c14a289029002601cc1a1834502461bec4318333024a0514098408380620314009808301f2370c83788f481f300c4062808300262d8c5d0839b05250316ad180728107020c52e4073802617e403992ef018a12241f183051bd24c14a2891772052404c83d8165066619c42bc85cb1e0620fc79e848706824492062c07300264bbc2fc8489002601cc018841902522aca039c77300e6029e0188ab280e701242fc80730911020e02485d1161901ce018801306b61dcc1f181652ee21bf40098073085e46dca67868d018901ce00986fd0b2206941f180310dfa5c5c0098591045a05940538073031a116c37088d7169101ce2c880728063004c3ab8031025229940418e4300620ccc3ab812901f21c042bc81c881f303e4018833302661c040098031066615e42e78f03107e3cf42438305224a1d5c431812311d61854a36413386661d5c0948701139e27ec43140f9806203e43ab833302521c042e78a4f035a2a3207cd5a301071d5c0418031066615e409487010391020e3ab80831a2e00c4199812900264bbc07c408380261d5c018812914ca17e404181fd00625c5c3ab81290605020e0b2803106661c040188333010615e43ab812910c6048c89881c881f33c0c41f8f3d0431020e01883330eae04a4781883f0e3e1c04804886302461c040418a770d4e0cc458f8e908063004c01880f9026606441f1902913e60624aed829a8323004c3ab8190831303e40098b01006204cc7218f3507c60c1498281270686048c0c48a39037e26fa0c4c01306e62b02099c0f90026062412240f981f2390c01880f900264bbc0998d17139e582c420905b100e20fc804858303922a34a6c8aa30df6179482489711d4e2a7a093c38f03b6546a07cc031048a03e40938f3507bd0a4e73c82711c3e1b841358eb2848b00c407c81270566160c18185910ffa050c1498355048a0d1a181c5f903fa10241e685fa856700c400982b302ca16440a1829303360c2438c945c856703e42624293806203e40938143069a160c122c6fb0393536c546412780260f8c81489f3024e0a6caed840e824f0f8c982830528a240a43ab80130832404c28f838f068605140938125026337fc0518f54824f0f8c2fc8a2c81f300c43ab801300960f8c8098305260a27cc07c888d071e103414d40f9868a0d0c37d81231b6500c63ab8013006203e40258a6326c2298207cc131006207240098127112a03e453241278062004c532803103920f8c009812701f3216c41f8fe9060603e45a8812b13a504c601881c90026501c09841c9802606260998a64826300c41f181310812004c0fb8b010392387c73c8269021a34ca098c013006229941f185f9081207f4093c1652ee216443ab8131277e048c26a830280631d5c093875700260f8c018870b1e1206248db8b1f0565062601890d103661c2c0b685f707c6147c00989f30312078c1e782451c2203142f28196848b1b8c36c86e12c1a0a345c19438832f02a49648f550b8d062601883cf21a23c24385813307c6004c25181891c224a1c4a280371eea22aa0c4c7570d4e4f0c0419049110e0624b20403187c61d5c00985f9006246dcb8b846103fa0d84159857f263d020e3ad870314ed00c6122845d0bf25c5c0fe952d00620f8cb90875700260c44a3981971c225dac05192c91eaa0a84041951720a60a4a188c5f903fa1b8459a4293866229da018c013006211842fc971703fa0f8c3ab83610afe0e4c8db81cb0b620a4a159c3c127720c44159457fa36e143c2f284b71cfe00e42e0857e86c3004c8db83e329ee001c004818507824ee4159403188c217e4b8b81fd048a54b41f197210b9e1d5c009803128e6065c708810d2ed6028c964828d05423d5434286872a2e020c8299247066215042bb95e7107e3fa476085e28107147c2f280b92be100c6a9697210eae1b8c36c86e12c1a0a1c146824101063e5c1b096830d9a00c41c9c5770726579a1b0d7210a3e179435e86b317063d341b04461848a004c2c8966108ba1ac40d2c5ab0b62069222ec3e3048a0594bb88757085f1644b308013085e03121c9c83f1d823872122c013280e16841c98a5f139e0e9412282719b8239e2122c4610726168452f89cf074a570c2c295e71082416c1f185cf0eae004c3708699048a1b343248e2508ba17c413b82711c2511760bd845d22fe28ea2d0d5a308c10e4e009940708c25c5c0fb83e32e42173c3ab8013048a0e4c708940f25fa5ad4829810d0146008401d85a10b4615dc2c78f752bce199c41f94651fd23b0419885e38382068c56345a38a7a15042d98643299116863ab88f511e10e4e3ab8c870dc2168446b944d072500c6325864929c616c401885408b431d5c4784245ae421d5c2f282451c2202cc05c95db1f825dc42d08fbd2a360efc1de92c909d916867aa87a8848b5c843ab86d92ed616842b0951b1eea5dc41888b83048a2c722d0c5a30bca5c849e18b830e5e1afa262c5f903fa297c4ea89ce88c31184251c013018911863ab85f92e2e07f42f283e302ca5dc41e98013085f256c217845b9f8a3842217d3c309661a321e5c4210a0e11e21aac33d06a9)))) (q (q (ReplayFast.packedGroup 6 0x3962f6807301ca057409487a5009220f44208ad71076416c1c88fd515e232fc228415d801a057403988d1149e2a149b681f1072206441f28a8d0e8e542c69083330df620cc28f85e520922a7c2878eb109be2a9c0d880dd179205f20c8c00d03e2234432e415d801a00740398583054654840ae8a4f150a29dc26081f129320f944488877231a2a9c81f8f8e82bb01242a440e5803a01cc2e7939f107a03ac072879729fa174c36440e58b9e4e7c420905b003a01cc1b98a8502fe46e4091833327562a7c3d1859d14bd01c63ba8c091546302c024837315e5008e3ba8ab10eea1dcc60c877508120074009802307ce0f9451982152e360e44a388e608047004c0a287750812007401183e32a1228cc57e96f117bd008e3ba81bb003b00340fb801d01125b0cb5e8013081201c4072807307ea008c0b0904f0272403c0c880210fb2044a072c27b00e21dcc3ba804b18320074038877300961dd4b5e896917bd01c60fb801d01125b0cb5e81230ee61dd420483e30046413c09c8071066607a40e1877301ca007404496c303ee10241f1802300e25af40918775209e04e419981e902ba30620f4c08915622acc00685cb26da18f4380865e81cb0c840f480e5003907a600e81f708120c8404496bd0026051444a83e30e8500763ba877303d226a41568211041600740a18342855b003415681f70d5d0ab61568773066607dc0098f6b0eea07a44d08a5d07ba296a156c35b055a16440fb80130e8a413c0a183090e3208ba156c1f70026051415683611f9620da1adc1f700263dac2c88773190e0d6c41b8195216e4abc61385410c921b3434991f3274d0d6e00987730e120d6c0a183931dee0e3a1c9c77300e60eb21c7c00d0b22050c151813b19be004c0a08773190e07dc9e7877503d224647cb81c9001a0f247a785b129c50d860098145055a031a1adc1e914bd0bfe71688d91d1509be0068b1c848f307437341e983d205943ba877304a207dc009835b05fe09bc204904f1e6a091c2f5822f0c8e1844aa296b5018e092c05080a5192213b42e38ff30aca32721add5a303d10bfe006850f03d21dcc12881f7002609bc204904f1e6a091c17f822f0c8e184430986150c9a127c3738b1d1fc21b520f4c25103ee004c1378409209e091c11786470c22184c32681e9001a082c12883f513c23f5c13086d528f907a600681f704de102412882470416220c009904f045e191c4f082612136022c051948704a207a21a0c013280d09be12881f700261d1413742a180260e640a2426f8812091e0098145048e0f8ca3882452b861b84a0b826f04ea3852123c2a10116091c30c8621041a5f9a150c1f700260d6c12280a30542186c1b086e506810d8600982a10d461a7c0fb81130dce4b0ca4b8f0921b65b84076435b8dc21b8c98c88a8848f022c03a87730026043c1ad8017048e0914150869f2c75091e370824711510d6e006807521362c7405182450dc2321c12688a886ab2b8c04e8a448683092445443118bca4f0c2a14303a1ae1ec2018ccef00622d1a16ec5370bd50ae60099470856b1b0c0a242b38b0a0e54a1142a3803a24ac149c09d11a1091615c8e1102890076107820b0026051470886190c4e1dcc36684b3048a18ac9e188bf261e1a3400e42458ee6004c0a2820f041608347088775118223fc02589f30dc2101c14385d6847316c49cc414f801a083c97840e581125b0c011c1f700265af404480e50046053c97d422d9f72550c37b876e829f534cb2440e5801a003c0a740238516592c142401b82aa0e44011400d845a24bc009823901ca1034006801b281e02fc2f284f71b1e458211cc22d04721dd449742398a9e24bc116c09d11a508662298d4683b708e473c41c9856a46ea0dfc8531bea0b746e841ad891a1a5c25b41a595c20f645ea41898fea40ca0a2c14516c22994024818915820dcc5b1419183d6240c0ef918c83130274bc0414599ba5d7a099c2ab1cd639c43998e608263179c363412791ce027445e40f9841e4c72062c72f0c3a186c07c81650b2241ec28f80c51b3a049c1bd8379026256d433285751ffa112409983b3054504ce310861f0b22179c28f8e1110fe215429e8767027641da098c72f02ca147c2c8812706f20dec63b812b16021a047fe412ba8e630b41d98fc2824f1cbc33882410e76313c58040c58e5e188430f861102ca16442f3851f0d86031429f88550ede04ec2db916b2b6a1124b6c9144818b049c2fb86c300261cbc30f861d0c2203e40b2907b018a0ddc1bc824107e23fbcbe58c8c818b049c2db86c30c3e186c30880f920f60314120836509f61be4a9540c58d861cbc310861f0c3a186c0b2859120f60dec06286812c5640941d98fb90906066c08690b6818b1cbc0b2837b024e004c36185f720f630e47f7828b187a02240628c58824f03e428f859102ca1cbc2ba84490d86188430f861b024e0ae405180212f965082093c51f0b2205943978575089219c433286210c3e187483d85e707a60de41458089024e04ecaa196d90e9e0cda093c1650a3e16443978575089256d4310861f01f2179c29e91c1094e5b6408f93e681f316442f393a4818b1dc410040a78092007a041ccaf1f5501ce3b980310096029a018c77300e60f8c0098083006240a406295db2d25031607c803180622acc01880c51742) (q (ReplayFast.packedGroup 6 0x456c0d58687036e19f434f84ed19c606840eb863d013a012437f886b143518f6415863c870f143c02786c10072088c10580b307ba036408685e9096e08e4246876f0707082c3b383df05b71a043ac8386844717a42fd822f047252f2027c0d50a1e082c11181f117ba044c02780d98a1e035401c820b01b207842fd81971585088e28780d504460e0c3368fa105b6044a31ecff91cca3a147b0890e8707035411183830c7a25221c1c20b0a1e035416d8bdd02263384027c04f04dd088e06a820b0a1e00e4111889101b10b6e0f9877681b3143c05980d88447065c11786470dcd03665ee838281ab03542f485e10932227206ac0bb01aa03640048197035e149406e850f0bee17ec11781ad0c22191c7c941978c9a08bc2eb40d98416036413740d581b2082c13782db0a1e1a74373864701aa002411980ba81ab036406a82db043a088c1058021035e17dc2928197043a04143d0469d81ba1a74364821d0e921b543acc6812ac91b2634e80bb01ba2534364469d81b21a7434d8894889701245fb42dba67e1b8436080d501b2082c1118021035e112c2ac86b30bae17dc2598749020a3eac9ac8741114e0b6cbe8880885b715dc36086a70a1e048c09e85990eea1d6467582db1be11d664558d650eb22a5a455c09d0dfe1d645fc48a78272499a448c1f31121227607287768897036422584b5095222562fb9307041609ba225c44b09664d62448c1f10eed112e01c85c10416224436b86811cc6225422548918072082c448889581660f72448c5d70b82082c448844b0db2398a448c5bd0bee19c42e2828b021a1d240f0444b885e112c4a346598c66114c32c92c4911b18cc22b82649117538c2e945ab9ff657a2153c2a70b5502fe15380be828b58cc0a24709854e1c22443c2a7280d065e1538196826304c40a244118822051207cc0f902890e061538380869f0d3c0a241cb854e072a22dc2a708b522064c78144837b06f40a2487991720512438c8db02890ec61d88144803300640a240ff81fe051227dc4fb028913de27b814490df43ec0a24015802a0512009c01302892196153887890c70a9c643446b854e11aa3eac2a70fa9215e153929e90a70a9c687478b854e1e2a14fc2a7053d2146153945c908f0a9ca364837854e305a419c2a7118d205e15394a48d630a9c358480d854e4882404c2a712ed1ff61538b088fdb2e2c0a247e5af5a0512243c4870289045608a814486730ce40a247e1ab7e051217ac2f502890cd619a81448ec31d840a24185854e06123eeca0902891f6681281448f9f3fbc0a247cd854e47ca3e2c2a71b851efe15392fc8f630a9ca3b47ad854e3f823d5c2a72d691e8e15395ce8f3f0a9cae94797854e55023bfc2a728051d9e1538e7e8ebf0a9c979475d854e557a3a4c2a711891d16153900c8e870a9c7d6473b854e5c5239cc2a714311ca689581448e170a9c9194705854e22c2206c40d02891be6bd381448d9b0a9c4d746cb854e46da364c2a7257d1b1e15396908d8b0a9cb3c46c3ad7e051235fc2a7259100ae153802a8d730a9c99246b7a716051235ad58d02891abe153954a81870a9c0614677a9420512171c2e30289197e153945e8cbb0a9ca37463d854e4ffa316c2a71e9518ae1538f688c530a9c9434621854e472230fc2a720a5183e1538fca8c070a9c7e745fb854e3db22f8c2a71ef917ae1538f54825304a40a242b7856e051210fc21f0289089e113814484670a9c11942b18562051205ec0bd02890a6614c8144816b02d40a2421d843a0512117c2a7045d08ae153822a853b0a9c14e45e38d6a05122ebc6c50289174e15386cc818f0a9c063422184420512114c229028902c60588144816f02dc0a24297852e05122e8cab70289173e3658144817702ec0a245cb87c640a22d5c5bf0b72171405094030faa065205fc78b017e07dc05183c68b530f542d445a3ae0a0082154cc9f19520aa464045a1819e028c122459da91a305415591b11da5155e2ab89e88aff27ac1c88b168af33ad43998ede83b7076c7484565930a01244b2454f802614bc0a245499db238ac1578e88843731fc10d452f9bea36e41578dd6801b00342974411801a104207cc00d01f10d3e006834e837b00340de4543801a25ea07fc00d01fd150600689ca89f70034b6c44f7801a29c226ac00d27c906c600681b0899300343e640ab801a02aa262c00d14f113060068934893f00344af4489801a2552243c00d0991120e00691f6864f00341934335801a0cd2230c00d1101117600686b886fb00341be442f801a2e0a20cc00d2a25103e0068d96881b00347cd43f5801a4e8a1efc00d2b410f7600691da879f003446e4399801a5a4a14dc00d05350e56006969e87270034b15438f801a4fb21b9c00d1bf90d860068c0286b7003493c4309801a5382171c00d29350ab60068fc084f700346124215801a48ba0fbc00d1f2d07a60068f48838700348b141bb801a426a0c8c00d21a505f60068f4c82d70034438415d801a3d3a094c00d0d6d0496006862c8043003401040e580e2008e011877518322acc024801d00e618a2011c77501ca2ac41d6802303e200743ba8a3315fa2ac42318333003a1dd45198013028a23b45ef8125179e55743ae40238eea03945588023075903963ba801d01ca273c0b5807313be283c171916f1405) (ReplayFast.packedGroup 6 0xe7e07787750a1607ec7b3839f1aca287c38083db15310ebe1748d6a80bf017c010433b86761aba178c09d05e2273a1cfce05114d0bc6667839f05d639e212cc10d0a5d084e03484050426270452883a50eea29ac1788e788427101403483af0eea0f5c70f821314bd08161fd8a76825f0cc4195814b02364f02034c771075e004c10280690842052c38f833114ee1c7c0a5809d0dfe2dfc09740698176004c202825907ee21a44ac806912d910162fc801e87ef02ec72282598176026400983d71a6508161d780bb040a026400983d70a1612642fc801f1d62387c7578d330c7e208443484551c45081600983d7075e02ec3b88499089a14140fd82590f8e40dc8ca8e1f1cf23abc1028d3284b3004c1eb814b0e3e0cc40538eb91d5e09646d343af8bc2142c7c288870bae12dc78f803911ee1234373894d04610e2e7f188be862b125c3eb428f9902335c1578ca8839b00ec564410b821625c20cfc77101c21c7c0558775033e05940f7814b07ed04be1eb812e833f02ac0708775033d04be6d48331025e29aa070c58d0bbe059433c84ff1ece177c107848b015a50d4a1b842d01c21504350817d12ea02d415240e189fe122ca1b820f1e4a48543cf80a901c25a840ee81bc82cb02ac27f85f302ca122ca1b8775039a147c2c68f67286a07ec2cf828f001e21cc2238a11075e5a0478d857501f21b6c58f86ed0dea0a24426975d06562c12147c4ff0916167c2f080ad085a50d4a1b820f1b9a134434f81250146008478d813b036a0a3a0e6c0ab15321dc40558bf9026e059427f85e1091602b420980ab0bba2fd4380857d0a5620b43da881482cb02ac3ba816517ea13242ca85df0cf105963ba877101562fe42be8527080a13242ca87750ee20c5405584ff180e1c0409b8a9917d6269c066882503462e0479b972902462f540b2838b104603ac8c481cd17720f34896438b8e0215f42958d5908261f445f34165826e269c0668beb02ca062c0b183f3177252c46e683e107163622202c775015610122cfc57102c637342674555809a053a264c0ab0eea07ec202c4ff134e10140548fae880b4dd469143af8d7e18acb4043158eea1dc4ad88315075e52cc370886e875f13fc1d786db09a50ebe36d83ae87ef2fe454c8bf525322e021d7c5710aba1dc4ad883150dc221bc0039373006e13fc682819b03f50e2e2738be6862b1904468428f862a048211dc09d14ed05d636d84f0815705d40558c8f0152027427f823b09160a3cb2a8b1f2d021b6c144884d14bd0a3e08280bb0c5a502a11dc175015602a47d78105051d05d60ba84ff0d7e180c26841758ee202ac04e83f709fe083c11d8447087e04dc559800306fa05d496e80bb016a07ec78d888309f505d604e8a9f07ee083c0ba838b12e2206c4e7956b07462a3414b8405075e2ab2202ca9f0f661c0484c8927239e048c9b688ab14bd0ebe0c8891087170bbc06684e71add0df604e83f71ace04da11dc0ab09fe1dc479284cf0b5e134c11d86db02f6183404e83f706fa05cc45381fb07160ebc6c6438b82a60274559817514be0e2c87843af843a2cd21c5c09d0fe61fd479e905b1fa630ac03081232962244454f8d5915590df605584ff0ee23c9426785af0926134c11d817b0c1a02741fb8137139e2acc0fc933512e229dcb1696650fc2030211dc6090b2a1dc4055823b051f0fdc59b423b813a229c11d8e0512dd08ee1778a48844f376c6ef849b1bb105ee1fb83d9026d02ae3b8850109fe213c055859503de0584bb28b450c1a3d9c95685b3234605ec62a88c682f707bc04e820f22f60ecc556809d26da2a141c587db124e048c26487b28157140404e8971109e089c41a823b02da13fc41a823b2a6250dc04e828f041e273c54683a30e8e429c3f887f30fea1fa4804905b075e1e6c2cf8aad204e59f437d8123199205ec055898c84770bbc04e936d2afe273c5428a8d0b162e6ca8586fb108a5c445564227909e0ea411d809d09fe083c868816d01520384113851f0b1a0df453e82ef013a273c53b858b0e062ed420287270aaa1fd48c5905b131a3f4a1bec3950e320df2113c8d911b61c0486880e107d206cc04e820f139e3f7c84c8a770246219418297d111560a648598f99029e297c1ad9437044e02f47c4834b02ea22c4321864f239e1f4454f48db813a54ca46cc09d1559235669f8d27055e341a469c48b0d7a0d6a468c45b07fa00ec4e346418d3219042e948cf8e225d72463c4ff0b2a4a7430694391de616bcad448c59dde394c1638e929183012452a48bf813e015c0104659804e196245ec1f7079122ee35f85c69173308c61085c69163157cb1a48ab860a0512453c3f7026d22761828342912b2edc0248a7a912321cc017809290e701346e9486b81d620f43de881d27d215145e2432398a6318c1918c5e8eb31bdc3aa43d1831a080a0d2c1a507a230c2102c26904091b262e688728d3b1a5c32585d28c7b04ec01043db825a5a6c61a438797421e9441f8ec101c90e0e534809d16e10b6e7658e6505563a12111c3db17a503661ee81e081ab186c2468214809f02ec027820b0a1e1b04059803907ba03640868223070e194c06a82db0385035602783870d96143c36080d50072088c2538413041602cc1ee80d9021a07ac3b885e90ee6225445b876f00224d0c3ce83831226))) (q (ReplayFast.packedGroup 6 0x38403482b10be605240ba8d6318820b1c6c2869f014d05d607a82c51c95052602885d7093217cc6b58e1519523a3471b863b042e1f243c082df0d5a3a3c34580a78c12254457c409981de0262034c0e10bae018c005813b0eea5d94077850b048a01a410e809981320a444518d2680d303842eb800b02765d9428580690292029c45189bd1a4d029e07085d702765d94034809b016a03bc39480a7048905261228e891afe39a4451827d05a2392a053c0e1043a1824077813b0032026c05a83dd0bae018c3b897650a16024c1418053246a49140538db116ee3eda08ac3ad1531038609d850b2eca002c03180808137142c09d976500c602f4005808181de11ac585406380c61b64005948111dd018e04d806300163c9c3b8877501de142c04092452e3e180c4eb8c8903b5037e64f8ca90556335a04dc06301de1784370868701024d7432e845a8103123c35f80de80c71dc409d87752eca018c10980b50bae164c00580ef0bc2142c2f98019017a020408a86750cfe1a0c0ba81d70136434410380e109060c340ae82b111020d0c3889411012203cc4b5809d0dfe0bb45898b2d105e2792079cd691a4a03cc73e409b8be61dc428585e102761dd4bb2800b0b26175c05a8063042603bc00c80bd0102045433f81750d060f741f6809b0df21064a97848d081d026e2f985e12eca164c05e817507da0f740de809b1f7e1cb438d92d72ace0ac44a4409b8c2e00840a4809b18f20ac4a3f41bd84960dc41b28443282215d429192d682eb0f742448f1302d616fc2e1809b096e5c7c23a814922b609241b6872d25ad0206077813b003202d43ba8063017a0f7400585930a161b6c040920d1e2605ac78d977900a22522040c3dd1e4e164cbb280ef0bc217cc0eb808100423e7cbbc805102ea1b5434f894882eb17cc334857501c2434478d894881c3081c61f4081802214940488f45155611fa031c0b50bae002c7938593027603bc2f0850b0be61a1c1b18019017a06ac01083dd0a4a06bc7a286d512a24672005c13b01de178428581d903aa002c2eb80b500c6006405e80810b261a1c1b181ab004214947f186d31e3e462c8638423064e3d42040c00b00c604ec0ee81d503b20202053c5e10be613cc1d885bb091a25442ba4081814e087404040a782765d9407785d7017a48dc05a828502ea1e42040c13b0eea5d9407785d7017a48dc00c850b044206f40538ff703c602042798fe30716554a040c13b2eca03bc05e92370032178428585f30a3e16340408f451f061b541938f56814f029c07041bd816a1dc428582b10bc20f1c1e085c10ea21d4c2088ef71f6a0ec2070cd351a4a0ac415e8d1c814f39e407b8eb08103142c2eb86e70d0a1a040778019016a1dc409d87752eca17842f9817501c20914a3f80bd043a02040de801100b2127c59c93c12da608e40d683c7081e029a0dec0ef01ce06f424584cd0ade0dec053cff705ae029c41c42d7918a03dc73d40818bae03bc04040e1827603bc2f0850b0be60384073800500b20b5c25b84370a3e3d5c7a985c70d42103a16bc5bb091a54c424f81250dea3e620bac68504fe015c12280e101cd020668d80811112038607084f28103020477c8d3105863462040cd291a920b1c68a406382761dd4bb2834b00c60a4469380ef12d6027470140638c1203bc09d800b0032142c3b887752eca0d2c05e821303ba07542f085f306020b5c0408479079611fc25381750db6171c1c5899f05e20c541b98c2100c632e21b9c09d05da0b2c5948ee6862b326465642f1907225ac65642d78ee2142c09d87752eca077400585d7069603bc0ea821300320c042e0971f062a02f445f8827016a1824bbc86db0b7a13ec04d86f32a8a1c6c68682d700c60bc43bc4063813a2ca40318a1e862b03bc18a89371fc50c56005877101de04ec0ea81dd2eca084c1a58019060216f430481d90eaa1bcc8c58fe2860302d42f08373062a1d443a98fe306010c5605a83c7078a3e4414c8314869700bc78e4315861a0c06285859307265de2005c0ef001618a2148c0ef062a0274722400b827607540ee800b03a303bcb4b40df8ebe0912005c77102765d94077850b00160744314858d00125f3caf593c0801704ec06f850b091650dc3ba80ef0bc21dc4314800b0ebe203401d80ad08c20e3c29190c70dee1bbc1a58e3107060a447388e65106a2dfa09dc775073e0fdc24580ef0bc2142c3b883db0b2a4a740b283d70bae02d405e80191e3e091420296810f3a0f4c36d83bb1e4a15bc22384fb02763edc18095eb117a0fc4b11934d25ee35ea1ddc51f0b2a17cc26583bb098a22fc5bb96271f6d0f5e245850b07ee05941eb850b091650dc2f086d10db23c7c12288530ca61e741fd86b0880b0fdc285848b286e17842eb80b51e3e0914b4086530f3a1b441fdc8cf02490f6e3ba83db1e4a15740fd929c87b7027c3ba850b07ee122c2f08c0529661b640b281fb0c520f6c12243f78a16164c793843f02ea323c23f43db9ece0ec21ebce2125b90ebe19083ac873f0ebc1cf87710eea2fe21d7c771109e0e7e07780e9073e02742a882ef1ad50e7e07787750f860e7c07483d7026e2a643ba80ef0ee217cc0d1892b11422fd42be87010f4e0ebc5c08bf51e72048c35b8b2f05da35aa1ebc77517ce1dd407787c317de03a428584e11afd) (q (ReplayFast.packedGroup 6 0x8ec07281708477050cbca417182ae01c412286e301061da40098863095250dc25992910dc258843ba82a9185a08ec2e581fd02e109e613c8d0282e3004c3c5874502e20d748ca87b706950d7614387910b1e19c21a5d457168e465423d8cf31306137c4c0423b90c6187430d82a9185a1d5441b8faa82af091404186490ed2004c1548c2d0e3e1c6c11d86ef096a008c3bf8c8280e3004c12280830ed20aa4616815706620d2c0118245002630b415480830ed21dd40ab83310696007432485d300e20d741b98a331562306457e8ec10f724d9a1b9c3cd2d0650621aec24501061da40098c2d0552055c198834b0c92174c03886970a6a14c429b801d0b0601cc00982450dc6588426d84e50b921b8404187690bfe20fc420835d00963b049dc8a3517a20f344a0435d953e1f44553434b80260ff4388801310a610ba198c64927864a247d5870882af004c122877501060aa461685b30b8a055c3bf84a309665e5419881fd037d0cc632486b302ea0d0a0abc013048a1b8cb1086e101061b643b48c2d02ae01c419884e509b602842e285c30b66004c06387ab0ffa01cc01796950aba0a34266824d109a2cca198c24501061da400986490ba6545c05086e10eea031c3d587bf005e06e414685cb049a21345a34157848a020c3b4802281070914041801307fa1acc35e84b3096a214c37094170ee61dd41548c2d2b860cc41a6834502461dfc3ac817d076e10240fe818d030e063c346828d20ca0ccc0ab8b4686630ff400f831506621a347a1880c865f0d3418bc331003d092e03c859915f1020e18b834d062e1dd400982a9185a091401b824b080e0d1436c87730dc2020c43187090f9a0cbca0a836500e60a1c4548b46865f0f8ca8688b4810702cc3598083076e0ed47d5424b881200dc18b8775003a004c1548c2d048a044408681052c42570c0bc85d50db21dcc3708a25051a0c6c43187ab018e092c050884d14be0dd400993b90b961a742bf855708f6139450b431b8ee6008a041c75901050c5e00f801d062b0c841958fa706610a4676682911d59024657c809080bf159c2b1852500bd0c0676f8d3f04f23ad2178c64d007a08ba14ec71f299218547da42138026084c00f94150c461c244ba824484771c24a7540c98d7e1b14064829c840b08ec535401f840a1dd400f42d781de2b2200fc31706020bc4102801306361b2c19783c1277217c416b8315003d0b5e1028409093a32dc16b431590aa0c52197c20506020cbc009431b86020814009832f06960c041028013062e0bc416b83c106360ba470484fd1d090d2e18082450db21274a488c8f11dd0cbe20381be862f08143b98316864f12bc1fe4301840a004c18083270466184c168432780720c06180820500260b5c077801f062a52041fe895b08b50c5e102896314ed0c5610286fd14ed0c0624e82d701de07f4102801305ae0ba46eb42f1840a1dd41028073003d0b5e16b8204803f007c53942d793221dcc53b801f003a004c1c38a028037055404e840317361fc43fa87f90fbe20ec82d903f06ba1cf4af3863100350b460518a06853f002c1fe41cf890a136c1ec80d310d6073c5f485532c7d0a463998ec884f743444a7901081ab184c06a424986424d7a10bc17b1531084e1908316840f007421441e3a84209120f0c027111907660098e7483830414b3141bd853e004a0c1c5e30fd9060601c88ca82f318dc151417584221bc4092414980720adc25980c68277189c22e40e1815220ca067c0cf0d85029e4f98486813714943a140998ef65802040c143119e177c2ca89e31bf254dc1a191ab2e0501a60be8495024901962c685df0016145c371851113c619e4122400b80161dc43ba8f5e801701a40058065002602ec4d3406580d201940b985e1010202643ba8a99165e17741d2809b15da3d642868be70302359204dc3a51532162c0b985e12f3236640918d652756163429d8be6813301a40058098810301a4005808101331dd44d3408180ca162c03481730eea2a6449585dd01020e441ce8bb91702026409b8153026a068c8568d6501361bec7db8123027a4c0c43e8061079a4c2c11f826e813701942ee85e10eea01a4285809b217a21f45ea83cd060a09eca2383aa8137147c03281a30bba048c0bc87c7013657543ad409b8bc21dd43b885f30d4e043425383c311aa349c13d82ab0772347a040c0690eea2a642ee80650b1605cc04c81372f3236640408123082e359204cc06900ca05cc28684631ac902063ba806915321774032858b02e6054cbcc8d99024635949d58be7010220ec82d854703061164a514081834617743d781c080d301941d1806905ce39e2034c00b0176342a032c77500ca0274005806920c625c2034c7751a2201960058a1f20c6269a005c13b0eea5d940348a1f00d2002c282850b02761dd4bb28be70a0a03bc0328df119fa13844488bee80d304ecbb2800b00d214140778ceb01022c44688408191225a62034c13b00164a742b081e10b86142c67085051ece1dd4bb285e111f2020401785d7096e10dc43c809880c71e2c0b5400b80d20384031800b02765d94077850b05622c2c04d8321246a029c0a480f51c2a368c1978e78829338ac6d6832f1d61029e6b08d4d065e35ca04dc13b0eea5d94031809b01de142c0058b0b01260144448809904a2) (ReplayFast.packedGroup 6 0x1154013825104fe37cc3198659083637dc25c8f608257497c282879c8137026c08f80310072084405080210026020c18d878a8137004c018808301360cec25a9503096612a499f8a23042204ac182830703620ccc47d85c70d2e1dcc40441b1810612d4a8184af0966004c0de800f047e1e2c1fa81b0837b17d42fb826f28ae32ac61b8c431b6a334a095c12b010612bc018933f037a1b64b0a41bd80261eb401c8211013e18a4010804f020a0c2ca6f412b8062004c0418039144604ac04f87490c52013c73981b18dc20a2a095c0310026020c04d9481067612d4a81833309661b841e286d9002600c4041809b067612d4a8184b30256101c14882c905aa0b8472c412ba4320cca04dc6210de20cf43b487230d960c42018c1b10de2004c01881bd0ed21024095948100e20f94b8083d7013506f62a780318362101c0de808300261eac1fe810d0ee607d446a81f10eea503400982a104e200c20fac211051a1a147b18f7b05420a6c97d41bd83621bc41088013037a0914a39828f014609e41df83bd140e12340fa4279837a0a820fac6130b8e03542f2871a837b06c40098769096a12cc25781bd1f8630b415481f51f5606b4a8c41f59f8601c40f880132b8602840ea87d50dc207d40f8801307020a3413c8b0b0ac906f600981bd090606cc03841bd895e12cc25a81b10c921da4203821100265a0c0ba86e10eea234c6db9291135608ec035833f060a06f49d5853d00e2570cb1094170ac207c4235835d04f215942bf804909c629620f6d4810a5d06f67e183bf1f5506c6197808300260c3c28f85e50362101c0de85f703e212cca8180370efe410431485c523f106f619781bd0966020a0dec07100260a9c187832f01061794820855b002601c434c851f0eb906c61978083061e179428f81ed002606c40388699096641042ad8409037a0ecc37b873a836317dc04185e50a3e084400984a9096612bca8190410ac2339c83694130812187431186f709da0e2c0ef81b102261b54a6593a6861f07b43ba832f0026118c2048315290201c4ae183e7090e10c4187941d0699118e197948108c510c634886fd0861118e0f6801300e207c418a8745283a118a243c3e507ce28820dec409076606f451041ed865e020c25a81ec854f0efc36241ed865e520404184af096607b40098c2d00e20aa40d68f091f561d943ac41ed803a004c2d9848300e207b415344838b8a16e42df85b3077a1cea197c24505420ef41df80a300260a3ca39832f006e2034307801d2ace179445d427184e209cc6064463869a007a230d20b0d1a3d0a22ec44703ed112626386d4885f5e445fb442d81121f1211ec0470f9608f2214c6c1010510662c19651072e3f9a20bc9c30092286a0d3c417034e2b6220bcddd148105060a0863c882302249b9440f8072191c119440594f62a1c7858a40880704d409b43fb823249c21c2c397070a29ea11bc23714f50fde1668d8287c737bc6fb8cfd1be6375c4428d5487b71c4c38680c502490f662ed857b266610542d243d78d2a1d521e5cf2104590f166c38d7d0a5235321e1c3250686007a1ddc0c50e410ede3a786c687631d8c3aa43ad97de269c26e8bea873f055c28e801e871f1124a49438b806e1dfc2f28d5c870f0d1400f438391822caa1bdcbe509d62f8a1bac0a3018d0c96192956886e7384c8818e348663078c194c69f0d260912109ccbb19020ca4626407f809a008200dc3a30b060f5400d403d807a010428f925f00fe065c01e821300fe17ec1588c9f0416194c6548f2b19290bc6005925e842700f403f85fb0a3e497c105852509f602ec009867d1d46014403e8213186501fe198803d0082082c292837305e21a1c145807f014600821b9c331007a147c92f820b06e61a1c14543738a4a01fc27d43318a3e00f492f85630ab209fc13e8f8085e3147c21c80de8427002c101418183f64da40ff403d9952084c0c0803d18ca0ac40e08331193d017e15a876e807b060401e82130416158c2ac82f101be56c40518375020e043c02f847d069709fc32e42f18426158c2ac82f108fa11dc08783fc85e3060434382f0830332a40c0837b193e082c751833083030dec1a585590ac611e423e820b06e6037c290818111dd0dce328820b056e0dca1a5cca911f60d2c1ba811118c90dd610585250ac6156423c84770cbe0dd21a5c20b0a3e158c2ac89b5069611e46688ea301ea31021a5c51f136a0dec1748c9f0696082c2b18559056e08a415f837318823a8c23e437b84264c7a1bac07905c50dce36e867f28fd0d2e01c85630ab20d2c23e86872d750d2e2b18559288a11dc08782132b62327c1058ea319520cc615f8c408427141c2dd85630b5a156425b847908ee197c15b41718a3e586207dc073009203ea0abc32f0baa046c195801e8107004c04183fd021a1d2436c8157144609f49d3415780260ff4041810d005e215c20486e10ee61c2443180c7021e00743df87ab00e20f9c1f2900f2e02543410985610ae2025ca7593c3288e11da041c0830ee6328c349801300721f3498f88ee8107004c3d8877310c61c240ab83fd0106390c03841578d32072409280370c920cba041c0130ee60ff43df8c2d055201c437181f120ba1024089860f07ca077c1979475066101c6009824501061da40ab807110c64a4424c84b50966))))) (q (q (q (ReplayFast.packedGroup 6 0x12c4094279a8320b6a132c2a10107004c041832101364cfc123c32500e20caa041c429048e1b6401c8fc30106126400980e50c5223ba123c09b00260e1c03883c2847b101c011401b8e56006a119c48b286e076c1ac422b895e09120d8c6c11c2206c210dc7851b550786308861d0775077e1e683c1269906c62e78244824f083412083de81f7220c0dd40f58eea042a03fc1c30eed011e75b85a71cf100b62c89758800300b400080fb134e00b40008d0a805b00b477186df008d01b601c80bd0c5a0912023c0471d1a3b6407a8d8301ee34fc0059438808f00b47718e8d1db203d46c180f71a7e37d44478ecb0a9601fc07d800119ae33641e887450406080475a91c707f21b6c76f82750706023c7c1837b03261b4436986f5024a0884997836d050d00b60168e8c808702a40ef83b9088900fe01d8628805b00b411582cb1d962d746fa402d9b060b347464029889a1df2013c65d0561009632181748003226c0138025000244dc1234027805a3b4c5688d3f004a015c6c180270dca3b7c36f83011d19009e568802500ae3a3476c8d8300ba00b469f8001004e004c01f86db1dc6217c25d8029059100fe69f8ed31db2115476f847b04ee049a013c0270f5500b61688025000200b444d8246805b2b441688e8d004a009c077804300ae017402d8d83036234fc76f8e8d04ee336476c802d1c5e09141888278805b3ddc92f826f1a0100a61398eb4804b393c0128d3f007e3a32012c02504ba3a32012c027004a00a4226802d1da6011c76f845911363b62023c0270c8900b607781e108aa3b7c3728ed8804b0094717931f1cda0aec7464029808e0004077806d0f1a1fbc0148edf03c21984132823d1da638bc31880411dca53b41a9402980523a32000c02701de094474680011c5e08cc76f86850d0e1b949238ed91da618fc0168ad11a7e11546fa81051b06011478b821b0f0e1ffc20e852706423ad448092e70b3508ce568867505e6360c000824501463a340138d3f04660c4430185151dc6221476992470c26281a119c2f31b0601140008e2f1d1a094407782791db206c616686df1dc500fe1628d83021237d2000c03f043a000400f83971d6900fe01f8ad11a7d00fe01f82331da500fe01f80271eee14540d84233807e3b7c7468233020e360c36f8300846700fc0d8ce8d0dce180c73682bf05e6360a01fc2331d1900a636d82c71dc500060138029263e39b4746800104fe0aec72740019d1a03bc12882f90fa61e24014821d003e02c41108039004e3b7c01f8d3f036200041ce8eb48363113422b84351da500fe4258df480533a342a58251004e03bc717824501460b4476f8635065e3e1c016802500523b4c69f8daf021e022404683f50206212c01f8bdd1ece06c2197c2d11dbe09140518e8d004e215c06382f31a7e00ec6c186031da60c064428ee285a30b4474640278a1e009c05d8e8d048a0c44168c6db05a20bce0828df485a30fdc77142c9964e027452c40278176013c005849901de2b4469f80270bf63b4c32e81b11dbe05cc1808d36804f2b4469f804f0016126407782511d1a03ec0d88173004e02e47698d3704663b7a05cc50f041602e405982d105921e72168c1ab0d0e33b47b995a502723e7a164c00b2f65009e01380ba84671b6c13f8ee304570b1c727402782e6126407786cb085a221c7698d3f04a234dc01341b1968603ee011840701f634fc7658e8d00261d2411540fb84663a3400980fb01ee03c476c8d8307fa13d438540fb84661dd44dc82330362008c20380fb1d9508ce01184071d963a34082822b8592360a0d8ceb50eea06c401184071d963ad474687730eea004c1158ab112e201ccb0582f3150a20fc52f835106ae40247548e4f0eb600c413f85788457004c174896e8363007455889cf00e617f2093ca57013a2c92038c7690c42520461682a90456049c32485d300164a4419f82330eee54640d8807084671da4324822b0ba612d4310877f0466002c3b4877684571da432486230d2a1acc3cb85370e35049ea4086e10c4208ac4298233024d08ae3b486490ba612d43109481055230b409286ef0efe08ac119c07103e2008a115c7690c920c6c2e94127841a5b1445481268397179c70584ed0cae072c61641bf8d820ad401c80c7014210a499f865707fa288c10586bb007a1a1c9ac808d0a2a4fe445786cd0882070a013c40f0d963b4499f8edf007208ac1288e8b04663b5c16881bf020a04346c08bfb1a7a009c4b088031e2d0b4699f840f1dbe3a2c1558b1f1cd508ce207933f1dbe3a2c1558e6b163e103c0888df2837f00e4119861305a206fa18dc00b0eed0c5619583868623180c373430f8b224e941e7430b84d222b470342d590860792153c3dd19c10a6e334953a80ff00bc04f807e852307fc027820284fb187430a81c30ba109e601289b284df157c94140c3895600ec06142239186049210cc0170d7e03242f581b50b8d08469a6882b013a0124111889483eb09a41298d1483db07b46a28ee908ae3bb20f6c1ed1a86116477541ed88aa08620edc70d0e2604920dec245108e1974328813383b63a44099857883630f941e040238ee606f400981b101461d7c011931e837b06c40f680128363004c3d08083096612bc24c8dd72c3636e46e88def144606c467e827d2f6106c66f8890d2f62) (q (ReplayFast.packedGroup 6 0x816002820487cf00147af4115800a04521aac00506a90f960028ae887b300147624217800a085a1ebc005122904de002813687a3001477a43c9800a2baa1e2c00515d90efe00287c28777001441c43b9800a225a1dbc0050a110e7e0028c56873b00148514399800a383a1c7c00523b10e2e0029670870f00145f94383800a195a100c005040107fe00281fe83f700140fd4381800a2ee21bdc00517610db60028a9086bb00145f7435b800a2b921abc00517650d4e0028bec86a300145f84341800a287219fc00514350cf60028a048677001450f4333800a2a52197c005152d0cb60028a98864b00145be4321800a24aa18dc00507e10c360028ace860300144ed4271800a0fca114c00517ed06ee0028bd481ff0a0c00c84ff0dce1b4414a820b0376088410f80ff099e11741ad40ff852a0a0c00c84ff0dce1b4c10581bb01fe08840be822883770014141801909fe1b9c36986d1052a082c00581bb087e164c901847724be194c7c2812506de0c341f98f9883770a0c00c84ff0dce0a5418d8771037a002c45280e5064206ea114c5c3113209c20ddc00500721b4c368820b11320c04114817d024a32cc0dd85c32b110c860028771013a012c1d08f5f2b562ab218dc1bd05060c6c190867b01c90c8607a81bd05b6039218dc00b0066316a16dc06712590a56002801900162da414a83fd0a020b6a14ac0050506002c14a82bf037a3ddc072867b06363974280810d07e206946fd431b89fe2fea15fc039296251847e8810d01810a56141800b10f20a542c994b125b602347e8960e852b0a0c00c84ff0dce2da4369800b037a3ddc5fd8fa112910a0e005831b0642124c14a800506360c8424885c30b82002c15f8f77037a191c27f820b0a02242c3448283263e049413883f1034a239405f432189fe43ba18dc31100160c4e01c93e086230014280810508050c0600285f902290afe27f800b087e518436d84cd09a6124c01c8105018100663708018830f139c0c34271800a0f241e3831307e50736426828901c906ee18688bc803313fc00c94b1037a21fc5fd401989fe002c01786d903760734a1c8e1b003228920e6c4ff053e06ee081810d1a0906ae063855d0fcd042e0028bea81930014085404f800a013c360831a809f013c2dc85bf0b66002c05c824501920c8400282be8343180c12240c98172013c0e681a10602039405080c9023206ec13888d48193091406483bd0785032612285b90b7e16cc06441a1800a013c2e181cd0172091425585b90b7e16cc0058311064a07ac30186e70eee06ac0d085a116f60ee41f7877d0a11068600280b9281a0734188800b009e170c19281eb0b6612ac0d086e70eee06ac2d08b7b0efa14240bd821726d6219a192c005048a16e42df85b303fe0c860d980c8862302e429741cd809e02840e640b9800a17ec365804f095600ec2e285c300160c4419088990f42043405c82908643001400586e70eee06ac45b8b7a8623028456443018966152a15fc1ff0a5d02ce002831a80ff0834a9c82ad25a9013e03f84b301660afc02785eb0489013e00284b300fe02cc15f800b009e1ddc3a783b705b70fc40d282da85f300143b1877685a3070c041407f85a22c7c16885fb0ca6082c15f800b05f20014340807e85f3001415f84b300161ddc179c76302650b46259803b08b50afe25982bf051e0b2628f803d0f390afe00284b3094e12c42e386570d9651ca15cc00508962a62150c08b0379086610e8287048203e410c427997f6099623d81bc849b023c0de4247843a039211ecfe9025a4454464423b81a244e493642359152039209ac005026908be10e828c844b1b8c5fd4203800a55fc1014219843a10341224203912a0e4420b41bd99d606f20fec00507d907c609685dd10f906f60028be6831f00141014187825a0f62072c00501ca027459740e5800a333c52a40bf9d12349c22a8e86813750541cf4083800a1dda039c17502b901c6002946a80d700145e68ad300062eda025c09d00162a8a018c1631f15008e0af81390335007611a87e48027082c10781b0800f0fac002c01d000e4c7c3b9849901ca0012003c007002606f4003801d000a008c082811100621b9c13f89488063004c00e8775009608f41e0877313161b6c09940078eea012c04d8006803b1dd411e8023000a01c40888013051e091403980a3009601ac002801d002600c48598f990686183c25b944704325072038c01300620f0c038831480e708f4025801f0046001400e8013006242cc7cc824706560c940a58539229e187a015ce7b1c2e34a2002c013000a00c4015403790520e3c0a0402b87860c54038803708b5001e11e83c0800b1dd4025801300561dcc11e80730ca2262c1178007000a06cc35c40058056004c0398651045e00143ba804b047a1dcc4c590b310a218841a080230bf607f411d832d24c236dc4d4824d04c21a243728c7480e700ac0098039045e191c3268013163e04ca015c23d00561dd4025402b80262c7c1e0802b073217c401c8225041602fc0be80130782026c3408132805700e400986cb267e1d9c58f875f07fa3a44230802b0b3a0cca031c18f2c4e061c338404b8572012c03982650106152c11e8023002600e413c80130e7207c40b680628097004c04182b9047a0b6c482801301060ae411e82db0ee6) (ReplayFast.packedGroup 6 0xf43738687020500f60d08107038200e401e826124be17ec365865329fe163c34383830dce3ea430181330706031c05086d501064fe47a241338a961dc42ef80c71df604cc34d817d2a31098613c93590cb907062878515020f030401d8f7704c103060de8103000203042878279017e1b6c15781c100020abc0de82bb08aa3b6c2a4827f058e392a060c1bd0206000408386e50db602fc15782ab01820a6c15482bb9daa38a413f82c71c910aa622a931f0a910a6e15781c19a0e09fc0e0810519f9041e13c810702221b7c1f142958cfe06f2134c5df010507c62d886950386222a0c8c507037905260a481910a2a143c08182891eee04440f84191832207320f8c1bd19fa37cc22b8dee8323052413484ab0a0e06f40c8819f9a4e07c4745419184d205242558507037a064436f82c7033d09a60a486df2b6209a471b8e51058238ca134c29505760b1c737414984d2052214ace5505a63a3a134c27904d2013c05d426982060a2498f894902060a24082931f1bae371415d8dd0829309e40648b0b0076027c0e6820b02923ddc92f93cd0b1e3f8c0db414984f22c2c04f81490002126402782b104d20a547458e371d121a3c72a429581ee392c15d8e6884d3349c68982bb1a3d07066898d4105be33d2081c103020a043407281c111ea009c36d88ee84bf18e424d880112c1070608180e5021a070412f8c0d1a4d097e13982671a0d07066998e1f04d239e2081c0e51bae040c51186e10381040e6eb80e5052a33f408781030dce37cc12f8c1f1b89040e14a8cfd01ca1b6c6fb8103004e4e6c75541038206355416c8dd0852b375c072806104ee09746f98dc50cce1b947c48112850705840b24263826a268a12dc25b1c9909861ba8244844b09d41318e3684473acc73c825f1c7d083e0818bdd005e17dc05882e307ba2d3457c41f188ae3a1a0e2cc2d05521d9477d41c1975236e20d4c6e10449067e6a08ed508ae3b820c8cd131c92115c72641878a2a06f20b2cbdd0b4504ae7b3812a827b424c8d74091887e06f2016c51f005e00b4048412f809e175a096c593037903d61ad809d148d03067338e6908aa114c68f8e6b0cbe1b841224085841e002c42b8103021a021403c80c105c5021628b810d010a52043738103005e028c10781ab054e2f7415283f5292d03065ee81aa81572a9c04e835c8127006404e88a702f62a9c40589ce810b083c051802f0206043478d82a7035500660558019018203d200cc019037a03bc05584ff0016164c21f96c91335006622680ef0156024c00c800b025a0a7c72e808510dd04b622680ef2e7904861d481e2815704f40de812f050602ac00581210aee16546b2818701ea1404196833b073204dc09684151e09048609081650ac615bc2b880930be61b6c0e6828d25a9059600c8093024213fc14187a3032202dc28081650da6250c3b882970da204bc10785f30db607340cf81a90e3e195411141a98db60a3418285730b763e641b8807e833f09c40e2824f099e016c2dd8f99053615d20c8c0930242002c51786db039a0a3460e4165827a04bc0059274827b04bc27f800b087e164c27c803b291504860978283012613fc0058121033e1dc409e81bd0b2613e48058683268a31e209ec283032204bc27f80ab0242059414a8d6501ea002c09e4191850604840b2819f01ea04bc055820f09fe002c2d784cd09a2436c2ae8447015206f43028187027f0dfcafb813f0041061e6b2813d865a0cec0c38398824304843028260824313fc09e85c10a0206ac00c877109fe0a0c049813d0d7e02dca1695310b86140409780ab041e002c0fc81051aca134c512857102ae1c7c7b18f9102420f340918191065e0f241a0842b10f90646196833b03e204da09ec4cd09a21574082860c825f13fc0058f670b1a04bc27c900b0db643d408293e2825f13fc2ef87710b1a3d9c14180ab041e002c2fc93a51222070409786db144a04f408a412f89fe002c14180a312223bcc3b880ab041e024c00c85f90dce0734097938d03220452097c0a31e36002c27f8f6712223bcc0d485010382242c2c685df274a031c2e084c7025e332416d87110e3203e216dc58d0bbe4e947d287a9022e09c41b88f56825f131c0518f1b0016244477981a90b1a177c9d2820f012610d48e88615057e04bc00f42bf872a016c7ab91272c710a0e0498019048903fe33d82da8127002c07f85df24be16bc0499203287213e2049c28301260306280810d0355024e27f80ff0b5e002c01c82832872133c22385710aba177c1fe80c11cba024c10e8f430c0a0662141c2830a020afc08281aa857f0a0c27f80ff0c0a044a141c00b0072030404f84ff01fe03d43028d2281ff002c07f828306250a560f795f285070c4407f42618a0206ae09a813681ff03fc14f80ff050613fc0058039035652c413041ab821a06ac30642619eee2fec0de40ff8506006427f86e7052a002c07f850121a20d840728cc304c20afc72e4361852a03fc0d985010506006427f86e70da61b44105800b0be6088410f836109260302002c0051661069600281a48423001410841df800a077a148c0050521072e00281ca87e7001421743f1800a10120d3c005034d08de002823687df00146354385800a0e121f6c005082d0eb600283ac830300140c0427b800a09ea1f5c00510b9))) (q (ReplayFast.packedGroup 6 0x9bc1b181db0ad23bec0db86e70ad215c47a281f71f9a06bc1cf8480806b00b403189f905161d8c3b4925f0e2e082c329804127f23ddc2c78035059200bc23280750dbe01dca90824103b6022c2ba85b505621a92045c56d1df60ab203bc7630b1e1dc428a818f18c60cda03ac56b0ec6163c28a833680c7082c329804127f200b403180c70ede070c337814880c7497c020865327f23ddc01a802d005e0ad44e4820b0b1e00bc3b785b7038611047d48d0105621dc428a80c92cc602840c7821d01ca03d467e80f104ee09cc6bc4035805a010492f8f770ca64fe401a89c90b1e082c0cd8763061d00d692f907b0082194c9fc83d31eee1a1c01a925f1e8e41ec020865327f20f4c020865327f20b24105802f056a1dbc2db8063038500d692f907b0082194c9fc83d31eee163c0bb925f041600b4017814101624f8c47c80c8805b00d401680750ca6497c7bb93f920f6023c1e94075805a507c01a80751e8e193c8e893f91f1a11cc3b1907b054601dc187819880ef022c04780e50a3e062c1ec8b41115101d6016803500ea41ec219808f01ca3e34308941f289a09541a64075805e0ad4016807700ea022c9b94075805a47ec2f380750a7d01de01a8017062e05342f3807587960c52016c02d283e01d403b810d2cf6039203bc07501ca00b4a0f919f00a222a203ac0c7005a00d4017886f00ea0a8c0168035005e023403b91d102ae0b8a03ac0c7005a00d401780df086a47448fd861902621d3c08b973d048a01dc051839500e9045e01a84350c2625fc152824481bf00b401a80df1f1a1c541b3834481bf11cc1c180c7005a507c28f9101116e1c5c3a7874b02f2511ca0a81c32b6a0dac08140c7805e0ad2016c02f056a00b2050c41f139100b67bb925f0ca6082c01a802f005a023403c823118c20b8a016cf77006a194c9fc925f005a02843b183a70b1e0cda050cf77005a497c2c780350ca64fe43b18c67066d00b67bb8469006a194c9fc943f24be082ca0f802f0ede27242db81c30142163c680802d022e08749dd40a5874a0e8419d40a18cd21b9a017c02f0146000405087d4805f0004052802f0142068412280df0cbe031c56482f31df5031e05281a10b6e0e0c3b3876e817f16ec16484b6814b1b0405083fc807b11ec0de80a5017e00f469640bf88a6116469540a588f602940de40b983a607b2052ce9d1a5e115474d40a18142043400040a181421e8405080a5263e14ba052c50f014a028405f81a10d7e02e425b40a58f4202863608185005e031c0e481c50c9a288c046865f28824cfc1c181f1014202943d587bf0e9206fc0d087650ed23bec0e58567283a059447d8262838b06840e241bf80261ec20c2c18510fe1b843718278830b06140df961e83e302244284185814606120f6c1d503ae05aa0e0c387013a4db20d4c61d0a4608520d0c76d0bd2068400081a9263e04343d041a98bd20ff20d0c76d017d04ce2fc8082824f07e406441078446089412d8e8a81ef091c00f40e19eee10d495780e081eb354c6918dcf0dbe0b646f040d98b2e06f2061c28d11ae039204bca3d013a0c3203ac0c30db602fc05d80c3283e01d4a1c810f048a028c425854b07a2025c9ce83f5050206f45ee835507ca089c2728d5b058a372204bc075021e0f4405f80bb0186507c33a82450146212c2a5838301b21bec321809700f246440418763116e1664125820f18da31cc638849b06a9025e07283d1017650e408782450146212c05b854b05c6025c5ee847106aa0f9407a82270b06136c9f48dbb1082099caef40d9817650e442580b707a2020c8af80d9026d030e05f80bb2872043c12280a3109602dc2a586e701ee030a081c287046903de1ee82a718a9030e087807507a21b9c19480bf017650e412280a31096030c6dd8d5b1c02376c162826b1b9203940288f1b238a224c093808281870f9405f80bb06aa0ca412280a30a96139426d81bd01ea242c90180830b5e0f7c0674075817e02ec12280a30a9603ec04580750186491c070c61303c501d612280a3017e02ec4259439021e152c19a8139016e01d414180fb20fa0d0a061c0bf017650e412280a31096043c2a58335192e03ec40280bb28720914051884b0a9602dc03a82830822516c04581bd048a028c20880e5021e212c09a835507ca13941138dc904a636ea05fc245017e235405182590fa902fe0308000813f0c2c1b9406f83da0992036c5830afa2aa201ece9908ae3a72000c001007a00ec259887f0c9610e428f858f0f62031c05080a500da15a422081f10d9a382c134406d800200f425983fd10fe10e42c7891d0205011623e81bc807f0d4c04e8aa4807b00f400081a9037a145401f403d800200f401fc6e104f100f6193800180de00f400080450696067c03681bc807b00fc01e84ab07f901be01e82e9019101160008039007a2c7c3148948800300f406482e9048a027c3018e8f007e00f40618e871c2a028c46a9473051e00041fe8817101a12b40708da31ad6011405f819f05fe235c037862e817f1b9401f409f84ae0a14072406d807e00f428383fc807f00f40648b0b007e0ff4314806d09e21c2a01fc03d01922c2c04f81bd007e1d7c2a4403f807a00fc0648b0b013e03dc3af88d4807f0324585803f017d03061f68300807b00f4027810326b2030201ec1c1020e) (q (ReplayFast.packedGroup 6 0x3bc04a40e781de039a0bbc0ef040105ce077818e822703bc0fd40c9822603220b7c1870191023604680c882db0a8406440bb817603220b4c50f0191059628180c8822304440644105820a03220adc5170191043e08780c882ab07cc06440db81b6032206ec0dd019102c605880c8816f02dc064410d821a03220a6c1eb0191035e06b80c8827f004c0d4413b83c24a4209ac66b089104c637783b081ab189c06a40bf8b5a02fa094c02f04f9049600283ee822f00bc2e74095889a025208ac44d0b310426226843681f711fc0de40f588ee06f2078c479037903b623781bc81d710840de40e9884a06f2070c4690379037e34381bc811b02340de40c7884e06f2062c4230379030634181bc815f11b40de40a188ea06f204ec473037901f603e81bc810f021c0de40978b1e06f2045c4430379022622081bc810b0a8c09240819a220cea03ccd39070101d67ce81ba80df0a4c19040698c4604ea031c02f0fb9017e85983aa809317042e180af078d00760248137003a02749d7822880b30314017874f119a04c40c18124803b006400e80aa80930074055801900dd007602c809d057200741e68068803b017c06480d100b212e400e8075009208046ab80631aa60bb415e82c301ca35446a782412bad012603a805f0192034402c801d009243441f98d7a80eb016404e805f09720ae4074406980be032402c809d00ea0f12031c0d11abe355c1658d5280bf018c02f813280c70164045405f80b2027415c8229026e160c06983d12cb220f407592c72f3a017c0dd405980c61dc41f384990bf2007404e83af003e01640de8069019208ec26c833b252e16548b881430bbe278c44e808080d3018c02c81bd0ee20f9c00e851700d2032c06981372f46025c2ca84d90dfd01a6031877107ce0274ba98819103e3cf43e08d59252e5e8c83f813723e20cea02cc0630ee20f9c2fc83af003e12142ed85f30bde12e400e809d0b2614440428321011204dc0d18ff1026a0cec30292810f721eec075823d1d8220ec94b851f2d2a5f54b4481bb060a0dbc03c80590e4e153402a883101da1d0414b88bc80b304240508059088203b40fb80688143162c48e847f1826039204bc16d03e62d1203cc07902de05a4171407986de0c1428f95b502fa03e445e902900f254bc1b88cda8113027400e8fd92f4606ec94b91052f4a0cea042c0630a22126425c80c901a213749d08d7e80ef06f428980c880c70274005810a803b01dc005801d010a018c25c808927420e2a042c137003a018c25c8077011203a413880c90016027404283e1205e1ef440e810b01a213749368d89011f14440de40898b2a17e428b81f90ee218342d885b3075e007c0d581f90b2a05849908207201e520c07d813e80ef022403b408b813a08a2044c09d010a08a42968062810b02741c04075a46208a2031c063037a01d4055801d013a01dc0d1838126aa1f8c072407780de04da031c06300eb0064055406b81120322031c06f013a08a41c081370b02422200ec0750032002c00e8063019201dc024809d07020cec08583ad01560344242808501ca1dc41f3806b02290216430878f0f26446c82d84bf0a8a0e32035c09d0016042c00c80ab090a176c1d680850d4e12840358810810b0874005809d0ec24bac94b4063813a1dc41c0833b00c60f9a03bc075003a027401783e7053e0e04031833a80eb0074037c09d057101ae41d905b00ee3c1cb43817e80c75e8c97586fe803b027400e8063026e0f4406480cd00d60cf466083d680d70f4406480cd013a056c8c496b90f760cfc82d807526ca06f2031c771003b00740fd80c9013a018c005801901d20efc1388d570116025c1bd903106ad018e00e81fb0192027403180cd00de0cf4660806a80df007403183e723121aa43dc406381920f9c04e809707ca0c049c793db0df60ee40de90490b1e23cc1aa401d87ce177404e806307a2030417e809707ca16140aa93ef0722007c39587a5271e048c41e88410df61f7c41d905b22961bac33a806100020d1c17d8f7906be00740724063826e02740d1806301ca1f8c1c04063826a002c2fc83e7013a023c0de8587070e0ebc00f80630cea1a14037886d0e6a1bec38095070dfd01be04e80eb23120e02031c08f04e2145c042810d00020874031800b24ea083400c8517016e21fc92392a101621ad407086e70c2a2de415f4063813a018c0374085814200040848085059d028608687e4811f1a1c046818109020a2a045c3e1026d01de0b9809d249e359203ac09d0b1605fc92792e502460d443c1832480bf02741e6802f0bf2017c1a7806387c20e0202fc01f0106017c1968063005e216c79f8841252e20ec2f383390df6294c1c04063838e069c10883f110b620f407591a90701017e00f805f065a3cfc94b405f810600bc15a8583038e179c062805f0e9e233419c813101f20cb422f83b70f9d017e04180c50b22179c01782b5003e0a8c031805f0df65e3c29f876f045a070c329832a80c721dc81f885b0659017e00f832d0b06071c42d909d107a048c07583b701ca0e6c91481a5255100d601781c302521dba016cf77005a00d434389f8806b010432993f9006a00bc02f40359eee00b4105874d0e960e4a016c20b0ca6497c02093f91eee163c164802d00c627e438b87690ec60a2c01a8fa908fe) (ReplayFast.packedGroup 6 0x9414c9514804b010c02382a30c86070c36d8063199a00bc05e80b50176001401281db046602140848cf10dda017c13884c1050206da021c0470546190c0e1800b02e200bc05e80b50176018c2f4801f000a045c2fb83dd00ae06cc78682a701aa431c03983b301ce010c1588cb512e601a627081c480af011c151864303861b6c0b88063199a00bc05e80b5022e015c0ed81e3039a4fd4b9240578bee00bc05d800b003e00142f4811705464e24246951501aa0c0c25b82b1035e00a429984fb24fa015a023c01d0546190c0e186db001605c401780bb00c617a400f8005022e05dc2fb80690776011c246951501aa0c0c25b82b103ae00a410d4047800a007c00580630c8605c403486db199a045c0f181cd04fe0e5c0234069803a00bc05d81770bee19d437d81b319c60354253802500be0fa41c2854710ee40fcb288ab080c7002c2f4801f000a045c01782a300f6030406f81710386018c01281db010a1f6437682b1017602d405e806901ca03641e7839b015e06a40bb85f700fe027c69940afad8202bcb2684b680f7001408b802f05461b9c03181db0daa17d470c848b02f203a40628175010a02d409f83fb01fe02ec03d80e281ff471c0e540e383720044071407b822e001403186e700f61b52031c0050bd2045c031938880f7001401780bd05461c940bc81f7142201340a4406381d6486a018c1731be1002612681be800b007400480e5000a1bec102839b001606440b484f50cf6151c0f388770c4a00fa004c01d040a00242f48031001605a4255806300f65e5402b407b80c600c401780bd0dca05a40c882a300f640dc077828c80f700bc05a814100f60a32031c01d001200c401780bd00c61b940028763001605a4102806907860a341fd818d0646439a034c01d040a052c02b4063803a0814b53821280af05cc9c3403985de073201bc0d90b220422002c01d040a43b42db85bd022e457c4f38005001217a40188e31088a12ac2304031800a00bc1584005803a002408b802f0eae06c40c88031000a00e401b82210212081437286df039a0e5c75a8eb31d423ae47578eb704121ba42058858806f00740d880390062064426b802f2d5602ec10280e50016007433d8e8b05ee0ccc474895c800b045c01787cf0016007408d820500c6007410282a303621944018882903861c843768171006e046c017821f0df6064400485e9079e13d402b979706ee22f444f80050ae9015e00e936d039a10645584037836200c43728651054620a40e1801d006206442ad855900120a8c873820507f6007401785590ab6439c25280b50c0e04542b0855f0362087c01b838506120ddc8e381b5063500de2af855d0ab6156400e802f023606c410f8de5032605dc1458ce303ae02e411f89051d5900c600e80310b22007c0318168806300c4255978e806317a4004802f01fe02d4255853d00621b9401b4031803a0a8c0a085e9274a08140d894f30e1a147c0178243047e0e14398805d0062127c0ef81d9198900de02b81b101fe00bc15185e9274a53cc05a84ab0a7a050403d8763006e076c36f806880af17a40d880ff05464e94a79802f016a12ac29e814100f6015c14540ff81fe046e01780ba81ff007410280639b3e002c0b98de4801300240c8400d8b8e484483e400980c6002408f8f6f077a06c42e2800d0dbe3d9425580fe80c70024031874f0e9a04c2031c01d001a002437d800b0bd2045c01782a3003e05a427a86e50236149428f964321ae3d9403183b307fe13ec08e80e50cf6079c65882f706d9047600e961d047e0a240b9827b042e31a208dc1690016439c2fb817718cd03fe37885e9022e00bc15187130a7a4e947dc811b1b96051c09d83db01f25452006c0090ab2156c3b1800d023e439a006c0090ec6156c2ac90e7001250ec7b7855f005e0a8c1de83b5036202f427d8f7f29e500262f48117054604a44f390ed063a0c643a68009001a064407f80350aba1b9436f86730462078a006c191003a17a408b83cb040a0a8c09489e7063a0474004801121da16dc18c90d7001600bc07f8035001a1cbc3388575017619ac0e482b103da46ac14884c283db03bcaab8ff3073a07341cb979a839b007419641c9839a0a1c04a40ff8012005c00886e5005e072411080e50176025407f41c9a1da1d344f382a5036101169308044810f021c0e4418b8ae2062c07d41eb849a08ba0f0c08d01be08ba0e9c08d0351072e26a8178839301f401041c78b5e492a0c1c16303050716275803e837f022407d40438bce1dbc38681db01f21a8c021831a837b037406441bb81162be407d41a9804e03920d2c54b05a2545427b86ed0252020a013c1a9004e069436d84c2804f009c0d48eaa804f06941288026835306940d481bb0dca06da0ddc87b034906de69180c883571b8429741a984a24e6c0d241a7803a085a0d2cdd71bca09d46f941a3878201d20d0c01d120905f6045817c825f0644373812f04c904f6272968f2ea60b34170813c82f3122c0bc407780ee3d9a0ccc7010a361cac7839207124e21b4030844f0826146421d80f083135d6c0c4405180a20252070caf90aea0254070418f82de09920c3c4e51be1061632781088307022c2ba418182da03220bfc83d10821f7c41d8d9523c2196a0bec0fb291203c20bcc091099d03be0778348812b)))) (q (q (ReplayFast.packedGroup 6 0x4d461d895103265c2a018c005005e003c016803d009a235a007c02d006203940c8806705da1b94007867b1a5d003e016800f017a00c407281910dca014408340318016020c0188039005900c63b8800f000a12bc05a821d095a033c38b86fb002602f426b802d03221b9400e828d020608fc01084ef01dd00760e6801d03820094b288841109220ec3cc87352b0e040422b85ab00610126024807480b3016403a409b8752026a057c21900e9029e1d48444814b0ea419840a3915601d204fc29d00e90276be88074812f0ea443c4095875220d2049c3a9034100d61d480348113029c03a408785ea01d2042c3a92a6101fe670807480ef48fc03a4073a1a201d2038c75100e901b61d481b880c70c1403a406187520c6a02fc3a903f9015e1f48074800f0ea4003404780e2009a019c7150009003e000805f0066082c01682e90016018426b805702ee05cc0b082d70e92003c0b583cd09ea35ac08080470f2a1fdc200405f8e0a08aa02bc02d05ae028c25787a0805b05a40164053a05201d2027c29900e900b605d802d00830434000402d805a02ec02080c90cbe06aa020c0bb0e920002016c0bb009e0004086804101ca00b4172803c80831624046403781b205b4078402d821a06a200ad1a10041003680880748013194c020803700be002404780368013002400a8057006e00349e080170082014c0058c50801b015c01b812b0012014c08986050ca6010400685f3002a00b47c282c904162ddca8b928900be03ac00c80df037602e49a9405f801622ca02bc2f1006d014e00a801f0012017c01b812b056204147308aa11cf100de00a802d0105002600a8009002a3e1432980411166037c92f80530bbe00547c28653008222cc126802d07ce007c01b808f2be603ec09392610e0601947a38edc80a7014c00a8f850ca60104459824d005a0f9c00f80370e06015c1cb80df00c63ae47a3819a80c705840c5817702dd015e00a802d07ce007c7c28653008222cc1268037041608a49b0916f00ea0e048d58f471186015c06f828a80af08fc12081f701f205741b280a680a700547c28653008200dc459824d0e6e00b41f3801f00ae1c0c0ca8f471bd500b6002802c802b018c029925f002a050c10e80e50e7e2a3c093860b039a0e8400c8065026e03346788d7680c7014c036401580a6087400a80e5014a018c0b994a300cb0064032804b09ba02aa032c10b09ba0d72031c053005a020c92f806502550056029802d01060b243298041043a014c92f802d1166005403a80e5014a01dc0aa81cd114e437c0404015843a0394013821d01ca01cc0ff8063002a0f3400c81cd00fb229c04080ab21e2054c6c8406380e607fc1388097043a0e0c07280a52a72069c7208e7b00c60974049407382aa020a036c02d0105014e005802380460a4410e81a8809b0874011803f80f60392011c20b004600fc03e804d027213ea026c20b004600fc03e80a102da03b4005821d056e13ec3298041006e0e0c164815f01c21b9c3348653008200dc1c182c904160b445498083035e43b40388ff32da100fe03f86530082042487186fb043a002c01180bb01ca194c020867b0b0e00dc1c182c9012a2be402680530e4e1cd443a88771eb640fc8869651132600fa011c00b0ca6010401b820b00da0424039802309f501b603680410ca600dc1c182c90416064404286db01f615c404580bb1526067405c8176810b01b410e8041032e01fc1c186530592082c097829505620f3c0d2846680db01043298037041602ec043810900da04bc14a82d080db01040c882b10ca600dc036820b0db61a6c04281bf026204a427b4087828606540cd816102ed02162e2804100fe194c01b806d07060b24105869b0eb254643aa8ae721c61bcc084818309f501fe2f085e9010501b603f888300da02d43298041006e082c0108163033a021c85a810880db002c05d806d07060b240bb81b3152501fe05d821d01ca002c03dc173004d01ce0208653006e058c794406d8e9e02ca00ec01d00d9018e00e823680bf00746cf4057803a0e12023c01d07d500d600e83ba8063007453f4029803a2ab2012c01d15610036096858d021100260058083000b00140068da10016007c2f48117005e02ec05a8025052a1b9c3368029096e03ac41480cf1f0a00c4004814b02e65b52018c09d029100a600680051b4200940448295022e071c2538829012e03d2012c005001a045c01780bd0176184400585e9054601a4012882902e20be401883cf0b2200a437386810cce199447b8c7701c900a6334866b005215d2012c00b005e02ec03480bd016a00343088005022e0a8c4f390ed047200947c286810dce19a401a8543006e00c201ac01d077633c42a8831b1b1100964f3800d0c3a092400f400d800a17a408b82a3001a04a44f390ed006a1d3411c865303c50036031800b003e001408b802f0176003437380250da201a40e683971d61010e0bb8df0805300742fb8cf10aa23122012c117000a0034373802f017a018c15181db030a386436a400d803a0a8c32181c30db605c4031802f017a02d405d801f000a045c0238043042e009418d800d03b608cc0f18cf10aa24fd41c28d74801b00742f4831b005e085c05a801f000a045c2469515096e0ac4014821b024a0032012c2a30c86070c36d8117005e) (q (ReplayFast.packedGroup 5 0x160c03980cb01ba00140558cd507310026003800f0bf207fc004810500e50026002800f0b060e6403c80810b9a006c1ea85ff05ce0bac072808d02fe037c004818e8023001409b81cf0731003e01281cd024e055409b87710032001404083a302a602ac1cc83e7034e0df482b807d01a6039404c81e0801700141cc807903823fac0968198800f0104002800b006a073400380250b060e642e685ff10921fec78890f101ed001e00581cd003a1b9436d86e10056001c0118024800f043401a800b000e0534030801101ca19dc007801e804700141cc8583006a17342ff80ab010220f442483a322361fec09e90f1004500ae0908491020a1342011c0df01c9002e00581cc802343fc0fa8d088017055409388a72ad60202003c01d000e1b9436d86671f12039401581cd05d60e8474080aa800f00743708005003a09fc14080df012e09440158667048a048408880b70162021431186a1116600b4008805d047e016c18f809b078600c4003876b05b9001e0908623063e0f0c04d8093003a008c12286a10d160214058800b029a01b40038033133e33a46148ce5190a1d5c3554033814e312c0e6400b822207fc0058e5b0bee34cc2e381d71d7e3af412f8eba806317cc09381550c0a182472d806d1ea500b613f80970cce0834127802102ae00c43b88605005a1c72018c27f041a00840ab80df0cce093c04181cd0ed600b400f8397004a3ac426f80aa805b14941c183070b8e04640a2402b841a00740b28105016e1b8436d84d1144a1244008812104fe44da011c6d70149007608680c302220024086827880270b340cf400f839a00141cb8399004a1b2409b400baafe0cec1c88380800b002c041802f001e045c05a8005017a17a4009802d003a0bb4072821d019e1c3c019803d0dce029401c401d806200bc00781170016001405e83830bd2004c016802b00460874438803f017e12dc11c8f1f20f60f3c0d681c707be1beca7686630cce0a541bc8069003900ae018802f001e045c00580b50bd2004c002802d019e1b6c37d87170ec60d64015812107be0a54034804300ee0072015c00b005a00bc0078117000a02f401880b50bd2033c01e80e500f61d8c01981b10706186c246804f199a02b401a80d90142011c39b81770056075c0ee8a93117203cc1368c7a808f51a402f90fe807b00cc0028717022e17a4009800f0d02037c1ef8109243500c6017800f022e02d400285e900261b9c018821d019e02943878033007302bc49d4031801600b4007811701ca01ec37380050062011c01c80a5020601dc6614039801600141c181170bd200bc007802310e202fc25b8f1f01aa) (ReplayFast.packedGroup 4 0x4dc6f884e5001e059c040400f800a036c06b809102da036401b80fb007600541b44009800e00340b281870012001c0e9400d8156073400884850b9a136c00381cd0026006c065800f02de079441f880f09421a9c2a58f2f1082416c0878081003a003403f807902a20e247e9845722a5007600381cd004e03945ee8035000202dc05881e907ba00841c7823f0cee0acc00f401b89b6001c00d80228027136c2e680130196006c0b786010036136c2e6883d107e446c4078bc51e5e10ec20980368027136c24285cd000e00ac0f2801b087a20f441f911b101e12f400e8f2f0826043c3728012803b160400e402b800e05bc0c0402382de37c200ec1e51082201c41f880f107a446c27285cd090a006c8d684a101961b3c35380c922761b9a00dc2d52ea5003e26d8df08013001c0b281bc800f07340028009029a003c2c18007002201bc0558399026e17344cb85ff00f220fc42088491e7a20ec3fd963101ca01ac099802f00b200a4043801f072e1c1ca6195dd29ba16ac091867501b2104c0224009800a0e6400785f903fe006c101800903ca20f488d801d027a020200ec00f0012079442487fb003601e41ea85a90156003c2fc81e51082416c41d883d0fbe13940ff85ed02ca037404084511b2a0b14623401b8012001c00785f903fe))) (q (q (ReplayFast.packedGroup 3 0x15c039812300c6068c0e8809d0aaa05f40a74009800a001c00783a3072e0e8400f80e500220e6404084e92cea20fc424880f1e7a40243fd800d043a00240ac802902865dcc0514011800e0044b3a88490ff6001c3f58078802300141cc400f800e0bbc00280070732442cb3a400d805e578c1f3400981be07aa003c009004a001400680070ee20f9c0ad8f67005200640558399287213640d480df031e04ac061400d800a00240038399004a056c3b880191ece0f9c055802909b206a4003816f011a0322004c0050732001c0068165001203240138df101ca13940464009801a059400485cd039a001c065817b00de) (ReplayFast.packedGroup 2 0x7bc30280810016062403c8d7f287200040f781dd03aa003404a8ec6801b001428f812d0be601242e38071001a039c00b80a900a64eec905809e801b147c02a808b0e5e03c40638088801700140038065011e37c40f78081074604b400c80ab0bde012c3b883e70bb20bbc01487012286002c84c94b5003e)) (q (ReplayFast.packedGroup 1 0x409b8cf10006182c6b74001800a001c00c80ab01a2019402582ef000249b440f879901f900060028007003202ac068877100ca0bbc047812d1be2) (ReplayFast.packedGroup 0 0x7340048025000a006400382ef0ee201941f380ab01a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39719 : (runProg 6 (evenMask 217) (s39719,get4 s39719 0) p39719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h70 h78 h87 h88 h92 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s39719 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z827 u78 78),Z4989,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5816 u63 63) u127 127),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7383 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z178,Z3874,Z178,Z178⟩,⟨Z1025,(R Z5133 u78 78),Z1025,Z1025⟩,⟨Z1889,(R (R Z6314 u30 30) u94 94),Z1889,Z1889⟩,⟨(R u120 Z2661 120),(R (R Z7649 u88 88) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4464,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1276,(R (R Z5326 u63 63) u127 127),Z1276,Z1276⟩,⟨Z2084,Z6779,Z2084,Z2084⟩,(R u60 Z2958 60)⟩,⟨⟨Z589,Z4790,Z589,Z589⟩,⟨Z1415,(R (R Z5616 u63 63) u127 127),Z1415,Z1415⟩,⟨(R u43 Z2247 43),(R (R Z7140 u30 30) u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,Z5023,Z922,Z922⟩,⟨Z1768,(R Z5982 u88 88),Z1768,Z1768⟩,⟨(R u113 Z2514 113),(R Z7447 u92 92),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4060,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1091 u87 87),(R Z5166 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z1967 u6 6),(R (R Z6416 u30 30) u94 94),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u113 Z2725 113),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z455,Z4568,Z455,Z455⟩,⟨Z1307,Z5371,Z1307,Z1307⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6810,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2996 u124 124)⟩,⟨⟨Z618,(R (R Z4858 u63 63) u127 127),Z618,Z618⟩,⟨(R u60 Z1431 60),(R (R Z5652 u63 63) u127 127),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z7225,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3760,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z971,(R Z5063 u78 78),Z971,Z971⟩,⟨(R u107 Z1818 107),(R (R Z6134 u30 30) u94 94),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),(R Z7523 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),(R Z4138 u78 78),(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z5221 u63 63) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2020,(R (R (R Z6534 u30 30) u92 92) u94 94),Z2020,Z2020⟩,⟨(R u120 Z2774 120),(R Z7756 u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z500,(R (R Z4672 u63 63) u127 127),Z500,Z500⟩,⟨Z1353,Z5403,Z1353,Z1353⟩,⟨Z2205,(R (R Z6853 u30 30) u94 94),Z2205,Z2205⟩,Z3105⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),(R Z4908 u78 78),(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R Z1513 u94 94),Z5685,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z7308 u16 16) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3467⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨Z997,(R Z5089 u78 78),Z997,Z997⟩,⟨Z1862,(R (R Z6253 u16 16) u92 92),Z1862,Z1862⟩,⟨(R u113 Z2602 113),(R (R (R Z7588 u30 30) u92 92) u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z344,(R (R Z4251 u63 63) u127 127),Z344,Z344⟩,⟨(R u23 Z1168 23),(R (R Z5267 u63 63) u127 127),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2056,Z6608,Z2056,Z2056⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z7788 u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R u107 Z545 107),Z4749,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1385,(R (R Z5502 u63 63) u127 127),Z1385,Z1385⟩,⟨(R u107 Z2230 107),(R (R Z7073 u30 30) u94 94),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z772,Z4939,Z772,Z772⟩,⟨(R u23 Z1589 23),(R (R Z5752 u63 63) u127 127),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2357 109),(R (R Z7340 u16 16) u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4996,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R Z5831 u63 63) u127 127),(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,⟨(R u128 Z2480 128),(R (R Z7402 u30 30) u94 94),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z184,Z3879,Z184,Z184⟩,⟨(R Z1038 u88 88),(R Z5139 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1905 45),Z6328,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R Z2678 u124 124),(R (R (R Z7654 u30 30) u88 88) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z384,(R (R Z4468 u63 63) u127 127),Z384,Z384⟩,⟨Z1284,Z5344,Z1284,Z1284⟩,⟨Z2088,Z6785,Z2088,Z2088⟩,Z2965⟩,⟨⟨Z593,(R (R Z4812 u63 63) u127 127),Z593,Z593⟩,⟨Z1419,(R (R Z5624 u63 63) u127 127),Z1419,Z1419⟩,⟨(R u43 Z2251 43),Z7146,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3712,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R (R Z5035 u63 63) u127 127),Z927,Z927⟩,⟨Z1772,Z5998,Z1772,Z1772⟩,⟨(R u113 Z2518 113),(R (R Z7454 u30 30) u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4076,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1096,(R Z5178 u78 78),Z1096,Z1096⟩,⟨(R u70 Z1979 70),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2754,(R (R Z7701 u30 30) u94 94),Z2754,Z2754⟩⟩,⟨⟨Z470,(R (R Z4585 u63 63) u127 127),Z470,Z470⟩,⟨Z1315,Z5376,Z1315,Z1315⟩,⟨Z2175,(R Z6821 u88 88),Z2175,Z2175⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u45 Z631 45),Z4874,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1466,Z5657,Z1466,Z1466⟩,⟨(R u45 Z2312 45),(R Z7255 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3764,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z984 u87 87),(R Z5067 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1830 107),Z6148,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),(R (R Z7532 u30 30) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),(R Z4166 u78 78),(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u23 Z1156 23),Z5241,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2035,(R Z6552 u92 92),Z2035,Z2035⟩,⟨Z2779,(R (R Z7771 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4692 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1357 u92 92),(R (R Z5417 u63 63) u127 127),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2214 43),Z6860,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3125 45)⟩,⟨⟨(R Z746 u16 16),(R Z4914 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1517 u94 94),Z5696,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨Z2329,(R Z7314 u16 16),Z2329,Z2329⟩,Z3496⟩⟩,⟨⟨⟨Z161,Z3848,Z161,Z161⟩,⟨Z1001,(R Z5116 u78 78),Z1001,Z1001⟩,⟨Z1867,(R Z6262 u16 16),Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R (R Z7599 u30 30) u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z350 u87 87),Z4276,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1204 23),Z5272,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2064,Z6618,Z2064,Z2064⟩,⟨(R u49 Z2902 49),Z7797,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4757 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1399,Z5592,Z1399,Z1399⟩,⟨(R u107 Z2235 107),(R (R Z7108 u88 88) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u128 Z3195 128)⟩,⟨⟨Z776,Z4944,Z776,Z776⟩,⟨Z1610,Z5762,Z1610,Z1610⟩,⟨(R u109 Z2363 109),(R (R Z7357 u16 16) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5003,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5852 u63 63) u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z7414 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z188,Z3988,Z188,Z188⟩,⟨(R u23 Z1044 23),(R Z5150 u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨(R u109 Z1930 109),(R Z6356 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2700 49),(R (R (R Z7658 u30 30) u88 88) u94 94),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u70 Z394 70),Z4492,(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1292,Z5352,Z1292,Z1292⟩,⟨(R u120 Z2092 120),(R Z6796 u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2982⟩,⟨⟨Z606,(R (R Z4837 u63 63) u127 127),Z606,Z606⟩,⟨(R u60 Z1423 60),(R (R Z5631 u63 63) u127 127),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2272 107),(R (R Z7176 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3719,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z933,(R (R Z5046 u63 63) u127 127),Z933,Z933⟩,⟨Z1778,Z6016,Z1778,Z1778⟩,⟨(R u49 Z2524 49),(R (R Z7459 u30 30) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u70 Z276 70),Z4116,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u70 Z1127 70),(R (R (R Z5186 u63 63) u78 78) u127 127),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R u70 Z1987 70),(R Z6474 u88 88),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2762 120),(R (R (R Z7735 u30 30) u92 92) u94 94),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z477,Z4592,Z477,Z477⟩,⟨Z1322,Z5382,Z1322,Z1322⟩,⟨Z2193,(R Z6826 u88 88),Z2193,Z2193⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R u109 Z659 109),Z4887,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1491 u30 30),Z5664,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u109 Z2316 109),(R (R Z7263 u30 30) u94 94),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3773,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z989,(R Z5075 u78 78),Z989,Z989⟩,⟨Z1847,Z6220,Z1847,Z1847⟩,⟨(R u113 Z2557 113),(R (R Z7536 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R Z4186 u63 63) u78 78) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1160 23),Z5252,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2046,(R (R Z6578 u30 30) u94 94),Z2046,Z2046⟩,⟨(R u120 Z2816 120),(R (R Z7777 u30 30) u94 94),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z512,(R (R Z4707 u63 63) u127 127),Z512,Z512⟩,⟨Z1361,(R (R Z5442 u63 63) u127 127),Z1361,Z1361⟩,⟨(R u43 Z2222 43),(R Z7055 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u109 Z3150 109)⟩,⟨⟨Z750,Z4921,Z750,Z750⟩,⟨(R u23 Z1574 23),(R (R Z5707 u63 63) u127 127),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u45 Z2333 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3546⟩⟩,⟨⟨⟨Z166,Z3860,Z166,Z166⟩,⟨Z1005,(R Z5121 u78 78),Z1005,Z1005⟩,⟨Z1877,(R Z6270 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2617 113),(R (R Z7603 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z359,Z4295,Z359,Z359⟩,⟨Z1212,(R (R Z5284 u63 63) u127 127),Z1212,Z1212⟩,⟨Z2076,Z6696,Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z7815,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z559,(R (R (R Z4767 u63 63) u78 78) u127 127),Z559,Z559⟩,⟨Z1404,Z5598,Z1404,Z1404⟩,⟨(R u107 Z2239 107),(R Z7116 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨(R (R Z1622 u87 87) u127 127),Z5774,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z906,Z5015,Z906,Z906⟩,⟨Z1749,(R (R Z5868 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u113 Z2510 113),(R Z7428 u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z192,Z4044,Z192,Z192⟩,⟨Z1077,(R (R (R Z5156 u63 63) u78 78) u127 127),Z1077,Z1077⟩,⟨Z1943,Z6370,Z1943,Z1943⟩,⟨(R u113 Z2714 113),(R Z7667 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4550 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,Z5361,Z1302,Z1302⟩,⟨Z2097,Z6803,Z2097,Z2097⟩,Z2992⟩,⟨⟨(R Z614 u92 92),Z4844,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1427,Z5641,Z1427,Z1427⟩,⟨(R Z2294 u124 124),(R (R Z7193 u30 30) u94 94),(R Z2294 u124 124),(R Z2294 u124 124)⟩,Z3399⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3739,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u23 Z953 23),(R Z5058 u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨Z1782,Z6116,Z1782,Z1782⟩,⟨(R u49 Z2528 49),(R Z7504 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4120 u63 63) u127 127),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5206,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1996,(R Z6486 u88 88),Z1996,Z1996⟩,⟨Z2770,(R (R (R Z7739 u30 30) u92 92) u94 94),Z2770,Z2770⟩⟩,⟨⟨Z488,(R (R Z4645 u63 63) u127 127),Z488,Z488⟩,⟨(R Z1333 u30 30),Z5390,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2201,(R (R Z6849 u30 30) u94 94),Z2201,Z2201⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z665 u78 78),(R (R Z4897 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,(R (R Z5671 u63 63) u127 127),Z1506,Z1506⟩,⟨(R u109 Z2321 109),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z993,(R Z5081 u78 78),Z993,Z993⟩,⟨Z1856,(R Z6244 u16 16),Z1856,Z1856⟩,⟨(R u49 Z2576 49),(R Z7575 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z331,Z4232,Z331,Z331⟩,⟨(R u23 Z1164 23),Z5258,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2050,(R (R Z6588 u30 30) u94 94),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2868 120) 128),(R (R Z7783 u30 30) u94 94),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4733 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1381,(R (R Z5472 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u107 Z2226 107),(R Z7061 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z755,Z4926,Z755,Z755⟩,⟨(R u23 Z1580 23),(R (R Z5731 u63 63) u127 127),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2337 45),(R (R Z7336 u16 16) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3561⟩⟩,⟨⟨⟨Z174,Z3864,Z174,Z174⟩,⟨Z1009,(R Z5127 u78 78),Z1009,Z1009⟩,⟨Z1885,Z6300,Z1885,Z1885⟩,⟨(R u60 Z2642 60),(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),(R (R Z4368 u63 63) u127 127),(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1227 u56 56),(R (R Z5302 u63 63) u127 127),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2080,(R (R Z6767 u16 16) u88 88),Z2080,Z2080⟩,Z2942⟩,⟨⟨Z579,Z4779,Z579,Z579⟩,⟨(R Z1410 u92 92),Z5609,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2243 43),(R Z7132 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3323⟩,⟨⟨Z821,Z4981,Z821,Z821⟩,⟨Z1630,(R (R Z5788 u63 63) u127 127),Z1630,Z1630⟩,⟨Z2435,(R (R (R Z7368 u16 16) u30 30) u94 94),Z2435,Z2435⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z829 u78 78),(R (R Z4990 u63 63) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5821,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7386 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z179,Z3875,Z179,Z179⟩,⟨Z1031,(R Z5136 u78 78),Z1031,Z1031⟩,⟨Z1890,(R (R Z6316 u30 30) u94 94),Z1890,Z1890⟩,⟨(R u120 Z2666 120),(R (R Z7650 u88 88) u92 92),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u70 Z380 70),(R (R Z4465 u63 63) u127 127),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1279,Z5340,Z1279,Z1279⟩,⟨(R u120 Z2085 120),(R Z6781 u88 88),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z590 u16 16),Z4792,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1416,Z5619,Z1416,Z1416⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z7141 u30 30) u94 94),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z923,Z5024,Z923,Z923⟩,⟨Z1769,(R Z5984 u88 88),Z1769,Z1769⟩,⟨(R u113 Z2515 113),(R Z7448 u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4064,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1093,(R (R (R Z5171 u63 63) u78 78) u127 127),Z1093,Z1093⟩,⟨(R Z1968 u6 6),Z6440,(R Z1968 u6 6),(R Z1968 u6 6)⟩,⟨(R u113 Z2726 113),(R Z7691 u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z459,Z4570,Z459,Z459⟩,⟨Z1309,(R (R Z5372 u63 63) u127 127),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6815,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2997⟩,⟨⟨(R u45 Z622 45),Z4859,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u60 Z1432 60),Z5653,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2309 45),(R (R (R Z7229 u30 30) u88 88) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3434⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z972,(R Z5064 u78 78),Z972,Z972⟩,⟨(R u107 Z1819 107),(R (R Z6136 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),(R Z7525 u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 Z296 70),(R Z4142 u78 78),(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u23 Z1153 23),Z5235,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2021,(R (R (R Z6536 u30 30) u92 92) u94 94),Z2021,Z2021⟩,⟨(R u120 Z2775 120),(R Z7757 u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z501,Z4676,Z501,Z501⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z5407 u63 63) u127 127),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨Z2206,Z6856,Z2206,Z2206⟩,(R u45 Z3111 45)⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R Z4911 u78 78),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R Z1514 u94 94),(R (R Z5686 u63 63) u127 127),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z7310 u16 16) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3489⟩⟩,⟨⟨⟨Z158,Z3830,Z158,Z158⟩,⟨Z998,(R Z5091 u78 78),Z998,Z998⟩,⟨Z1863,(R (R Z6256 u16 16) u92 92),Z1863,Z1863⟩,⟨(R u113 Z2603 113),(R Z7595 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z347 u87 87),(R (R Z4252 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),Z5269,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z2058,Z6612,Z2058,Z2058⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7791 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4750 u63 63) u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1386,(R (R Z5508 u63 63) u127 127),Z1386,Z1386⟩,⟨(R u107 Z2232 107),(R (R Z7086 u30 30) u94 94),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u128 Z3185 128)⟩,⟨⟨Z773,Z4940,Z773,Z773⟩,⟨Z1599,Z5754,Z1599,Z1599⟩,⟨(R u109 Z2358 109),(R (R (R Z7344 u16 16) u30 30) u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3660,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4997,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5837 u63 63) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u128 Z2481 128),Z7403,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z185,Z3881,Z185,Z185⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5141 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u109 Z1918 109),Z6332,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z388,Z4474,Z388,Z388⟩,⟨Z1286,Z5347,Z1286,Z1286⟩,⟨(R u120 Z2089 120),Z6788,(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2971⟩,⟨⟨Z596,Z4826,Z596,Z596⟩,⟨(R u60 Z1420 60),Z5626,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z7150,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3713,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z930,(R (R Z5041 u63 63) u127 127),Z930,Z930⟩,⟨Z1774,Z6000,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R (R Z7455 u30 30) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4084,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1099,(R Z5181 u78 78),Z1099,Z1099⟩,⟨(R u70 Z1982 70),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2756 u56 56),(R (R Z7703 u30 30) u94 94),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z471,(R (R Z4586 u63 63) u127 127),Z471,Z471⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨Z2176,(R Z6822 u88 88),Z2176,Z2176⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u45 Z633 45),(R (R Z4875 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,Z5661,Z1477,Z1477⟩,⟨(R u109 Z2313 109),(R (R Z7257 u30 30) u94 94),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u87 87),(R Z5068 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1833,Z6160,Z1833,Z1833⟩,⟨(R u113 Z2554 113),(R (R Z7533 u30 30) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,(R Z4168 u78 78),Z300,Z300⟩,⟨(R u23 Z1157 23),Z5245,(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2041,(R (R Z6572 u30 30) u94 94),Z2041,Z2041⟩,⟨Z2780,(R (R Z7772 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨(R Z508 u78 78),Z4704,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1358 u94 94),Z5434,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u43 Z2216 43),Z6861,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z747 u16 16),(R Z4915 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R (R Z5697 u63 63) u127 127),Z1518,Z1518⟩,⟨(R u45 Z2330 45),(R Z7315 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3498⟩⟩,⟨⟨⟨Z162,Z3854,Z162,Z162⟩,⟨Z1002,(R Z5117 u78 78),Z1002,Z1002⟩,⟨Z1870,(R Z6264 u16 16),Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R (R Z7600 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z351 u87 87),Z4280,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1206 23),Z5275,(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2067,Z6620,Z2067,Z2067⟩,⟨Z2916,Z7798,Z2916,Z2916⟩⟩,⟨⟨(R u107 Z556 107),(R Z4758 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1400,Z5593,Z1400,Z1400⟩,⟨(R u107 Z2236 107),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u128 Z3196 128)⟩,⟨⟨Z808,Z4947,Z808,Z808⟩,⟨(R Z1619 u87 87),(R (R Z5767 u63 63) u127 127),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2381 u78 78),(R (R Z7360 u16 16) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z894,Z5010,Z894,Z894⟩,⟨Z1731,Z5855,Z1731,Z1731⟩,⟨(R u113 Z2507 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z189,Z4004,Z189,Z189⟩,⟨(R u23 Z1056 23),(R Z5151 u78 78),(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1931 109),(R Z6364 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2708 113),(R Z7661 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z404 u88 88),Z4508,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1293,Z5353,Z1293,Z1293⟩,⟨Z2093,(R (R Z6797 u30 30) u94 94),Z2093,Z2093⟩,Z2989⟩,⟨⟨Z609,Z4838,Z609,Z609⟩,⟨Z1424,Z5636,Z1424,Z1424⟩,⟨(R u107 Z2273 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3722,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z934,(R (R Z5050 u63 63) u127 127),Z934,Z934⟩,⟨Z1779,(R Z6106 u16 16),Z1779,Z1779⟩,⟨(R u49 Z2525 49),(R (R Z7492 u30 30) u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4117 u63 63) u127 127),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1128,(R (R (R Z5192 u63 63) u78 78) u127 127),Z1128,Z1128⟩,⟨(R u70 Z1988 70),(R Z6476 u88 88),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R u120 Z2763 120),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z478,Z4596,Z478,Z478⟩,⟨Z1323,Z5383,Z1323,Z1323⟩,⟨Z2195,(R (R (R Z6839 u30 30) u92 92) u94 94),Z2195,Z2195⟩,(R u60 Z3067 60)⟩,⟨⟨(R u109 Z660 109),(R (R Z4888 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1503,Z5665,Z1503,Z1503⟩,⟨(R u109 Z2317 109),(R Z7293 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z990,(R Z5077 u78 78),Z990,Z990⟩,⟨Z1849,(R Z6236 u16 16),Z1849,Z1849⟩,⟨(R u113 Z2558 113),Z7540,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4188 u63 63) u78 78) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1161 23),Z5253,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2047,(R (R Z6580 u30 30) u94 94),Z2047,Z2047⟩,⟨(R u120 Z2819 120),(R (R Z7778 u30 30) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4708 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1362,Z5448,Z1362,Z1362⟩,⟨(R u43 Z2223 43),(R (R Z7056 u16 16) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u109 Z3151 109)⟩,⟨⟨Z751,Z4922,Z751,Z751⟩,⟨Z1575,Z5712,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R Z7329 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3547⟩⟩,⟨⟨⟨Z167,Z3861,Z167,Z167⟩,⟨Z1006,(R Z5122 u78 78),Z1006,Z1006⟩,⟨Z1878,(R Z6278 u16 16),Z1878,Z1878⟩,⟨Z2626,Z7610,Z2626,Z2626⟩⟩,⟨⟨Z360,(R (R Z4312 u63 63) u127 127),Z360,Z360⟩,⟨Z1213,(R (R Z5291 u63 63) u127 127),Z1213,Z1213⟩,⟨Z2077,(R Z6732 u16 16),Z2077,Z2077⟩,(R u113 Z2930 113)⟩,⟨⟨Z565,Z4771,Z565,Z565⟩,⟨(R Z1407 u92 92),Z5600,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2240 107),(R (R (R Z7128 u30 30) u92 92) u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z812,Z4957,Z812,Z812⟩,⟨(R (R Z1623 u87 87) u127 127),Z5777,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,Z5016,Z907,Z907⟩,⟨Z1754,Z5972,Z1754,Z1754⟩,⟨(R u113 Z2511 113),(R Z7429 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z193,(R (R Z4046 u63 63) u127 127),Z193,Z193⟩,⟨Z1088,(R Z5160 u78 78),Z1088,Z1088⟩,⟨Z1955,Z6372,Z1955,Z1955⟩,⟨(R u113 Z2718 113),(R Z7668 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4552 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1304,(R (R Z5362 u63 63) u127 127),Z1304,Z1304⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2993 u124 124)⟩,⟨⟨(R Z615 u92 92),Z4847,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u60 Z1428 60),(R (R Z5642 u63 63) u127 127),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),Z7216,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3756,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u23 Z954 23),(R Z5060 u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1784,Z6120,Z1784,Z1784⟩,⟨(R u49 Z2529 49),(R Z7506 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u70 Z289 70),(R Z4124 u78 78),(R u70 Z289 70),(R u70 Z289 70)⟩,⟨(R u23 Z1149 23),(R (R Z5207 u63 63) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2006,(R (R Z6498 u30 30) u94 94),Z2006,Z2006⟩,⟨(R u120 Z2771 120),(R Z7741 u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z489,(R (R Z4646 u63 63) u127 127),Z489,Z489⟩,⟨Z1341,(R (R Z5396 u63 63) u127 127),Z1341,Z1341⟩,⟨Z2202,(R (R Z6850 u30 30) u94 94),Z2202,Z2202⟩,(R u60 Z3076 60)⟩,⟨⟨(R (R (R Z692 u6 6) u16 16) u30 30),(R (R Z4903 u63 63) u127 127),(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨Z1507,Z5678,Z1507,Z1507⟩,⟨(R u109 Z2322 109),(R Z7301 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z994,(R Z5083 u78 78),Z994,Z994⟩,⟨Z1858,(R (R Z6246 u16 16) u88 88),Z1858,Z1858⟩,⟨(R u49 Z2578 49),(R Z7576 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z333,Z4248,Z333,Z333⟩,⟨(R u23 Z1165 23),Z5259,(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2051,(R (R Z6592 u30 30) u94 94),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2871 120) 128),(R (R Z7784 u30 30) u94 94),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4739,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1382,(R (R Z5487 u63 63) u127 127),Z1382,Z1382⟩,⟨(R u107 Z2227 107),(R Z7062 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z756,Z4927,Z756,Z756⟩,⟨(R u23 Z1583 23),(R (R Z5737 u63 63) u127 127),(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 Z2338 45),(R (R Z7337 u16 16) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3569⟩⟩,⟨⟨⟨Z175,Z3866,Z175,Z175⟩,⟨Z1014,(R Z5128 u78 78),Z1014,Z1014⟩,⟨Z1886,(R Z6302 u88 88),Z1886,Z1886⟩,⟨(R u60 Z2648 60),(R (R Z7644 u88 88) u92 92),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4422,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨Z1254,Z5305,Z1254,Z1254⟩,⟨(R u120 Z2081 120),(R (R Z6769 u16 16) u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,Z2946⟩,⟨⟨(R Z586 u16 16),Z4782,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1411 u92 92),Z5611,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2244 43),(R (R Z7137 u30 30) u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3324⟩,⟨⟨(R Z824 u78 78),Z4982,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5795 u63 63) u127 127),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R Z2456 u64 64),(R Z7372 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3653,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4992,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5822 u63 63) u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u128 Z2477 128),(R Z7399 u88 88),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z181,Z3876,Z181,Z181⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5137 u63 63) u78 78) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z6318,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2667 120),(R (R (R Z7652 u30 30) u88 88) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u70 Z381 70),(R (R Z4466 u63 63) u127 127),(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1281,Z5342,Z1281,Z1281⟩,⟨Z2086,(R Z6783 u92 92),Z2086,Z2086⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z591 u16 16),Z4794,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1417 60),Z5620,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2249 43),(R (R Z7142 u30 30) u94 94),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z924,Z5027,Z924,Z924⟩,⟨Z1770,(R Z5992 u92 92),Z1770,Z1770⟩,⟨(R u113 Z2516 113),(R Z7451 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4070,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1094 u87 87),(R Z5173 u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u70 Z1973 70),(R (R Z6454 u88 88) u92 92),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2731,(R (R Z7697 u30 30) u94 94),Z2731,Z2731⟩⟩,⟨⟨Z460,Z4572,Z460,Z460⟩,⟨Z1310,Z5373,Z1310,Z1310⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6819 u88 88) u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u45 Z627 45),Z4861,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u60 Z1433 60),Z5654,(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2310 45),(R (R Z7239 u30 30) u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3436⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z982,(R Z5065 u78 78),Z982,Z982⟩,⟨(R u107 Z1827 107),Z6140,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R Z7526 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),(R Z4144 u78 78),(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R u23 Z1154 23),Z5238,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2022,(R Z6540 u92 92),Z2022,Z2022⟩,⟨(R u120 Z2776 120),(R Z7761 u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z505,Z4688,Z505,Z505⟩,⟨(R (R Z1355 u92 92) u94 94),Z5410,(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u43 Z2212 43),Z6857,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u45 Z3113 45)⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u30 30),(R Z4912 u78 78),(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,⟨(R Z1515 u94 94),Z5687,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2327 109),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3491⟩⟩,⟨⟨⟨Z159,Z3835,Z159,Z159⟩,⟨Z999,(R (R (R Z5101 u63 63) u78 78) u127 127),Z999,Z999⟩,⟨Z1864,(R (R (R Z6258 u16 16) u30 30) u94 94),Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R (R Z7597 u30 30) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z348,Z4262,Z348,Z348⟩,⟨(R u23 Z1202 23),Z5270,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2060,Z6614,Z2060,Z2060⟩,⟨(R u128 (R u120 Z2883 120) 128),(R (R Z7792 u30 30) u94 94),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4752 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1397,Z5587,Z1397,Z1397⟩,⟨(R u107 Z2233 107),Z7089,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u128 Z3186 128)⟩,⟨⟨Z774,Z4942,Z774,Z774⟩,⟨Z1601,Z5756,Z1601,Z1601⟩,⟨(R u109 Z2360 109),(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5000,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5842 u63 63) u127 127),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2483,Z7405,Z2483,Z2483⟩⟩,⟨⟨Z186,Z3976,Z186,Z186⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5147 u63 63) u78 78) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u109 Z1924 109),Z6340,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R (R (R Z7656 u30 30) u88 88) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u70 Z390 70),Z4476,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1287,Z5350,Z1287,Z1287⟩,⟨Z2090,Z6793,Z2090,Z2090⟩,Z2978⟩,⟨⟨Z602,Z4833,Z602,Z602⟩,⟨Z1421,Z5627,Z1421,Z1421⟩,⟨(R u107 Z2269 107),Z7160,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3715,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z931,Z5042,Z931,Z931⟩,⟨Z1775,Z6004,Z1775,Z1775⟩,⟨(R u113 Z2521 113),(R (R Z7456 u30 30) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4092,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R (R (R Z5182 u63 63) u78 78) u127 127),Z1102,Z1102⟩,⟨(R u70 Z1984 70),(R Z6462 u88 88),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2757 u56 56),(R (R (R Z7733 u30 30) u92 92) u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z472,(R (R Z4587 u63 63) u127 127),Z472,Z472⟩,⟨Z1317,Z5380,Z1317,Z1317⟩,⟨Z2177,(R Z6823 u88 88),Z2177,Z2177⟩,(R u107 Z3041 107)⟩,⟨⟨(R u45 Z634 45),Z4881,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R (R Z5662 u63 63) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2314 109),(R (R Z7259 u30 30) u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3767,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R Z5071 u78 78),Z986,Z986⟩,⟨Z1837,(R (R Z6198 u30 30) u94 94),Z1837,Z1837⟩,⟨(R u113 Z2555 113),(R (R Z7534 u30 30) u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u23 Z308 23),(R Z4172 u78 78),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1158 23),(R (R Z5246 u63 63) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2043,(R (R Z6574 u30 30) u94 94),Z2043,Z2043⟩,⟨Z2785,(R (R Z7774 u30 30) u94 94),Z2785,Z2785⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4705 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1359 u92 92) u94 94),Z5435,(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u43 Z2217 43),(R (R Z7044 u30 30) u94 94),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z748 u16 16),(R Z4919 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1572,Z5700,Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R Z7317 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3512⟩⟩,⟨⟨⟨Z164,Z3858,Z164,Z164⟩,⟨Z1003,(R Z5118 u78 78),Z1003,Z1003⟩,⟨Z1873,(R Z6266 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z7601 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z352 u87 87),Z4292,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1207 23),(R (R Z5276 u63 63) u127 127),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨(R Z2072 u56 56),Z6640,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2921 113),Z7803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4759 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1401,Z5596,Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z7110 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u128 Z3198 128)⟩,⟨⟨Z809,Z4950,Z809,Z809⟩,⟨(R (R Z1620 u87 87) u127 127),Z5769,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,(R (R Z5011 u63 63) u127 127),Z904,Z904⟩,⟨Z1742,(R (R Z5856 u63 63) u127 127),Z1742,Z1742⟩,⟨(R u113 Z2508 113),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z190,Z4012,Z190,Z190⟩,⟨(R u23 Z1057 23),(R Z5152 u78 78),(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1936 109),(R (R Z6366 u30 30) u94 94),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2712 113),(R Z7664 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4510 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1299,Z5355,Z1299,Z1299⟩,⟨(R u120 Z2094 120),Z6798,(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2990⟩,⟨⟨(R Z612 u92 92),Z4839,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1425,(R (R Z5637 u63 63) u127 127),Z1425,Z1425⟩,⟨(R u107 Z2275 107),(R (R (R Z7179 u16 16) u30 30) u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3733,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z936,(R (R Z5056 u63 63) u127 127),Z936,Z936⟩,⟨Z1780,(R Z6108 u16 16),Z1780,Z1780⟩,⟨(R u49 Z2526 49),(R (R Z7502 u88 88) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u70 Z283 70),(R (R Z4118 u63 63) u127 127),(R u70 Z283 70),(R u70 Z283 70)⟩,⟨(R u70 Z1131 70),Z5197,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R u70 Z1989 70),(R Z6482 u88 88),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R u120 Z2764 120),(R (R (R Z7737 u30 30) u92 92) u94 94),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z480,(R (R Z4620 u63 63) u127 127),Z480,Z480⟩,⟨Z1327,Z5385,Z1327,Z1327⟩,⟨Z2198,(R Z6840 u92 92),Z2198,Z2198⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u109 Z663 109),(R (R Z4893 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1504,Z5666,Z1504,Z1504⟩,⟨(R u109 Z2319 109),(R (R Z7295 u16 16) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3799,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z991,(R Z5078 u78 78),Z991,Z991⟩,⟨Z1850,(R Z6238 u16 16),Z1850,Z1850⟩,⟨Z2574,(R (R (R Z7569 u30 30) u88 88) u94 94),Z2574,Z2574⟩⟩,⟨⟨Z328,Z4202,Z328,Z328⟩,⟨(R u23 Z1162 23),Z5256,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2048,(R (R Z6584 u30 30) u94 94),Z2048,Z2048⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7779 u30 30) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4730 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1363,(R (R Z5453 u63 63) u127 127),Z1363,Z1363⟩,⟨(R u43 Z2224 43),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3153 u127 127)⟩,⟨⟨Z752,Z4924,Z752,Z752⟩,⟨(R u23 Z1577 23),(R (R Z5716 u63 63) u127 127),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u45 Z2335 45),(R (R (R Z7333 u16 16) u88 88) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3559⟩⟩,⟨⟨⟨Z172,Z3862,Z172,Z172⟩,⟨Z1007,(R Z5125 u78 78),Z1007,Z1007⟩,⟨Z1879,(R Z6284 u16 16),Z1879,Z1879⟩,⟨Z2628,Z7630,Z2628,Z2628⟩⟩,⟨⟨Z363,Z4352,Z363,Z363⟩,⟨Z1215,(R (R Z5297 u63 63) u127 127),Z1215,Z1215⟩,⟨(R u120 Z2078 120),(R (R Z6739 u30 30) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u113 Z2934 113)⟩,⟨⟨Z567,Z4772,Z567,Z567⟩,⟨(R Z1408 u92 92),(R (R Z5607 u63 63) u127 127),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2241 107),(R Z7129 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z813,(R (R Z4965 u63 63) u127 127),Z813,Z813⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5778 u63 63) u127 127),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,Z5019,Z920,Z920⟩,⟨Z1755,Z5976,Z1755,Z1755⟩,⟨(R u113 Z2512 113),(R (R Z7435 u30 30) u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4048 u63 63) u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1089 u87 87),(R Z5163 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1964,Z6384,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z7673 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4556,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,Z5363,Z1305,Z1305⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6808 u92 92),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2994 u124 124)⟩,⟨⟨(R Z616 u92 92),(R (R Z4848 u63 63) u127 127),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u60 Z1429 60),Z5645,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2300 45),(R Z7217 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3758,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5061 u78 78),Z960,Z960⟩,⟨(R u43 Z1789 43),(R Z6124 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),(R Z7507 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 Z292 70),(R Z4126 u78 78),(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R u23 Z1150 23),Z5209,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2017,(R (R Z6500 u30 30) u94 94),Z2017,Z2017⟩,⟨(R u120 Z2772 120),(R Z7742 u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z495,(R (R Z4647 u63 63) u127 127),Z495,Z495⟩,⟨Z1342,Z5398,Z1342,Z1342⟩,⟨Z2203,(R (R Z6851 u30 30) u94 94),Z2203,Z2203⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4905 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1509,(R (R Z5679 u63 63) u127 127),Z1509,Z1509⟩,⟨(R u109 Z2323 109),(R Z7302 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z995,(R Z5086 u78 78),Z995,Z995⟩,⟨Z1859,(R (R Z6248 u16 16) u88 88),Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R Z7578 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z335,(R (R Z4249 u63 63) u127 127),Z335,Z335⟩,⟨(R u23 Z1166 23),Z5260,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2053,(R (R Z6594 u30 30) u94 94),Z2053,Z2053⟩,⟨(R u120 Z2872 120),(R (R Z7785 u30 30) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u43 Z532 43),Z4740,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1383,(R (R Z5493 u63 63) u127 127),Z1383,Z1383⟩,⟨(R u107 Z2228 107),(R Z7063 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z758,Z4935,Z758,Z758⟩,⟨Z1584,(R (R Z5742 u63 63) u127 127),Z1584,Z1584⟩,⟨(R u45 Z2339 45),(R (R Z7338 u16 16) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3570⟩⟩,⟨⟨⟨Z176,Z3868,Z176,Z176⟩,⟨Z1018,(R Z5130 u78 78),Z1018,Z1018⟩,⟨Z1887,(R Z6304 u88 88),Z1887,Z1887⟩,⟨(R Z2651 u56 56),(R (R Z7646 u88 88) u92 92),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4448,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1255,(R (R Z5306 u63 63) u127 127),Z1255,Z1255⟩,⟨Z2082,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2082,Z2082⟩,(R u60 Z2949 60)⟩,⟨⟨(R Z587 u16 16),(R (R Z4783 u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1412,Z5612,Z1412,Z1412⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z7138 u30 30) u94 94),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3325⟩,⟨⟨(R Z825 u78 78),Z4985,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5806 u63 63) u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R Z2457 u16 16),(R Z7377 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3654,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4993,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u128 Z1661 128),(R (R Z5827 u63 63) u127 127),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u128 Z2478 128),(R Z7401 u92 92),(R u128 Z2478 128),(R u128 Z2478 128)⟩⟩,⟨⟨Z182,Z3878,Z182,Z182⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5138 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u45 Z1904 45),Z6320,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u120 Z2673 120),(R (R (R Z7653 u30 30) u88 88) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4467 u63 63) u127 127),(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1283,Z5343,Z1283,Z1283⟩,⟨(R u120 Z2087 120),(R (R Z6784 u30 30) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u60 Z2962 60)⟩,⟨⟨Z592,(R (R Z4798 u63 63) u127 127),Z592,Z592⟩,⟨Z1418,Z5623,Z1418,Z1418⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z7143 u30 30) u94 94),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z926,(R (R Z5028 u63 63) u127 127),Z926,Z926⟩,⟨Z1771,(R (R Z5996 u30 30) u94 94),Z1771,Z1771⟩,⟨(R u113 Z2517 113),(R (R Z7453 u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4072,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1095,(R (R (R Z5177 u63 63) u78 78) u127 127),Z1095,Z1095⟩,⟨(R u70 Z1976 70),(R (R Z6456 u88 88) u92 92),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2734,(R (R Z7699 u30 30) u94 94),Z2734,Z2734⟩⟩,⟨⟨Z466,Z4584,Z466,Z466⟩,⟨Z1311,Z5375,Z1311,Z1311⟩,⟨Z2155,(R (R (R Z6820 u30 30) u88 88) u94 94),Z2155,Z2155⟩,Z2999⟩,⟨⟨(R u45 Z628 45),(R (R Z4867 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1434,Z5655,Z1434,Z1434⟩,⟨(R u45 Z2311 45),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),(R Z5066 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u107 Z1828 107),Z6145,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z7531 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),(R Z4152 u78 78),(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u23 Z1155 23),Z5239,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2034,(R Z6546 u92 92),Z2034,Z2034⟩,⟨Z2778,(R (R Z7770 u30 30) u94 94),Z2778,Z2778⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4690 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5411 u63 63) u127 127),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u43 Z2213 43),Z6858,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z724,(R Z4913 u78 78),Z724,Z724⟩,⟨(R Z1516 u94 94),(R (R Z5692 u63 63) u127 127),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2328 109),(R Z7312 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3495⟩⟩,⟨⟨⟨Z160,Z3845,Z160,Z160⟩,⟨Z1000,(R Z5115 u78 78),Z1000,Z1000⟩,⟨Z1866,(R (R (R Z6260 u16 16) u30 30) u94 94),Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R (R Z7598 u30 30) u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z349 u87 87),Z4274,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1203 23),Z5271,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2062,Z6616,Z2062,Z2062⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7794 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4755 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1398,Z5588,Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R (R Z7098 u30 30) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3189⟩,⟨⟨Z775,Z4943,Z775,Z775⟩,⟨Z1604,(R (R Z5760 u63 63) u127 127),Z1604,Z1604⟩,⟨(R u109 Z2361 109),(R (R Z7355 u16 16) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3582⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5001 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5846 u63 63) u127 127),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2505 49),Z7406,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z187,(R Z3980 u78 78),Z187,Z187⟩,⟨Z1042,(R Z5149 u78 78),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z6352,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2688 49),(R (R (R Z7657 u30 30) u88 88) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 Z392 70),Z4484,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1290,(R (R Z5351 u63 63) u127 127),Z1290,Z1290⟩,⟨(R u120 Z2091 120),(R Z6794 u88 88),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2979⟩,⟨⟨Z604,Z4836,Z604,Z604⟩,⟨(R u60 Z1422 60),Z5630,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u107 Z2270 107),Z7161,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3392⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z932,Z5045,Z932,Z932⟩,⟨Z1777,Z6012,Z1777,Z1777⟩,⟨(R u49 Z2523 49),(R (R Z7457 u30 30) u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4100,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1108,(R Z5185 u78 78),Z1108,Z1108⟩,⟨(R u70 Z1985 70),(R Z6464 u88 88),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2760 u56 56),(R (R (R Z7734 u30 30) u92 92) u94 94),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z475,(R (R Z4588 u63 63) u127 127),Z475,Z475⟩,⟨Z1321,(R (R Z5381 u63 63) u127 127),Z1321,Z1321⟩,⟨Z2178,(R Z6824 u88 88),Z2178,Z2178⟩,(R u107 Z3045 107)⟩,⟨⟨(R u109 Z657 109),(R (R Z4882 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1490 u30 30),Z5663,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2315 109),(R (R Z7261 u30 30) u94 94),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3771,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z988 u87 87),(R (R (R Z5072 u63 63) u78 78) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1841,(R (R Z6200 u30 30) u94 94),Z1841,Z1841⟩,⟨(R u113 Z2556 113),(R (R Z7535 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z309,(R Z4184 u78 78),Z309,Z309⟩,⟨(R u23 Z1159 23),Z5248,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2044,(R (R Z6576 u30 30) u94 94),Z2044,Z2044⟩,⟨Z2787,(R (R Z7776 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4706 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1360,Z5437,Z1360,Z1360⟩,⟨(R u43 Z2218 43),(R Z7054 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u109 Z3141 109)⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4920 u63 63) u78 78) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1573,(R (R Z5701 u63 63) u127 127),Z1573,Z1573⟩,⟨(R u45 Z2332 45),(R (R Z7320 u16 16) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3540⟩⟩,⟨⟨⟨Z165,Z3859,Z165,Z165⟩,⟨Z1004,(R Z5119 u78 78),Z1004,Z1004⟩,⟨Z1876,(R Z6269 u16 16),Z1876,Z1876⟩,⟨(R u113 Z2616 113),(R (R Z7602 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,Z4293,Z353,Z353⟩,⟨(R u23 Z1209 23),Z5280,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨(R Z2075 u56 56),Z6676,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u113 Z2924 113),Z7805,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4766 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1403,(R (R Z5597 u63 63) u127 127),Z1403,Z1403⟩,⟨(R u107 Z2238 107),(R Z7112 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3209 u94 94)⟩,⟨⟨Z810,(R (R Z4951 u63 63) u127 127),Z810,Z810⟩,⟨(R Z1621 u127 127),(R (R Z5773 u63 63) u127 127),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z905,Z5012,Z905,Z905⟩,⟨Z1746,(R (R Z5862 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u113 Z2509 113),(R Z7426 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z191,Z4020,Z191,Z191⟩,⟨Z1076,(R Z5155 u78 78),Z1076,Z1076⟩,⟨Z1939,(R (R Z6368 u30 30) u94 94),Z1939,Z1939⟩,⟨(R u113 Z2713 113),(R Z7665 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4512 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,Z5358,Z1301,Z1301⟩,⟨(R u120 Z2095 120),Z6801,(R u120 Z2095 120),(R u120 Z2095 120)⟩,Z2991⟩,⟨⟨Z613,Z4843,Z613,Z613⟩,⟨(R u60 Z1426 60),Z5638,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2277 107),(R Z7186 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3397⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3735,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u23 Z941 23),(R Z5057 u78 78),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1781,Z6112,Z1781,Z1781⟩,⟨(R u49 Z2527 49),(R (R (R Z7503 u30 30) u88 88) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u70 Z285 70),(R (R Z4119 u63 63) u127 127),(R u70 Z285 70),(R u70 Z285 70)⟩,⟨(R u70 Z1140 70),Z5203,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1990,(R Z6484 u88 88),Z1990,Z1990⟩,⟨Z2769,(R (R (R Z7738 u30 30) u92 92) u94 94),Z2769,Z2769⟩⟩,⟨⟨Z484,Z4624,Z484,Z484⟩,⟨(R Z1330 u30 30),(R (R Z5389 u63 63) u127 127),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2200,(R Z6843 u92 92),Z2200,Z2200⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u109 Z664 109),Z4896,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1505,Z5667,Z1505,Z1505⟩,⟨(R u109 Z2320 109),(R (R Z7297 u16 16) u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z992,(R Z5079 u78 78),Z992,Z992⟩,⟨Z1853,(R Z6240 u16 16),Z1853,Z1853⟩,⟨Z2575,(R Z7570 u88 88),Z2575,Z2575⟩⟩,⟨⟨Z330,Z4224,Z330,Z330⟩,⟨(R u23 Z1163 23),(R (R Z5257 u63 63) u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2049,(R (R Z6586 u30 30) u94 94),Z2049,Z2049⟩,⟨(R u120 Z2867 120),(R (R Z7782 u30 30) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4732 u63 63) u127 127),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1365,(R (R Z5463 u63 63) u127 127),Z1365,Z1365⟩,⟨(R u43 Z2225 43),(R Z7060 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3158⟩,⟨⟨Z753,Z4925,Z753,Z753⟩,⟨Z1578,(R (R Z5724 u63 63) u127 127),Z1578,Z1578⟩,⟨(R u45 Z2336 45),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3560⟩⟩,⟨⟨⟨Z173,Z3863,Z173,Z173⟩,⟨Z1008,(R (R (R Z5126 u63 63) u78 78) u127 127),Z1008,Z1008⟩,⟨Z1884,Z6296,Z1884,Z1884⟩,⟨(R u60 Z2636 60),(R (R (R Z7634 u30 30) u88 88) u94 94),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z372,(R (R Z4366 u63 63) u127 127),Z372,Z372⟩,⟨Z1218,Z5301,Z1218,Z1218⟩,⟨Z2079,(R Z6764 u16 16),Z2079,Z2079⟩,(R u113 Z2937 113)⟩,⟨⟨Z573,Z4774,Z573,Z573⟩,⟨(R Z1409 u92 92),Z5608,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2242,(R Z7131 u92 92),Z2242,Z2242⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z820,Z4979,Z820,Z820⟩,⟨Z1625,(R (R Z5782 u63 63) u127 127),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7367 u16 16) u30 30) u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R (R Z5020 u63 63) u127 127),Z921,Z921⟩,⟨Z1756,Z5980,Z1756,Z1756⟩,⟨(R u113 Z2513 113),(R (R (R Z7444 u30 30) u92 92) u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4052 u78 78),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1090 u87 87),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z1965 u6 6),(R (R Z6414 u30 30) u94 94),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u113 Z2720 113),(R Z7685 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4560,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1306,Z5368,Z1306,Z1306⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z6809 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2995 u124 124)⟩,⟨⟨(R Z617 u92 92),Z4857,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1430,(R (R Z5646 u63 63) u127 127),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R (R Z7218 u30 30) u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3759,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,(R Z5062 u78 78),Z970,Z970⟩,⟨(R u107 Z1815 107),(R Z6130 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R (R (R Z7522 u30 30) u92 92) u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),(R Z4130 u78 78),(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u23 Z1151 23),Z5211,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2018,(R (R (R Z6533 u30 30) u92 92) u94 94),Z2018,Z2018⟩,⟨(R u120 Z2773 120),(R Z7744 u92 92),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z499,(R (R Z4648 u63 63) u127 127),Z499,Z499⟩,⟨Z1343,(R (R Z5402 u63 63) u127 127),Z1343,Z1343⟩,⟨Z2204,(R (R Z6852 u30 30) u94 94),Z2204,Z2204⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4906 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1510,Z5681,Z1510,Z1510⟩,⟨(R u109 Z2324 109),(R Z7307 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3465⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨Z996,(R (R (R Z5087 u63 63) u78 78) u127 127),Z996,Z996⟩,⟨Z1861,(R Z6252 u16 16),Z1861,Z1861⟩,⟨(R u49 Z2587 49),Z7586,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z341,(R (R Z4250 u63 63) u127 127),Z341,Z341⟩,⟨(R u23 Z1167 23),Z5266,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2054,(R (R Z6596 u30 30) u94 94),Z2054,Z2054⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7787 u30 30) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R u107 Z542 107),Z4741,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1384,(R (R Z5498 u63 63) u127 127),Z1384,Z1384⟩,⟨(R u107 Z2229 107),(R Z7065 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z764,(R (R Z4936 u63 63) u127 127),Z764,Z764⟩,⟨(R u23 Z1586 23),(R (R Z5746 u63 63) u127 127),(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 Z2356 109),(R (R Z7339 u16 16) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3572⟩⟩,⟨⟨⟨Z177,Z3873,Z177,Z177⟩,⟨Z1019,(R Z5132 u78 78),Z1019,Z1019⟩,⟨Z1888,(R Z6312 u92 92),Z1888,Z1888⟩,⟨(R u120 Z2660 120),(R (R Z7647 u88 88) u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4450,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1267,(R (R Z5312 u63 63) u127 127),Z1267,Z1267⟩,⟨(R u120 Z2083 120),(R Z6774 u16 16),(R u120 Z2083 120),(R u120 Z2083 120)⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z588 u16 16),Z4789,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1414,Z5615,Z1414,Z1414⟩,⟨(R u43 Z2246 43),(R (R Z7139 u30 30) u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3326⟩,⟨⟨(R Z826 u78 78),Z4986,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5810 u63 63) u127 127),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7381 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39719 ok39719)
