import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s40130 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522847) (lf 1044951125180874820) (lf 57349)) (node (lf 3825541159) (lf 1144021519816441908) (lf 8707664936990316838954) (lf 3825541159)) (node (lf 1044949476249747652) (lf 1008922871206674460) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257863) (lf 8265060184905422045248) (lf 15638257863) (lf 15638257863))) (node (node (lf 9731907719) (lf 3391821) (lf 1153051256106614792) (lf 9731907719)) (node (lf 16040419471) (lf 1144030864524427348) (lf 1153055660998295662) (lf 16040419471)) (node (lf 8781650092016033906830) (lf 9371846796239801221150) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127590605) (lf 9372081028500401651824) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671480971) (lf 3359103) (lf 738671706507608084) (lf 10671480971)) (node (lf 35737953542185) (lf 1135001673762045996) (lf 35737953542185) (lf 35737953542185)) (node (lf 974937) (lf 8855446054063609479208) (lf 974937) (lf 974937)) (node (lf 68727329300565) (lf 1044951121959649300) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 1279072873654419468) (lf 878296495940796446) (lf 134151156957240) (lf 1279072873654419468)) (node (lf 17114325151) (lf 774711497837576220) (lf 17114325151) (lf 17114325151)) (node (lf 2089183) (lf 7822284277342989189172) (lf 2089183) (lf 2089183)) (node (lf 14093884496544902398014) (lf 1098994318696153126) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1204359) (lf 3309867) (lf 1071984269629177960) (lf 1204359)) (node (lf 128104447385737) (lf 1135014320964337722) (lf 1153052357899960362) (lf 128104447385737)) (node (lf 59928820162635) (lf 7600815249972386922526) (lf 59928820162635) (lf 59928820162635)) (node (lf 15638257865) (lf 9372026958916594040896) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033271307) (lf 3391835) (lf 1098966279404814348) (lf 5033271307)) (node (lf 167133283975208) (lf 1144052854756982908) (lf 167133283975208) (lf 167133283975208)) (node (lf 114912858316945) (lf 9298167906335885885470) (lf 114912858316945) (lf 114912858316945)) (node (lf 140203907735787) (lf 1062965519663857672) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 720655664502898824) (lf 109964250185800) (lf 1153019371074240532) (lf 720655664502898824)) (node (lf 16845889723) (lf 1080966174814896186) (lf 16845889723) (lf 16845889723)) (node (lf 761931) (lf 7822257251347178405932) (lf 761931) (lf 761931)) (node (lf 139104664461525) (lf 14966587448) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 123705863954577) (lf 1080953531370700830) (lf 140753327358060) (lf 123705863954577)) (node (lf 55530505183301) (lf 918828887084204060) (lf 55530505183301) (lf 55530505183301)) (node (lf 942181) (lf 9298086853637220974644) (lf 942181) (lf 942181)) (node (lf 17249067233) (lf 1071979318270083114) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3506485) (lf 630578718380752904) (lf 4630618117)) (node (lf 129204227498123) (lf 1135012670153392192) (lf 1153055656971763762) (lf 129204227498123)) (node (lf 112713566560397) (lf 6862999530218191224862) (lf 112713566560397) (lf 112713566560397)) (node (lf 7181262891) (lf 9372081006510169096264) (lf 7181262891) (lf 7181262891))) (node (node (lf 42333143932933) (lf 3211625) (lf 9002776796880513089548) (lf 42333143932933)) (node (lf 8929061900174174208146) (lf 139647641436188) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 132506252353681) (lf 6862999535715749363752) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974385) (lf 1044957718492545036) (lf 1974385) (lf 1974385))) (node (node (lf 10182981059645083369476) (lf 139648916652158) (lf 801730904363253796) (lf 10182981059645083369476)) (node (lf 16980123821) (lf 1135017066924834888) (lf 16980123821) (lf 16980123821)) (node (lf 1728715) (lf 8855337969871575646252) (lf 1728715) (lf 1728715)) (node (lf 8523833459) (lf 1004396186398179364) (lf 8523833459) (lf 8523833459))) (node (node (lf 29140078370853) (lf 1080971124227833896) (lf 7010564478907416199204) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 864793387331960860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 9298023806540972556346) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 140751649783858) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1006706695) (lf 3506497) (lf 8707601867903835865096) (lf 1006706695)) (node (lf 11068532857727317475340) (lf 1080976073842098252) (lf 140753863868472) (lf 11068532857727317475340)) (node (lf 8707854109071898083468) (lf 9297996769550045495326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792233005) (lf 8855392031758801862734) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7527046280383705464964) (lf 3195253) (lf 1153052355886694412) (lf 7527046280383705464964)) (node (lf 12148170901) (lf 837761899331797032) (lf 12148170901) (lf 12148170901)) (node (lf 64327403610133) (lf 8265006128515753967656) (lf 64327403610133) (lf 64327403610133)) (node (lf 141303419347177) (lf 1044957718626762766) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1269787) (lf 113262784528412) (lf 936842191719497770) (lf 1269787)) (node (lf 106115691405471) (lf 1135039057157390448) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 9371954890327439704108) (lf 6241755165) (lf 6241755165)) (node (lf 14020088513050675347548) (lf 1071972720797663268) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 1008913530458210348) (lf 8560145024297365651492) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 927851479636181020) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906709733) (lf 9371900854828492554298) (lf 15906709733) (lf 15906709733)) (node (lf 3293455) (lf 17181597752) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 90119) (lf 3260709) (lf 1099000917779185732) (lf 90119)) (node (lf 57728185999399) (lf 918841538850160698) (lf 1062942977796014122) (lf 57728185999399)) (node (lf 1044949476249731208) (lf 1080987063388209180) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15503777959) (lf 7822347334334842257472) (lf 15503777959) (lf 15503777959))) (node (node (lf 13490004103) (lf 3408207) (lf 6567707499954620760076) (lf 13490004103)) (node (lf 16040583311) (lf 1080987066810892384) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434573) (lf 9298077834343338311710) (lf 62127843434573) (lf 62127843434573)) (node (lf 9298240007368016167084) (lf 950340894362599432) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13892837519) (lf 3473791) (lf 9002749779680795328532) (lf 13892837519)) (node (lf 171528109367336) (lf 918833289694380084) (lf 171528109367336) (lf 171528109367336)) (node (lf 679959) (lf 9372026945722454507560) (lf 679959) (lf 679959)) (node (lf 13724936101521842143284) (lf 1098994317488193556) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10551960982613777399830) (lf 837756396002107422) (lf 936856485370658884) (lf 10551960982613777399830)) (node (lf 175926223028280) (lf 900812289282998300) (lf 175926223028280) (lf 175926223028280)) (node (lf 12986944728738600517712) (lf 9371810779537410097204) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358887615) (lf 116009885696042) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335435) (lf 3211569) (lf 1071986468652433516) (lf 1335435)) (node (lf 127554691563656) (lf 1144021520219095098) (lf 1062947375842525234) (lf 127554691563656)) (node (lf 59928820162629) (lf 9297915704756752678942) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241449) (lf 8265060189303468556360) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403029131) (lf 3375457) (lf 738667308461096972) (lf 10403029131)) (node (lf 1466419) (lf 92368640737308) (lf 1466419) (lf 1466419)) (node (lf 132506252353743) (lf 9372080983420424912926) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192058063) (lf 1004380791624548364) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 936836693155217544) (lf 116557896908867) (lf 1098959680723943444) (lf 936836693155217544)) (node (lf 12550758555) (lf 918839886764146752) (lf 12550758555) (lf 12550758555)) (node (lf 614427) (lf 9371783753541599313964) (lf 614427) (lf 614427)) (node (lf 8523800691) (lf 116012436684880) (lf 8523800691) (lf 8523800691))) (node (node (lf 15101075617) (lf 1144003926154002462) (lf 747687701855387684) (lf 15101075617)) (node (lf 97926681115941660810297348) (lf 1080958476085461020) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 9298113875234985246772) (lf 942187) (lf 942187)) (node (lf 141304358772929) (lf 140752455024682) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 9463472261) (lf 3227961) (lf 6567707497755597504520) (lf 9463472261)) (node (lf 8633913990596238000266) (lf 1144019866924638272) (lf 936856480001851448) (lf 8633913990596238000266)) (node (lf 130306960662733) (lf 7822230222052832739358) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726059) (lf 9298086866831360507980) (lf 15906726059) (lf 15906726059))) (node (node (lf 9887797121271134789642) (lf 3178861) (lf 855760899175546892) (lf 9887797121271134789642)) (node (lf 64325255864371) (lf 837756401773658142) (lf 64325255864371) (lf 64325255864371)) (node (lf 8855446076609906966672) (lf 9297969753449839362088) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 7584211049) (lf 1099000914021089292) (lf 7584211049) (lf 7584211049))) (node (node (lf 12147925125) (lf 92369915805724) (lf 1044925284241702948) (lf 12147925125)) (node (lf 138551351525556) (lf 1008918476381487180) (lf 138551351525556) (lf 138551351525556)) (node (lf 1663131) (lf 7822338316140471222316) (lf 1663131) (lf 1663131)) (node (lf 16980599019) (lf 116009483042852) (lf 16980599019) (lf 16980599019))) (node (node (lf 88255274414891845003001860) (lf 1144021519011135528) (lf 8707664933691781955620) (lf 88255274414891845003001860)) (node (lf 6912811079) (lf 1080966172666970140) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 8855337977568157040698) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 116011630624824) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3195205) (lf 7674647250169005228040) (lf 11208302727)) (node (lf 15906218155) (lf 1080977173353726030) (lf 1153035866970128452) (lf 15906218155)) (node (lf 100949364644900102929465414) (lf 7600923336363444011038) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824868412175078228012) (lf 9371954909019137376334) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 3342709) (lf 1062937482520002574) (lf 1171471)) (node (lf 134702322573461) (lf 1008898685172187176) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632852) (lf 9371846801737359360040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731837160) (lf 140752454795278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671579283) (lf 123158389325852) (lf 1098971778305130538) (lf 10671579283)) (node (lf 17114341567) (lf 774706000279355420) (lf 17114341567) (lf 17114341567)) (node (lf 16980386013) (lf 7084387492795500675124) (lf 16980386013) (lf 16980386013)) (node (lf 16980599021) (lf 140751649669156) (lf 16980599021) (lf 16980599021))) (node (node (lf 10847144904496058220550) (lf 1144021519279570988) (lf 8707800041680603316260) (lf 10847144904496058220550)) (node (lf 99135754527523827993837576) (lf 1135017065582231580) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443613413) (lf 9298239979323086733370) (lf 16443613413) (lf 16443613413)) (node (lf 3293461) (lf 950373883335802942) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 1062965524495695952) (lf 548883)) (node (lf 31338833158153) (lf 1008908577555300387) (lf 1153025969620500522) (lf 31338833158153)) (node (lf 13893214411) (lf 1144046255204073500) (lf 13893214411) (lf 13893214411)) (node (lf 13282160193960349040680) (lf 8265096213702441074752) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13490004101) (lf 3375445) (lf 1153002877862707212) (lf 13490004101)) (node (lf 130854635782286) (lf 1135030264486920288) (lf 130854635782286) (lf 130854635782286)) (node (lf 53331750395977) (lf 8855364983772758523934) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007367613317292) (lf 950352988990685192) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 114908697059469) (lf 107212988088350) (lf 8707628896098669903892) (lf 114908697059469)) (node (lf 32439015923739) (lf 1135006071808557108) (lf 32439015923739) (lf 32439015923739)) (node (lf 974871) (lf 7527082324569524437036) (lf 974871) (lf 974871)) (node (lf 139104664576213) (lf 122606553661476) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999887088878043278) (lf 878307491057238046) (lf 1044949473497514064) (lf 999887088878043278)) (node (lf 140750441922720) (lf 1008898681950502940) (lf 140750441922720) (lf 140750441922720)) (node (lf 141302345474209) (lf 9371846808334429126708) (lf 141302345474209) (lf 141302345474209)) (node (lf 9445881521099197104318) (lf 950367284923760682) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 1099009165123027054) (lf 7158066364012550996100)) (node (lf 10994736881380184383522) (lf 927847087293972544) (lf 1153025970157371442) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 7084324430306089467934) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 132506789159081) (lf 8265069196502723313736) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11476787339) (lf 3490145) (lf 8781388846397831544844) (lf 11476787339)) (node (lf 11289920812058490978322) (lf 105562780467228) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132505178579145) (lf 7379472340983537303592) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 950352989259120652) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 123154966773827) (lf 8707800032884510294036) (lf 12013707411)) (node (lf 12953542837) (lf 1080969473349779520) (lf 12953542837) (lf 12953542837)) (node (lf 1810643) (lf 7822284272944942678060) (lf 1810643) (lf 1810643)) (node (lf 17181868264) (lf 129757338665068) (lf 17181868264) (lf 17181868264))) (node (node (lf 319523) (lf 837761900606865448) (lf 765702100364902436) (lf 319523)) (node (lf 112713432342661) (lf 864790088797028380) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 9371954894725486215220) (lf 1990885) (lf 1990885)) (node (lf 141304224686305) (lf 1004410480989077554) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 738678308946083848) (lf 10000375941)) (node (lf 7315234859) (lf 954873085252239432) (lf 1044949469739221048) (lf 7315234859)) (node (lf 121509793800333) (lf 9371756724247253647390) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846250155) (lf 9371900864724097204300) (lf 16846250155) (lf 16846250155))) (node (node (lf 112709673787531) (lf 3342701) (lf 8707718963693170966540) (lf 112709673787531)) (node (lf 31339638464533) (lf 927828394321231902) (lf 31339638464533) (lf 31339638464533)) (node (lf 696403) (lf 7527109343968265453608) (lf 696403) (lf 696403)) (node (lf 7584161873) (lf 950349690858405902) (lf 7584161873) (lf 7584161873))) (node (node (lf 2080563219) (lf 102258473984028) (lf 140748495519780) (lf 2080563219)) (node (lf 1564735) (lf 954876380364570702) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 9371864818334892130348) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 950367284521107492) (lf 17114816699) (lf 17114816699))) (node (node (lf 99517145063557) (lf 864785697394393132) (lf 855774093315080228) (lf 99517145063557)) (node (lf 15503843527) (lf 918839882200645660) (lf 15503843527) (lf 15503843527)) (node (lf 7047258181) (lf 8855355991966666555450) (lf 7047258181) (lf 7047258181)) (node (lf 3178761) (lf 127557509644344) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 140746615619592) (lf 13356032135)) (node (lf 130303739076749) (lf 1008922875703066708) (lf 8781713142954398154832) (lf 130303739076749)) (node (lf 114912858267791) (lf 9298023791147809767454) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 9298167936022699835476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 87420906365067) (lf 3219847) (lf 765699907515662356) (lf 87420906365067)) (node (lf 134702322458773) (lf 810742500590780460) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704470204565) (lf 9371864816135868874792) (lf 134704470204565) (lf 134704470204565)) (node (lf 1153054011597586640) (lf 950352989795991572) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 12550627467) (lf 138551552344092) (lf 1062947379332612146) (lf 12550627467)) (node (lf 1564859) (lf 900806791724777500) (lf 1564859) (lf 1564859)) (node (lf 1135030266232471756) (lf 7822257255745224917044) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249050845) (lf 116009617260582) (lf 17249050845) (lf 17249050845))) (node (node (lf 11342766215) (lf 878304193998700596) (lf 9003074047650059616292) (lf 11342766215)) (node (lf 110514274869385) (lf 1008918473160097820) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 7600959383852160712768) (lf 16443547813) (lf 16443547813)) (node (lf 3440925) (lf 1062965523287736382) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 140752455336016) (lf 1204357)) (node (lf 7046766601) (lf 1080966172666970147) (lf 1153035865225297962) (lf 7046766601)) (node (lf 13893197963) (lf 6862945487022662680606) (lf 13893197963) (lf 13893197963)) (node (lf 13282160193960214593576) (lf 8855446067257749012544) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13490266249) (lf 3490133) (lf 87970325921804) (lf 13490266249)) (node (lf 7583834157) (lf 1144037463741677664) (lf 7583834157) (lf 7583834157)) (node (lf 12396716465226540220488) (lf 8855392005370522796062) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 69826572574799) (lf 1004407179635572744) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417976457) (lf 102265521307706) (lf 7010564470111323176980) (lf 88520417976457)) (node (lf 11585104749883086422042) (lf 918836588229263418) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14899888326) (lf 9297969755648862617644) (lf 14899888326) (lf 14899888326)) (node (lf 16980549813) (lf 116010423418930) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805829777) (lf 927848736225869854) (lf 1062977066146562152) (lf 10805829777)) (node (lf 1630403) (lf 810742494416699420) (lf 1630403) (lf 1630403)) (node (lf 1153045214564941984) (lf 9298077846437966217268) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002353) (lf 1044951123436044330) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 2483101701) (lf 3309875) (lf 140753864646772) (lf 2483101701)) (node (lf 11611234443) (lf 1008911880586788928) (lf 9003074055346641010738) (lf 11611234443)) (node (lf 100344827939109294114897932) (lf 8264916051025648255006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449976939) (lf 9371900862525073948744) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 765688906225369100) (lf 7453250302387237781643)) (node (lf 16308936883) (lf 116557896908828) (lf 16308936883) (lf 16308936883)) (node (lf 132505178579089) (lf 8264916056523206393896) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773452495) (lf 950363984375562252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46731190509587) (lf 131951059927107) (lf 1153052356423565332) (lf 46731190509587)) (node (lf 16980074677) (lf 927851484065415240) (lf 16980074677) (lf 16980074677)) (node (lf 1827027) (lf 9371810775139363586092) (lf 1827027) (lf 1827027)) (node (lf 2056315) (lf 17181696160) (lf 2056315) (lf 2056315))) (node (node (lf 1368227) (lf 927848736896958504) (lf 8707628904894762926116) (lf 1368227)) (node (lf 117111747289221) (lf 1008905279020367900) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 7527136375461634375738) (lf 1990887) (lf 1990887)) (node (lf 17248952513) (lf 1062972119552196658) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 13221666949) (lf 3244351) (lf 1044923083607834632) (lf 13221666949)) (node (lf 3020201997) (lf 927853686511222860) (lf 1062977062656868408) (lf 3020201997)) (node (lf 8117504253868195217548) (lf 7600896314765679738910) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722662989) (lf 9298239989218691383372) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 112711552868493) (lf 3457393) (lf 1153035863212032012) (lf 112711552868493)) (node (lf 11363446580124630417428) (lf 1134993977180651550) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1728707) (lf 8855274917277769089064) (lf 1728707) (lf 1728707)) (node (lf 132507192107217) (lf 950357387439915022) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1310868) (lf 105564055535644) (lf 1062940782262845478) (lf 1310868)) (node (lf 69823216705567) (lf 1144030863249358932) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241820749) (lf 9298113870836938735660) (lf 6241820749) (lf 6241820749)) (node (lf 14020088513050675347548) (lf 1044951123033391140) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6641602578041397330052) (lf 900827139401121836) (lf 1071946878650089508) (lf 6641602578041397330052)) (node (lf 57729259987013) (lf 1080969471201902620) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 9298086856935755857978) (lf 7315693605) (lf 7315693605)) (node (lf 3178765) (lf 130856044576824) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 8707800026287440527368) (lf 9740205152082650513412)) (node (lf 11476983951) (lf 1080980471888609364) (lf 1153055658985029712) (lf 11476983951)) (node (lf 8781650092566125297862) (lf 7822320294045380313118) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507057823917) (lf 9372081013107238862932) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 3441021) (lf 1098966279941685268) (lf 113809185431687)) (node (lf 1556658) (lf 918828891647868972) (lf 1556658) (lf 1556658)) (node (lf 1098995421161226388) (lf 8265096200508301541416) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16846315699) (lf 122605479067668) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478164980977407000588) (lf 756694358199435294) (lf 107762877497400) (lf 10478164980977407000588)) (node (lf 17114325179) (lf 1008893184392282140) (lf 17114325179) (lf 17114325179)) (node (lf 1040479) (lf 9371783757939645825076) (lf 1040479) (lf 1040479)) (node (lf 9445872513900345131228) (lf 1044957720237375526) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1384489) (lf 1008905279020490804) (lf 9002812839971183280166) (lf 1384489)) (node (lf 128107132035269) (lf 954876376337989660) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9298059838636526469184) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 1099000917376532542) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 90117) (lf 3178789) (lf 1062965523690389572) (lf 90117)) (node (lf 2751782921) (lf 864793393975787578) (lf 9002812842170206535722) (lf 2751782921)) (node (lf 936859236700815496) (lf 1080980466318344220) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15638257831) (lf 8855355995265201438784) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3457357) (lf 720657313635139596) (lf 92918464454791)) (node (lf 12819161231) (lf 1144030862041055299) (lf 12819161231) (lf 12819161231)) (node (lf 1712209) (lf 7822338308443889827870) (lf 1712209) (lf 1712209)) (node (lf 130307497500845) (lf 14966587475) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 13892706443) (lf 3383707) (lf 7010501419716539875348) (lf 13892706443)) (node (lf 1405158271937314856) (lf 1144008873016803372) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 729111) (lf 9298167911833444024360) (lf 729111) (lf 729111)) (node (lf 68727329169461) (lf 1062965520469164052) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1302559) (lf 810734797835231262) (lf 17181179960) (lf 1302559)) (node (lf 17114325151) (lf 810740295393411100) (lf 17114325151) (lf 17114325151)) (node (lf 1826975) (lf 8265006135112823734324) (lf 1826975) (lf 1826975)) (node (lf 14093884496544365527102) (lf 1099000915765919782) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1335431) (lf 3326251) (lf 1099005866588143720) (lf 1335431)) (node (lf 92919873962120) (lf 1144016568389681187) (lf 1153055656434892842) (lf 92919873962120)) (node (lf 44535388921869) (lf 7822176178857304195102) (lf 44535388921869) (lf 44535388921869)) (node (lf 15638257833) (lf 9372081002112122585152) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885804043) (lf 3490139) (lf 140748226920460) (lf 2885804043)) (node (lf 167133284139052) (lf 1144052852273938499) (lf 167133284139052) (lf 167133284139052)) (node (lf 123709085573321) (lf 9371954882630858309662) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192090831) (lf 1062972116733624328) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936828446616682632) (lf 112163273441356) (lf 882786895388934164) (lf 936828446616682632)) (node (lf 12550824107) (lf 1135009370343440442) (lf 12550824107) (lf 12550824107)) (node (lf 1007709) (lf 8264979109117012951084) (lf 1007709) (lf 1007709)) (node (lf 139104664330421) (lf 116011228725310) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 123708011454623) (lf 1080971123556745246) (lf 140753461575790) (lf 123708011454623)) (node (lf 55531042054213) (lf 927836086473162780) (lf 55531042054213) (lf 55531042054213)) (node (lf 827459) (lf 9371873829932193398836) (lf 827459) (lf 827459)) (node (lf 17249067201) (lf 1098994318964588586) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3522869) (lf 7674476113383164837896) (lf 2483200005)) (node (lf 12550758539) (lf 1135014321366990912) (lf 882809985133166648) (lf 12550758539)) (node (lf 130305886871693) (lf 7084360459103108497438) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960235) (lf 7822347340931912024140) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217805837) (lf 3228009) (lf 1153014972490792972) (lf 42334217805837)) (node (lf 1482805) (lf 756691608480841758) (lf 1482805) (lf 1482805)) (node (lf 8855446076609906966728) (lf 7084360464600666636328) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946281) (lf 1062972117002059788) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 83418980840616371454885892) (lf 139651064135806) (lf 90170691354660) (lf 83418980840616371454885892)) (node (lf 16980025517) (lf 1144024266179592264) (lf 16980025517) (lf 16980025517)) (node (lf 2056403) (lf 9298059827641410191404) (lf 2056403) (lf 2056403)) (node (lf 8523833403) (lf 950357388916310052) (lf 8523833403) (lf 8523833403))) (node (node (lf 88253503491431971867082756) (lf 1134999476013858856) (lf 7231925407792333471780) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 900822184887795740) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 9371810782835944980538) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 140752455090226) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3522881) (lf 1153011673687425032) (lf 2617319431)) (node (lf 11611234469) (lf 1144026468625399884) (lf 7674728344649111994430) (lf 11611234469)) (node (lf 1695823) (lf 9371783745845017919518) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630988) (lf 9298113889528636407886) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918828891648401546) (lf 3228021) (lf 1153055654421626892) (lf 918828891648401546)) (node (lf 16443154611) (lf 864783497096069160) (lf 16443154611) (lf 16443154611)) (node (lf 64327135043605) (lf 9298023796645367906344) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856721) (lf 1062972117136277518) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080612379) (lf 116559171977244) (lf 1044928582776586282) (lf 2080612379)) (node (lf 140200686117051) (lf 1144046256412147824) (lf 140200686117051) (lf 140200686117051)) (node (lf 8389369885) (lf 9298239971626505338924) (lf 8389369885) (lf 8389369885)) (node (lf 1711436585663037532) (lf 1071979317867429924) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1368103) (lf 1080971124496269356) (lf 8707718976887310499876) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 954873077803057180) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16443580645) (lf 8855446063959214129210) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 17181696056) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 140751649931332) (lf 155655)) (node (lf 3825541157) (lf 927848738104918074) (lf 1098971775351849002) (lf 3825541157)) (node (lf 1663051) (lf 1135030259721961500) (lf 1663051) (lf 1663051)) (node (lf 1071984270166769830) (lf 8265069192104676802624) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 9731907717) (lf 3457359) (lf 666609714423037964) (lf 9731907717)) (node (lf 104465014505614) (lf 1080987063388209219) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750412361) (lf 9371864810638310735902) (lf 53331750412361) (lf 53331750412361)) (node (lf 8855504637150434525356) (lf 950349690455752712) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7600770206283894702214) (lf 3506559) (lf 1153011674492731412) (lf 7600770206283894702214)) (node (lf 1405158271937314856) (lf 954862086713409588) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 778263) (lf 9372080988917983051816) (lf 778263) (lf 778263)) (node (lf 16980549875) (lf 140751649538068) (lf 16980549875) (lf 16980549875))) (node (node (lf 10551960982613777399822) (lf 837759151492251678) (lf 1044942876427747396) (lf 10551960982613777399822)) (node (lf 12953575585) (lf 918826688060915740) (lf 12953575585) (lf 12953575585)) (node (lf 1585320401457348696) (lf 7822320306140008218676) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 140204578824383) (lf 122606955462698) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3244337) (lf 1099008066416705644) (lf 1597579)) (node (lf 1400875) (lf 900827140743299136) (lf 1098976173398360114) (lf 1400875)) (node (lf 44535388872717) (lf 9371702681051725103134) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108474212521) (lf 8855355999663247949896) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476770955) (lf 3408225) (lf 7010501415318493364236) (lf 11476770955)) (node (lf 32439150206995) (lf 94567664025628) (lf 32439150206995) (lf 32439150206995)) (node (lf 123709085573265) (lf 6641602578033813061672) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175194343) (lf 1004384090159480844) (lf 16175194343) (lf 16175194343))) (node (node (lf 1543675923) (lf 116561319952468) (lf 140747420925972) (lf 1543675923)) (node (lf 16845856939) (lf 927847086018904128) (lf 16845856939) (lf 16845856939)) (node (lf 1007643) (lf 7379562415175108132908) (lf 1007643) (lf 1007643)) (node (lf 8523800679) (lf 122609506451536) (lf 8523800679) (lf 8523800679))) (node (node (lf 123708011454609) (lf 1144021518340046878) (lf 7010510435711887654948) (lf 123708011454609)) (node (lf 97926681115943859833552900) (lf 1135001672419213340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 9371900851529957670964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050865) (lf 116010422566962) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 10000343173) (lf 3277113) (lf 666607515399782408) (lf 10000343173)) (node (lf 1417261) (lf 1144021520621748288) (lf 1062957271447273528) (lf 1417261)) (node (lf 121510062301325) (lf 8264952079822667284510) (lf 121510062301325) (lf 121510062301325)) (node (lf 16846282987) (lf 8265096220299510841420) (lf 16846282987) (lf 16846282987))) (node (node (lf 81000834017453136196747268) (lf 3195245) (lf 1062926485121597452) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 864777999537930270) (lf 29140480991253) (lf 29140480991253)) (node (lf 8855446076609906933904) (lf 9371756729744811786280) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 7584211025) (lf 140752454778892) (lf 7584211025) (lf 7584211025))) (node (node (lf 14295408773) (lf 107213658325020) (lf 1062939682751217700) (lf 14295408773)) (node (lf 138551351525548) (lf 1080976070419546188) (lf 138551351525548) (lf 138551351525548)) (node (lf 2056347) (lf 8265060173910305767468) (lf 2056347) (lf 2056347)) (node (lf 16980598971) (lf 122606552809508) (lf 16980598971) (lf 16980598971))) (node (node (lf 88255274414894044026257412) (lf 810742501865848876) (lf 8781451909986754379812) (lf 88255274414894044026257412)) (node (lf 13893181639) (lf 1135009369000722460) (lf 13893181639) (lf 13893181639)) (node (lf 1876069) (lf 9298059835337991585850) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 122608700391480) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3227973) (lf 9002812823478508863496) (lf 13355786375)) (node (lf 130303739125901) (lf 1135020368882270286) (lf 1153051260133146692) (lf 130303739125901)) (node (lf 100948774286038799349235726) (lf 7822284265248361283614) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 9372026966613175435342) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 43432789794827) (lf 3252619) (lf 6567779558648170446862) (lf 43432789794827)) (node (lf 12148056213) (lf 1080956279210246184) (lf 12148056213) (lf 12148056213)) (node (lf 102762974726246480931749908) (lf 7600977385056530694184) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1085498367919587536) (lf 950349691261059092) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10671579275) (lf 131952334995484) (lf 140748898172970) (lf 10671579275)) (node (lf 12953575583) (lf 810734797835190300) (lf 12953575583) (lf 12953575583)) (node (lf 14832804045) (lf 7379535397975390371892) (lf 14832804045) (lf 14832804045)) (node (lf 141304224719085) (lf 140752454975524) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144904496058220550) (lf 837768490630152227) (lf 9002947946860493013028) (lf 10847144904496058220550)) (node (lf 99135754527527676485877768) (lf 1144024264971190300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 9372026955618059157562) (lf 15906676933) (lf 15906676933)) (node (lf 3326229) (lf 1004417078864248894) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 1062972121565462608) (lf 77978150488493595035746308)) (node (lf 57728185999397) (lf 1008908582051905594) (lf 7674728333653995716650) (lf 57728185999397)) (node (lf 15772262603) (lf 1144052852273938460) (lf 15772262603) (lf 15772262603)) (node (lf 108807456308923179341512744) (lf 8855392024062220468288) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 11342585993) (lf 3391829) (lf 738678309214519308) (lf 11342585993)) (node (lf 130854635749518) (lf 1144037459110920227) (lf 130854635749518) (lf 130854635749518)) (node (lf 62127843418185) (lf 9298086841542593069086) (lf 62127843418185) (lf 62127843418185)) (node (lf 1957999) (lf 950357387037261832) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992841) (lf 107213659177000) (lf 9002776801278559600660) (lf 88520417992841)) (node (lf 67623924949035) (lf 1144013271063314484) (lf 67623924949035) (lf 67623924949035)) (node (lf 103367511432038938879508502) (lf 7822230229749414133804) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664576181) (lf 122606687879206) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 999903581619609754) (lf 900809546275553310) (lf 1062963872007028816) (lf 999903581619609754)) (node (lf 565315) (lf 1080956277062172700) (lf 565315) (lf 565315)) (node (lf 141302345375905) (lf 7822338320538517733428) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153061708313116862) (lf 1004410480452206634) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1089541) (lf 3195187) (lf 1099009165928333422) (lf 1089541)) (node (lf 10994736873683535806474) (lf 927848738507571264) (lf 9002893911361545863218) (lf 10994736873683535806474)) (node (lf 100344827885064449117683724) (lf 7379472335485979164702) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15638012073) (lf 8855365006862502707272) (lf 15638012073) (lf 15638012073))) (node (node (lf 13624270987) (lf 3514795) (lf 9002749775282748817420) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 109960827043868) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 114912724066449) (lf 7527046293573482151976) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203773485263) (lf 1004396184787566604) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 12013756563) (lf 123158389719136) (lf 9002947938064399990804) (lf 12013756563)) (node (lf 12953542829) (lf 1135012668878323776) (lf 12953542829) (lf 12953542829)) (node (lf 1810635) (lf 8265006130714777223212) (lf 1810635) (lf 1810635)) (node (lf 2097396) (lf 130856850292846) (lf 2097396) (lf 2097396))) (node (node (lf 352291) (lf 878304193193394216) (lf 7010528450110397169700) (lf 352291)) (node (lf 125908377215173) (lf 900818886352863260) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 9298239976024551850036) (lf 1876163) (lf 1876163)) (node (lf 141304224686273) (lf 950373882530496562) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 765699906710355976) (lf 11074117765)) (node (lf 24741897609229) (lf 1008916280780783688) (lf 1062963868517138488) (lf 24741897609229)) (node (lf 130305886822541) (lf 7084387480700872769566) (lf 130305886822541) (lf 130305886822541)) (node (lf 15772246187) (lf 8855446073854818779212) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835723) (lf 3285391) (lf 1153025967607234572) (lf 112711552835723)) (node (lf 64325255864357) (lf 954849992085504030) (lf 64325255864357) (lf 64325255864357)) (node (lf 942163) (lf 7600896320263237877800) (lf 942163) (lf 942163)) (node (lf 13577312605488510992464) (lf 1004392886386851854) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563207) (lf 102265520603164) (lf 765703206855852070) (lf 2080563207)) (node (lf 35738356244511) (lf 1008922874427998292) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321741) (lf 9298086849239174463532) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 1004410480049553444) (lf 16846315707) (lf 16846315707))) (node (node (lf 125906229469349) (lf 864785690951942188) (lf 936838887815708708) (lf 125906229469349)) (node (lf 13893165191) (lf 927847081589604380) (lf 13893165191) (lf 13893165191)) (node (lf 7047258149) (lf 9298077849736501100602) (lf 7047258149) (lf 7047258149)) (node (lf 3227913) (lf 127558314950712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 891803995215036551) (lf 3375433) (lf 7674701293364533772296) (lf 891803995215036551)) (node (lf 15906218125) (lf 1008922871206674499) (lf 9003074071839315427408) (lf 15906218125)) (node (lf 131405666967695) (lf 9371810767442782191646) (lf 131405666967695) (lf 131405666967695)) (node (lf 130307900154029) (lf 9371954912317672259668) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9731956875) (lf 3375485) (lf 801728704534691860) (lf 9731956875)) (node (lf 1098977826827436180) (lf 837764098355052588) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1098999269653364932) (lf 7822347321140702724136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852679219) (lf 1004396185324437524) (lf 7852679219) (lf 7852679219))) (node (node (lf 837756402512576650) (lf 139648916504604) (lf 1098976176351641650) (lf 837756402512576650)) (node (lf 12819325087) (lf 918821190502694940) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 8264979113515059462196) (lf 1826911) (lf 1826911)) (node (lf 16980549869) (lf 122606687027238) (lf 16980549869) (lf 16980549869))) (node (node (lf 1368199) (lf 927848737702264884) (lf 1153051257985663012) (lf 1368199)) (node (lf 128107132035271) (lf 1080976068271767580) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 7822320312737077985344) (lf 15369543845) (lf 15369543845)) (node (lf 3473693) (lf 1062972120357503038) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 1062977069569114216) (lf 1335429)) (node (lf 92919941079177) (lf 1080966172667043898) (lf 1153049059365027882) (lf 92919941079177)) (node (lf 15772246155) (lf 7084306415907579953182) (lf 15772246155) (lf 15772246155)) (node (lf 16175145191) (lf 9298167925027583557696) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454313395251101828) (lf 3539285) (lf 882793497290637324) (lf 7379454313395251101828)) (node (lf 7583834153) (lf 1135039060579942512) (lf 7583834153) (lf 7583834153)) (node (lf 114912858317001) (lf 9298113863140357341214) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 950367282642059272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697043081) (lf 107214867136570) (lf 7674647256766074994708) (lf 114908697043081)) (node (lf 12819325107) (lf 927843787484020794) (lf 12819325107) (lf 12819325107)) (node (lf 6510288981) (lf 9371756731943835041836) (lf 6510288981) (lf 6510288981)) (node (lf 16443547861) (lf 122607493185586) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 954852741804097566) (lf 1071984265401319528) (lf 12953329823)) (node (lf 1663171) (lf 837764092583575580) (lf 1663171) (lf 1663171)) (node (lf 1153045214564843680) (lf 9371864822732938641460) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 141304359002337) (lf 1062965521945559082) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4630585349) (lf 3326259) (lf 140753864745076) (lf 4630585349)) (node (lf 15772000427) (lf 1008913531800387648) (lf 1153051258925187122) (lf 15772000427)) (node (lf 130306155323595) (lf 8855211861385427648542) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742795) (lf 8855446071655795523656) (lf 7315742795) (lf 7315742795))) (node (node (lf 1155085) (lf 3309923) (lf 7010528436916257636364) (lf 1155085)) (node (lf 102816485367955) (lf 123154966773788) (lf 102816485367955) (lf 102816485367955)) (node (lf 132506252353737) (lf 8855211866882985787432) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 1004407179904008204) (lf 17114718439) (lf 17114718439))) (node (node (lf 29139004465157) (lf 131954482741360) (lf 1153055654958497812) (lf 29139004465157)) (node (lf 16980074669) (lf 954873081829687368) (lf 16980074669) (lf 16980074669)) (node (lf 1827019) (lf 7527172396562072010796) (lf 1827019) (lf 1827019)) (node (lf 8523849851) (lf 950350791846445092) (lf 8523849851) (lf 8523849851))) (node (node (lf 1400995) (lf 954870334661230632) (lf 9002776810074652622884) (lf 1400995)) (node (lf 8412670172896167502018) (lf 1080962874132037660) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 7822284280641524072506) (lf 1892547) (lf 1892547)) (node (lf 17248821441) (lf 1071972721737187378) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13221798021) (lf 3350935) (lf 6567779555349635563528) (lf 13221798021)) (node (lf 7315234853) (lf 954875282128011340) (lf 140753058463800) (lf 7315234853)) (node (lf 8707800064226900869260) (lf 7822257243650597011486) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727060930637) (lf 9372026965513663807564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112711552835717) (lf 3482023) (lf 8707908114877520871436) (lf 112711552835717)) (node (lf 11363716797751741530132) (lf 1144001176435408926) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990867) (lf 9297996775047603634216) (lf 1990867) (lf 1990867)) (node (lf 141303419363561) (lf 116008006647822) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1212552) (lf 107215269134364) (lf 801734202898137130) (lf 1212552)) (node (lf 1432179870104240158) (lf 1080987065535823968) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 8389369941) (lf 9371900847131911159852) (lf 8389369941) (lf 8389369941)) (node (lf 1711436586065756268) (lf 1044957720103157796) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 8412526040113757855906) (lf 918841537910636588) (lf 1098968476816965668) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 1135012667535654940) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564549) (lf 8265096210403906191418) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 130856849883192) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740205152082650513412) (lf 3162443) (lf 8781587002582412951560) (lf 9740205152082650513412)) (node (lf 16040419495) (lf 1135023665269669972) (lf 1153051262549065832) (lf 16040419495)) (node (lf 8191291231262545068174) (lf 8265042151815214858270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091597) (lf 9298240000213807661152) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10671497359) (lf 3473789) (lf 140748226986004) (lf 10671497359)) (node (lf 1458342) (lf 954857688666898476) (lf 1458342) (lf 1458342)) (node (lf 9003002017000365523092) (lf 8855392010868080934952) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1126034063570387122) (lf 950363984912433172) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 1279072873654468628) (lf 756691603313459230) (lf 114359947362360) (lf 1279072873654468628)) (node (lf 140200551866527) (lf 1080950779503951900) (lf 140200551866527) (lf 140200551866527)) (node (lf 778271) (lf 7379562419573154644020) (lf 778271) (lf 778271)) (node (lf 2089087) (lf 1062965521677123622) (lf 2089087) (lf 2089087))) (node (node (lf 2751782949) (lf 1008913530995081268) (lf 1044926379994841126) (lf 2751782949)) (node (lf 114912455598217) (lf 1008919572671741980) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 9371846814931498893376) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 140751649882174) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 1062972120760156228) (lf 155653)) (node (lf 7046766631) (lf 878307492936286266) (lf 1153019372550635562) (lf 7046766631)) (node (lf 1044945627757707400) (lf 1135023662652096540) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040911047) (lf 9298077853035035983936) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499207) (lf 3490125) (lf 6051198665889813790732) (lf 110510650499207)) (node (lf 16040583335) (lf 1144030866671910996) (lf 16040583335) (lf 16040583335)) (node (lf 44535523156041) (lf 8265060166213724373022) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127393965) (lf 116009483362340) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10671480967) (lf 3408255) (lf 7674584206371291693076) (lf 10671480967)) (node (lf 171528109367348) (lf 837768496401563700) (lf 171528109367348) (lf 171528109367348)) (node (lf 680007) (lf 9371954888128416448552) (lf 680007) (lf 680007)) (node (lf 13724904574675183108148) (lf 1062972117538930708) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 34636696838159) (lf 810734798842003486) (lf 936853186835775550) (lf 34636696838159)) (node (lf 1581121) (lf 837761893560287260) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 8855301945472603127860) (lf 1843297) (lf 1843297)) (node (lf 14093884494345342271550) (lf 140751649685542) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597575) (lf 3391789) (lf 140753059340392) (lf 1597575)) (node (lf 127554691580068) (lf 1144016570873266234) (lf 882803388063350834) (lf 127554691580068)) (node (lf 42336231399437) (lf 8264898036627138740254) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145189) (lf 7600977402648716738632) (lf 16175145189) (lf 16175145189))) (node (node (lf 5033517067) (lf 3539291) (lf 6272631652368769122316) (lf 5033517067)) (node (lf 167133284139048) (lf 1144052856904466556) (lf 167133284139048) (lf 167133284139048)) (node (lf 132505178595529) (lf 9298239963929923944478) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194347) (lf 1098994316682887176) (lf 16175194347) (lf 16175194347))) (node (node (lf 936836693155233932) (lf 116557896908835) (lf 936830091722686484) (lf 936836693155233932)) (node (lf 12550824091) (lf 1144016569598197818) (lf 12550824091) (lf 12550824091)) (node (lf 761883) (lf 8855274919476792344620) (lf 761883) (lf 761883)) (node (lf 134705544077493) (lf 122608298491966) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 12953329809) (lf 1134996726899245086) (lf 140753864228980) (lf 12953329809)) (node (lf 46734143692805) (lf 954857684640038940) (lf 46734143692805) (lf 46734143692805)) (node (lf 876647) (lf 8265096207105371308084) (lf 876647) (lf 876647)) (node (lf 141304358904033) (lf 1099000916034355242) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 4630683653) (lf 3178809) (lf 8707493781512778776584) (lf 4630683653)) (node (lf 15772115115) (lf 1144019866924613667) (lf 1062953972912341048) (lf 15772115115)) (node (lf 130306155323589) (lf 7379508364282998194206) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846266603) (lf 8265069198701746569292) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652997285959254020) (lf 3309929) (lf 801717703244398604) (lf 9887652997285959254020)) (node (lf 31339638579237) (lf 774706006990356510) (lf 31339638579237) (lf 31339638579237)) (node (lf 8265082710607389065360) (lf 8264952085320225423400) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 62129856946257) (lf 1071979316256817164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12147925139) (lf 86863767650332) (lf 855774099891798052) (lf 12147925139)) (node (lf 105565599989932) (lf 927853683088670796) (lf 105565599989932) (lf 105565599989932)) (node (lf 1728667) (lf 9371846803936382615596) (lf 1728667) (lf 1728667)) (node (lf 17114833147) (lf 1004400584444756004) (lf 17114833147) (lf 17114833147))) (node (node (lf 88255274414894044227608610) (lf 1135014319756378152) (lf 7674647265562168016932) (lf 88255274414894044227608610)) (node (lf 1630279) (lf 954865381221548060) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 7822320309438543102010) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 116011227922488) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3547567) (lf 7674593206973476683784) (lf 2617368583)) (node (lf 130303739125925) (lf 954876383787122766) (lf 1153051259730493502) (lf 130303739125925)) (node (lf 61028331806795) (lf 7379562407478526738462) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630630956) (lf 9371900865823608832078) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918828891447050372) (lf 3277173) (lf 765699907113009166) (lf 918828891447050372)) (node (lf 99517816152213) (lf 918826692624613416) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632900) (lf 9371810772940340330536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303419347153) (lf 1071972719321268238) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3959660571) (lf 116561319460892) (lf 1062942981286101034) (lf 3959660571)) (node (lf 1581247) (lf 1144052853481914492) (lf 1581247) (lf 1581247)) (node (lf 15101305045) (lf 9372026947921477763116) (lf 15101305045) (lf 15101305045)) (node (lf 17249050875) (lf 1098994318561935396) (lf 17249050875) (lf 17249050875))) (node (node (lf 1324080283297005574) (lf 1135001675037114412) (lf 1153025969217847332) (lf 1324080283297005574)) (node (lf 99135164195684672269221896) (lf 1008916274136809500) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241477) (lf 9298167921729048674362) (lf 15638241477) (lf 15638241477)) (node (lf 3227925) (lf 950367286265937982) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 1044951125986181200) (lf 155659)) (node (lf 2751766537) (lf 954865386523361338) (lf 140748897321002) (lf 2751766537)) (node (lf 5302231115) (lf 1144037459110920220) (lf 5302231115) (lf 5302231115)) (node (lf 1908841) (lf 8855365002464456196160) (lf 1908841) (lf 1908841))) (node (node (lf 92918464454789) (lf 3539279) (lf 8707529812508821061644) (lf 92918464454789)) (node (lf 130854635782310) (lf 1080987068958376032) (lf 130854635782310) (lf 130854635782310)) (node (lf 62127843434569) (lf 7822347315643144585246) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368015970476) (lf 1004392885984198664) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 79724190736521) (lf 13087408156) (lf 6567806583544469602324) (lf 79724190736521)) (node (lf 1531963) (lf 1008905282241953844) (lf 1531963) (lf 1531963)) (node (lf 974919) (lf 7084360466799689891884) (lf 974919) (lf 974919)) (node (lf 16443662549) (lf 140752454844436) (lf 16443662549) (lf 16443662549))) (node (node (lf 10551960982613777367054) (lf 837756396606275614) (lf 1062957274937262148) (lf 10551960982613777367054)) (node (lf 17248559295) (lf 927833887449874460) (lf 17248559295) (lf 17248559295)) (node (lf 1585320401457348688) (lf 8265042163909842763828) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 1153061709118554334) (lf 950363986388828202) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1335443) (lf 3309873) (lf 140753327775852) (lf 1335443)) (node (lf 58827831861259) (lf 918839882200645667) (lf 140749434191922) (lf 58827831861259)) (node (lf 59928820162573) (lf 6641602572536254922782) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175145161) (lf 9371864833728054919240) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624254603) (lf 3440993) (lf 7674584201973245181964) (lf 13624254603)) (node (lf 11289668610479358230546) (lf 98965710602268) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 132505178595473) (lf 6862963506918730334248) (lf 132505178595473) (lf 132505178595473)) (node (lf 140203907735759) (lf 122606285062156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3422724115) (lf 123154966773795) (lf 1153025968144105492) (lf 3422724115)) (node (lf 105015911276699) (lf 954868683783176256) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608356753915930) (lf 7527136367765052981292) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985321) (lf 127558315409512) (lf 17248985321) (lf 17248985321))) (node (node (lf 1008911880453079184) (lf 774711505823563816) (lf 8560036937906308562980) (lf 1008911880453079184)) (node (lf 117111747322053) (lf 1144008871808172060) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 8855446060660679245876) (lf 1892581) (lf 1892581)) (node (lf 17249050849) (lf 122607492333618) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11074084997) (lf 3309881) (lf 7674512142180183867400) (lf 11074084997)) (node (lf 3020251173) (lf 918844288233209928) (lf 1098986069003108408) (lf 3020251173)) (node (lf 130306155323533) (lf 8855247890182446678046) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943819) (lf 8855392030659290234956) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121271134789636) (lf 3244397) (lf 1098955282677432332) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 900806796556959774) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609772716176) (lf 7084387486198430908456) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7584194665) (lf 950340894765252622) (lf 7584194665) (lf 7584194665))) (node (node (lf 14295670933) (lf 94568939094044) (lf 1071946882005975076) (lf 14295670933)) (node (lf 138550948823212) (lf 1135019265948090444) (lf 138550948823212) (lf 138550948823212)) (node (lf 9224371956932425629850) (lf 8855355984270085161004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 950363985986175012) (lf 17114816755) (lf 17114816755))) (node (node (lf 99517413531813) (lf 878300894926897196) (lf 9002812838871671652388) (lf 99517413531813)) (node (lf 15503794375) (lf 1144016568389681180) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 9371846811632964010042) (lf 7315726437) (lf 7315726437)) (node (lf 3318163) (lf 116012436029496) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3260741) (lf 936823494652919816) (lf 11208351879)) (node (lf 11611185293) (lf 1144027568137027662) (lf 1153052359644790852) (lf 11611185293)) (node (lf 100949364644900102929465358) (lf 8265006123018195828766) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057873101) (lf 9372081009808703979598) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789794823) (lf 3449251) (lf 9002812826777043746830) (lf 43432789794823)) (node (lf 16443154597) (lf 1134999474738790440) (lf 16443154597) (lf 16443154597)) (node (lf 121510330671253) (lf 7822338313941447966760) (lf 121510330671253) (lf 121510330671253)) (node (lf 1153054011731837136) (lf 1004392886789505044) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12550660251) (lf 131954482479132) (lf 97867272749106) (lf 12550660251)) (node (lf 17114341567) (lf 837756396002066460) (lf 17114341567) (lf 17114341567)) (node (lf 16980353237) (lf 7527109350565335220276) (lf 16980353237) (lf 16980353237)) (node (lf 17249050869) (lf 950352991003951142) (lf 17249050869) (lf 17249050869))) (node (node (lf 1384615) (lf 837768497676632116) (lf 1153035864822644772) (lf 1384615)) (node (lf 99135754527527676485861384) (lf 927853678659469340) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 9372080998813587701818) (lf 15906676901) (lf 15906676901)) (node (lf 3375389) (lf 1044951124778221630) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1106053) (lf 3260711) (lf 1071972723750453328) (lf 1106053)) (node (lf 3825541129) (lf 1008908577555374138) (lf 8707746001783609655338) (lf 3825541129)) (node (lf 13758980235) (lf 6346436652957855711262) (lf 13758980235) (lf 13758980235)) (node (lf 13282128667113555558440) (lf 9298113881832055013440) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 13490069641) (lf 3424597) (lf 765699906978791436) (lf 13490069641)) (node (lf 4362444841) (lf 1144037461594194016) (lf 4362444841) (lf 4362444841)) (node (lf 62128917192781) (lf 9371873817837565493278) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856929871) (lf 116007603994632) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 114908697059465) (lf 107213927612460) (lf 1153014973027663892) (lf 114908697059465)) (node (lf 11585104751532957909018) (lf 864793392700719162) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728711) (lf 8264952087519248678956) (lf 1728711) (lf 1728711)) (node (lf 16980549861) (lf 116009886548010) (lf 16980549861) (lf 16980549861))) (node (node (lf 999903581619609742) (lf 900827138461597726) (lf 1098992669026058320) (lf 999903581619609742)) (node (lf 614467) (lf 1134999473395925020) (lf 614467) (lf 614467)) (node (lf 1153045214564942032) (lf 8265060178308352278580) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1148555359906676926) (lf 950373881993625642) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3227955) (lf 140753461993582) (lf 872488965)) (node (lf 90068884532266470469812234) (lf 954868685058244672) (lf 9002947954557074407474) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947084) (lf 7527046288075924013086) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8855486620552901755048) (lf 8265096218100487585864) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11476885643) (lf 3539297) (lf 1153011673955860492) (lf 11476885643)) (node (lf 12550840499) (lf 112159850332188) (lf 12550840499) (lf 12550840499)) (node (lf 132506252353741) (lf 7600833269868454576168) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 1004400582834143244) (lf 17114718443) (lf 17114718443))) (node (node (lf 945853788618653843) (lf 131951059927075) (lf 9003074038853966594068) (lf 945853788618653843)) (node (lf 16980123835) (lf 1144019868133081152) (lf 16980123835) (lf 16980123835)) (node (lf 2056413) (lf 8855301941074556616748) (lf 2056413) (lf 2056413)) (node (lf 1999080) (lf 134155385176180) (lf 1999080) (lf 1999080))) (node (node (lf 417827) (lf 878307491728326696) (lf 7231889378995314442276) (lf 417827)) (node (lf 117111478853765) (lf 918833285130780700) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 9372026952319524274228) (lf 1876131) (lf 1876131)) (node (lf 141304224555201) (lf 1044951123972915250) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13221601413) (lf 3506491) (lf 87970057486344) (lf 13221601413)) (node (lf 59926403964965) (lf 1135017070347386952) (lf 1098992666072973368) (lf 59926403964965)) (node (lf 130306960629901) (lf 7379535385880762466334) (lf 130306960629901) (lf 130306960629901)) (node (lf 9224444023324234301610) (lf 9298167931624653324364) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 3342703) (lf 7674728317161321299980) (lf 95117487743109)) (node (lf 64325255864341) (lf 1008893187614048286) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 7822257249148155150376) (lf 679955) (lf 679955)) (node (lf 132507192107241) (lf 950352989393338382) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10805747849) (lf 102259078152220) (lf 91270202982438) (lf 10805747849)) (node (lf 69823350956091) (lf 1080980468466057300) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 8265096202707324796972) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 950373881590972452) (lf 16846250171) (lf 16846250171))) (node (node (lf 99517413499013) (lf 878307491996762156) (lf 1044925280483213348) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 954868679756480540) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 9371864826031473524794) (lf 7852630117) (lf 7852630117)) (node (lf 3293449) (lf 129756532932664) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122313) (lf 3408201) (lf 7674728314962298044424) (lf 1122313)) (node (lf 1062944631225090188) (lf 1008922877850550356) (lf 1153051260938453072) (lf 1062944631225090188)) (node (lf 131405532717255) (lf 7527172388865490616350) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104396091621) (lf 9298239993616737894484) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 87420906365063) (lf 3391869) (lf 87970862792724) (lf 87420906365063)) (node (lf 12819259559) (lf 864785696119324716) (lf 12819259559) (lf 12819259559)) (node (lf 990909030104334484) (lf 8265069178910537269288) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986896947) (lf 950357387842568212) (lf 7986896947) (lf 7986896947))) (node (node (lf 51129237020685) (lf 139651063988252) (lf 140749435043890) (lf 51129237020685)) (node (lf 17114325179) (lf 927828389891653660) (lf 17114325179) (lf 17114325179)) (node (lf 794719) (lf 8855274923874838855732) (lf 794719) (lf 794719)) (node (lf 16980549853) (lf 950367284655325222) (lf 16980549853) (lf 16980549853))) (node (node (lf 1892519) (lf 1008905279020367907) (lf 1153052357497307172) (lf 1892519)) (node (lf 114912455614601) (lf 1135019264605519900) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 8265042170506912530496) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490077) (lf 1071972722542493758) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 1062977070374420584) (lf 1597573)) (node (lf 128104447402149) (lf 1080971125435793466) (lf 9003074050948594499626) (lf 128104447402149)) (node (lf 8634004080183119200394) (lf 7379454321087469649950) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789404873) (lf 9371954901322555981888) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1006739467) (lf 3359063) (lf 1044923083876270092) (lf 1006739467)) (node (lf 167130062749736) (lf 1144046259834699888) (lf 167130062749736) (lf 167130062749736)) (node (lf 123709085573325) (lf 9371900839435329765406) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 950373879711924232) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 114909770817677) (lf 105564056191040) (lf 8707664924895688933396) (lf 114909770817677)) (node (lf 12819325099) (lf 954865385248292922) (lf 12819325099) (lf 12819325099)) (node (lf 5973385289) (lf 7084387488397454164012) (lf 5973385289) (lf 5973385289)) (node (lf 16443547829) (lf 10738098232) (lf 16443547829) (lf 16443547829))) (node (node (lf 15100813471) (lf 954870333990141982) (lf 1071986464424575084) (lf 15100813471)) (node (lf 1613893) (lf 864785690750451740) (lf 1613893) (lf 1613893)) (node (lf 843877) (lf 8265069185507607035956) (lf 843877) (lf 843877)) (node (lf 141304359002305) (lf 1062972119015325738) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1409392645) (lf 3391797) (lf 720652915320127496) (lf 1409392645)) (node (lf 102815948431499) (lf 1080969474624847936) (lf 9003083062545895768114) (lf 102815948431499)) (node (lf 114912724082829) (lf 9297933719155262193694) (lf 114912724082829) (lf 114912724082829)) (node (lf 7315742763) (lf 9371954905720602493000) (lf 7315742763) (lf 7315742763))) (node (node (lf 24740957888523) (lf 3342691) (lf 7231889365801174908940) (lf 24740957888523)) (node (lf 12550824083) (lf 131951059927068) (lf 12550824083) (lf 12550824083)) (node (lf 123709085524113) (lf 9297933724652820332584) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114718415) (lf 1004410478438940684) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190509573) (lf 138549405024380) (lf 747687708834709540) (lf 46731190509573)) (node (lf 12953493677) (lf 1008916277358231624) (lf 12953493677) (lf 12953493677)) (node (lf 2056415) (lf 7600959372857044434988) (lf 2056415) (lf 2056415)) (node (lf 8389615723) (lf 1004393987374891044) (lf 8389615723) (lf 8389615723))) (node (node (lf 1466531) (lf 1008898686447255592) (lf 1153014974101405732) (lf 1466531)) (node (lf 7822338331541218279556) (lf 1135006070465789980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 8265006138411358617658) (lf 1892515) (lf 1892515)) (node (lf 141303419248833) (lf 1098994319501459506) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 7231862348606289805445) (lf 3375425) (lf 7010501413119470108680) (lf 7231862348606289805445)) (node (lf 7315234829) (lf 954875284275494988) (lf 1099008059235991608) (lf 7315234829)) (node (lf 8707854109071898132620) (lf 8264979101420431556638) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930605) (lf 9372081008709192351820) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 774698310208405636) (lf 3506545) (lf 9003074034455920082956) (lf 774698310208405636)) (node (lf 11363716796102272647188) (lf 774711504548495400) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1728659) (lf 9371783751342576058408) (lf 1728659) (lf 1728659)) (node (lf 132507192074449) (lf 122605076414478) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1310856) (lf 109964249595932) (lf 93469226237994) (lf 1310856)) (node (lf 12953575611) (lf 1135030261064368224) (lf 12953575611) (lf 12953575611)) (node (lf 6241820701) (lf 8855446056262632734764) (lf 6241820701) (lf 6241820701)) (node (lf 1711436586065756252) (lf 1062965521542905892) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 8412490009117514285188) (lf 927848737165393964) (lf 140748494667812) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 1144019866924613660) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564517) (lf 8855392020763685584954) (lf 7852564517) (lf 7852564517)) (node (lf 3293453) (lf 134154579509304) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188989886728839174) (lf 3244363) (lf 9002947931467330224136) (lf 1188989886728839174)) (node (lf 12819193999) (lf 1135023667417153620) (lf 1153052362329145452) (lf 12819193999)) (node (lf 8781650092566125297806) (lf 8855337962174994251806) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139104396091565) (lf 9372026976508780085344) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113810124972175) (lf 3506557) (lf 6272631656766815633428) (lf 113810124972175)) (node (lf 1556646) (lf 1008900884195442732) (lf 1556646) (lf 1556646)) (node (lf 729171) (lf 9298113868637915480104) (lf 729171) (lf 729171)) (node (lf 2007157) (lf 950367283447365652) (lf 2007157) (lf 2007157))) (node (node (lf 1279072873654468620) (lf 878294296917508126) (lf 127554087092280) (lf 1279072873654468620)) (node (lf 1564831) (lf 1134993975837704220) (lf 1564831) (lf 1564831)) (node (lf 1843423) (lf 7527136372163099492404) (lf 1843423) (lf 1843423)) (node (lf 69826975227967) (lf 1062972118746890278) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 31338833174565) (lf 1080971125033140276) (lf 1153051258119880742) (lf 31338833174565)) (node (lf 128106595131529) (lf 1135020364117164060) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449927719) (lf 7600977398250670227520) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 140752455188542) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 1071972722945146948) (lf 286725)) (node (lf 31338833174537) (lf 900827140340645946) (lf 855777391849963562) (lf 31338833174537)) (node (lf 1044949476249747592) (lf 1144030862041055260) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040911015) (lf 9371864829330008408128) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342520455) (lf 3359055) (lf 6272559594774731063308) (lf 11342520455)) (node (lf 16040386703) (lf 1080987063388209187) (lf 16040386703) (lf 16040386703)) (node (lf 53331750412365) (lf 8855355976573503766558) (lf 53331750412365) (lf 53331750412365)) (node (lf 9298240007368016167116) (lf 1004379691844468744) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 13892706439) (lf 3441023) (lf 8707601874500905631764) (lf 13892706439)) (node (lf 171527639564328) (lf 864790094165835828) (lf 171527639564328) (lf 171527639564328)) (node (lf 974931) (lf 9298239969427482083368) (lf 974931) (lf 974931)) (node (lf 112434676543674628493180980) (lf 1071972719723921428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960965571011592206) (lf 878300893987373086) (lf 1098982773421408318) (lf 10551960965571011592206)) (node (lf 4362592313) (lf 864783491727163420) (lf 4362592313) (lf 4362592313)) (node (lf 12986944728738600517712) (lf 9298023803242437673012) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 115457101795695841518534718) (lf 950357389318963242) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 1204363) (lf 3178801) (lf 1071986467847127148) (lf 1204363)) (node (lf 127554691580040) (lf 1144016568389754938) (lf 936846584397103154) (lf 127554691580040)) (node (lf 59928551710733) (lf 8855193846986918133790) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241481) (lf 7822338331533634011208) (lf 15638241481) (lf 15638241481))) (node (node (lf 9597722763) (lf 3318163) (lf 6567779557548658819084) (lf 9597722763)) (node (lf 1369155863667114024) (lf 86871082516508) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 114912858284177) (lf 9372026940224896368670) (lf 114912858284177) (lf 114912858284177)) (node (lf 140203907735783) (lf 140752454746120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 936836693155233928) (lf 116559172468820) (lf 1062930883168108564) (lf 936836693155233928)) (node (lf 16845856947) (lf 900825488254632000) (lf 16845856947) (lf 16845856947)) (node (lf 1007691) (lf 9297996777246626889772) (lf 1007691) (lf 1007691)) (node (lf 9298262528114529304756) (lf 114359947386960) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 15100813457) (lf 1135014319085289502) (lf 6567788577942053109796) (lf 15100813457)) (node (lf 97926681079912863791333380) (lf 1008900880973791260) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 8855392017465150701620) (lf 942183) (lf 942183)) (node (lf 141304358904001) (lf 140751649718314) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 4630814725) (lf 3211577) (lf 7674485120582419595272) (lf 4630814725)) (node (lf 129205167022219) (lf 1144019869408149568) (lf 140750239547448) (lf 129205167022219)) (node (lf 114912724033677) (lf 7527082316872943042590) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726091) (lf 8855365009061525962828) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797121270128132100) (lf 3342697) (lf 9002812825677532119052) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 810734804009386014) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855378520966094717072) (lf 8855247895680004816936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7584211053) (lf 1098994316951322636) (lf 7584211053) (lf 7584211053))) (node (node (lf 14295408787) (lf 86865915133980) (lf 936838893184614436) (lf 14295408787)) (node (lf 1135012671697354924) (lf 954875280852942924) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 2056395) (lf 7600977387255553949740) (lf 2056395) (lf 2056395)) (node (lf 16980599027) (lf 90165523972132) (lf 16980599027) (lf 16980599027))) (node (node (lf 88255274378863047984037892) (lf 1144006675268616232) (lf 8560090981101837107236) (lf 88255274378863047984037892)) (node (lf 5302198343) (lf 1008908577555300380) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 8265042167208377647162) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 122608297689144) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3178821) (lf 7674611221371986198536) (lf 9597689991)) (node (lf 11611234445) (lf 1008919579315667022) (lf 8707800059272789360708) (lf 11611234445)) (node (lf 61028331806735) (lf 7527136360068471586846) (lf 61028331806735) (lf 61028331806735)) (node (lf 110016382146554406048989228) (lf 8855446074954330406990) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 3309941) (lf 87970460139534) (lf 918828891648401540)) (node (lf 134702322573477) (lf 954855489643642920) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762089264516544363790356) (lf 7527172394363048755240) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419314385) (lf 140751649488910) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3959676955) (lf 123156241842204) (lf 1071950180540858410) (lf 3959676955)) (node (lf 12953575583) (lf 756691601501437980) (lf 12953575583) (lf 12953575583)) (node (lf 15101305037) (lf 9372080991117006307372) (lf 15101305037) (lf 15101305037)) (node (lf 16980599029) (lf 1099000915631702052) (lf 16980599029) (lf 16980599029))) (node (node (lf 1324114368224616482) (lf 1135014320024813612) (lf 1153029267752779812) (lf 1324114368224616482)) (node (lf 99135754491495030974873608) (lf 1080973869248479260) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241445) (lf 9371954898024021098554) (lf 15638241445) (lf 15638241445)) (node (lf 3277077) (lf 1004410481794383934) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 548875) (lf 3162407) (lf 1062963868517163088) (lf 548875)) (node (lf 7046766629) (lf 954870335869190202) (lf 8707718980185845383210) (lf 7046766629)) (node (lf 99740291179273090748661770) (lf 1135039055815114780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129453998121) (lf 9298086860234290741312) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 11342520453) (lf 3178833) (lf 9002677717688710758412) (lf 11342520453)) (node (lf 130853293572238) (lf 1135030262339436640) (lf 130853293572238) (lf 130853293572238)) (node (lf 62128917192783) (lf 8265069173412979130398) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298226494919463764140) (lf 950350789967396872) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520417992845) (lf 89620802043934) (lf 765693304271880212) (lf 88520417992845)) (node (lf 34638576115755) (lf 1080962876280012852) (lf 34638576115755) (lf 34638576115755)) (node (lf 581655) (lf 7379508371979579588652) (lf 581655) (lf 581655)) (node (lf 16443662517) (lf 116009483894820) (lf 16443662517) (lf 16443662517))) (node (node (lf 105014166282383) (lf 878304192522305566) (lf 140750643003460) (lf 105014166282383)) (node (lf 17248559265) (lf 954855485616750620) (lf 17248559265) (lf 17248559265)) (node (lf 1585320401457315920) (lf 9298059832039456702516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153061709118423230) (lf 1004407181917274154) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1597587) (lf 3326257) (lf 140753327874156) (lf 1597587)) (node (lf 10994520700901422022666) (lf 918841539252813888) (lf 9002866889763781591090) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 6862963501421172195358) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175145129) (lf 7822347338732888768584) (lf 16175145129) (lf 16175145129))) (node (node (lf 10403045515) (lf 3473761) (lf 8707601870102859120652) (lf 10403045515)) (node (lf 11289920815357093109794) (lf 102264245534748) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 123709085556937) (lf 7084324435803647606824) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1004392886252634124) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 123156242235488) (lf 9002893894868871446548) (lf 10403094675)) (node (lf 9224227823600260169882) (lf 1008911879311720512) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 7600923344060025405484) (lf 1827037) (lf 1827037)) (node (lf 17181868264) (lf 129756533358700) (lf 17181868264) (lf 17181868264))) (node (node (lf 303139) (lf 878296496611885096) (lf 6567806592340562624548) (lf 303139)) (node (lf 125907840344261) (lf 837768490630152220) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 9298167918430513791028) (lf 1925349) (lf 1925349)) (node (lf 17249050817) (lf 950367285460631602) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 9002677715489687502856) (lf 13221568645)) (node (lf 3020251149) (lf 927851487487967304) (lf 140750642249784) (lf 3020251149)) (node (lf 130306960629957) (lf 9297969747952281223198) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040943787) (lf 9298113888429124780108) (lf 16040943787) (lf 16040943787))) (node (node (lf 95117487743115) (lf 3309933) (lf 140746884055052) (lf 95117487743115)) (node (lf 64324987412501) (lf 918821195066474526) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728595) (lf 7379535391378320605224) (lf 1728595) (lf 1728595)) (node (lf 7584194641) (lf 122606285078542) (lf 7584194641) (lf 7584194641))) (node (node (lf 954862087049461892) (lf 107213926793244) (lf 1098968479770247204) (lf 954862087049461892)) (node (lf 138551351476396) (lf 1144026465202847820) (lf 138551351476396) (lf 138551351476396)) (node (lf 1810525) (lf 9298077842039919706156) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 1004407181514620964) (lf 17114816747) (lf 17114816747))) (node (node (lf 95119098552453) (lf 864785690750451747) (lf 1153019372147982372) (lf 95119098552453)) (node (lf 13490512007) (lf 900825483422728220) (lf 13490512007) (lf 13490512007)) (node (lf 7852597349) (lf 7822338323837052616762) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 122609505796152) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3293509) (lf 1098953083654176776) (lf 13355835527)) (node (lf 15906218149) (lf 1008922871206674467) (lf 1153049061915164752) (lf 15906218149)) (node (lf 100949364644900102929432590) (lf 8855301933377975222302) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873069) (lf 8855446078252865290324) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1216014781350232070) (lf 3187075) (lf 738678309751390228) (lf 1216014781350232070)) (node (lf 16443154581) (lf 1144006673993547816) (lf 16443154581) (lf 16443154581)) (node (lf 134705007206549) (lf 8265060171711282511912) (lf 134705007206549) (lf 134705007206549)) (node (lf 1153054011731804368) (lf 950350790772703252) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12550627475) (lf 138549404860444) (lf 936846589766008882) (lf 12550627475)) (node (lf 140200686117023) (lf 864777994168942620) (lf 140200686117023) (lf 140200686117023)) (node (lf 16980353229) (lf 7600896326860307644468) (lf 16980353229) (lf 16980353229)) (node (lf 17249050861) (lf 950357389050527782) (lf 17249050861) (lf 17249050861))) (node (node (lf 15503532199) (lf 837768491234181172) (lf 1153049058962374692) (lf 15503532199)) (node (lf 128106595147973) (lf 954875276826345500) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 7527172407557188288576) (lf 16443547845) (lf 16443547845)) (node (lf 3391773) (lf 1044957721847988286) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 140751650029648) (lf 1138821)) (node (lf 7046897705) (lf 1008913531397734458) (lf 1153029268155433002) (lf 7046897705)) (node (lf 15772278987) (lf 6641584558137745408030) (lf 15772278987) (lf 15772278987)) (node (lf 13282160193960348811304) (lf 9371900858127027437632) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 110512261177481) (lf 3473749) (lf 801728703997820940) (lf 110512261177481)) (node (lf 7583670313) (lf 1144037459110920259) (lf 7583670313) (lf 7583670313)) (node (lf 62128917192777) (lf 8265096195010743402526) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856897103) (lf 122604673761288) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 114909770817679) (lf 107214464483380) (lf 801722101290909716) (lf 114909770817679)) (node (lf 11585104751532957843482) (lf 900822189719748666) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1827015) (lf 8855247897879028072492) (lf 1827015) (lf 1827015)) (node (lf 16980549845) (lf 122606956314666) (lf 16980549845) (lf 16980549845))) (node (node (lf 999903581552459918) (lf 918841536971112478) (lf 140751448309840) (lf 999903581552459918)) (node (lf 1614019) (lf 1144006672784883740) (lf 1614019) (lf 1614019)) (node (lf 1013431976714698912) (lf 8855355988668131672116) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17249067261) (lf 1004417077522071594) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1409359877) (lf 3277107) (lf 140753462091886) (lf 1409359877)) (node (lf 12550774955) (lf 954870336271843392) (lf 1153035865762168882) (lf 12550774955)) (node (lf 100344827939107644646129676) (lf 7822194193255813709854) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1925227) (lf 8855392028460266979400) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3162467) (lf 6567806579146423091212) (lf 13624500363)) (node (lf 12148170899) (lf 113259361976348) (lf 12148170899) (lf 12148170899)) (node (lf 123709085556881) (lf 7822194198753371848744) (lf 123709085556881) (lf 123709085556881)) (node (lf 16040943823) (lf 122604942196748) (lf 16040943823) (lf 16040943823))) (node (node (lf 1220629) (lf 131952335257712) (lf 1153051256911921172) (lf 1220629)) (node (lf 12550840493) (lf 918844284810657864) (lf 12550840493) (lf 12550840493)) (node (lf 1810587) (lf 9298023798844391161900) (lf 1810587) (lf 1810587)) (node (lf 2097384) (lf 17181597856) (lf 2097384) (lf 2097384))) (node (node (lf 1351843) (lf 918841537642201128) (lf 7674611236765148987428) (lf 1351843)) (node (lf 125908377247941) (lf 954862082686615580) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 9372080995515052818484) (lf 1925351) (lf 1925351)) (node (lf 17248952545) (lf 1062965522482430002) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 11074183301) (lf 3522875) (lf 936836692550746120) (lf 11074183301)) (node (lf 59926403964941) (lf 1144024269602144328) (lf 140751447654456) (lf 59926403964941)) (node (lf 8707854109071898132676) (lf 7527109338470707314718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1941613) (lf 9371954907919625748556) (lf 1941613) (lf 1941613))) (node (node (lf 112709673787525) (lf 3375473) (lf 1153029266142167052) (lf 112709673787525)) (node (lf 64324987297813) (lf 1080950781652107294) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 8264979106917989695528) (lf 1745107) (lf 1745107)) (node (lf 141303419363565) (lf 1004396184921784334) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10738630792) (lf 107214866432028) (lf 1044926383753330726) (lf 10738630792)) (node (lf 69823350956063) (lf 1135023663994601556) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321693) (lf 8855392013067104190508) (lf 6510321693) (lf 6510321693)) (node (lf 2072701) (lf 1004417077119418404) (lf 2072701) (lf 2072701))) (node (node (lf 125906229502117) (lf 900814494413422636) (lf 1062939679261130788) (lf 125906229502117)) (node (lf 1646665) (lf 1008911876090232860) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7822347331036307374138) (lf 7315693637) (lf 7315693637)) (node (lf 3326217) (lf 129757338239032) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188972292462395396) (lf 3424585) (lf 8560226073697495678984) (lf 1188972292462395396)) (node (lf 12819194023) (lf 1080980469741125716) (lf 1153052360450097232) (lf 12819194023)) (node (lf 131405532684431) (lf 7600959365160463040542) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507057823949) (lf 9372026969911710318676) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9731956871) (lf 3416479) (lf 1062937482922655764) (lf 9731956871)) (node (lf 12752142502) (lf 900814493138354220) (lf 12752142502) (lf 12752142502)) (node (lf 1098999269653364884) (lf 9371873823335123632168) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662515) (lf 116008409301012) (lf 16443662515) (lf 16443662515))) (node (node (lf 1279038238836817932) (lf 756691601501478942) (lf 104464342564920) (lf 1279038238836817932)) (node (lf 12819325087) (lf 954849988058529820) (lf 12819325087) (lf 12819325087)) (node (lf 778319) (lf 9297996781644673400884) (lf 778319) (lf 778319)) (node (lf 16980484317) (lf 1044951123167608870) (lf 16980484317) (lf 16980484317))) (node (node (lf 15503515783) (lf 1008905283517022260) (lf 1153055656032239652) (lf 15503515783)) (node (lf 128106595147913) (lf 1144026463994478620) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 8855337980866691924032) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 1071979319612260414) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138823) (lf 3260715) (lf 1071984268823871592) (lf 1138823)) (node (lf 128104447402121) (lf 1135009371618508858) (lf 1153051258388316202) (lf 128104447402121)) (node (lf 1679437) (lf 7527028273677414498334) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 9298239982621621616704) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2885787659) (lf 3359067) (lf 1062937482385784844) (lf 2885787659)) (node (lf 1369155863667114024) (lf 1144052852273938467) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 132505178595533) (lf 8855446048566051340318) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573222) (lf 1004417075240370184) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 114909770817673) (lf 107215269789760) (lf 9002812830075578630164) (lf 114909770817673)) (node (lf 12819325083) (lf 1008908580776837178) (lf 12819325083) (lf 12819325083)) (node (lf 6510288969) (lf 7527109346167288709164) (lf 6510288969) (lf 6510288969)) (node (lf 16443416757) (lf 14161281080) (lf 16443416757) (lf 16443416757))) (node (node (lf 106113677910161) (lf 1008913529518686238) (lf 1099008062188847212) (lf 106113677910161)) (node (lf 46734412161093) (lf 900814488306286620) (lf 46734412161093) (lf 46734412161093)) (node (lf 876645) (lf 8855364995867386429492) (lf 876645) (lf 876645)) (node (lf 17249067249) (lf 1071972721200316458) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 2483134469) (lf 3424565) (lf 6051162634893771505672) (lf 2483134469)) (node (lf 129205167038635) (lf 1080971125838446656) (lf 1153052358436831282) (lf 129205167038635)) (node (lf 130305886871749) (lf 9371720695450234617886) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449960491) (lf 9372026963314640552008) (lf 7449960491) (lf 7449960491))) (node (node (lf 42333143932939) (lf 3178857) (lf 8707628891700623392780) (lf 42333143932939)) (node (lf 16308986035) (lf 138548129792028) (lf 16308986035) (lf 16308986035)) (node (lf 132505178546321) (lf 9371720700947792756776) (lf 132505178546321) (lf 132505178546321)) (node (lf 9372026984762366017742) (lf 1004417075508805644) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 46732801187861) (lf 138551552508028) (lf 765702107344224292) (lf 46732801187861)) (node (lf 16980123829) (lf 1080973871396290632) (lf 16980123829) (lf 16980123829)) (node (lf 1826971) (lf 8265042159511796252716) (lf 1826971) (lf 1826971)) (node (lf 8389615675) (lf 950352990869733412) (lf 8389615675) (lf 8389615675))) (node (node (lf 1351717) (lf 1008913530189774888) (lf 801730897383931940) (lf 1351717)) (node (lf 8412634141899923931268) (lf 1144013269854748700) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 8855301948771138011194) (lf 1990891) (lf 1990891)) (node (lf 9482770506746634698944) (lf 1099000916571226162) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 1105927) (lf 3408193) (lf 7674584199774221926408) (lf 1105927)) (node (lf 59926403915789) (lf 1008918479804039244) (lf 140753326932024) (lf 59926403915789)) (node (lf 8707854107422429315212) (lf 8855274911780210950174) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722466349) (lf 8265096221399022469198) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 918813498284261508) (lf 3178869) (lf 1153051256375050252) (lf 918813498284261508)) (node (lf 12148170917) (lf 810740301567524904) (lf 12148170917) (lf 12148170917)) (node (lf 1744981) (lf 7822284270745919422504) (lf 1744981) (lf 1744981)) (node (lf 141303419363537) (lf 1004407180038225934) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10738630792) (lf 112163272884252) (lf 882798996190953514) (lf 10738630792)) (node (lf 12953575611) (lf 1144037460319125600) (lf 12953575611) (lf 12953575611)) (node (lf 8389369933) (lf 9298167914032467279916) (lf 8389369933) (lf 8389369933)) (node (lf 1711436586065690716) (lf 1062972118612672548) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 8412526037914533249156) (lf 1008900885470511148) (lf 7231979450987862016036) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 918844280247222300) (lf 57729259970569) (lf 57729259970569)) (node (lf 6778560549) (lf 9298113878533520130106) (lf 6778560549) (lf 6778560549)) (node (lf 3211535) (lf 134155384815672) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989886728839172) (lf 3375437) (lf 1153035862943596552) (lf 1188989886728839172)) (node (lf 16040583339) (lf 1144030862041055267) (lf 1153055660864077932) (lf 16040583339)) (node (lf 8781650092566125265038) (lf 9298059819944828796958) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057627309) (lf 9372081019704308629600) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892722831) (lf 3539325) (lf 6567779561946705330196) (lf 13892722831)) (node (lf 12752142502) (lf 1080958478233501740) (lf 12752142502) (lf 12752142502)) (node (lf 729159) (lf 9371900844932887904296) (lf 729159) (lf 729159)) (node (lf 68727329415253) (lf 1004410478975811604) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10478164980977407000588) (lf 774708756708950046) (lf 129753110380600) (lf 10478164980977407000588)) (node (lf 2089151) (lf 1144001175226662940) (lf 2089151) (lf 2089151)) (node (lf 1827023) (lf 7600923348458071916596) (lf 1827023) (lf 1827023)) (node (lf 14093884496544902529118) (lf 1071972720931880998) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57727112241189) (lf 1144013272338382900) (lf 801734195918815274) (lf 57727112241189)) (node (lf 128107132035209) (lf 1144027563506122780) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040927463) (lf 7822338327135587500096) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1004417079266902084) (lf 3490079) (lf 3490079)))))))
set_option maxRecDepth 524288 in
private def p40130 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bc496953118df24cb437c824b00be17b49a090670bce41dc83c86cd0fba172c16192d520ea4c8c435c09f085e4d2a37cc05f058606dc0ed81d90bda014c83c934310d5017e99186f9061a0b0c0db805f20da4c4483492d720fa0b5499352d7836e4b5a993d04d00ae04c40f085b10581017e836805f263309bc83c405fa66641a4131906704964c8c37c830d058618f41369043013e4c6483e82d5209a017c119531984c6419c125933320d209b4821809f0c7a07e4991823310321f04413932726314cce83682c920fa0b1c82693230496098c37c906704da410c04f826f20f218f41879073039e4ccc9a4821d20ee1734366934b8cce23243e0881904654d26833863d03f24194119881b0f8a20440f381e50bfa019483d93478512411a468c7cf11a14d16477880ea64706cc8338263036a41a40d9932320cd4d06131886a8df30b0c0db86f92682092c0ed81d90bda014c83c934384ba410a9a0c2c30df206dc9a085ed04de076a9a0c2c30df24b5483a8393036e41e4065907d0baa1f74435826320ce4d040ef803300a6015c821904d013e10bc96992f104694d0637c80cb20fa21ac13190670fba41e42ea82c325aa41d42f390770d9a4c5c996c26d20854c5e04f842f259e08d296ac1b700b617cc0ef52cb8baa0e4c020842f07561c0c334486ba0f20b0c0db92e303b6076483a85e700a641dc821845b0d9a10bc6a692cb25aa0a1c37547dda0f20b0c0db86390c7a41ec833826325c6076483a80532086116c140842f2595032e83c82c3036e17c40ed81df0066014c02d8057208641d482687cd019618f499647cda62e41e2065d0790bae10bc1c98667119a233c3e387cd10d61f741d5813f0196027c996c26320cd1be60fc86f920d241b416382c9265a4c44826907d20ce092c0e7826d04de4c7482190791032206c31e87c10f8a23244089333262e199c2ce85cd03ce41dc10e9064a62f1b3498b9076a67f232433348138f8e204a99ed32f0c7a4cee41188bd8b561f3c45e533980a6078299bc24b036e005c05581e1208617b412e9078a6230b0c0db82c705924134988907ca667107c21792b120e94cb616181b7058e0b24826907d04c64c4602b85f103c111de1cc806f08ee18141ea46f9858606dc988904d00ae04c437c81e10b62179c2f682c120ee41e4366932d26664cd61289330a66707e414f88270f82206499793318646419a997c63d04614cb6988904d036e0b0c02b86f903c216c409882c1063641cc1c3906c8df31be4836532b8d0e4ca632286470a991be61319067263a20643e088450df207e418d9073070e0c2298ec24b26391be6131906704964c4482682c304da09bc8219079013e18f411a805f9032206c3e087c5104e20448368131036e0b0437c85c500ae07e402f9327843a0bd483b90730d9a02ce1c3829e80bf3a7474f906503ca017c0328031208e02cc057854d029e15b417e815d07160d22992c80f11de209a0fbc5c9006207dc17e5311a622419c1319323858606dc99185af0b620c8c160802704914c8e1619321836e078400b801906460b042df8248a63f014c8218017036e097483c92f786464bda98dc82705414c46988931b20d94c7698a8231208618f41389078a637092c0fc82d520fa09b4137904320f2027c31e823510321f0445f88c92632087483b85cd0d9a199c20f842f20ea4bf41eb8616a633089c98bc72d20fd4c4683682d5262241f298ac09f049e08ba988c1f9058606dc2f886f703c20074019805300b6410c83a809f049e08bc40c881b0f821f144089311262707b483253118726079c2ce85f70bfa4b4c2e4907b085e190c83c530f90224c36478881aa6170c3c16f9068a6131f0446f8704906f0bb40ed42ad825a0ab23e4c7c9106d4c1e3e0883105594c16181930390624c064778844a5ff4bc43ec52fd872e016c2f983bea5f7137c271907525f30e5c02d85f307814bde3248248a5eb06c40f352f382821fa63e687e8a5e323bc40c52ef902223c441952ed836a1182959c1b504124acc230c00b0561116e230853308b54bae33480cb119e4ba645387dca5cf23ac43552e58dee0b02971c1b700b617cc0ee52e1919a4b7e4758806a5bb176402181caa5b7194c05b8248a5b304c437b832305814b5e2f886f7058200640f052d5a0ca1834102822719654b4e3ec8867019604fc1d548b98f8e22e42d552d18bda1baa967c667103223bc46452cd843a0bb483b907d0d92173c2fc8610a597048c57c52c98aca165a963c2730d1b1a342d78690a58b06cc03281e8a587240c3fc487991b621e2960c57d097a165a95fc57d257b135c28c52bb8afe4a8a95cc3ef0a313ae675c8ebb0a31496636886cf24b11d563aa87530b914ade9478197256b05ac01852b38bf607aa958c39709e217bc1e1464d8c9a192c2a652af9156186647b88928c2f18642ce8616a55b1fbc955c8f711554aa62c08518a54f06a45b7450b8a22142c3c052a58afe0f2c208849b08f54a8e1e5847ea5430f2c2be84a308f54a7e3a88790a53b15f425785670b294a6e2088456a5331e043ff88b312154a5e0b28314a52b4a4c124832b0a994a4e19480b504914a4631e8664a51f05a40cb46718ce21a042e4528d82da064a945c5750a3615442c55289a0f61b1c83c5287815202b42a65285835e071a941c05101bd) (ReplayFast.packedGroup 6 0x1f1c83f53198366203c40c81e9258b0024119507f85be0d9468647c783a6419c00381b7070a41fc16f831b03c20d1c029805b0ede410c83a90792512175c3ee422d83a2074c83290670366032c0fc822d03ce074c833907b0c7e06cc00388110f8a206c9968232845b074c83381b3258a4c7498c822d0f8d4c660e9906703664c64962c0cb03a2074c832906703f2206c3e28811258a4d1a3e3c1d320ce06cc00387c683a307440e9906726824cb604f932ca683032c83285fd20f616940e990670366001c0fc823310361f1440881e500ca411c144907303a6419c0d980cb03f2001c2d2823310321f04422906d00be4c4a230c6b70b91074683285fd20f61694065906d03a6419c0d9800703f2017c230805303a2410c9aa809f051208cc8398819070e4bbe3e08845060511862d380cb044e179c0e9906520ce06cc0fc805f036e078416f934f20d24134230812d00124bba3e3c23301464d1a230c1d320ca419c0d98007019607e402f85a50b4e08cc40d881d0f8a1f1c408883508c2079299ac1d320ce06cc98cc007046618f498c5313870e0c0a82bd057071e41fa977c2b125de07920e9c0cb03f2017c8368263266a074c989838720e64d3c17682df209a41f4834812d0de606d49a59065056220cc3e288112682079a9a5d06d26260e1c13b9072a6274d2c3e0880f019607e49839312a6a706c42fe81e6a697209c065800703f20a7299ac26320da001c02f81b726a6179c0f0805326aa0a0413e9073070e4d2c68686c125121924344833526694d56003805f02462bc29a5c0cb26a60874832906d000e07e41c3934aa6a7032c9a8c1ed044d4d360d882aea6970a7c9929306a6931f0c0095335802e0922982c5ed0d11001e83680070bda41e412890670b5e092c0db825d208602ac124831d20e64cd4834830d0be241f406581f900be198c1c39304a68317f49a053078362079c0f285fd00ca41ec1409046a52b17e4348c6c90c21198e0da86f3055d001e12581b7269e413494a8005000e00cc01e804503c2410c83a869120f2094433190668d23114c348466385da41f416f90690de6032c0fc805f036e3a7474f80ab01ca107c22984510882198c83c529584964d3c82681b7260e41e412e82512086419c02980ab03c2039420f82df20d204b4176907d0de606d483c80ab019607e402f81b71d3a3a7c9a484e320ea11442208663a52a18dc328864f0a9a4a24194934d0de606d42ea838506961d5c331932711914d2620f86f320f2175405580cb03f2017c0db8e9d1d3e4ccc98f907508a2110494a86370ca2193c2a6928906524d24152838506961d5c383866311c7238c47588cca69304b437981b526954c1e125934f209a017c0db93072086014c0f082ed05be41f48348691083e114c83a9333263d1a469a7904d00a606dc0f082ed20fa4d2474e8e9f01ca1a44966c7770ed24a1a348c2ed20fa0b7c83486f3019607e402f86910d1e190c83d935120ee089c2e78705259a238447888c0a6a31b8483f534989be138c83a9337872e0f0e22983c2a63f0e4c2ed84e307554c1e125934f209a06dc12790670c924d2483e82ed0ee6078499b8689263e09243609069061a4d3c826812d036a0bb406581f900be0d3c1c282a5260e209a9a7c1b700ae0bac0f053498dfa092c1279067036e1924949805f1d3a3a7c09b934903c20b7c83486f311ce41d49a8843f025a4d3a9a8c39707861a3c227c56d09ed10fe227843f0a994d3e0da8649019607e402f876906561a241a586c1070a4d36152934ba64e209a473c12d0de6092c1c985db09c64ccc1d5841f01861a3c3ab88e6a693093c833824b00be06dc00b805b263e092483a9069061a0e4c2ed84e3036a1bcc09682b310621f043f188670286030c1d540cb80be06dc065824b25c641d41c9934b03ba076c00b803300a6015c821904d049e09748339079263e192412482ed20d20ce483e868f0bb6138c9a4534b8196092c97190750726017c2e585ed0be241e483e825d04a2410c8338053106e02ac17582df209a41a407284e3008a4d2620f933307554d0e4778830a68309fc83d48e78e0e050c3f4c7e911cd4c8e41a88eb10394c461cb83c2a61317fc31a486d90da239646988e48f9b0a1483940cb819641f40db8e9d0f9a0bac826906d2612014c13681dd25c6179c83a907709c6085c27c8cb6a613410c98892e320ea032c83e85db0f9a0bac82684e300be0b7c83486f326121f34175904d05be41a409680cb20fa1bcc0da805f26454cce09686f3036a219c993c7c1264720c415853118f9a0bac82682df20d204b4065907d0de606d402f826304de419c83c863d10d7027c119881d0f8e20d415847cd819641f402f92d520ea176c3e685e70bda41dc83c86cd106e410c22d842f1a22098c3ee9066906f06dc029826d03b11f7631e81b310d51f36065907d25aa41d42ed8393036e076c0ef826304da09bc019805720ce410c83c904d0366027c31e842f09c608cc1d5881911de219a065c1b70be2032c176826303b51be64788828819717c40db883720ce09bc83c863d0f9a06cc176826d25aa410c83a809f085e175c9a5405f80be1be412587dd20fa09bc06547dd8586017c0db931103be015c8268053208600cc37c824b25aa41d41c993230bb6098c137906720f21f7404f842f0466)) (q (ReplayFast.packedGroup 6 0xacc379934720f91f0e74f8e9d000e417c181825b20f20934833824b03761924949825920864d54195907f0b961774983868e8f83014407245a384761722181c0cb106641cc003905f20da082c1c383031185032e003905f1032032c83442aba686200a0f3c00720be1f0440c90690556410c003905f04b2237c4199073103241a4187906703ce09e482382ab20860274003905f007e096413d907b100a201c47888eb10521f6c15080c70d824a24364841f0c9209a483b83c38bc21a2a155c83320e62064834830f20ce079c13d81bb061a001c82f935504ce4bdc83c92890c6e176412d82ab100a201c47888eb10522334332875725620a7c1c2834a8557001c82f87c1000e417c4199073103241a4187906703760c349aa907904b6176497b863703ce09ec9448267035e0f0c0e288cb058623c4414829f070a0d120f3c83320e62064834830f20ce06ec186800720be06bc83281fb0556411c140907b0bfa079c40788ef1192200c2d1904326aa4bdc83c86370bb2096c1e145a3800e417c12c92c520d90aae003905f20ca07ec40c9069106641cc1879067061a06bc074806505260794327880f102223bc47888030f861f3446182ab25ee410c01f809d038e168c00952f7837602ac13382488f9b06ec003905f04b21f340559042a58b2064834800720be0b140fe88c2906720cc958c0070f82417a83ac27325ed20ce40c9069000e417c0d7883320ca09dc142828320ce41ec823824d26162074475880711bd0f0e40c9069000e417c46182cd20fa0b2c82681af038e00cc02383c320ea41e494492b1083e199a419c81920d2001c82f931d01964b14833800720be230c0f48803208e23bc1448832a63b4b148338007049a417a983c77320f94b16003905f037609fc83d85fd25ea203c4778803258a096412d904320f20c749aa52c5903241a4003905f11bf032c461c00720be06bc0e181c50066011c021803f0bb2177483a904d208641e483e84532561206698e906511864c9c46f9339100623bc40c880f20da001c82f820b035e4c1c0f381e520ce1694962531da66241cc461932711be4ce440188ef1032001c82f81af04ee0a14141931d20cd4cc6836838711864c9c003905f041606f40d7934b20ce09ec998904326aa41e494485d904b60a7c37c81c4a663230c993906d000e417c1059330a6ab1924055826b04914d2e836838711864c9c003905f0416093499c8303900a23c44238302a66309649a546f98df22012461d331063641cc003905f049a41b41c3830d04160c9c19288c326974ce4402934191e220a414e48c3800e417c126906d041606bc74e8e9f05860b44169904d20fa230c9a081c7100623bc40c9315265e08c482190790c6e41fc13993478ee617a43475341800e417c74e8e9f268d4ce6836800720be082c99c934081cf02d42a640e381c6005c07353478bbe176483a907900b210fc9585341800e417c0d781c503861774461907ca673001c82f81af05c60b8483e904d0bba010c0e453358ede0d2a996c80511e2211c1835327a0da001c82f82d105a6413483e9319837a4c6298ed07b208e4c2e31f930a83d301940d7931d03d216742d281c525de4c2a98ec1af101e204447788f11006206c0e2859f26154c6609882e925c94c2e0518232a603159427b52fb8c661cd21d5c393085e0eaa97bc05101ca4b341a744418a9a4a1c22080e4a5df4bc4401486f914e21ba968d345100541fe22184550a9919a631e8668a0af0f3c01848e98726138c1d447c781461f1a46fc1bd000e417c1258259049a096c821906720f202ac97b48c3800e417c0198047008641d482684f10262053a1e1c5e9000e417c0198047008600fc83a904d20860e5c27883c2906741ec2fe863f26311f3e04e80c48f9b001c82f824b049a092483347c7835e093411747c1841641b20e9c5e30c69074602c84f1029d032e162906c801f016495840078196003c0e8821d20ee074c83381b3000e07e4137826d20f2410c31e86cd013e08cc30ac8190f824c6a007c1d103a6419c0db800f0c7a18fc83c907b0bda18540f08053050e4d5230ac00f0b4a0b7c30a906880bf1f3c474400f8196074410e9077001e17e483d906d03a6419c0d9800703f206dc02f8285050e41cc8239355070e028c029823303c220642f687c120f2209c366829e80bf032c0e8821d20ee003c2fc907b0f9a032c83681d320ce06cc00381f900be0e1c985823106064c0440c400f8f8e0b7c00790688f8f41b43e39073070e001c02f90571a1918560e990670366017c17582ed209a41f409686f3264e18523e3c1d105ea41a4065821d20ee001c02f81b7001e0a0c142935520f6014c36481e125a2345a007c0cb03a2087483b81d320ce06cc00382eb05da413483e86f30b9e18543e08819116e08cc00785aa8c2b032c0e8821d20ee173c0fc805f117e237c30a870507ae4bea3e2c8eb118508b60b8816f006107460e9906520ce06cc06581f9044e179c0e8822d20d2079c40887c5103620cc3e381d320ce06cc003805f036e4d3c826812d056216a4379823320fa027c176933920851f1e0e99067265a4cd2116c0cb03f241b4832822d20e6017c1c381d320ce06cc0e881e725de203a116c0cb044e179c0db822d0f8e0b7c0f0828900a64d523e3c22d0196089c2f3800700be) (q (ReplayFast.packedGroup 6 0x45e61c2830d069532d62aa8575115223cc2c686cf0ebd32ce2f0868887b34ebc3c486930f4232e43cf8cbb0f2e32f456e8b8107b24e742aa85750ae6123c2c688a9115622c4456890311ee22cc47688870fde237443b87350c1a1b4c32d8387196645e48c243d9997a1a4c2aa857519761ad435e8cb5091e45ec2c688a9115622c4456890311ee22cc47688870fde23d446e887707b2196c3668cb322f312cc65883c70a3e0fac234846f00ea14a4074817d017604821ecd17b197632f48bf875f0da61a3434485eb0a4e12cc8bc846907b232c29dec65b0ec54eee26b84f2a77322cc45853b782ca05ea9dac60d0e694ece2c083830f1d41ee312907aa7631e5c39953af8ae61cca9d6c5030b154eae481884f062a0aa49d4c37f05f1410e15a9042a74f1c3438d93a58d6a1aec2e453a386fe1e3a9d0c70f0e3a17229cfc6af0f191a863cf85810e161c543a286a0a73b1af465a52ab89a24aaa9cdc73f0eb91a863c686a10d4e17229cbc579272d461e2bc9186a733160c1b38192a72f162c4548903230f1fe44809186a6d315e49b452c58ac64b12944c57d25114e5645987f502f54e4e0b580f103214e46945938f871222c44598860a71b18b439b5307a60e224a9c5c13702b14e264549387920624029c2c37327070ad417c5381827e4d1a9bfc3730b064a329bec8a925154dee0cc8adca6f309142e4537786e64a32962c357258941ce2be81a9251115ce2b99073196e1c5c38f834f26e7069456e4573a0e632dc38b8cbd0dfa4dcc2c1857d0b02305465c8cbf0aaa1cec9b5875d195e23d447e88f7116622ac3fa857317014dd61b282f88ae715f465c8583182a15cc297936f1e721ee465d5373a0e632dc38b8cbd0e3e1bf45c0834f069a158c9588cbf0e764a2465c875d11ea4dc647b87fb115624142bc858d0b16120c28185010a3e1e043bf8cb106a21a4c9468c1502c6061c0748467257632d29b7c4d702c605ec2c68137092e125427a8cb1075a32ca944c56525114db63c08901120621741c4536b86ae15ec9b4c55511be4c7447a850111ee22ac2c553678afa411a9b2c37d05f14d8e47b88f4a6bf15ec1a9816703114ce647c889509d14b26455928aa5131eec2cc50738dfa4b2499c907319721eec9448c150346411c2cc853726bd4d8644c88b311fa1d729afc15903260bbc1b0834ca5132e049af87bb0aba13440b1928909d2147465881a90b3612f456e535f8f7615742688137035216640af859b0ace01d42418cb30e6e18341ff8cb10a3a0e7c272935d87da4d6e44988f710e941ce9648b810aba134437e851b20e613a409f8cab0e320cc465e8cad0e7e4d663ae9357a0fa4a2a839c51b20e632fc5c0855d112623dc45585790b154ce65c0855d09a21bf42c1857d182a32e40b1851b26724aaa44ac8ed11294ce62c18c15259241cc65f8b81026e04fc655833102b232b41c5838f06b23ff2964d073197e2e0465792c9182a160c5c09073197e32bc9648c1526620dcc9469339069e4d2e17182f8a6732e048398cbf2592305437e8719267232aa964c35725914d1e2ae9326a67304fc2ae9327033a32e2993c4d1264d4cc61a5871906894c9e28d84e9255e4a2a98ec5790e76237c3c088f5260f23dc48252c98af2157426886fd02c64b1465e8719195604fc0bd87ef0fe223dc47687fb112a062428184e8a58b15e439d88df11ea23dc3fd8905230f06242888780a0e716048c3875120e632e43d092c4a0e7461c3a8858120e64b161ba878ea0e7461c958876d20e632f2958c7510b021e8c1b1878ea30f16048c38cbd0e321db43b3834506d21e3a8c3cb81195a1bf43ab873f06960d34177870f0e3a461a955c4e92513225447687f102f5461e3d189ad135e1cdc83d92891972461c60a819b02b14a262c081a90b3616640af83ff0a6a18d42ff878ca30f15ec2ae851b228b1d742c5907da55623d283dc5810c3617243a786a10f1941ce2aa86fd0eae41cc47b88f511be1d7465f873f195a0dd483cc2f9056a0d3a83bc4d70e3619342e4507391564a2c65b906d8e3e0d3a834c6fd0eb9419e38587150b91206640c8b808fff22cc3ff48198af6058c2ab8159026e05ec3f788f70ff622ac945858b196e140c40c906586a2062282fc58302b204dc0a68cb70aba411c65c928b255a05ea826c8f70fdd411e2b487ad0b31410e1bc82f89d3b0e243fc890310b9237e39d875c91870bcc39a804d0bce0772419c7f91063240c3f64819829a32bc0a589ad03b220644188f11069e0d148a8928d0f2e30541ab8cbe906305340a589ad03b22e0465788191956155c26b8575026e20c4790834f068a15b43a5883323020b348b683250a9a102c9468c1502c60d5c0bd8cbf0fde0c0c3cc87950d7a23dc65d85190d2632d444483c5091e11a2419c76d230520c60a68cab0296051c4d689af05a6057417c82fd00d200c403484d7069e0d14192856d0e2e1d2c2798f350e6a153428c87c307fa10641ea4819995645dc8a282d3069e1c5c8c348118afa4b22407c71f0e65201e0b58192838f011c0e347cd8ad60eb427a47c38c121462181c7510f1d079e2df85c302660b02003c81920d2001c82f81af1d3a3a7c0f383030496093412d825920ce41e482181bb0c924d540559293065641fc3e0904d00860b2c09692b10f86072440188ef1062) (ReplayFast.packedGroup 6 0x147c6988d2b09ae1c5c2b684f3273a1cd495c83f91a5a12547e7418592fe058c6998d0d282634d4a0a835105fa07cc0fa85130a1e0614238889d891e3d1c69780ff15e911c669985571a1a25fc2bd858b115623dc44993d70e6a22b447688770fde058c4ea818308e206b4a0d877d8c1a25fc0b18d2b07d601d4a0c447182ba3c8478f917b21ce14641ff847107a9144e699855712fe15ec2c588ab11ee224c9eb87350c1a50541a882fd03ea22b44768877116222cc46e87ef1152240c3fc8163282634d44e789d3061a0f640c380e91e8e144c286877d0e561ca43698af5283634ac31a83eb0b96179c106933d23b209ec8d845139a6625fc0b194131a6a155c2bd858b1152240c3fc818701d23d1c45588f711264f5c45688ed10ee1fbc44e81831e3a144c0d64f47892a125c2478d2d1a564a94697451392fe15ec78e873505fa07d40b1941b0c6a179c695860d07b2505c28983eb041a3d1aa0dc09528334eb40ad5417878a0f641eb83c70c6a34bc2f3857f0a323f347a4811f041a3a5278ecf1d1e423c7c9e08512a7af1c5c9eb84d11a6150564bf8d330aae15ec2c588ad11da21dc45588f7112622a448189010ff2058ca098d3507b20624284850f0a224f5c3c287350d32183469783710afe0bf47e2851903ea0f2c6958635092e179c1f5820d23a1504e2ab87ab0e6e1ccc31686fd0e2e34ac698851f282304fc95547cb9072004e00988a70f9532b63918caca81f0c041c4540d8bc21722832c57b20c9502e1ab8388a8130dc48bb50658a22419417c53ef86f24fba27bc56d02f604dc27b53af8b024ebaa03c8ab11ee1fbc0be5405812a04a409380a701ca500e0288156a54303fc950489991662262443c903110d500614d8afea7ff4a1c9fcc04901b94f962be819d208d4dde3d8936ea51b15f40ce937692ff1d2c9468339185a0f646188301130225fc1b882f905fa0c940f981f527ca1eac7f187330e6e3f8428c877520ce18b42a6841707a94fbe2c093f8a51b4fbc19c83770b064a340cc8af0a7fb14ac291817aa7ef04dc09f844f1aa94fbe1ec93f706020dcc9bf93d90b060f640cc82fd00da04240fa829b122a2bfc3d58fe10e6e4fbc28c53fb859e05ea227c4d7089d4e7626b939c8f9b135c3e653f98f321abc3c853f7a6fe4fd60cc8af491b3236c46c53f38ade19ec3bc53f18c361cba9f7c62d07a94fb62b78778a7af1bf438b93d71a614fae3a5837527d10ece1d984f2a7d316043cb878ea7cf135c2b6872309ed4f9614d8c3aa7c704dc0b0817aa7c3135c38b856d27394f7e38c8732889f1c5c22753dd8f561bb2656c4d70ada32b2078c583033206440ae815901e205149b94e9d8af63a729edc4d7195932fe2bc8cbea6db15e49b653d98b0605b40cb53418822153265ec5750aaa1cec65e430386ba15f43d48302a5331fd445988fc997f4a640c4481ba682206a3cec5810f3a32fa9ebc13f09d14ebe1ba8302a75b04dc0bd53898a6e14bc0c9537b812a05729b9c08b010200c2428c8f710a14dc6268839f09c94dbe2be84bb0b29218e43288629117236c44551878cf612e422e4cbf8e8a1e3a65ec7812712162a3dac7b5197132ee2c1837b251932e62b48598995b053427b45878a3e125c2c34cab81fa4a9260ac4db0a992e06256847e935f159c25a8594935b1eec39948198cd61d243bc43d990324dcc1ec45738bce076a1ecc819275e1ebc65e87bb19722e044d78c1502c6155c1ec8cbf0ae626b40ae8159009604dc4188cad27a232ec15a8f351e4232ac0ec82d31e2120c60b1873b06b205ec418918699770f6465f873b0aae05ec9b887ee935f20644d689af02b205740258806996305ec418890086c3160c1b048078b060d9c40380670329201e2c183672732201c0b4803086c30d849464caf81fe4a92461c2a905f120669d78caf17020f6465f8573135a206460a835702c632c465e873b0ac64b148c3890310ba1fb41c4817b026e0b540ad8cab118632de15a834a9963058c1ec8cbf06ae15e43d687ab197232ec2ab8cb1195a1d0c8c393971206146c3f688a9196e15b49b74cb187b232fc2bc835702c61eb465c85570f5632ec1b882f90ede1dc41918cb11152240c3fc89010312062c28880e90f0a1a4c1484cb18ae61cd41ec8cbf0af24a2c2c68cb7092e1b3c26b84f319623fcc95c505f90ba218448188b30ff222c49d6818890334dec6578b8107b232fc40c8cbd0e76158c82f8c1506ae058c8c389030fda4f569c5817aa603135c980505f9032160c9bb834a90334ebc3d68cb920be206460a480190ca20029e9c2b527a30dc417c53cf9152240c42793cd862a4f2e1549364a0bf2e042c19377195a059482f8344896f159c25b8596a793025431a53c787121d0c0b3885d1206461a9e2c8f711ea1d7a9d5c85d10c2240c45987f911620624292858a9d3b3a740c443d98ae60f6465791858f461cca1b7c58106de064c2a5878ea0f31d3c3a685c895bb135c27c43d98b0241e48c28b8115ba4ebc3d08cb90f2e32f41ec8199182a058c3cf8cbb195a1cfc1a993ab19694f0e2c0875106f61e5283cd3af0f2e0e1483c834aa77f135c9df5079a75e1e2483c53c1878a14629dfc56b09ed41e69d78797070a41e28bcc4d709ed0f669d7879707b245e29cec3ad09e545e62c09179195a46163a883790f29)))) (q (q (ReplayFast.packedGroup 6 0x160c0cb544f879a1462a26c68d0cb64682a25c7ab289318b4397472183ea182a1d9c4d70e420ecaa22c57f0796146265bc77b0e761efc3ae862d287113e62c584d7030a5114686871f029a13e49718cb705e5511e03a87350c1a0fb2a22c18505860d3a834c73b20d1510e03a83eca8831cec69c543f90a21fea9c9c15902ba051c9b953398b064e4a960c3f70a3127361b982f88b17162c3b589cca0d341a439a52a18e064ce24e6c185139a162ca1d8d351a6e50f4696868d15ea196c96084bd0a664a848c9543b8f6e4e3247ac73b0af213442b1875911ea50ec47b84e9120a14043bf543d8afa159c2578596a8771cec2b19360a85315f434986991a5e0f2c25184790a66165a3bec57d0f6e12ec2cd458b939a061469894290efa162a449c1ad0fdf02540ad477d826e1df40ad458b9a66146c69b85630aea162c45588f711261fbc26884e928423474a16943b18624fd465d543b8ac650baa14cd33030a34dc69889cd0a36158c2ba858b115623dc47a862d28521e7c69c94238e7650e4a115429a87604fc686862d0a36158c2ba858b115623dc47a89d113aa1cc4a0f86fd285150ee316851b0ac615d42c588ab11ee224c26884e928731bf439a54378f3e34e2a10c563276d273669894210ed6273265cc70319714e7e2f18f1e939b34c41ec8d2b030a34dca1089cd1a6a183c2be89d5286e107c32d839f0d1a46649cf918ca86f34b425b8af4a86b23f4442c8b311094ce62688563267150ae44c88fc939b1dac4e649af8afa26ba4e6c7b70afa27342cd5421830a0d2c0c28d37284250ac3818d0d208650b2a19c563197605646189431826e50be0b1817aa85b1efca0e542b830a34dc6958d330ac614744e788ab11ee224c26884e9027e34348218d370ac634ac28e8d33139e22ac47b88f52853237c69c5421830a0d2ca108d39284f1e7c9d754258e76508e2b1875ca843061469b8d2b28421c0c9e98d0ca843061469b873b1a6614742b191458aea451299cc75d027e4ce2a0fc7330e6e1c3c83d541d8dfa1cca9ebd35b07c54a8695084891a5d4e7e2f283ba9973158ca0849cf8aea162a4e6c4c115e9272e0a6815890d7122c68b4573836e15ca0c2d2ab07b2272c9eb818510d64d9c0d3940090d70a6c6ae418593964f5c0c283d9273e0c0465c89cd195a273c435851b0536355a65cccb907b1506e3a487470b914e7e4e593d7030a0f6465c939f139d32e614d8d2490ef23b443b46758cea32e2a0bc62d0f561cdaa0ac8f7026e1fbc9db539f86aa4e7a9ebc1850f564f7c1a2539f8e8621ac280936ca6ef22d49db87f790ca1fda998c56926ed32e633585c89203240c2bc89010f0122c62be8cb890d705942ab85750e860d542c588a9115622c448188f71166213c48087ef10c20c5418b87810f064edc0be940f036a04b437a863f10d520d64758834a5571d141bf93e89a271eac3a28581273d272e0c289cb0f2e4cc439949cb9a72272c0c28d1d255634d41ec8af5282630c42ab87430332344c9eb937b1a55504e2ab874327ef05941ac9397a72e4fbe2818501197d4f5e2bc851f092e183c2c388a9115a240c476890110ee1e0428683eb00ea0572955d2ab1397272c69952ab8aae1eac0c28d1d02ca4fbc695862d274634349eb872f0dfa1c5c698851b25554fbe2ab81650a3e1ccc37e87190e2e343469892ab27af04dc09f844f1a614e8e38c8730a67b1eac9ef52b583324a8e2c180fb024e0644040808b02d24ad28ecc7450b024e8a873c5810d5a1e324bfc1990b060e044bf4f478b063d1a823c0d700613d1e08492a289cf13442734e9f8b0615a40ce85989a2706642c1835112ff03ec0ca41859a2606144bf83d90afa411c0d394010afa411c0d3874b27de2c0a4bfc1851a2625fc74f83d89e3f146430086349d3f15f43d69047034e0ce41ab8af106020dc49234d17878e0faa689c185139715f4823876b834e2bd2279c1a7258106164bf818507b213cc3b583391a291dae9fb830102c64fac6b08357281e3a7442f851111ee4db43f793fc8a27157495544f3830a25fc1ec876b0a36147c289889d0672272c6898d0f0e661cd426b856d089e4e740a584f30f5634440ec83f907fa4ae468b84951eae3a7c1088fce913b1c6438b8d128a270c0428993eb1a8a356c26b87170ada4e7427987351aa20fe495c862d1f9e12546b2476b92fe06141ec93eb113a1dac39987ab0672273614d8d168ed7155c2bd81830dfa1c6438b870b0e2a272c4e68d13268e13442c58137115605640ad88f7035a046408f80950116224c68783c109ca0e7c688856f08b611643b586710a8214ec78ec73713a7180428c489d8aae058c289889d0e661eac4e7c29b1ac9227637e87172822356a3fcc7ab0e65144e2ab847182c615ec1ab905f281d061619c897f02c634cc2bd847112061fe44e883d91a1a0614a098d350a26140c28d851f030e34c469580e909ae1c5c2b6844f02963d1c39a84f303b20fe495c83fd1eae084474f451392fe058c6998d0d282634d444e897f02c634cc2bd85571a1a162c45588f711264f5c39a88ad11da21dc3f7851328321df604a8af48a2725fc0b18d2b0efa0f141e38d2f0afe146426b8d3109ef04fc0bd44718aae1fb4454928b1a62135c38b84f6830b34344bf8d3302c6504c69a8471030a4fac69c44718a36) (q (ReplayFast.packedGroup 6 0x2bd2a7bc62f0e6d4a6e24f929aa67f16ac99f54f58c76227aa78c79f0e6d5366a788b9ca9231ac4469543389f22e72969c09302bd05aea1992d31a6653646958d351a6215444e889d50b0e22ac8268159026e2e742c5942f18620574043804b292204240c8816b025e00c2a79c79728d953c62c594ef8126056aa19cd3329b234ac69a92d31a6e34c42a885871156186428d904d173a056409b84e92842507468e94330f7d53b6049815ca5a734c4a6c8d2b1a66146c69a84970aa2162445592d3026e2e7482693f5a85e4fd2a70c2bf0df54fd69fa8c30a5a72e742c5815b012606b4043808f25a627444ea94ed292334cca6c8d2b1a6a125c698851b0aa21624454888713a2275469783c7292211bc07494e0a5a72e742c589d113aa056c03a8093011e021c0d692d31a5e53b608494e186fa23aa969cd331a6a34dc5ce94d91a56125c698851b0aa21624456887711564d8c4549387110e27444ea83c707d61834a1c947b1a3a53b469c873b29c21a6407492d2a9db0dec9e188eb0d2603a423754eb8c521722a74d0670e69539e2f99310a9cb222c45754e3890e51aaa6ccd331a622e742c580990aa2146c4e788ab0c32056c09b94d909d153869c388870e761a643bf850d08dd1aee35d86b520cd537e44589090f094d761cf855926ba139aa6ec6930efd536e02a83bea86f4e3465b9436a9b31bf497d54d790ee0faaa6ac87707c9534e38b93baa9a30e043ca54cf91061fcaa66c6330c520efaa65c38329931d443c754c7a8361532a62c73b0efd530e3068404a983013c024845a8c5718ac98854bf80a20372a5ec4130b9152ee1be9476a973104c22b54b785721beaa5ac5270efd52ce2958780a3b31e6c8ec54b187da4d6e9ad84e4a95f0f2c23d54ad882a1162a55c3c708d552a602783bca94f17a434454a588261532a51c0970c6204a4093840900aa528605380e4a93f1edc2cd549d8ad21eb42ca549b81fe11f2a4cc0ff024d525e358847ca55f4abc27254958ed21532a49c39f09ce10c444bc883112d524634c94871a71523e2738619115616229ebc559073e4f5c273548d8e761e02a45c62f0e6952269fe875ca90f0e0c9f45485856e04d2a41c5ef077d1be694286f9054d52062c492af09d1228e00988a2a8ff1e6c9d7547d8bca0efaa3dc563273551e60f68292a8ef07b417e547583e20bf2a39c0ab01c951c632d86d2a8df016c2f981e0a8db1d143c6546b881a11a2a34c2e528cf087417d53bd8aae1bf438b93bd1a6d519639a839d0c1a0f8aa31c4310a4e1d7aa30d3bb28bf01641df545d81f6514aa2dc1e1045151660f682f6a83f1e849d7541188761532a00c69908d14eae2f283baa6b30d449f4534987961002999c04b009e13d2997c06b0a314c9e1db93baa62f04dc56e53158bd21cba96ec5650b294b6632b875ea5a727444ea878306a223aa95bc72d07fa4eea953c4890cb610c4234888710fd32de3ab8cb691cf0b2447350778e1a41da83dc39325a5417e3cf941e9703175c98b49038aba504247bc55526b120c62b1883091e315d49d548ef8aea417a476c2c9266523ae2c192b691c31e7c83d48db8aa24c9a3eec2570fb9235614a940091a715fc5c041c78bbe071a1d5c5d70755232e17092d8855b06d415648c783664c52459c1b3265d21960d792dc83cb0674953418b8af6062a0d8c1b103c9163e2ba858e856306d415842af836a0aba159c1b5056508ce0d98232845f06cc1174235836608d2118c1b304610e9e1c983a687530e4c1d441c5835e07120e5c1af039511ae2bb846a89d3134427444e589a21392275c4d109d516362ba858c8f0315e43c041878af6061a0c6c57b03191e0e2bc87828eff15e43bf47878af21e1a237c57708dd11a62bb846888db15dc23641c9835e07220e1c1af0385215e43288569087219442148a1916622823fac8b30fe91f9647587e48fa723ac3e9484991d6212245dc8f1269122de47888e090d323c4434480591e22012453c8f11195220e46d8882907f23b441f487b91ee21ea440c8f7110120f647b883c904b23dc412489f9206227a427c903109d216e42d88d4914b216c463487190b621c23f0c8a70fc11f5645387d49097234c42547e791a61f9a2d5c8ef0b55103e477840e8b5722dc2d548a3917616aa296c8a50a592286451852c913f227c296487b914214b2207c87b081d21f643e840ea8af17ec0f5c1b103d5161e2ba8586831315ec0c445898aea1622a2ac02705814e762b5939c8f0b15e43c243b38ada0eca25bc57d096d1ed62be87b4a63f011498f530b83664c2a972c1bd25c94b5e17392d6a53f160494f41e1836e07820efc1b703bd0eee1cb83ba87830e5c1e046fb89b61bea949c1bb252504d626e813483b706dc0ed41dd836e07720ecc1b703b116662be85988b2f15f42cb45958afa165227dc4d709f513d626b84f4883b0e6c20e43bd872e0ef21dfc397077d11ee2bf847a8b3715f42cd43d587320f52124c1bb049111f62bf847c88f315fc23c447f8afe11fa240c57f09011e562c087948f1b16043c647918b021e42160c1bd058106562c181948323160c0c841938b06064a3c7c5810f1d1e4e2c08792a8a70dcc9ec53e98e8a4fa23cec3690f394d560dd9354a5b706ec96d528f8b064a3aa28c62d0e691a9e3a7874d0d4e41ec9d08730832f) (ReplayFast.packedGroup 6 0x4806013814ea23f480412d91aea22f4a1cabd80dca1ff445c88f91cd05aa43fa88fc2d305a2447a88bd22b222e0b5c8df5595849e093485350b7a16e09648d755938bda076aac8c051029d563e2b080c302fd06062b2859882ef05dc2928180ab1b154c2c4558b814e037aac4c05700b613d2ac3c6ad095a1bbaac2c5550aa63662ac1d5830cba196c68855839b32197c68c55818aaa1622abfc419006155f623e8549032d55ee028805509e955e607980f70061020e0468083006109c60298270aaef184c452880caacb067cab255758e8654c207cc3d301f211eaab9c25b236550fea1f8314aae305a40c9556f8e06236a4e8c9d1074d55b60b48134aad711cc26455698092037aab3c40d08d95006249840d078e5002ab2c36b2ac703ec0ca556186d6065225ec4bd0b35557e32d873f0ebd557625d859aaab710742a6555986da1e4a44bc559073e225aaabc8a111f94d869b084e8aaab1d3c3ca5237a4f248dc16691ecaaa719843af5551897e1022aa7c24d04b24302aa6c0572a9717c40f0554980b24c42aa3c523139d55161f98518aa871544274554189264d72a9fc1b3049a071aa98d5310b1109c62f6827103c154f607e8190aa770e7c2735539a856237aa9bc23f0b914c369868828aa6b05942b1817c894b0f2c2528406a85f155ca17553382ca05f294dc67b253554c648088a8aa5f1fd442a52c9a09a4b22a96c56f0cf6115a421c4e91136210c16d552b8c5a1002353c78f0d4e1e4aa94d04d284154962ae952525150ad615f82b50e4d524e28e949290fb22e443e55278e764a82982c64926095496455904d285d1e463578790aa4714cc2ca5521858e0c52a8fc49f08f954761cd854caa371abc3c955178f724e32a8ac5510b1153661ae9382a9471e8c8c283690e6e1e3c3c9871d288317fc83c542984864f5e0f980309a731e3c69bc793230a34d639b874f0e9a17fc2f185c89a63059c1ac8743272d34be02981e09a5b07b41124d2b8bd2347632185c89a1b0db43c74c31850e0bf25cec36920f21e3a57ac65b17412746438880c91eb1ae435985c88ed717ac1df458b827e4f5a0b5c16b0ed64d9c2c58d1d2a2922c60b181888f4b0f5428c458b8ed605ac2c588b1069e54540b5876b0b1616642b38d2d116234dc2cd8d3102922bd426084bd1a6a1a3469583bd0cb618ae1cf926a8b171dac0b593672a2e34b4698876b1a6e18ac6188b9d0b16056409b88f51a1a546c3d248f593a24ce457a462b9a6e545c6968d310ed605aca6c8137173a18ac68687030f4a147469587a10f6e34e469a94290cb623d23d2c7030ab205ac95084e90e76225469c88f90f4a1d8c32d8d348c5734c4a8b8d3729b22e742c5813702d60524a208d2f0c5634ac1de8d2d1a6e1dac0b594a30f6e34d2a51c39f0d82196c346918c8c57128c04c83cb080618ac2035441973a058c696876b081a528ca20951b8a3a41a469554a39a5a120c24484851a6a34aca518af4a88315ec2ac84d102d6546c695839f2926139c32d88911a6a227c3d29440aa371dac834489789ca225c21c49d58e7e227a4e8c9d113aa05140a48b9d0062162ca8cc08702b9545e0b5876b096e2bd2a8ac1590ed71dac0b555118bde0eeaa44c7b729ed516e18a885711fd50ce3d0873282d750cc0b5809315e905ae0b5815ca7eb50bc95689cea0d302640ae4d33a772273a0b5d489173a34cc2ab816b1a56147c4e788ab209a04dc9fa44f98e2e1fe20b5d48902aa05ac0a59069173a061465684f9076618c4a2d5489a0d2113c0b55437814e0372834d0691a6d50c63a88794a0d334cc2aa94311a56147c4e788ab26c650cc27c862f29e241a469c5431a866026427c8d330aaa2e740ad813727ea1fd447e9436a7830f2c23c44f982d652245ce84f9030a052c2b6871727764f04a668734a78334d4699816b173a155ca888d2b0b0e22b443b84970a3e13e42b6871727760e7426b9431186254549e054319a6a34cca448b9d0aae5444695858711564134a1853c18b06057403a93c107c954560b59489029613e4656856d0e2e4eec1db81e11a6a34cc5ce85572a2234ac2c388ad10ee22ac82684970a3e0e740c2813709ae0554a178c310b0608a430693c107c554460b584f90e2e2e7497d8184a91305ac22784f982d6347427c53bda09a4d8ca44506d8c661cda293c527086913e65ce84f91a6634d469b855502d65444695858711564d8c8368d2d277a1cca836d06d277d13e60b584f91a3b05341a744f982b234d46998d370aaa2e74a888d2b0b0e22bc46c88ad10ee22ac9b18881092e147c0b584f91a5a196c9de917915ba1cd4299839d0c1a10c41f186d3081a0f143498af51a5e120408b847889f334d46998d370aaa2e74a888d2b0b0e22ac9b184f90f7e16040b584d713a227542b593bf0dfa1cb4a3d8d1d2a2a06b49e1816d0a32181483b5515a77e1c7c38d856b09ea0ee40f09513812608a2a88c4f91a6634d469b855502d61f3497d8d2d092a4ef4a87c8fd27721632a86c08702b5542e206889eaa1319ec25c86f0aa0f01541de55058a921172a45c3c728d505ae0b58d3329165362a81c5510a3612441cf948eaa0318bc39854ff878217ac22e548b9a624a2c45586191a62154409b851b09d21bf45ce948b0b1553f60cb94fb8202041401854f9893e1044a4b54d9a9b2))) (q (ReplayFast.packedGroup 6 0x2e2c5c78723277d40162a88d30838b16042c190050b02160c0e28c1b06b233920e2c5810b064c6a059c0b3038a0b7c7be82f8a6370d4c1aa8c2aa05f044c0ad4f7d85060bea7adc81325e902ce05981c4999b1bcc41a82b081670d0c19b833d016602ec29f853b036e07540e6826305be0bac05c8ccd0a7e04d42c085831efa3d6c5b38b85172e2e540b383530e8615549cb4f7d8afa26fc7be4f5b8a7e04d42c18f5b12fa3df601881f305f53d6e29f81351eb63de61a882f89eb7058c2ab8ecb272e504c39d8cda9d97160457789c91d834dcc0ad4ccd8b0215f42c18ce3183633946708ccd170e3a9e2b1873f27ed07160e28343067a092c2c0857d1ed61efc36082a11056212416183071e953a8e03080768bef018caf541c58586092c05995d7100a20a44019345037e0d0c19e80bb038a195c13a82a10cae16042be86c12baa17dc3df9036855f0c3c15741c58586092c05995d7100a20a40df8343067a02ec0e28ea304ea20144148803268a092c7538f7920513a9e12595ec9d47092c1348ea2838b0b0c12580b32bae2014414880b25d2200c978803f037e0d0c19e80bb0456027c13a95d9046618dc0e24e878f7e3ce20e2c57f0b0215f415080c70d82107c3df86870b5a1afc81b40b384960b0c7ad833d06864c6c743827304ce02cc1258273038a201441482670b0215f481740b385860714402882901663a8e15085810afa1b04af440b385860714402882910064bc42c0857d01663b0474b8387053e1b043df8ea6816702cc2c0857d1dba0e1c14f86c10f7e3ba20e2c1af038e070c0e280430ba6177475140b3858607a42bf85812bf24c2c31b859f0c7a07148148f7d100a181c41486bf1fae1b040594e8784963a1c40288291d9557ee4028829054157e60518232a6370b0c7ad824b0072070c402882910064d141a1833d0b0215f4afc8ecb04e657ec817d5ff05421b04aea87bf206e3ea48178289050a18f498d8ee8abff0a84afec5810afa1b043df8ffcabf70b0c01c81c3100a20a42c0857d053a0a841c386c10f7e3f8a765c24b054216042be86c10f7e3b2aafcc24b04ce09a47bc8ec52bdb57541504f798bee0a820f5c06303d53b062bf8583014e3b022fbc6c10afe1604327827b0d7e0a042fb85ff1ef21b3477195db1ef93de67bc95db1dc13a8e2ec8ea2aaef18fc119501d8d820a82760c10d2bb93af62e986c90bf255dc0e24ea39d464072743c1c3038a177476485d31d82177c75e803900863a1caf68eaaabe70194af555f180d200c245ec2b3002222f2af7c87b115540166668c1906ae3372751cea31e0a40ac80295ed89e256e2af4c7bf1f51576e03281eaa637028c0f482331efa20742ec92df03893d6eaed8eaf2bde3d6c98d8f63067a0d0caf695c98b0215f4af8531b867a4c6c349857f0b060a4414680a700da57a4085531b9e824c6c1418ed30146092c16183432baa572298dc24b05863cf42fe83432baa4bd49a2931aabe31efc7b555eb8bfa07aa7add5db0afa160c7ad833d2be13d6eaed8eaf2bde3d6c7a0824b2be618f436682a11056209c3e992f10466000c00480a300ee57ac76955f78d8256f2afac6730b9157ceaed8eaf04e63d7aaf8c1ad1e2157beaed82671d5d515e0329456abdb1b6c7b555eb821a3a32af4c10f1e21576e13195daabcf15fc669853b0a5e3afc22e95e682f3058c2ab8178abb757a413695db039a075c0ea81b70a7e14ec2be85830a5e0cf413782df05da0bac0d68ec3026a45e404a80810226047c1e080b91d7e117475e8031085226daaf4c2eb02b5579e2438cd0abcb1cdc399861b274156b638f95acaa2b146ca8a55e38a1a1e02af0d4131719577e2be858303595776033810aa61b4c3414e55db84da3ab2aecc2c30686575412595ccabaf00fc0e155d5849616042be86c10d8e1efc817827304d209bc7658fa91ed600fc31f809f0386574e97782329fa757447e9820f1e95574610582171eb5573e01c9284a5c31764ae592e10ccd573604f95c8ab9700fc94255c98c7e0a84986d30d046516762ce85a50ccd571e04f8232ab8b069c25b55c3878e122c23555c194ba296c01855bf83520562913c10928a5446e88d912523a60b2c913558b80920434ac54e339c6638ac2458e46a23756fc88d82d1238956fe16282c72209389624a8e249c5312242468e289c4b123c24b8e249c67121c2488e32ab7b190c3435253a1f645441689182a3d344c48f482d124a5534e2b694d28d531aa41e88478ab7715ac208849f0cee0edc22b54c78ade531aadcc3fd0bca013c1e055ad829a4efcad68adc912f147444b53158bc24c52adbc51f09161622057c12f015e00c2ac0c51f2b0156d628f858eab67123c34c95b30efe1404286858929ca11a2ad9c9091216222c9dc846909fe1622ad8c08b0296055a9c7c557271e273aad7c6290e694d36379934cab5b1cd40ad95ab809e17941fe83bea4a3494c3669250a3374674366919aab53046408f8458ab4f236445755a587ae0e9aa40c51b2901568e0cd81928f6b06a43da55a18be2076aacfcaaf01862c62aced287297d566e0b28902a3e346ec12891f0ab3342cc12e91f0ab2f42d412e91f2a4cb0b148a85211a4220934128824f23ca499413890d2810f023c0438030a457473c12d923a90830b6c9ca8840a23f447c128824d2391) (q (ReplayFast.packedGroup 6 0x26f44e1936b12fa25e49b949c3938a270c9b949bd937e26f49b949c78b02271c7654f93870a00147c9834a9fcf15f42c18fe6a06715f42c19029835a024c9a846f58e121a7c07483850afa160c4a586f51fcf024c0d64eab8b0215f46a3c62f0f7d1bd6002838501d21c2434f894b0e4605542be85831a8e06b408f86f49a8f0e14384869f01d2252c0aa80050e46351c18d872d05e5351e1c280050f560d2a37ac3850b0215f43df872d06721dbc37a47238bce351a37ac53b0a5e1174002857d0dea3ad41ec8723170a334466b80c32bcd1c8e00283d90b063aac3918b669d5716042be85830532342461394131a01252e29f853b0b0215f42c1815b028a0bac17095df02923a3409186e70f7e0ce417d827703da07cc0dc80b9006227244df897d1366504c4a54d47844201340ee469f8d3e3aec1c38eb68d3f1a7c7fe8c59870e3f8a34fc3850a7615f42c1852f1a8e4d2c7f383390ede06b465682fd05f207b416f82e1038a3a347e9811f2b72117462c869f1d560d5c1aa8c569fcf4d2c07483850b0215f43df87350dce18bc36d86251f170e14002857d0b0606b41a5812302aa022c0ee82f306460a426a3c385000a577c7c58d4705da1cb477f8f4f04b2544c1ec4f8babbe00143b78ff304ba3f9c7c54fff80c23f6c4054fe79fe614ec297811f01263fac22e8185085a2e826a3c57f0a7616042be852f0f7e1cd437386e10db63fac22e8ff31fee097421684671a8d3f6e3ea80769f173cb40ad4f3184be3fca796c2e105f11c2679c80e91f1604940908ead070a001479083871e4a3cb43b78f3104ba1db479a876f1e6217543ab8ead058615fc29d857d0a5e1eac39a83ff0986117cadc84df089e1c2417588e51e222024b004f2d8b0215f41a587bf063a1b0436f86e71e2e3ccc7968fcb849e57327dcc20b07b13e2e7c58eac9f271db439a4f8b870a00147c5825d049e3cc478b8f21070e3c9479c831d26693e2e00285810afa160c5628b0315562bf40b183570aae504c9cb8af30e760ce45804f838516181c35f4f7387fe18d27a9cfc7042a3a6279ec40d0e7656ca74bc0d300613a3674b821504163a3274bcf4b041a3a5a782c53d0a761a9432a4eff9f8e082c7a74ec58226577a42dc1ad0232056a059c23927ad0016059833d066e00141a8885b1d8a3be617c8ef385c20562776c5810b062814525835913213b161a8853b0b0215f42c1852f035a0be416f82e305c23f4c8bc815b2b72047c08c95a918b23aac6dc8c6706b2381a755ceab04163adc2158fce9d573abc2158f5698b33d4c1058fca90b70d442bf853b0afa160c29787dd05f20b7c17182e11fa645e40ad95b90d3e06b408f80952b520d5c1aa8c5d18b2316c62a8c5709160e7c7ff469f82b614bc8bc853b0b021a7c08f81192b520e1c75b8fdf1df23f2c7e784e3085639423eec3871e411a7e2c0858315b60d4c59240059fce3b14059824b05861a7c10580051d560a0c13b82851f163f7c75b8edd1fb60bbc139930b1df23f5c40e92df10c90016059820b0fba092c1618eb50bba0a0c13b828505ea3e2c7d68edd1fb61bcc985881d25be20d40e5800505611a7e7f38ec50fba0cf41a180b304963abc13982671ebe3d04ae4863d0d821a7c2ea8eb505060a147698f631fa63d2c985821510463a344688667083e3dacad586e71ea610a47ab46f585ea0bca34fcfe70fba0d0c19e8ec51d5e09cc7af95c90d82099c7a0863d0166092c1618eab1ece0a0c14282f505de3b4c7b18f451dda4c2c096881d104620d4468885b056216842d386f52522199c34f855f26393b163ee8583067a02cc125857d1d8a3aac1418277050a0bd47e98ef31e963d9c7698f411ec6085417780a326163a347768821007a4ba4063841f2b563c447a981ad08565772779c0b304960b0c01f820b1f5a3f7c76e8fdb1f160bbc9858ef9103a04b4764d2df106a072c2d082b09d8b1f7405982c30176092c2bf857d1fa63ad41418277050a0bd413a8ec51da63d8c7a28f4b1e82028c379821526163a3440e8821106a4ba43f092ed056203bc0028467018e3d5c20f86e307fe130a762c03f0bba082c0e58f8b1dba3f6c40192f126153ad675a8f3d04163dca75ac20103f63d2a755c2fb05c63e0a3eec24b058614fc29d81b703aa098c13782df05da0bac13682fb1efa04d414281f3017200c41cb852f22f23aac7648fa5205640cc80486c70bae1f72755c52f0a76117c29f80b9026a3aac7798f9d1d663e4c271842f2b813aae7828eff1d6a3aac76293231d513c167dc90291e0a3b8c991c6f3025a4c2c7fcd32305613bfe04f863d04662074410883525d23bfc0208fb1885e031a77fcfb11dfe3fbe379812d05613f9e1a1833d0166145c29796051e9e098c13782ed05d609b47c78ff31f8e3fe48bc8eb9042e0854afe85d51fde3a643ee95b91fcd5816059820b1f8d580e31e8232ac0300fc0e55485828a5212affcf1304023c827c1cfdf04023e0a796cf2d042e3c82af9c6390ccd5786025809aabbb047c7ab4cf78162577267ac94b26e62aa2669c5e10e6930862bf85810afa160c67a8c2119a6578467b55dd8afe160c13c822302265772af6c6c9053d4b4696895f2abd307b411155d9abbe3c92aeac51f1be54fde2aa8d30a6371cec9cb47238afa16045c88b971a6215542a98551172a) (ReplayFast.packedGroup 6 0x539ab2bc05703bd52662539498acab025c11356538bc208a2b28c1310581593e98094831dbd59361fd9333077d592e96d854c8873192412444338866148421c5649882e1532a3ec3f928f9591e09882f8ac8b1af4a1856438b6e1a1ab20c7a91a1958fe018963d83e60bf2b1dc73f0e7637aab1cc1ed051558de2d885bf0d0d27562bd89d4ac6b121cac656338bda0782210c421113d58c607f92baa85306ec4e29428ac5f17c40ef562d846e0a4245cc5f9117158ae25686b129354af62bf83cb2579041e0838030ac5341f49cd56278cde1722059c29301660a42b12c1cd1a59588e1b487a72a3558862438e0caa631ceca9855498bd65522b0fc06901354abe248839f255e1622b0ec5e92aab56f4aaa8686ac3707d483c4b3f89222cfab0cc245048607daabac3592ae949ce14d8aeca4cf0a6c14c83d8a26349cc89884e324cd585e3af85278a46149ab0ac3d1257d584e32d875aac230734111560f849216bc0f0560d8aa6161a06ac0cf01aa00c207bc14702ad01ce07b81f300e50aee15d8134a3e347c412d824d2439485612e824f2429564eac981db0be21de2b05c1bd03720bea1e7c4db05820bea039c3cf00e558261ab83551881581e20384030bca4c429adc0670092026a32cc4d10ab221ea03fc96312ca00c203ed35b07c5000603e800100fd0e862498659074210c24eac16713a958161bf9476ac0326944d3803081c3090c11b80e0abff046c0af55fd81fe52be25394aeabcf0df40ca553b8956165a970c5592a753af61078ebca4b3097c9705251a4b24942acfd59f15e5557e2af955eaa831474aa0535d8a3a4d7247bc70311ed571e1b29476a903093cae34e339c4a38ca714c48f1c514d36164934ca58b1544a40440f872a103a278c1632589071e2f784f0835f06bc0e343ab80820eaa465c1bd1195523e28d8551291d5536178954cabbb0aa418c822b05be09d2a92c13f2a4955fe39d8357272d3f9e18a885510a21ffc4828fe688ff11fc23e83d32afd57660d4818086c3066c1b055cda58615ec39f935f02ce142444f55c980d60fc41ea52a7881a157c95355c1997214ac95055b382da0642a96c19902ba4ce49b9552b881a570aa75c1c12b2d501e0498634a6c31c0c9b053d7a85613a29a8c56527754cde1cd8399095603fc23d532393ba27a434c89e2a2131eec819c5670b3140be3d187369eb712cc7ad5009a1fe44a416291089fef12fc7ad4fe782ce3ee61ac8fa18f023e7628881889f2f093412d92089f2714744814f8f8b023bfa7c5c49f1ec53df62418f311ec6296652c84870922293a52cca59091629327b1c397073654b27adc397073202542014f53872e0e6c2b7867b08bd3cce865825121713cc61cb83992a553c5e2a894072a293c4e25c80dc9dff13641cc85189dd31c649d84ee394c6295c1cf8a849dc31e7c3c64edf8aca13d276ec1ed1daf0dc417e44f189e20f0269ac62329d5192e2ff864b0b911d8e3d094330f2634d43c7475b8eb6148c3b14ed38e461cd2767c0550bd64cda765c6ab0d4a1722762c1ed05f53b0e2f885e70e693aee026815a9d7314ec29783ff07fa116275bc6550b91172e9e985ca9d5f3c841c38f2485570aac1594ea9837609242e080309d333ad41ec4c218036039234fc2e902b5172e34f838505863abc75682eb05de05346108f4f1d523bfc2e58f250232043c74c8eb91dbd308634f83851d5a0bac6108e8d02aa3c841058f109843160c1c2869f1d5a0b8417d81ed050a09dc7be82eb000a15f41ec8eb5035a047475b8ed31ec630847ab4eb980723b2a75bc24d1dae3e847cb8c2188ce308275aceb51e21172e2e585df0bba1764804902b00aa4cda75ac24d1e2d3ace9d087349d5f1a7c1c2835105f20b84756c57d0b06216c0ac4ea9870a576267bcf6b049a3ea262ccf4f0a2e3cc475c494b92963acc12a8ec29297094c12f8f9c8fbb3abc7a082571ebd1a7e1c2869f0fba33dc4a5825904ba3b4c7718ee905da3ab24a5ccf712961f7434f83851d523ad462c934b1d5a0e1c12e8fd69d5b16042be8eac9d6b0e142c0857d04b209747a78ff31ffa0bb4756c76f0f7e1b8439a4ea99f263b147c5815a99ef252c3ee869f070a15f42c18ea91d6e0e1c75d8f9305d640bc0d6494b8fba1a7c7678ead1e420e1c1278f2504fa3c5a3eec69f0fba252c7678ead1e4a33dc14195fe99ef09f414482831e2e3ccc789863f0bfa571c4e3cf5b1039252e3ee869f070a33dc76f8ee91d6a252c76e8005138e3f9c7dc8ed29d6b3b740028ee12066085c1ec4cf7870a15f42c18cf7022606b267bc00519ee3df417a82df1d6a088c1ec4cf7870a145c75c8ffd02b600147a983d905d633dc11482231f1e3aac143876f1fee3fcc36395cc9f170b947be47dd800a4c8c3ee8351070a16042be8583067206b462c934b0f7e1cd431786e70c4a1b6c4e383d91f16044c74653238b02160c9918c3f06a634a2991c35706aa30ba7ffc6f305653e4e7c982591da6093c13e8f409f273aa4757824d04fa3aca384c20f04b20f6237ac06100ee1f4c40e469f8e121bd434f4ecb9ffe072234fd3df0d3e0e1400283710695271e00282eb12f31c8c0ad46f58dea25e47e989c385da1cd24bcc0e90e121a7c37a83850afa160c0d690330a7e14ec7c9831b063a0ce405c87350dfa0bbc0ad8135138e))))) (q (q (q (ReplayFast.packedGroup 6 0x5dbe1b48d398f4634e2bb6c4f50e4d5dae16f826306465d8416080272c1d5da610795caa3ab475410291a8aecf450c10b9148a203440416791da91bb083c105917c91af1f0c3d246e9852a2b9a290cecb0dd111a646b88dd110e4ee42c6858f0a4213fc23454b58aee154ca85513ba276498416891f688df135c26d872688db11bc236850d296954ee07e953b034214dc0c857658d625c22bb1c19d03295d8600c80170646098c12485bf058141ee2eb842f20f55d7e1ef83a6aebb1304a4f40f181e205a4a96575b8f3e53dabacc51d25414c76280931caeaf0694a7657558aae273aba9c16706a6062a0c6c35703195d46b9c815aae9f4a9424d828705120bf2ba6d5b908bd5d2e83c969cad931a84b6446218c4e188483c53ef82ce1d0c9f7858e831b4e1c961818cae930b8c39357038aaa1632b80c5552e014c9e38d9326aa770684a9d479186da1e42aa1c51b2a8504d60b78134a6b7146cb8152e18a3a4b8267ac10d26b5239e02088e69293252467a48bd836a22f288bc4d7222d41ee020907aaaff1554abf49bd812626f2353c79f0d4d162e28e858aa9631474a584b8183662e02ba3c4130ca958a62aa96292d210b9e17397458dee1c9aa6ec3c50a1a537424057438f5e5d0638b8732ae7f1554b824fb982ce4e1c96187431f715cf61ab86990f091ae62c086b8ae3316349459718ae77189439a5739ab72013c1e085ef0e6906360c5818d0a56142ab9bc7352e6b1b9c370845aae670dc476e961f05f9551e31083cd08011e1696193870f061e142958f9c91e30d5c42e886111e24e1c9dc95470a155cc63819668ae5f179c02b81e0ae5b188439b572b8bd21c9ab54d54b2d520782b94c2bd05f15c9e69a8734ae4b0e6c1cb845eae471974b90c73b0ebd5bd635e97089c1b1bf446d4df7848602e23d3c7a71c1a37da3d3c4972de91e463d38790996f32dc9c65717ad225c5ab8fc6270e695c761bf82ff2d391a76075869d1145149e24a8526ac330dc40f6957904460bdc113828b057e179cb0c571b905e0a82ae1c0e92b855c662478b50aa3b1364a8e5717a5162d5ab89d713164d5c5622f845b0822132ab89c49716615c462aa88deae1f19ec2588456826b0af409a570da65e026ab85cb33195a2cb2b84c0ff09425c1e208847cae0b41f43af57038aa21392b80c73f2dff19743af56fd80ea056ab7dc1f50519547e208951eab77135c2bf8411093e1aa4add53418afe4d021dcc3b909e95be63e693192739041e02b82228207040c083446185160a440fa8460ace721a44604c158d7a398224dc41109364f0235cc4110d723052addd5bb2ce530562e48755182952461e5949091a703fc46956f79a2e35fa8c3c56f230d535624594d52b6d383624b8e0cadeb123c6f856f38d260a3a1e8c3d10a31537e34c94df28d55bc602c8402a7eb155c9fa56efaa4a384ab10c4952c415bb630686d2add70b540bd56e9817605da988c497092a37ba706c48b1c19439e2f593108f331e643a290e6adab4db4b6a8388adcf088c09896e580ae053a0e3c059038d5b8e15482faadc3125c2c756df8be60f02a34c22728d2088ab6ec2810dd54c9699281b0adb704dc9db56d9ac5a0612a41c4f5290645e2a71c3c72b6a22a444394e2ac5b0dc4b1656d78ade036434296a28577051415d557b829655ea17fc1bd03720bfab6ac85f209a4ff2b69c8ef07115b461a983571b995b3e37e93008e231c44a7056cd840617da042d2c326bd01ce0428072ad975a346eb569989665a62b64c7990e8a4fcaa48c0ff292121e643c88aead8f04dca1043e5878e12141f2529f86f24a7aa57d4af1c155b162f585e927755b0e09b942ea99f5b04b5994cf0a4d5b062b186612d664a643af412581d20492b5fc5b70d1138be717849709163982717ce37091e38ba949c64925255af632b825d1e655aee47e93b90b0d5ae60338030825312e4094566b9b9659ac6e956b796ae2d041cf8b4c857705bc15d54ffa9fe1162a83c4472a0d5ace2b096b2ad6b499c68382951ac55ace061817cad630d4c9c756af8102035409256ad82ce3f9ab55c4b908b54bce09692f2ad530edc27d56a789720492390c7210b915a964508854a87f04ac096943ead471044250845cad43174c0e5566facde22aab4fcc0315d70a6c5c748d591aa499c57545a1856616840e552f3a5e620e2b34c65d0eb51d6621896690eb155ee1da93332af6562402e56178fe61fdc44188ff2c2d522e242948aa87f50fc9af569da74a546ab4dc55b27355a6606c8128ad2f4b5413a569582ba056417e81f32bc15356a6a88acad2717243368413048a1952b48c555139d5a3e357951aad1b1af4a8d568b85b620fc3f85689884e1d7ab43c3850691518e2af9462ad0b4a640be56838da623ee46c88faad0312fc378567f846e09d2b22c3752c8951e61b89478acfb39cc6568db0acf70dd4a1856798bd60eeab03c3cb094e581ab3bc55f2aa559d6329841cace71d542a656718cb6197c58050578732415ab37d3630eb559b632b875aacd70e7c6ef551b86fe1e529d5c37f2a3546468c493ab232159a61ce86fd26a1599e2558810accb0dfc3c9561183da5842b31c4a725755986b308dbd06ae379ab30c35306b23872b2fc6790be209d2a2dd45b2735590e2d69642acbb560c8cc565b89021b7c23d565980b6) (q (ReplayFast.packedGroup 6 0x26b43dd81a92b7e59342cd873702ba4c6429895450bc6274c17d821f0c691ba63d496410a6a59322f7c73f252d02fe44480bf16aa17bc6898b588bdf2ae459d88b510c622242f78b0b15f62b9c374830107120d5419d8b1c95f702fc5aa8889124b1eaca7b46e98dd22bea2f7cb3b1152213c2f78b1d06aa1d0c7dc8165279a2b4a2f7c339111102fe44480bf0bde2d6205fcb4716ae02fc5a98355124a2c725a3cb3b1156413405f8b53070a2ae45a38ad3261706b4699d6c302b12d1e5a38b1d06e60bf414d81ed15cd2d1e59d88a915721d0c7dc8165279e2b4a59dcb57111202fc5a9858d139e147c59d941716aa5c6424a974f168d17be3cb85ee96af02fc5a98557157124a62808d32911302fc4948b5916ae2d4c4448ad328fe55fa5a8c355071122265ab892916b21cec05f8b5315720df44448b1d06aa059417c977305525a4418a850110a224143c0488986ee4f6408481051572160c05f892916b222245aa892b124e4e0c5858edd139a0bf457382bd057e09e418094fb052a2bec98588d716a23f82985c62d01221cd40ad872700a2597a5a8cb51017e24a45ac888916aa2d4c5ab85551676235cadb848b1f9a22ac3739363284524a649491d98d5e4eaa41dc1ed051d02fea2d93b315a647645ac874310762d5c1a981671fce0aa405f8ec526162d528ecc83b23b22d5a41dc83b16b224ac49393489077516c9d98ad315721cfc1a9816709e220c42b18fe71f7250fc167979f0de623cc41d972100be175438254b3839a34d4112545b963a516c5ab94b316b24ecc5698ab909e21bf476e8ae705362d543db8732a967507c58e545ba8b62d5414c833b15f552963118736a947058cb59547f82c62ae2a2dd3b3017e2b4a9f7d4a50b914f9624e9706a7970bac13a53a9833a4ea4bb153b3a7664a3458e53b3a7664f945ab53b3a7662d641aa945b120a4fbc5aa87b7135e1ccc5a38ab90dfa157c0b293cb21a54fbe9f7873315721bf41be856302ca230c869545ba7662d641aa874310a22ae40b293cca7df1d0c3c186930d322d441be81092afa164caf353b39256249c1c08762a7571e7cb3248e191c21d3477053a9815e064a325c22b04e917be2f78b0b20862c747748b571572158c49589270e6e1ccc2f186fd0e1e4e6c9d483812766192c3c953a98bde2c2c7748b57173a2ae48218b1d11fa1fd4a10813702b224ac49381ad26930dfc3b145ef85864aac5ce8b2d0bde1ccc3cf892996aa0a6c494530b85362b9a2f7cb9d15722d5c2b186fd2616178c2f794f10e6e2d543d08b53269222ac826936327361d7458e93fd2cf60dd409b82fd02b206b41439452a6931634b8c858709064d2459d530b8e4e1bdc9d44b9d9256249c81787a3230a178c3ce94a3173a16e439350d38e7e516a494d60515cd22265a98b570aaa1cec4448b1d06aa34c45698cb515724e1c0b287810a020df4bb9971691132d4c5ab8555124a222455c492586ae2b4ca29922701d22d44b8c8699091e23c623688a891131cec65a92c3270e1e0c285869911622d449138ad290af217447888ef270e1404a5947fda7de3ee445440bf8f6215a44d78595090612a405f8b508a5b186c39b40bf95722d1c206933116760f1c2b081630f62249449490d315f60cec58e83530a5a04ac28484d511621fec3fe904d10a2222c0be93b7062e522c235803d017e4c2a296c74327562d62095c353081a15840b1857b113e14b443d87ed1002215c444817d276e5d4c9af8317291600f405f812b261703b498580131041434ebde8b4715720e143d8824b0186038c1a2947f16b20dc41ab90d2af7b2d1c2068ab90ac2058c2bd87b106722c741a18afb2d661fb43fb92c326be14249d5852d0e862d62bddc6770b91535628f83c729a95ee69999482ac9f1594999964eaf6f075c341827501b7034c06d8030af6b121cac694b511515ece03483ff2bc20562155c59f0b520aac0e54eb789b2136c2a085431d6d5ec63108794af5f17941e055f98c7a57e2bd6c42907ba0e9abd5c3f9077522ce97888b29e4b092c345486d89c623a443687049e473c9479185188b43207496f88350b415ea631e8234af4f19fc22d52d1a5a20722bd2c25510c95e8e06e80a9032157ce00f801701351b1636295f2af4304b40a0579f8de60ac2051c0a3261603bc3f08820af3b005c11c81dcaf37174c0e4579983fa0722bcbc7950a96065a82bc1a70b31022682b80310112100abcac15d2f2754b408a979182d206429e2c65b0ac61ceca0093c5111159360d4859881eb066407a8190a95b02542b583ad0f9a12ccabd8403028e415c06894ac8fd3057cb2688108cd309543344707825a138c37981410fd21c1abc7d78f05a20b2c916578fa2560b14890578d8d921b3493e54df8912537abc5c12f02e55e262a885530aae2fbabc3c1a526f55e162b085631ca905e62ab81792ecf4134455858c91bb2374bb341eba68a4d0c0f585a705615e0e956942086df066c3d1836e815f05740ac8067009602babc0c04d2eff179c0ef577da5a6024c9a78222aef7137426b814eaef30dac1c854958eee5252937c6cb0d9249baab0c19b2ac1595e1789656aeef1fdc0bb577584024bd2328c65104913ca67948f2b0a995dce454884f11860c52236c887270e11b2b67c7ed11e65084a3d81372d9d5dc6945907d28f5) (ReplayFast.packedGroup 6 0x1ee223947c80bf01542204037806e457c2eb805f07ae096c89f824b075201ec2f9c1d9009a05721d4c25b227e00dc8af85d700be0f5c03d81f90cae092cc03980500a6602c8b48d2f0bce458c3668617118221a402290f1075202648294045808a23a203dc70705d60114878403780be0f5c12d913f049617cc02d92e303c207e4161915d006e414c391821b22c6454c2e686cd0bf6184c45f980b05be4d149a1916922b61bcc959403784b644fc12592e303f2017c1eb803722a608748b186cd0c2e23143ea8000806f096c89f805b049617cc0f082c325c607e402f83d700c61fac878803700f61f440f582df22b507ae09681ea8fd7096c89f824b0be64d3a383c2eb05da43c48b488e905da45a416f915b11da457202fc86d04b644fc32b824b300e6014029805f03b20bac0af405f8496096c89f8657300e6014029980b22d21754436905303f2017c9a782eb0bce17cc8b1915f07be1b34b3983a980760f7c1d4975f09be107c0a780270f81017e125825b227e195cc03980500a6602c8b485d510da414c87880370e0e457c97e96df08a2137cb5482c305be456c09686f302821fac02f87048e0f07e4125825b227e195cc03980500a6602c8b4870710e21f5c8ae88ed0002456c1ef82df22c6179c6974707806e092c12d913f0cae601cc028053301645a42ea88e9263e0f7c33091630bce078416182df0e0e456a436c25b227e195c125804d0e46458c2e69807300a1b3443681f90436454c2fd8611117e4d14aed90e5021a50da436c24b009a602c8b49807300a1c8c8b192e303b2457c16182df05d6456c878915d0de60114476886d263e0f6c20f9161023660327ffc12d1ffd1f8ec0398048ba3138c8c743ab89c623b41d541e7864a079a0a1c24b301a603c45b85ed02864d3c019805b009a40f412790f122be414c2e887e322d117462f682ed0ee65684346868f03f21b042df87270c5e137c2e89162a07b603c45b8143009a016c019980d0bda092c84d903d2106428417687732b421a3434781f90d8216fc393862f09be174484e5083b01e22dc0a1805b2136092cc0685ed269e420c27180bf0dfa17b49a7805b15b922de45b9095049a424a45bc259049e44fa0a1c24b301a17b40ee81f92c660b0cc07980b269e0b7c0a190a1212e1bcc8b392fd29ce0f5c26f93e70d1a1b04318909d0b9e22dc30b51678bda092c9a790a12136420c3f1c4e315ba02fa0a1d80d049658cc16f85ed269e602c0ee824f22d243c48ad915d0fc6190c8b3814309be138cc0447e3a1e2092cb1985ed0d1e239c8af93e729cd050e127915d05be456cc0685ed04964d3c87891690586050c3b7916a828704b437981b5007a17b4125868d0d1e18dcc0892fd22be0e4c2ed88ed263e030c215814322c21f8c37185ab0bf2458ac08c6c103f20f5c31891630b9e17e430988b7918222dc38245d18ba20f7c1d49673ace6185ac07c24b01c56036125980701c66012c05c2ed2a956026a73915eb00f09741279164b00b427c128909491af07cc46b55e78342579ac01d4fb11d5600697480c6afff0664af357fd83424dfabfdc7970e6d1e161ab8784997f14242838cbeaa47128ca9193c08a1724143fd87430a164d7abfcc1a907215dce0b29772a71f0d549c7464b8cae192aaf3c0fb2bcd5fde9ec81ac83a71cdc0e98732afeb024c09048f191e25452bf9c6c70d9a407abf8c747296d5fbe0878290afdb158caa954c98f425322a1ad4350ebd5faeb59852b2ced5fa60b6854cafcf1c7c8c257e5875a1002bf1c71f277d5f863dd8598afbf15b42a657dd82c655fa94cd29928495f6e28189ceafb34b0c45857d782f65f563f6904d270e22ac3c08501139d5f4e0d39366afa306640c957cf833256cabe6c16306ae05f43f692c3270e22c4288948caf970ffc39b57c9ad0a237abe3c71f27b55f1609f9542af8701340af579383325e4a35dc6bb29e55f06455904d2d854d862ad851d26c11ade35b84c6af7f03ecad957bda73623cc47e92c327724d7c2819690af2f179439745ad8b5a17fc393872e8763152429b84b30762035c22c52a588224a941e58459021a100ab2bc5f12cad5d8e28c83f702b95d7e2e8975eae9f0fdc31a571986f64fa2b8bc56b075a115ab5fc38302125e5a58ec2c91639597e39b87330bc65d12adfc14502b156367c78a4a81cf4b6c32480e7049151fe38c9500a8d713249ce84caa7af14742ad93d72cd1516e1629238a87f06f40dd832ea84731141cf8c48a79f136c16046c388621b0c1f153cd91aa05ac571cae3052e2cc29d9c63d2ba65e929d5c5ad2d7d01ae1fa806b07a94e660dc81bb051d4c0e1ab81630e764db483ec5111d393f9e3dd91a09977069ca764b9d81c615bc9434b598e6e178c8c24b5782b60bf4040809511ad2d560b18cb909ee021628180850fd913de2ae84f6965b066465d4b1d860e4c0cbcf477f910e4e1ca35850d0efd2c2e2b196fe817f249c05f8b2d163a53645854b1d817e2cb44938b1d168e0b0c1ae82f9057a0e3c5a9c15902ba012c0a74b4786ba0ad617c87330e6e178c15a4b3b8b5a180c3938734963b02fc5968335124d1ef63de955c95a70d9c57d492ba0fa5632493cb1d017e2cb45ce8b591256249c1b282f905522b9c5698afb83364e64057c0af03292b9e3a18ab982ce0d647f348898afa))) (q (ReplayFast.packedGroup 6 0x1c7c94d88e3072e13641cc8a4f134e534c4ce928b11524e1c53289a313e64aa44d549f386aa27ca532c7ab29ee3bfc9ef897d1fc60c044c34a4f8e3e4a6c4718a4f1f1e299a527c3530e3e4a6c47187fd1a62123c5328551149d299e1a9830d0b8a00bc4ee8eff0b960b045008ec513920c049c848e38e7e15547c78a6706a6059c9cb88ef11c60e242819691115222ac77f884f26c6172c18a939b05922802533cf8f0e7e0e5c4d5835526d21bf477f852f0b964eec4c388f71339238e2aa873f06a6059c74e935f0ff64b0c4289363115232d418a83170ebe4e6c945858d0de60b2431e82510baa121c38288e30ccd01fe2ab855100fd299638f848b09063df47988a54949f0e5c53c94d3153528ce1aa850b197e21ea505c7b7135d27ce3a186990f0527761cb8a8529a62a924d6c3971522534c53a407f872e0074017802b004a01fca69897093331bf4b4d49618e9626b238fd19112c21c7c519839709b20e649548eff253629b42e5899913e65f74a928a6b29a629924d6c58302da5472484d0ff20120b1c16591da8e3f26b438f833514151c7e4d687af0e661bf438f8a65231e299c28d890913e6566c4b049b984425e024d6c71f14ca24244f98a6b0b66171439389ad14ce146cae0896092130cc4505929b13322424535919127ee3e3c5364909a53626644b0833114161c7c532855d0e321e744d68a6d1a62299a38fc39713721c7c48449b9a53626644dc839729a629ac4b0816313ba293a4dcc01d0b6629a41c7906d1372077c1cb8eff0a5e3a340aa84f4a537160c77f4a698b66007477f906902ba14bc79c8f211372077c95b95d0949f158c5348a4f25364a245338587115641349ea529b86ca16ec2d9838f0e6e51dc31a49dd803a16cc3dc962314da4a6c5058331066627cc4ee81e10e6e18bc4dc81c11ed63bfa94dd3f72323299c8c7c57d1dfd45ae2a1853d0a31432e297853113a521ae28f886aa177096412690baa17342a485c8255219545a61a98deaa2c715b49dd4fe7823a038a78bc0c3169d359e0618f169ac719e4b134d5f80ae0bac0ec4d598f421cba6a9c3c7073e4a9a173c5f105cd353e13182df0646583a43ec63d29010f261e383c910f9350e2bb840d113e45aa693d0a9049a42e268cd3b92e0530f6b48850129192eae017814e96a319fc3764b4784920a42580c6990efd2bde247869911e1128e25181a095e71eb49ef4927821253e2389c7132fe11ec63a196ac89471eb425144af9f721fb49db44a38f6215a482b8595155612bc2518af70f6a06142b49057124d12be3da81850ad2165482b8b01095e2bdc493d3df1dba5d043998af115e6249c37e851d2b352c0683684c68f631ed42b487b120ae2aaca7b818493cb0afc17c49d78f722d1a0d0c1a1160124260a68adc896f0cc41ae8347ae522d4a0d0c4b70342357c4848d430a3e0d1c61e8159175604dc9fa4909896e4dea1a3c3472aca05aa445c78526f912de0d2816b068f0d1c5d544a580b251f21a3c88b068e24246b343479a4e06841a38d5f1ac6155c25b84a5187a22ac0cc904d276e0a6c09b92d307b124260d08d5f0aae129445a886311564134454884f121234644458d2702ca4edc1aa87432a422d42445c1a11116357a252c1a11abe279494589cf0b1a356428f8d43012a52b46a78495090e358c2528d529213279c4f280f1187a06846af888b096d22360a697e29117222ca2e8c3c91172eac2ab8163111623bc1b889d70711222e1ab8d67068e5814b5a44b79a4e2eac2ab9413096e359c1a396b4896f12dca7687ed209a066496188ab187a20064e7850326bd12de049815b026e4edc5d5434793ce27943cf905f068e4ebc6934347870a0c341a341a18342069c58041a196022eac3de84b71a9e0f5c0d0816b0f76458c9448fe683431ef4bae8d63096e353c249868d07ae463c3d08d67034220046a984ab1022464c6ac839f0d9a4642400c3c70d325004a6f888d11161444400890911621e0c61e874322d1463e25b8d4f0f7a0f5c0c08d591fcf0e7c1de918e834306841aa8d2683432c041a894c91ace0684bdf8c3d06ae05ac3dd8390834306840d58c3d02d60d5ca0f8d6693af3b749c183d9060234623dec9d7253650f49bd87b50f7a1a3457c8aff2ce23f9a94dc9d70efa4dec0b5906911a947ee244865b0e765c8434c877f11e545ae43f84349a7b555caaf49d981f606424ebd3671a86275c0b597e10f76159c69d91fb289a35024ebd1fb15ee35045cf93671a860e142b189d713b2571469d868d0cb646843d0834f1a8a03c4b908c3311e645acb9e84ab1a7947eebae8af6a2d71e143659192a2d34dfc69351678f765de28b1d2891ab145860d0975c877b0ef4a54815ea2bb159cb26515b895617ea8abd5892a9501f628e839f090a0f1c03e44b5a5ba4c049a885e500b251f41fc84b50c69454e57c849115ed20ce0b1942f1066062206bc0d72f5d44f698c82faa1e315bc94d50e586be0e42434c55b10d142768ab8213227942561b28390a1070bb4ad05053a6f20a4281ec5b905820be2474c0a7250523162f187ea917f188439b486d841e47ea434c51d09d11fae3c994410f1d1c1e4708736877b01641de46d5834e5d72252c62d0949184e2b595ba8bf7069c2cd44418bc21b5434443a985925e7a190c31f064241fa01bc251006d) (q (ReplayFast.packedGroup 6 0x42e012807f0b8a1c7c7fb810b0a7a265c4c789950992147c4d59635115222ac44393632a5603a4a3c962d12fa260414a8991066a269c39d96768a7b1c7c2e2807f004a3fdc52c810b1d06243429e491780ea5352486cff7003a16cc4868a2b145e147c77f96351dba22b41b889b510ee4e0c0ef8e8d1fa601d43068d16921b13247fb801d0b663bfc2e5891714c6295c50095b51152221ca9580e928f227240ef83011219245e1ab8edd1dfe172c00e83990b66077c1b88feb1ffa3c8c17c811d0dca1eac1a7832304e924367908fcf023e3a3229eca051dfe243429e8956921b172c4f894f713660c047f1410b9fee29642e2871f0d262434085899729c62652085cff7122e29343498a590b8a042c4918921145d248eada87851151245e7fb8a590e3e245c490c7b9123f0d7c87f49178d26538c7fb891709be247c52a8a2b2fba1abc52b491fa9c6257248bc6931fee1b0448a8917110e22a4b1a95150a3e294248bc6931fee1b04a458a510d5e222c52b4915945628dca4594e52a2924365048a070a7f147ca458887168d009603f802489931e7c94f410b9412509c53140e1afee56ca012c5c51246246c264893b0a7e0d8449184c9127614fc38f84870b0a009434984872a2e538c49040258b8a246c1af80250056042c491801d052208dc0708915121a030ca8b84c51d7e3bfa29fc71f0b8a246c48f929b122214fc49f890d2fba509c4a1453f890e0e5ca6980bf2a2a22ac826890d02c65acc29f44c98e3e248c264893f12263e3c4a149138aa63cf2264c71f1246121c2e2891b0b0a4fac4a184c912261ebc48f4913853214fe19d891480ff1c7c1cb807f12924a6c488853f127e534c05f85510a36244c48f8917204224ec2c488a92e7a4fac4a14917803a00ac7a9833b01b9244e03f853f127e0cd44a4453f80fe4a6c4a4853f123e244426c839906e23bfc76e92a90b96244c4a1891706ae0c047e3453f8aaa01fc4a4853f11564d8c1ae9383122e3bfc95889430e7600742d98edd0666244c0ef89152dfe070449d87b91ed514fe03f871f2b6e248429f90210b1927163dc90e49293171403f891a8a7f12c4798453d8f3e1eac5148a212fba4a6c4c7407f8a7a16142e2871f1eb6281c28f848b12ae01fc2c488ab209a4a6c4e296c3131d14f62c2871f1f1e01fc29e8f5b1dfe14fc5d5897512ba56dc454894912b60d5cb9e896d09720dc47f549499dfe14bc1cb801d005e00ac2d9835d034a0574bab938316a625240ef93bb1fa61cb487f453f8a7a3e3c29f49c59dfe14bc1cb839b02b256a40ad453f9dfe14bc1cb801d073600bc2d983711dba4e0c17c81df0a7e3a64ad4815b029e534c74689c9136a5f744e24e99803a16cc0ef8eff0a5e0e5c0178f3916a64eec39688dd1d5e26d229fc1a506663c84788832304163a6229ec58528ba01fc38f91b30a7a0e5c1cd8f5b1dfe0574a7689950a5e01d44be851f091656dc22c88ad097221dc4d1860f1a2d14f68d9945d0e3e0e6c7ad8eff02ba2654297853d0a7e046c2458f28a3673e3ca2e89ab0e3e0e5c1cd81a5132246cc7ad8eff023a03644ca852f0b96115c24590190ede0d3a8d9c58500fe0e5c00e839b005e26447ad8eff132a14bc2e5848b2b6a56a422f88ab02b6195c9b1814f2e42534c4d35191826e4b4a880c56b09e943fe0d28390a17704dc37e8f7ca043123c49d500983324dea7bec56328421fdc47f939a9ec70664ab146c3891e54544568877115622042a8851f078e10341cf86c329c534f639f8577081a34f2776c4b901b25e9a74ec51b255d132638f85c10b761b0434c86bf099249da5d5c48b091e25747fb896c94a329e47fb8a509213242487f82c9059a44025a3c8a92c6927563dc8baa91c742ec8d9824f215517164ea88e3123e0d94a3b85c48d3f1ee4a7b45c593aa0c3400e85c5005e00945a387b906ca545c39982f901361a7c1604bab83365de25a3c9d5061a0d942e085c509b200bc1cc802b0b7600949548eff25360be435f810b058200145a349d5a31e238c186871f13aa5d5c1b28baa9d0706945334bab834a2eac65fc7b907212eae2e2802f0b7616cc0ac82f926f60b041748a6d8c6a1cd2535c2d122d929a61cb801d005e00ac012899d29a65802533c7b9212901fe03f89690ac615744d64a55872e2944a698a5494a71b040d285bb0b663bfcbab937b137e18d4529860f204101fe2aa807e949f06941cb801d0b7616cca6987af067e2eac969815f27921cda4eaca3b072e275452194d3146e154494d89911a6256324eaca3b13aa28bc7ad8a2b0a3e122c4ad8a4f0aaa1624455904d2d8e0562527c19913223a9cac649d594761554186840d12b605945338a4f033258d44c888a92586275428488b11dda3bfa533c73f147613f428f94b5145623cc7fb955f147d293e527840d0aaa58d445489d51d063bfa52fc36b2b45293e94d899091c7463c4714a338e7e158ca9a94210ebe00f404f80c725fe580a471d29b149e238c38f84d90732297c51992a9153128ce3a1840d02ce15dc53389ad0abe28ca533c743081a059c2bb85591465297e4718a5f11c60c342e2802f14ce2a3477f85cb05823b1414d89be94cf4a6c52788e312d224cc1cb839b09b20e6425c8f631522158c9548eff153214bc22c80bb2f9929960cc94ec949f238c8c7899e91c7) (ReplayFast.packedGroup 6 0x174c758803f14aa082c12c81c3101a229446881b90a8a150426c84dd009e00c405c830b1a73013c26b94a90782107c2f58f9b0b3b1b342ce86108e133e647588259007e06fc26b8e9104521c2403b800104ea00241eb83df018e3e4420f967886170f5c75e82871f3d084669c8e9104223bc40218a5509ae082c18595b91f22177c99681c8861708441058ef1008629540f18f6d1f32174cbcd8809101a212c45287351f3229ac7cd86cd061618441c385f91f1a0a147cf44c58a8214542c984c52cb6133269cd6fd0423135c26e8d27029e01641088f9114aa3ac40df85410a623e6c22f825f085e09d4688421194aa135c26e814f00960574748821100b23e442ef8d271d6200fc0e48d4f10161f549748d39069e1dbc7d34d4f871e3e9a69cca4d1daa135c1258077000200241ee80c71f2a0e7c6a74a5585860b4416982c51de23e8c7c38d391f32084c6938eb109ba074474e8f9114aa3a42693c0512ef529565358f9b1a723e641ef825f14a929ae3b98a6a83c7078c74c8d2705860b141e7831b1f0d349e6938803268a3a640fe92f5036217f40328f9f05123b5274ec4d709ba012c174814e9a9f045c05f4d279a9e349a74cc1e305f9353e2ee85d31f463e6469cc72d1f4d349ebcc803900863a4477881551e2932de02484d909ba029cb5c4bab80c62eaa40bc8170fc203ba318c3dd08562b943188b3697575b347ed881697035af4799824f24112d1e5a3825904ba093c8dc4b47968e42bc12690be968f094412d90a4954b096412e8f5c953b4bf4b2b93ba95370b4ca2d4a6b8bd211ba534c42d2005298e18d890894c314749b84a5994b2435c934842d24d5296652c92750856437a52cc429085e436252bd7150999127624e81ac94ab10bc4a445f78c7e17dc987823294a75cfc2c74a519a4e096412791b0879b0f341f8806b08ad293e1dd95112f2d215e1ab88568ffb0d4c3fe4949808e2522526c0351d4528be2b1972080fb156403e4a2b834a5fd250ec69d2d9128262eb97ac8cd317643344a0784b25da24fec5531d390f3e26e83ce932f095c4cb49e984a257e24f3c2652609278e4e48d4e93b70b3c7ff44418c861102022c5db0089272616f97609383155cbc247118ea61c424dfd337004926de1349292816f02dcb3a49b58ad64c9a34ecf8b00491a6e34d869c8d73545c65b46b38d661ae2059d399016507de17f81f693671564a4949978c7a2e024c8c56f2e1d263e28f96e093030db43d187930d7a009417f8d3892fb180c39b496183ea0bf24afc049286d25763a994e09293177c4e881ae903718fc40d82308c9b1764942413385c60c9409992e483cf079c326491584b6097484943b98ad60ee2263c4c72066132a436c86d03f608048ea486d922a082c4364915a352085c8d64105aae224547548105032924862b7834c922b02c40ca48f1a46a44cc16392548e3f41bc82782c720d51b4e845908f05924222361c7af072117168cd86c70d9246622e0c81303610b2e1658a6a8b77557c51945b38d7a5afa29ec0d90cfe12e477686eb2b72048a27ac51b254113269c9814e88db1fb427b4431a50210c493642f1a7760bc427a44698ada2582218c4e3227110160d5975c852706ac25e418b8f765932012d18f004901fe0b1818a804b009403f8f8f153101fe012807f14761dec38f85c10b760a4c3dc8a8d0d7e1a640128a5312650a4e012877b0e3e17042dd8293151a1afc29e4293804a01fc51d85c5142e27140d289328217413427b407f804a4a6c4cf83570b8a285c1b88eff1dba172c7e389bf060227ea017c55f23f5009694d807f0b8a1c7c2e085bb021600945308a09091e3e3c35f8a630d3200bc454846d01d258b4a3c89db052e26da017c58d0aae257a012c07f004a042c7c784c90b8a00bc50e8a9d052628fc5278a9b12da1cec0b196c10666278a149c35706e23bfc76e85cb1f8e270418089fc805f17042dd86bf0e3e13242e2802f086210142438553072e0e642c694e3115211a4b9e82991452295c4f482930cb60cec5524469890e154c2c688a9110e559c07494e3072e0e645028a2b0526197cb16816a880b16cc2e084870aa60e5c1cc86570d0e1d5ca69840508d21b4c306858d11525cf44788914880b0e5c1cc8a4b13ba1b0c52b89490536101404b89c8886316cc2e085bb0d7e1c7c2438553081a17141cb83990d3228a4525858d1156220449086570d0e1a2c21894d31dc625242008405022a58b2490c71f0d32292c2c28487072e0e644908aa50f7e196c93a91a10986047c2028949853618cc4e449218e3e121c2a9858d115622042e286991452103419d93230cbe10d40618974921b04dc3f7402f8b8216ec35f84c9005e24344ba81630b8a28a438f84870aa61634455904d2d660ccc991490d8b8216ec35f802f0b661c7c243839707322434a718687154a295c32d8293a4e211a48ce86d3023e530a017c71f090e154c2e289130d3224342c688a908da03a4510801d005e0d7c14882932c5a51e4a14829713cd24362c2871f090e0e5c1cc87af08d2468c9369277023e047426190e1085e5bb420248f1812a1012264c5c10b76268c38f89970b8a263c264899111e23e3c35f48f1890e59ec4d589130d3229a447880e9053258b44c0453d8d3240dc77f44c993461c7c2e2898f256226ac4898335134d)))) (q (q (ReplayFast.packedGroup 6 0x1b04343841f018d075e0dc8ff51fe2181c0d9c4db09b234aa0bac09f049e55dcb0182330b4a5dd47bf8f7b0bd21dcc127809f018e0a8420f95f680230b0c15980111dd604b40ba8f3b03661f2415885a90b4e5204987977482eb0044775803d05660aa417982ab061e3d34127809f0586135c1428f612aee207441087d30fca4ba40ba8e8b042a000406397a107ae107c1cf95111ea105d601e824f013e55dc41092e91e1e06e437e830f1e9a3a141888313045602ec2a2854109b2133c26b84dd00d20a0c05c8ed100621f3c02780c702ea3d4420f842f084a10ac7ae88a11eaa1dcc47e811f0ec20244b5b401180225b8c15582a905860bb41d5830f061a093c04f8f071fea40c409681d70466333440e41d78c7a409c1379035071a4cd20d9c815103e004ebba85a529010046159824f013e0b0cabb881d106a204c00880131dde3fbc2ce401384024d4a008c6930022075c00986031385004e0db822b04de3ada008c011013e093cabb8821103a08ac1ec92e3042e085400987231d360bb401c8ea48027027c0d982c31e02400401e812d05da004c811401183f20874176824f013e55dc40e863f0366004481186c91f95004641a86f3075200440968f010b9e22e2159c24f013e0b0cb718f49055a55dc40e88351dee04b4176979f1fb9004e379883507264bb400942ad85560c3c7e282851fb10aae127809f055a0aac7a48ef705da198c7ee42ab855a093c04f82c3007e0aac0968ef685570aac2d08234855f0f8440142ad849e027c16182af0bee0ab2157c2c3049e027c15983e11006170477582ed0bee3c2437982c3269a0abc77782851df50f86978822e85670f84127809f05863c1c09687051ec2170440192f1268608d42d482b28e0b093c04f82ed2062198e4ed85f78f92207c11745c1807e082c0e1459d9f020bb479d44c5842e57b21f0c09f049e55dc40e883525be208c31f82c307c2131478082170bf2575c77582ed1e12173c37988bc898b3c2c41a82c30e5a198c78443e1813e093cabb881d106a0b0c156421183ba011602b815a80730f841ce80bb0bce002c2a084d70a62093c262845f008a00e4750842f042207746a4805709c63a22108cea1085e02ec005809f27960b7c74482111d2500e605d800b049e00e49e5815a807302ec298839d0a82117c26b81dd07b2015c10a8ef700723f52022c3e1098a011400585e7043a07342fb81f9036e136c26c859d0bfe172431b85c1269e3bba2e0c0632902170440e45f7817614c41ce854108be093c26b8ea1085e3524271934f1d1113161f081b7001a1314022859d843a07e4005824f013e0bac7838e890bee3bba262c00b049e0f8402282eb04de3bdc744821507b11006978960287c31c8c16f826f05f6179c0db86031d6e0eae14282f884234c7c43388ed25e2580c7ea400b89ae002c79f821107c21c8c4dc95b904da09bc17682eb05be3e447588f9b1f463e2477883ab1f0d0f860058f3f0e6a136c26b85f105da1c9c185c76d0e6d08460058f3f02b6135c26e805705d6053a0f1c2df05f5072626b84dd2dc9046e08d827482831b74ab540438bc21b8c31a400d8bfe0032005c00b1f1100e6271842f1a91003626d84d90bc23472005cf15041629540f18f6d09ae002c01c806902aa012408c8ef100860034125825b01c63e6c20f844d1d9e3e547c885df0392202c43783a707ae0f6c04d821f1f3100360aa8ef1008604640f18f6d009201a41058a5509ae070c4068805114a20a40a0800d1f32087cadc83d901363e4413983ff12923e6c2148f94801b082c0068f950da20a82006c00d1f361b3430b414182aa3bc40218a550416070c40688a511a2078c7b681b900d2012408c8cb707ae026c10f8f990ba63e9c69c8f9107b63e5400684c51f36107c2ce40398016082c52a84d71d2208440a08f9900720f5c1ef83e11f22541c7ca40398072295410581c310161f540f18f6d1d7a01e47cf82871da9084601c84d70496096c7cd8ecf001a3e447ca85df07ba0724405886f0faa0e9c03c841f1daa043c07141419d2200e41058a550386202c3ea8141000101e6030807882833a4401c8a550416070c40688d110161f5410881e31eda135c1eb80451de20bbc0288fa32f5e3e441ee8f95001a3e6c0a08f9f050e3a8c76a4141823a177436386390cce107c7d380df014e1312022c13702b50036139844d1fcd002e1058a5503c63db426b8eb1007e09640e1880b25d21f54022830b1d2200041eb800b1f2217941dd841f018e002403b400b807e29540e1880b0faa4ba440488e50fce200c9a182110bbe003403b80090016031c1cf8140801b3bc417782e11f463e1c3798705073e031c006979e8617180c7588259037206fc26d84d909ae087cadc83d91f2209d42f08d630c6a0f5c1ff894908563e52022ceb1007e295410582590386202c3ea886f25d208440f18f6d037206fc2a285430a8214c47cc8fa7071e1c240aa8ef106163e440228401263e25247d183db05c61db47ca811f0b2606b447a827508be0d2c262818f065d23d62c985430a82136c26c85150dca17a426587bf11ea12040c787948803107c215842f1f2a3e6c08f85930dca1332022cf911f3200fc12c81c3101621bc28a83d708023af44a480451f3e107c2178fa30dbe3e6c3b985e92b790c2e0f18f6d00d2) (q (ReplayFast.packedGroup 6 0x2ec2a084d70a62072c0ee965925f2075c22e8f7707f6086474741dd8026072c7bd81e9037e3bbc0088f7f1eea175c2178061119a4b9c98f859c839707a400981f90022000400585150c9209942f681cb03ba182c7c280170dc2092419c89e683d3004c79d820b1ee101863638639085e199a009c0110002002c16184d7002600f40f482a704f2180c0de8aa500c2082c1068e952b723f5443282b110163b9480392e9013a3ec2158c4d72b720b0c2ec88650d8e18e440688d10cce10bc7e440618c0606f4552827909ae3d847688061119e3d74363863905623d44adc8e8b042a3d22158c2ad0bae199a0dec1bb09b613640de4061813a00f40dd84db09b24ba443780611ea20ab498f80c71eca2a942f486490b910ab620f842b085e3d547ae86e30c9209a41e140618fc24ba404e81bb09b6136426b95b90bca3a2c2e480610c9203bc5528467018e3d5420f97aa854f07a41538f59042e3d22153c20b041e3f420f4c001001609dc26d976b05f1075e2a084d70a62596497c83f908b9072e0dd84db09b219242f685c880270b0c000800b039600440fc80131d12085477b4013837602ec2a285430a82136426e8531009a01a4018827904ee090c11c979d0f2a065c77d92e30bda3c0c009845f04ba347c61a83591aa1072e0dd84db09b2135c1878eeb04b2083c1068f011d1209e430195b91d9a3bf404e85df0396202c97480c7002606f6324940c83670814a2b40139e0610bc77e40118002002c13d827f05f900060f481d7036600040de80130022093c05d82c305be0a9c15982ad05ea003436e831105620c6c3c48d251aca0df43a196ad18750bd6112886d07b10ab617182df037a08ac156827485670d4417e42a7837a0acc1c3824f013e0a8c415882725be4bc42e096031eba00347ac8217054d0ace17a824f1e9a170410595fa83d3000400981e905c606f415641e98586004c00081d705be06cc127809f045602ec13a82b306220e1c0b5831305560e3c2e081e920590c4e12783130b823c3a189c24f013e200c97896031e5d0c46127809f1e9a3fc40f485c0856708ac05d82750d8206f412785450a82136c26c84d709ba14c417a82b1071a0a240b580b924ce089411195b907fe020c69a845f0d6d0ac61278f69205a1704977887c83af00040eb82df1e91075e00081bd0026075c17182ad1fa9075e01f824f013e0b0c2ec81e9039506ce0008013049e08ac05d82c30a8214c416f82e30562117413a830f05660c4c0eb81b31f9a3f541888fe0862714c405d854108ba3d747aa8f69085a0c4636786db1a99075e12785c11006202c97892e9049e027c26b887d2022031c0eb8305ab72056a159c2b320363d647e8900d0c7a10b4367820b24b10ace11580bb04ea06f4127809f09b61364182821705660f642fa82250c0e0bd42e486370622574cb504311842e093c04f8f5d1eaa3d3436782a6861f00fc01e8eea860b06cc9288fd51e9218f41079258856706f4127822b017615142a084d909ba085c1ec8225045201a40278031050e02e2158c00105c606f400982ad801a1cd2153c387261a16942cf82a710561f1430841d7885629a20d9cfd5085a3f3201cc8a52e35000600980111dea093c01e822b013e00047a181d710164ba426b8515007206cc7d980c7083e10b47db90e72cf2006c027800d080d075e16185c11f5506ce01c822b013e093c00082c303ae06cc15686430bd656f41a1868a855b3d0c9d98fb683d3100440141b39e8600f4127809f083e11147db97a53002202a01cc22b013e093c0008f43007a0b0c7d785df0396202c974886f0faa00e47de81b3018d075e36f8fc08367107c215842f1f6e3ecc2f487730db256f201ccf1909ae138c98f842b017e3ecc08f81171d263b641068a4c80030bb47d58fbd00023ebc01c8734800300f426b965925f2107c1eb80c70fb61f143e981b31d26085400041b387ae135cadc83fb1f6a3ecc10b86d10c2d004e008824f013e004c0d982df1f763dbc0eb8faa8367004c127809f058606cc7b08f491e76075eabb82010bfa271a0d9c24f007e06cc40185c1055a070a0d9c24f013e4d1497895771fb23dfc10594810b4a4bd2009c011049e027c16180131dea3c1c77b82df2aee075c7754013802206cc127809f0586004c16f82e320623f747b2957703af4bbc2e04013802206cc16f801103ae00f40d9824f013e0b0c0f49577103a4b7c42482b100263d22158c2f5049e0b0c2e08f4d070e0c12155c16b071e3da20f4c1b9049e027c26d84d91fb23d8480f85c10c06200c97882330c6e18f42e485e1204d075e37e93b48367093c04f822b05863eecabb881d25be1f147d585c11e860bb47de81b31f6a05d62fc85cf02e906ce1768fbd0372180c10e85e700723adc7d7826f25c505d610b8690802717740e5401182ea00440df82a9049e027c1618ef705e61704401934525e255dc78380131dde06e430381b32c063c0a0bac011007e093c04f82c3025a05d4abb8ec9103905d60ba80110556075c7ec830f03d23f141448eda83d307a4156c1fb1ee107a612782c303d23dc20ebc2ad02eb004401f81bf05560c3c154824f013e0b0c26d84d904161704179880310162034402934525e24ba445288292aee05d40dc9603046618dc2cf85a503ae0a1481385e90ee61724301901f0c22) (ReplayFast.packedGroup 6 0x1fb444f840b05f21ccc15687750ece4c640998f0d0a991f960d2819b07160e3c3f287e7154e1fee3a18359225a5ab416392468fcb1f945538359248d1f9e09b81a50f6a236c55d47e58e860b2455c8aa68fb74c6439947d9881a26ca3eac0e30f491f263e4825b04ba40fa3e4d06104b241123e2d0d104b642aa3d2d59704b6096486f4209847209d20ffc0210f4907f60fe909d22a907f60ff917d03fa45220ffc1ff0412450a3c5ccf11a12196c6854761a28e45ec162916e8e9b0594869473d861e1e3a394c1a50116057a393c56b27751c96259868508b51c86342856f2e291c262f086350b6e432c30086892b5200142a085188a0f175499f41cb86ae5234394872b0a0e1cec2bc856302c613c40e597cd0ff64d8c43d8a2f0c76175412e8427267d072e0b181ca8e0f1554aaf84952a1d1c162138a328de71e8c36fc30f1a191b260d280932efa088c2f382268d431254a3846118d421842043c08702bd1b1639e94f50ebd1ade3a8832e8d234e1c9dc8c3c8d17235c17d46778aae4ddc9454663858a0b248fb425fa172095c12f91b08c3f4a1c3e0461da3b230ea30bc16706a65b4a308c79f2891182e1be94fc8c0f34d439845fd8ac64ef22fcd35128be4c022fbc4a9293d17d60ce81588bdb1c2c37d45dd8ade11722e7c56b268117362f6826f269d1706128861513d116ee2ab976702ed14a6294852b286a10d22d4c72522f1169e255949a8b4b1d349d287928b4328cc18c459fa48e0e3c8bb459d82ca158cb42947a8a9706e40dd828c89b31fb428197d8880f1f64063430f8802101c18744cfa3ba0b1c8e74479892a24acaaf440786da0e3c7c7840688031d143a88348860b595c18242b18f421604b058eff05610f0eb8085ba85630f0c20082b0888b146c65c4425ae0a1622187c74d0ea20da41874407ac1634da1e1c7450b02597c1e182b088031e2c17c431386261cca1fdc50d29ae22b21f0c5e50bc64eea1e1c54b0a6a1ccc39b85ff20ed0eae16891c08753006404d4393833a1662096c12d007a4bccbcf43138bc61cda188d4212a5e17ba187c1592ca20be2182d2d50be25db217ac29b18510ace4e983d485631d343a785430b021cdc45f87071a6a274c0e942ad89ba4f3a132c4a30eae0e14102c34f03d34f4c1a541dd86fa4ea20e5c3571f3a52320e1c4191bed06f63638a2e831f1edca8040618e860d5401cc38926da24a44304013831e045c0d6401183d2004c16181dd061e00e40e1880510520a8400881cb00c2000400582c30026077418781e90072070c4019345037a409c13b93531ef506f60de801103960994161801303ba0c3c0f480390386202c43784d72fe61b1c3968f072062081498f8305200d099613286c70d9e4052132d0270d964042030c1cb0586004c0ee830f03d200e40e1880d114a234400884d704ca3fc47fa80610bb218e43639259083e10b47f48203252a3fb2132c01103960b0c00981dd061e07a401c81c3100a20a4404884b26263f547ec86c7054107ee19182f880c33fc47fa8fe50bb201820e5c1bd0586004c0ee830f03d200e40e188051052000400586490ede09a41ec901d054e56bc34441bd8026077418781e900720044000800b039607ec785903504ca09a432482c303862014414880b10de0a9c81c82ad067210e40588ee70bba4b441508f850d9207bc0de9024855b1a34344841f0bd64c7c80542a78ee6529a132cd2d0c3e06f20fdc0110586004c0ee830f03d200e40e1880510522034468902d03f65fcc15041cb8586004c0ee830f03d200e40e1880d114a2344008800100160f6413481fb0395081626b841f085e401c101c5e52f5507ee26b9035205a1764363863900c2199c805841f085a1794bd590168397409481a85d3252900e60ee801103963d640f480130002002c0fd8f610d9217e41348f5d0b9a00e434841fb802607a40ee81cb1a5a0f620e5c1dd03d207ec0088f611eba1b1c00982031ed21cb43738f651eaa175421681cb0d89080e0ee8f6903ba3bac0f481fb00223d847ae86c709ae1cb47b282050686080c6ab420583ba07ec0088f611eba1b1c3968f651e1e0e3c009800100160bcc1328323040a0d2a132ceeb09ae080c67d42058002002c0dd84db09b208ec69a420389c60c147a841fb83ba07a40098001001606f42f0864904d2080c1ec41e983ba0c3c00980110002002c1258259154a3d8432481e90bc206f41028f5103f6080e30f8202840b06f43018f3b09ae56e45d58e8a83f706f42f0864901760e7415681fb0407080c34441fb8a82145429886e10dc618742ca84791eaa11646778ceb0916339a0f4c0010016077455286490022096477580130376136c26c851503d207ec2e482050c1507ee12c81dd0002002c0088013154a07a40fd8f511ec23d643648eeb09ae17a47b284e319f619dc67680c3171d08160fd8f511ec23d6436486490376150426d84d909ae145413c84811da207d42e485e91eca138c67d8cf308ce3d543728f6884071dbc7b441fb8c9206ec26d84d90a2a17ac39041e99a5a07764e180010016098c4bc41d78bae01820e5c8d12e35004e00981fb04023d24009820504060804000800b1d2a098c3918fd08027004c0fc80010016136c77781e9037e072c125825d25c616747bd8f752ed619242f68f6f11ce3dc20e5c1e90026))) (q (ReplayFast.packedGroup 6 0x1d6254ed589153a58bc8bc41b182961322004c00903613436248926899e75e244e74ceba0ce1fe2673c3770d6255f2666c1bb036e0d141a4867d04e9097e180806084a7097c90490b904a6475a013c0272b2133066608cb904b62a6a660c2c505925662331c663245a473c169924091db23b48424cb9a14e09748e44c5998b2447a331c66323ba0b349304cb7ab2a42da62cc4cf058e0eda610cc2114a11dae33d94d300b2512c3b54c21858a0b243bb447b873611ea5d5c5330a6e02e2155c2ab23ba085483142ab841a0aaa4c8c0ab13212e763498c790a7e32322acc55914c111ee1cc847b00492ae66b68d6f00fa35aa401c6b1004a3b2a3d9c0291841039601583650f65009e013801901c90ede401824d076d2a9616a914e94d3135cbef47b38f660e420ecc83703b201340904a558ee62d1a23dc4ad08f5293600d802d029d28ce29690670e65276e3d7802b2129271ebbd851882671ccc0998158938746fc12d9228936753ec0ca405380a2014c48449798ed25e2a394c1d91abe1ca2219c493073e10ca494c037125225e24c8c04901c925e601b9164925309348a54915922a452c12c909e924301244af97a291c7117c26148cf809a1c8caa58730917315b4a37915722c521f6aa688bf0e6113ee2b684fa9027204c887920b059e47fa409c81322260b1c901481385aa0b24886480d84ba421a3f3d0c104ba48723f2c24f04a242323eac5b12ca10926124932081cf455c9dd402b81ce0d0419f802b071e56842b987308f9354043b985208f8b093412c90c2899f3e5c2674777a166093c8dd44cfa36209448eb43b79006094488343abaf1e133c885402b8056039e1c5947680570cd419f802b01ce2e1466087b50336335c60c97432a4a3352073c02b066a0cfc07381a51609039e015838f066a0d043da819b034a039c1d58297155e2b245908b1f02c6155c0be87f1112a13e439980bf0dfa5f12073c1a503361ed401583350682039c1d5cb9b1a4630bca9297431a41039e1a083352b3e02ec1c78297164219ec3d2402b8f3a0cfc073802b034a2c4a015c02b01ce20343ce838f0f6a06945af844f017e146ca0e959a805700ac09887e6805706940aa80e7101a1e741a0802b01762bbc5818f1703820a5c12e8b630cf61f2410a91d68557082c838402b82aa039c3ce802b15de0aac854820d20810aae1058215207d00ae073879d066a0d0419f80e31a4e014449080dd029e00a4015815515de3a345ce876727760edca0d87c313a621b20cfc02700320372099d31905f1039e073833f02662e0c15581ab033e3314a098c1685570cfc0738adf02670cfc1a0838f0716039c09982ab052e1ddc1ac91d1042e080410a91e12356417403483ab02320124587809b01c6037405683fd13210eae1c58f4f1e9a0cd41a090ab11c60eac4674777867e039c0cd81a5158d0aae8f28359055504ce0738341067e1d5c09984a317323454a0982ab833630b2099c1330ee62052099c38f01ce04cc15588b906b20cfc3ea42ab87160e3c1a082ab27da233c3e281a501c50aae1c58335068209643bb87c501561942099c13305521f9a099c33f06820cd415587670eea039c1c5838f245604cc1ac87d58416066c60b41338266202496d877784b621f2099c25b1fe5039e19a813301ce4c643f342ab871e22e2073c2ab071e0d04073856f0eee06943ea4769802e4802073c0e702660aac3f2838f066a0cfc49487790e8e1d24b2887690592472488f825d25ee429a3b4d1f125ee5662073c13305561f941c7833f05a640ec3b4825b04b2204c0738d271d8d204e1a0856f0eee47c486e87fb81561f02073c38f01ce1de23b4c25b1025039e19a83410ed2039c3fd954e92530aac3f2838f066a0cfc4bc8f6b125125e67b282ad12570b247a149298ed20aac099838f066a0d0407387fb117b42d412791bc8ff71da419a83410ff5204e19a833f0e8e1da4b2888128ff74b3430f88bd20fd1f961c7833506823f848ee8fe3049a22e490683ab8eee1da407342ab86821f941ec838b071e0aac923820b23c90aae1ac82aa82670e2c1c7834102661f943fd82ab83365d0c61b4133855624a43b987670eea0e2c1c7833506820cfc1d58133248d20261568808875724a41558359034a0eac0cd8ac287571dcc1c794ea82670eac4718c59055a04ca155c33f06820cd449487750ece1dcc495838f070a06944bc83d9041608541558f6b27fe418a4bcc1a5067e0d0419a89290eea1d9c3b9892b071e25e416282d1049a200c05580dd00324b948904979867e0d0419a89290eea1d9c3b9892b071e3da488591f31ed60b1c128922b237a04ce099964a9293186c833492b871e477445c83d92f1e3f847f1820d25ca4a1c838801902320372494c38f11c923d612e91d691db093c87e48e785ae093488748e5a276239416982d52215239689582d723b909262d785b128aa0922467c25904ba478a45fc5e7269d148638587150c5e148245ed59d033e5e2a45cd25f04b64772433c86723c621f6126920e90cf0944ab948658be234ba1d5c86507564462432c2c5058e440a425c21d0ae520d60f6881f809a076240ac38f0e65204e54d9229059a4972406c79d034a2b02404c1330a99200e888825b21f91f9e1c582f88fcb1d0c2bc838b071e134419a833f0fca04fc2ae8165276e) (q (ReplayFast.packedGroup 6 0x235c22b96f5093a5a52749c1f30f2a5c7413d97b69d23155c6ff89cf0b0e140c6f98833121a02fa747c30d0691355e6ab960524cd355e6ab82952c0a33ea6a4c36900b61ce495580d69003035c237c5810f3e582c77f8737143a3524399938d20be1894356846f2cbe1a2a2eec7ed209a4b0c455880081af035c2ee8e911d1e326414c8c369d1f504c73b82991ab5177618680d71d2202fc74785dd1d260a5461b4e93a8260a546ad4e8f8c5e3b14049873525ae08a268cd60b1a311776611941319fd035e06b85dd017d38be04996108bbb155c74885850bba1efc74787330dfa4e6c47988fd25864ee43fa89cf2842140c28f813726be1fbc63c45ddac1603642b786852dae5c9471784b30e4a17742a0853b0826513c95c94e89c5f155c717858d115641349db813702b2056c08f973908b5035e06b80be9d2331ac6fbd4131c2d1a76b05869d1bed035e18680d9097219fc06b8e91012a1fbc31681232dba4f2a748ceed01b212e433f92f92e7209d40ad812305c209f417c40d781ae0d22747ce792826326a06bc7ab0686035a39cc9810e7125264a4875e8b4322a4455884f209a4d8c2d04791861e1e4239cc3690e72016a68bc5c300611ce605f831313b655940d287390aae5e1cbab815d02b25ce403a81371a2e504c73b8e791c72508495685869a2f05942ab8c9b193231e4611851f0b0e183c24b88ab115a41349b1887702fe1d7c68b80bb0cae3234250845a9d170c34742c1a502671ebc1b281329c970254a034ccd8e860d54bb94839b00220e24a4c2570631035e34e950901ae151c20993f3068a252406c8ccc81af542431680d69bff22a4455884f209a2fbe9b1812c8e731d0c39f8e7880b70da439c8bc51bfe2f5476e8b8f00b60a6c601405b817e0dc417e81f512c64e0c5f7805b040937fe39c836f178929761b881a506620d1a39cc36914ba1ce47258dff1bc237747428dba85d30ba439a4e898b0a060c9854e85ac0a39426ffcddd1b7637fc05f4e5185363352727d41d284937fe6ff8e4f2ffe316a727c5572fba1e146ef8299115234842c696d7091e375a726d76f1bc1392e05f8e439bba155c0d295652f0e316c6e285871c4f22ac699d04d1a6537fe34986992e12375a39cd1d914ba0da46f0873918b628345078d2b017d37de3d58a330e9237fa39ccdf7070a283c506855702c65f741ab8ddf272e1ce46ffc67b0f5628cc99e84130d4a195411d83449bef0c4c6dd4dcf80560e42189c3650f72425417c873306261bdc01597489a93417c1878ee09a5712e495a4a5d86de29741b48d2b0b0a35246c9c1ad1abf4f4c1b88d4f82b2591c5a94d4998d626744cd837127a6352464c829b1846041e0f6945901260af4b0c810702b505c6068841502e203cc6fb4d4998d6016c61b8edd052a308a68cc7ab0a5a2fba676c5870b1a31e42478caf1919320e33697ba94bb0dbc52e836880b7036411b83712eca33b433f8eed004a5164049827500b60bfc15e961894bb29741b881830b0a3b749c182f905fa0af415f8b53035a320cb2f8d190ea259ec7c7971d04f63b0c1a78d1d81b21a0c13a4d198b0a3462641c37105fa07d417c82bf2c163b740b1855727d62fbc64187ed209a4b0c45597550a0606241ab8cdf99fe0a6c73b4c838ade05f40bd80bb026e1fbc0ad811f01165ce4a7f845b073619c25f7c69d17dd29761b881630306155c2c28edd2706337c17c82bd16a606b464194272dea384c704848f0b1a22ac456904d10ee05ec09b87ef02b637cc03a8a5c990716140c1837127060be415e8b53035a3b74641965f1a331efc1a78ced846e19fc06c96971dd9320e1b882fd03ea3b7466f8a37146a0cec0b58bef052e384a5f7c7ab282e33aca84841301ad1bae31686ea953b190c13a40d78cf615bc25c918701ae115a240c48100490dbe1ae938305f20af41b78b5294bb183c4354a5b9a3223f23f5c8ab2ea91a9e068904686d31a9c52d8dff0fd6373c1b48e5106aa33b4725874317de5e240b297d527a9296e54e8c8314ba296c5694a9d99da392c1b48e510fd6373ca098bee8fd71fac6ff86a7153a4dfc64147eb817e33b472597890d4e1fac68e8e4d0b0e16347138483091e0254721815f2c0e0f2cb784d1d81ca275a3f5cced1c965e24455936306d23944353835d197e39341998d49212a1ebcb918e4e8d4f0dbc6ff8a9d1906066405f436f834a02fa1b4c36f1906353c6ff902f0f46297452d8b5906d21faa1b7c6a706de37fa353ca5d14b60e0468e8e4d0f3e1a9c39e4d1d8536347269bc37b27b230c4b3d459983460dac9c4859899db33b469b8dff06ca5fe2676cd370f7637fa54ecbef1a6e392c6a78e512826373c6768e4d06e25f7472783570f564e0c76e8a9d248d33b669b8e4b1a9e3944a098dcf1dba0a6c6764d4f9a9e393414d8d5e9a9f3a14bad8ced14b6297482f8d93060234dc72585550c2e353a742cd131c9d357eb028cec9a9f509c6e74d379a7234dc9b38e4e9a6f34dc52e8a5b269134de69b8e50825b05942f7856328f65084a9a93fb025934de05f8d371c9632ec676829b0daa393269cc1a7017d34de68f8c832fba2fba695d45d017d347e1be8f63017d3476a5d8cec953b33b41808d9290ff141cb9042f185e22a723bfc1ab25110bc697e82f08eb31a6439d855f0cb610343bf887f11e6) (ReplayFast.packedGroup 6 0x160415941ef9a6a07ba159c7350d2a0aca0f7d4b30e6a07bc9d045a185362ba2269c5a111861874955897f0dd20e14200851b09a6146c2c0855d2a360dfc35e82f9055a273ca928b57115636cc6ba81372a511ba61c293af06f259ec3cb86bd004a582c17c82fd057a0afc0f9827b274a1ba4102461d92fe410c774851b0b0215744e788a91156213c82693632c163bfc1bf88a305f20aa430e8163285e05f409b815902b6047c089879c8c3b329462f861d0e7e54d40b28948918716844bf8c9f1186378c4628dad16aa4aac73d48c59dd258144518d01052a3572461c163275e0de43cb8e7b208636b409f84f70e061fc441f960505f234042dec2a906020b6a0fec19914ca03c40ac815d0b6a16f40dc81b7026e392c0fe93b713610f0e6258d73010b058c2ae817b010a144a18cc16507861cfc18c48a386fe0be4170837f05f20ae415b82fd03e6160477f960b02b2056c045811326e602cc11c93a50dd33b0c06a86e8910b1cfc3f687f7109e23fc96c95dc8b4316843a7479390d603ba3a7c5810e6e582c77f837f118a1cca2d0c74f0f2e25fc2c083850aba5814b058eff06fe0be415485a102c61e4c28d89cf11564134a17817d026e05640ad811f02260d243cec15b01160dfc2c082b700222d5c35e847e8f27058c14d855d09be335c68183530e7e14142f790d3026e213c271815902b61fbc479811f2e721d7c36792628b430a6c14c855d183230a461281650e0e1cfc28d85a1139d1d3e14c829b0f2e59ec35e802506f21d44b02960b05f20bf41ec82bd057e07cc13d80d52d3a3b0c374cd1d04ea587466946c3984a30a460b8697827e55ba34ad7b10e69196639f953502ca5a2432c44d58fda41343fb884f10be23fc2f7838909aa4e6a282c35302c605ec7be83110fda4134961885f26be0e240a884d585362c7221ac7a10869134e65295c1189911ae65095c1189510d61bf87930d7a009417f876287f705a4ac843b1afa203ec03983b111d50e864288bee81830ec4116405b818225944b1805b15a62dda1b7c4170ca9016e02d833500b63a1405f405b86de275c02d436f80b603045e28c050e9e299c0d48c0080b702fc52e80bf034a03045e28c0300b60da4602855f11125e1c0ae89812eae30045f1850500ea301c5c7851f2c1a55d430783fa86db12542488e3681830dbc06043138cbe0682092ceff15f5030618980bf2aca02fc06080ed834a03ae1b286c2818303040758c991bba39d475388891cdd03ae0758ddf0182016c1b481a51c86376cbc38dc5278a2bac6eb40eb80b60da42b080eb19365e1c63c8a7b1112325a075c0c100b60da4444941306b21d0c2b08e710cb61d7c479884f06ca230c2f740c181821e7402d8de1017e1ed43ce8e731cee0da424a8561034a03ac53c8e390a3e1624455904d08de0d046ad40eb834a1ed4bc3879d1cee0da4739849509861ebc8cb40c1824a03043748e788183049451a80c1141a283c72640c1817e016cbc380c10dd239da060c1a915d60da4aaf88fd110a23cc443865b0ac21ba464e8a7f1506399471c840d1a7a1224a4594ab086a0e8426984d50d2a1a5c07580ed0182228a092c0bf024a29f42354125834a016c0928a7901fe118c51a836906da376c6ee8de11b8a5834455890d1a420cf418796ca86db15841b68a7694f30254a4c4a7794ee29e4bb78e7686db1cfc676836d0d7a0a44115955f11e6213c461831899db39cc71c8a7bad76557a282c495092638d2092c369024a397c7308dd70e0e398a092c025024a11ae53d976f1cf10496bc38025034a28d42618125141a3932092c36919da158439f81251cde38dc28f8f272f690496206865b2abe34f44798505201e221c963812508d533b624384891cdd2bae2558a378f76166a0d1c1a322cd28d60b1816518b526ce06185ba921b4d8c82697ea88df0594b59405b80b644240d4805a831717fc39b405b883e016c0c5836f1bb504b63f688f310a204b2158c2b12c81062e0c5846e900f05645a9813126e920061c682f88e730c3c3d1878e8317159c0c5446f883e016c6008a7514e20c344c08e7308de05640ae8133026e012c73888071062325a237c7430336325c1ac836505f20aa4b5644258aaa1cfc212405b86d2016c06b880117aa11bc60187392c0a2baa400c73912c62594bb747399a3e11bc6018c0716ee059c05f880117aa55fc3fe8c05091e0a6439c48019d16200234ec0952d3111be237869c8e732fe4b6b8ba48d3b1a7448680be8d3b301c39c8bd5061a2ddc0b3957f0d3a3012486c96312ca34aa39cc73916ee0d9c4b2896315f51ce639c80e510034fdc602474f8aaa26046988c068e73588c603467386fa1ccc17c82e32cbd14d62c1960b1dfe03c206bcd1f01ad1276ab889b281af1ce402d836901ae20046a4849d1aae155c70a8e1302d61cfc58588fd017e4ee43fa8587284224346f9449d86d2016c39c8d49093a200429a8c99193619cc1a882fd03da1c2614d8c228ce7155c6ff8ced017d14d61b4805b0e72035c2c08eff2c16352424e880102ca155c2ee8e89276e05f406c813702b21fbc0ad97390126047c22d86731d1e0044384873527421f0c17182fa893b20047098e1518d628dc51a80d70b023a3c748835105f20bf415b82b903da07d474985350a86151c3a7907927421a0c39a86270bca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22c08c9373045a070a325c29b18490776a2e833b1dba23520e6d423188d06d60e681b503ba2d8226acde91d021d0ca5d8ca5095f5ab423cc2a91d8907760e68383095e58ec23c81b5164207745b1408d86aa02320eec35514fa15e40b2855d09a207745418ad683bb24ec49b81dc811b13c4981808d106107360e684af08f206d41c181ef96ca2c8c49e893f06aa1d0c0ee8ad92d5a0aa47629272839b13542578479036a211c1aa8a7d02ca582c2be8eff03ba157414d8299037a07bc5618265276e54cc5638ec52c2258940e6813701760aa403a80990c1a192c00890d3159a21d428c84e309c20f141f44847ac1615f477f81dd0aba137c564816306ae13c498197cd14fa1bf4380829b053206f4582873515c20c1c132817b0c663b140f68845108e58440e6813d09c65ce415c92f1100a4a14a5988c7047646d2325c35502ca1cec4289363062e192c51741bd8e761fb43fb81bc8d2b1a0c34a49398afa582c77f81dc8d2b116c22e83af297913560da8383095e2c940b284790afa157434a8adb16aa14141a98b13026e04e414d829902b613545778b0300ea54cc762962501320044154860d168614642f790d30a3a0f1442984e310ee0fa234ac94312820772257c1b5095e2d8425781b50d2924d614d8d0a8d2b3b7493944af88f206d41c184af0d2916ce18085b28d2b2d8c39d8579126a24e42ae84d1251a2b5c0b184f12f9a072c37e8905209a4d8c43d8735145e102c21386571696159c34a44af88f206d425793d3251a3b7452e835714fa29e614d8ade94bb0a6c5614673853630aa257c479251a06d41c18adb27a62c4c38184d306a20a6c17e81ed15dd11e60da838308f20e1426f87bf0e661bf42578b5c88f30e1426f87bf0e661bf423c84af91b604dc0ac8673035911e61c284df0f7e1ccc37e8b5f09e219cc56a42b5a9f6514a0dac3830aba137c15a84792b8a069c0da8cbb02b2057452e937b026e01d453d8a79095e37a46e98cdb1292372a526c159149a5e549514a5d834e15f457541b588f2069c15a855d09a229742bc873b17c605941aa8159026e4edc7be83110fda1fdc37f8701036a213c9c3889f11fe0c5ca468395145e1b14052872b04a24cecb014be397c6069cae28cbb02b205749bd813700ea2fbc62f8a19143637446e481cb260e4b825f7cbef09e21bf414d873519a2333c306954097df315c60c894918a929761c182b508f22f8c0d395c50aba32ec0ac815d26f604dc03a8a5d02c605ec3f8889517de141472d92e11c7d2fbe6ea92e11b992f8e0d3857d09be2baea9d868b8a6a05645a9900909ba04c43454479856a0e0c23c8be3070a1efc5758bef0e661bf46448c311949322639b87330bc61bf43a183552d5a021415481371d8a0bec3f7897d0c6930c665088db053604dca778c2897df2bac2ae84df1bd23794630851b2516222c45488ab0d261a640c686190e66376407486fd2e12598cb3584e497c711e41c183850f7e0ad45758a9d06aa2fbc5f183850f7e327ca0e936897df2a741aa829b03de1ccc37e8f7d26d204dca778c24953b2a745f1d41d09e12a7662e928b11564d8c727447987060ad42ae84791bda39fc740928b115641349db8137053653bc685447987060e143df82b5153a2bac23c8e7d15f75074bb844798706157457d8b5506a6141409b813d02721354a99847929de2d5e14d8d0488f3146c9458479107222aa57dc55d19464a2c4559363283a4e6a575c5352d0d2a762ae84df1bce28a45128deb0d2e4a2c6bc88ab0b9603c4826936318c6058ca17817d026e1cdc39980bb02b21fbc0ad94ef0dfa047c0e9808b2c26432c4e98dd50a8253fa541d7cd048320c47dc850b027a04e4479887b1072109c51741ef86aa1cec2ae84f126061414046d6ad02722c72041d611011a07340f682b9056e07bcabc808304822a741474a7f86fa33320ded38711fe06f43c14a5d94ba329a53ec55d0e064c74a9342b589be29dc15a4a7b9d02397468589491c8129e66528c891852252463f4a77834e357a1a3d383068d29766458c2b129232024e7d53909d126c607f9638856b0e0c15a4965acbe0be215ac3850f7e137c1b882b492c70c3cb4746418c820c5a4a4c60f2a8123ae13d82df168d20e639f81630af61574268885126c621ec2f7831727361d7c050979f04ae20e2341c6832be91e4e3ef8792918b016422d48c386f605b419748a3809257cc06f479d837606dc00d8029030a2d1c78987b289d715749ad84eb027e312a374c5812c163bfc82f4383a3b20e0a34ac55d09be05ec0be813701765d340ad454395ae134c58744d9aa8a235a269c16309a50e0e21a838289a713dc26c890288031af401293a48707134c34a83830a860e1420081ad09be1ba2200c2b3161e1a5ca438b6087071a5426983830a3615744e788ab209a0e1414d96051d122b0a1c1c69509a60acca4383830802146c2ae89cf11564d8c82688a9109e228c0b284f70f3a2c42451cb050d2e2c8a3cec2f905520c6234ac4d316b6134c34a46e986fe353a34ad6050b41187609f87031ef910061c2840107061e5461880e08b6704fc38182da8a87134c1c282b3035a0dfc77c42b387020be415c82fd2c163e3c2d981f303ea150ca6882b30e3a41e22a1c5810d6a0a1c9d293a1032e1cd42a2862711ad0ace3ca916b0a86) (q (ReplayFast.packedGroup 6 0xc520edcca103fa31720c8c0e908f9019e28d855d0b124b14a4788ab0dfa0e748268546809f00740278067267a1eac2c1837d0e66505c17c82fd25ca0ab40c7c8d702124a3a033d33d28ba019a0abc0c31691019e0b6874b0f560e141bb833b244e50fc0128a3329ee16bc33586a5048a06140ed974701c62d1a027c01d009e0674033937f2d0d019e0ce87b7072614dc0c8955d22c217d40ae80672bc20bbc0c7404f8706139c027815707f64a2c455904d0b66059427b97ff162116ce26f8b231442287c0da43fb8a365a444559363209a22a442786970aea157426f84d107f61cec51785b302ca0d54a99889f062e095e12b87048b672c144f689f103690fee26f89ff151228040da415789be055c5488a8f036a2d720abc4df0b6619641aa8a7d13f627dc58692b5033203ecbc9819102420fec0ab4659affe2c7a2d9d7ff16bd117e21383c9042a0fa2027c65909ce0074027928b08be29fc5918a21143e03c222fd28b115a21dc4559363209a146c2c1855d09be50942d986fd0fc20df422f86b90e6a05246668b19162e18340ad8491073e510a027c58309be14d43f0837d2976117c0a4815b009a0244027892715d22d2459e8355073e477c1059242924f24dc58f465989ce0e0c29a865916c9117e2c18eff2c161f841be814905f20bf40ad82b903ea0244b9c804908bd196600e83830b063bfc29a960b0fc20df40a482f905fa056c15c81f500920244027845f16be15d428d969111564d8c826855d164a19645a7445f8b06249c46b8c830a62150422f4a8dae6e1cca2d9c19901f606449f1815889cf00741c1855d09be582c9c28373139a0bf44b282bf16762a342d9928b11564d8c570938528ba137c1b984e712c92f8ea28873511ae18943708eb689cf4a2c4558619209a146c2ae84df162204fc9a384e702ee1bf41ce80bb28a21cd4b9a96b695c30dcc17e94530b065c4451786b90dfa195c39a862504f21b6c75b922711ad16cea2e8b5d139a0aa49c2945d161a1c0ca1288f91dba20fc2d98ae8951b4e14a2e8b5f15132d9434b8b128d531bf4b36449f8822127c354951f0d463aca541ce571cba1a5c6cd4a799c82364434b8e3c94ab1cecbac45478ade19ec2a393f2927b226c05d97768a8f151cb74845e92770d5453e468b8b4609d22a1c40b08f907f61aa831083bb358414a8d0481fb03f4be741b58b060664a96868b02d254f2085c7ad0e661c2c38a857d1dfe1cdcb05949d0eae0dc476e82fd05f207d415e81d30b920ffc122815b06765534ac88a55094500760da810b293a1eb42be801d070a3a7cbe98af30e661bf40ee884d06a2150a0eecedd06764f32085c01d036a0e0c49d81fd03ba29e4085928b1156413449e94132a4a35d249ec55d18be24f4626410b870a327c6f196611b5a058c085850a94f30e1453c928b11523b74541888b2a4a06343498cc701d20a54b6c4a83984e0cec14a8c3a94f3327c6d6816306ae13dc8268edd10be503c68041dd92760774526928b2ffe29e2526d7ff16b507f649d93d303fa15741c28a4d251622a4455884f209a2a0ca098e89127e33641a182951a492a0e62f81650e860d54a998317049e0d0c61d4a4d870a327c5ad8de32cc2058c7dc850b0e861fb44288317127e54cc1278343030907f6526855d251622ac82681fd14f329fc5904a4d96b62a3454480f0927739f45b1928b115641342ae893b1b6a04fca9293b7194e51746f5493b868624fc480cd65052a3422426c73705f20bf415681ed03ea55140e947e1ac163bfc5aa401d836a0e0c00e87ad2fa63a7c57987e10e661bf4426816511aa1d0c1aa893b2b3613dc28089010fd924ee1aa8743158e5ab41548ec514f123565898adb06a6134a426cb05164a2b241ab84d28fc31eb4a4e857d06e23b7439b82fd03ea074caa28ffb070e3f8200ec3830aba137c1c288d5109a24ec94588ab209a007452681ad16a6056409b8131276e3b143f04a4d91564134a5d837d0fc2059466684f716251f8614d8ae0803b0e0c49d84df003a284c94588ab209a0e0c3f0816509ee2934a09829b182d293614d8cca8fc30e0c50b87e115bd285e14d8cdc8fc354943f0401d89be066407d819102d2007249dca17163e2c345af816509ee1fb47dc893b15a9285e2ae84df2ffe284c5ab864b14f604fc14d8cc49427024c0f68ec52dce056a49ec13f276d00760cc8a4d02b200740a749379426285c078484d836a0b0c46a8383126e24f43f08a83068621325aac37d05f20bf415b8aeb83e6600a426c84d2976499a426c29915891f8694588ab209a22a4961855d02c60d5cb9e818d02fa4e44458809d0536054c18380ef0fc22132541c34315052b7e14d8c189507499c49fc09303da51a4a7741fd8b963bfc0fe493d926e4a2c455904d070a24f4744942f026e0e14a7783430532061249ec937127a2b6ca5d829b15dd24f694588ab209a157449e8c63276e04dca778672927b07f40cc81592db628a249bc55d070a24dc49e9661127e2c7c0d68b5f0a1650540ac493f870a24f449f83430532297253dc16302f60a6c3f68fb919ad2976b308d23030a12be3a184ae927f24fc4dec2991ac124fe7178b56927b24dc56a893d053230e249ece2f0c9524de49b893ba976168249bc19926720574adf829b137923560da88479dba0cec93341c381fe) (ReplayFast.packedGroup 6 0x157439d942511fa23fc44c8863002202340b283550712085456781dd1599023662a8a6118ad004660f8a61183900069e982c300ce013c00e855d070a0ba499e801106ae023407780011a62222c945869311520634074928b11524b0c458850f115a21dc455904d0a36137c1c293911d1250bc10b8215052a04dc0d087ef0a7a372cb3583e880030b0c077933d0aba13446f2874306ae058c2e585792d5a3ee428582a90fda214443d82f905f64edca99831708160a14141813700022d740ac815b0fde235c08f847c81df0d5c0b185790d82157426884f10e764c0c37e97cd042e0854a28824109e25f741ab81630aba284450a8dc70396147448289071216413443b87ff02f622c4271850f07d10236033855d011a336c6988d02811b019cbee873b011a335a008c01d009e4f4c0338307070a0ba427385cb0af2157426880ef18c232840b2874325165f540be88a9276e213c9c3889f026e2b6418a8783081605640ad87ef00220aa434980810226047c28c82fb08fa18241ea40ef870a0ba4273855d0e7603bc0d68159026e2b54bea93b7159103be39d838505d2139c2bc86c10aba134407781db0a364a2c9c893692faa32f445488ab115a085c10a86fd0dfe0a54286872b109e4e1c9b1887728a21e0cb90863907760594a9a83170e0a227a1ddc98d13123154283839f07d1076e2e58eff2c16317413e81db0a5a1cccaf286fd0e1e1a947be8295026e30e40ac815b1ac6047c376427da8a242ec3f741db98ba05942e58eff2c16157463d851d03b61cd437e94250a26167486988fd026e0044154889902b2056c17d8a610226235c24f8c8483b731ec28e8c5d02ca1cec2bc855d09be134430686250dce1b6c37082951872076c1dd8c85073e09f4210821507d20f941e288d3191d10860b2873b0af21574268887310ea227c82693632a6a109cb90427d8712492c924842110b9076e77680d90a7a4be413e827481df172c77f960b0aba0be417e82b903b64a2c9b48ccd0dfa2a7439a86250c3603bc2e441db85f23bcc15b82a90b963bfc62e81db02ca04dc869829502b61bf461c811301161ccc39a86db01650c1e00e804f00ce4f4c1c282e909ce0b0c2bc855d09a230644bb897b185230940b287430a364e3c9459369197a0c1c45486ff0e021cac422884f113e19042d544e78b963bfcb05855d070a0d441aa82f905fa317460c8c61057207d49458a9d11564d8ca1286b90dfa1cd431285c901de06b4b4a40ef8e6a1b6c077823b07070a4407f8be281df0a546174067809e00741c1806701de139c3db86d50e661bf446a8b2489cf582c03384df070a139c0b196870f56505c29687330e6e1bf4385860d0fc2146c48185131402364409b8a330cea05640ad81ad023e34649ee8d9b0d4601f46d144e780ce318c6288ca302ca04fc34b851b0a2632a437e87f881df007499e80ee88ff52742b484a90dc62064012879d19d503be1c1801d009e03bc36a8b65141650ec36a80670f6e151c39986fd0e6e18345928085026e056c03a81630af61cfc5a78b4303bb1574268839f14c252c4448889b113e1fdc211817c81df0e0c00e804f00ce0e142d982e903ba146c0b1855d070a4a2c45488ab115a4b0c8268877285e05f47448137027a04e43f7815b00ea03bc6f68aa3153e342c72096b126be5d4c0a9809d042e22ec3c940ef89be4a2c455904d285e04dc1c28e890fde056cb9c8159023e01d40b1855d02fa02ec09c813d115a21dc9b188a92586146c161847f0cda22c403f8153013a03bcae6873f09cd03be5138a231b9a375445d839f07ca1f7c077466d86a65b446ea8491073e0e1c924447fad561aa454641dd8b96019c77f960b0aba137c1c28de71cfe07743998737271a579437e860d1c7a021409b815902b606b403a81192b7211fc72b8a61073e224444d94b12b9a1fdc211953488ff19b4b5541dd870a019c1748de70e7e172c77f960b02c613440ee8e572d82221409b815902b62a5c5498b5f0fde044c08f808b1c7a04ac73486b1292e11fc2a49484910b15749db80850fe21bf444a945125c238f20eec1dd2c16137c5af976501b23bb4442813702b61fbcb9c488582c6172c2ae93b7010a221437e82f905f607d413b828517c50ba63178ec505d217d22d9c383003a013c033855d09be13446318ca91946059439f8575251622a4455889f209a4d8ca10953527361d7c09b80bb0dfa109c6458a8d28a25d42033c5b3267a1eac3ab806714165f4ca4e833b01c6128c39b94890dc615cc5a381fb863a07ea033c5b3267a1eac1c28733282e1bf403381630fc2146c3d587330dfa582c99e89030a26280409b8a3302b204d40ad81ad048f0204089811901164dcc11682471073106c05c47e19b623e4c71e4067994616cc99e874b0f5626a44d58c51146604fc33587e10ade019c9f9841309061bf422e893d2a851f8609f87ab1916540c9c68c808b67137c9e985b30cb31edc1b889648b674f4c2d986591cfe54946db4659a7a616ccb0581630aba137c1c28d5f1dba0dc40d682f905fa0aa415e81f30cb2146cb48869711562804826942f026e056c3f7807503864dcc53c8da302e253541cf8a828cb336c4682813f0e0613dc180968a8beb53bc0d681588b6732a42d993d318a116ce34b8ca30a8f1b5456d44e78ebe109c41c43fb963a))) (q (ReplayFast.packedGroup 6 0xf2c201453f8d261fbc71b853f182914f62ab8385092a163445588af26c62364b0986fd0e661cd43df860d2cf61a4c350451381ae155c64c84950cb61634455904d26c61d7c14d93fd184604dca7744e98002095c64b8e711cde158c2898ddb0a0a04dc0ad809309d1144e73784eb9dba13a213ec257000213ac9e985130dd209f464d8ddf282639e213ec53d2fba37841a9827d1bfe38e428f97548a7b316c1d08c9c8a274f4c64b8e7114ea376c538835320be39cc096cfb9025a142a275c00104ae4f4c275855701ae139c2878e751bbe34c473c9605053633f2287d7dd0a26377428796051bc1144e06b85570bba50841a98dff026e16343f7836c8a1f035c3838e5089cf139c64d44eb80024f4c12b8385192e39c46ed8e6f0ac6141409b85f509d30a6c67c44e799321c1c62d447f837e09d212bc2570002117c23f44d3889e051c0a584c186fa2bac17e449fab5a02fa23fc47f0002095c05f83852b5a0d220c7c18f25c911fe000825708f702fc235d60b244e00941b982f9057a0bf426b858328a605b4913860b0786235c048815a88bf02fca69871709ae160c28c84f90e6a274c2f283ef297618d2210c14b02b510763e183e589ae26d42b583d18eaa4fba1e1c147029653ea1ddd34107a21d5212bd5e704ad0e0e1aa96cf109e5b8c2f7425784ae00041c143a586aa155c3a197d5276d0e0e1c183a38b060a2a1d0c73b0aae0d546ff97d5187a0e844824383a8ba0e8c1d2838301ad0e965068a0f03690e8e53a8a7103690e0e1be856106aa1d0cbea9533083e05942bc8ccd05f233cc2c682a909fa108cb528314860f06644ec42e987c21cd207ec4d72d8a4caa07ac1992672160c0b6874b01fa03d42a68d170839095e4bf85830002095c145c1992672582c77f939284af2a1454081b4848312542c688ab209a22049b196130dfa196c3af946327fa0e7498b42178f9a42ec9ce41dd837206ec14541db8e2e4ec20c8c1370dfa4efa046c4b32a8d02169ce863480cf13042fd404f804a55e200ec5772a15004637e89fc800300740278067000202343db801106ae085c00887b7141615f40c89331293a12a4b0587370e660734296860d0c4a1b7437186fd1572021409b815b00d6146415683cf1d6e09dc17c419180221b543db87330dfa13c458840118daa1edc0c8801126621ccc37e81cd1592566c28e8acc839b52743db87370dc615a4b0584a9004a28cc3a494890eae1b54505833b27a20c8c25180e32b262d1a0c8c6d5158d00463db84df2cbe4f44008408d8002019c027801d0aba02340b18357032207340ed8d3111164a2c9cb88a911561d04961818d0c3222c40a981512a4a1eac4f789eb0e66505c37e8d6b26b629841d2839d074635b434d90f11add076e04681cd0f560d5c10b808d039a1eac0b1857909be0e146b987430e6e1ccca0b860d0dfa36341e1813702b2056c0d680751a3207746ca41cd8aba0734bee8d312a4a35da0c8c067003a013c000808d03b60644445928b0d2622a40c680e90f56137c1c2960b0e6614b437e870b27a24d1c15e813716a6056c0d6811f08f619d49ee419183b61eac04683570322085ea0e84d28323076c3d5808d06ae157426f838513ee27ec39b87331466505c30686fd27a2363415e8b53035a34646ca8a6100fa22446ce92c3095a1a8c20b819100fd076e04681cd2a4a5f7494588a9031a222c76e8cc901d21a4c14a962d034107361ab8163039a134c27b8a7d0dfa413439a885f0c5e0e241808d02839b058c2bc86c10aba13446d789f513f213c439d93032f9a072c37e86ff0e02241448394510e6a41349b1887b10ee3634306862f02f65c8431d80a10a3a3314271845e811b137c1c2808d04821eaca0b87330dfa076c9459347115604dc09f861902b213ac0d68d190399076e04682410f561ccc38586fd0e6e18942969417070a03bc10b960b0af215742688c4b18ba267c63d81db027e05943a18a330cea506c28e82a909d20be417d8891050a09dc44f840b0ca909062ae8241251622ac8268257027e1a5c9db8c6084af4a2c4559363209a22a442785790aba13446208c4f2c1205943a183172a665c8412b889e8483312c62e893b1941085e2ae8c251832305c0b2874306aa04fcbeb40ef8c5e3b1439a86f72ca217d2046c4df070a023407787ab282e1ccc37e93d105520af45a981ad1a3254440ed9347026e04fc0ad81cd188e311408f8d0c83b715746258c7b027e0c0428e884281df582c0ed84df070a328462789a7027e0c049a393910dfa0d44399895d0e6a0d1c312861b035a03bc2e441db89be0e146c9875703b6509447e93b911324a2c275846b073a147463d862d012a55420edd60b0e761b042ae86fd0e061bfc399895d28a21cd44c28983130e312c622860d0c4a186c28d928b0b9222a445588ad0c6e4e1c9b188772e4203bc9c88781052a0854286872b07d60fa4214850681df1cd437086db0c360d4417e82451e0a0e0a046c08d01de1eac39994f70dfa30949c08c1681df328462786c3027e18bca1c9346811b1d5c76e86c28003019c2bc804f003a0e149e9800114161edc36a943b011a00440b187330e6e1bf430684f116461d0c042813702b601d45a681dd168102363db852d0e320d0c9d1947f08fd0046505943b0daa1edca4487330e6e1bf43068ad90af2) (q (ReplayFast.packedGroup 6 0x317c19d88b918763b74613830103823d2c95c8f1e830b1c5c39a844f03b6534c1ce8137072e0e940c28adf0c1a18cc0f68c5505fa147c24b898f06a222a445588ad270e413443b93fd2bc60f8a0c2c44f026e0e142b687170e6a0f84a69833b1dba061424f84af0c6a180c76b44afac160e141fe8569035a05721cbc7170e6a155c2278137072e318c9db904d115619cc4c7863319010e5e19d8299187d0b6e07784eb03b6113c09b8505072e39f46d6835705b60c046808edd095e378a1cbc4eb0e2e03bc282838503b6113c09b94d309ae144c42396610b7a0b6c14d829914ba0e5c96a8cd714f616843d8856105520b141648cef05f63d9c9f096d711ad0e5e2828717089e0e140ed96610e6a051cb0594d300b20e5c76294cd0c460aa416085bf0f6216cc58f45bd83b6211c38b8735089e051ca698059137a2d5cb0583971d8a533431182c10b7e2d7c2d9d5792dae024c0f686bf0446098c1474513acfa144c1ab833b1ae61d0cb56829b05523b14662451385323452282c44f026e327c0ed850518ba144c9db8561190a328c62e874306aa0a6c14c8c2518723b1456a82a92dae4a5c6478851120a27ca289cca318ba1d0c1aa81650fda213c18a829b05523b146124505993e3b7432544eb8a0a13ac2ab80ef2556144c6d38e7706ae34c442b83891bba0c0476e8cfa8a2713ac28292ab01ae155c24a858d1156413428980bf285e04dca778cdf1a623942289c0d702c6155c24a858d11564134b598385017e50bc09b94ef06760612282c0ef19320a6c6118a13017d13ae7378c97255639cc1ab84eb1bb61d0cb5682a905363b1467c449f892a26ca16dc16320fa5b52077d5ad01dd09f62ab85dd276d03be07792ab0aae09f416d93d319be34c47288ddc87430a6c67f42db9932308c14b8343186d09f649f80be81df56b473782990686355201cc257000200e424f85050a2617ec2ab8385035a03bc13e82db16ca05647448357026e41342d942db870a5f740ac8e89026e1fc4826883f11565a44281851f10662d0c1a8906928a20be457786fd0b7903be2828513017e17ec1c281ad158e2b6c56c8911121e0e8456480ef15860c048c1834f05b608fa2fdd4272d0d144e28286c115aa47645af892d12622c340e58b5c8a0b0e140d68504893f095c01c8001093e0e140d685130f7e02fcb438f371e7205640ae87372ec6052cb9945138a2602fa24fc0390002127a282c9cb017d10862b1850484fb2c4cbee8b1084831c340e140398072090413e84e90a7a582c21096868af714f4b0581590fde056c09a808b010204640899373045a08f45d580b9082a520a11fc4e912ba1cd4a28861b0db61b843aa85c9047e15da210c37105f2108415e95b12af215ea2d9c83311565f6a2d5c71b0c4a1cba2bdc38505fa0be40fa8349057e11c22bbc6552e8e14cc2a3d46122f110861b882fd08420be229ec0250afe3bfa210c1f5057a0afc210847089d31c6cb9d44719006414a210c113084255e2077c3851dba03ba16dc72d22fa237410c962f009a4152120c03904ae00041c2827d09d20b6c29e87bf0aae582c39987370e1a1c6c2a382410aee3a046d984711a0d15de26b83852fba15dc6da8d090c6a0c0495e94ad1fc639ac72d9545090e495a120c3850482155c2bb8e4b0c6a056c95e94ad026e50bc82688ab0b1a12542478e4884830e14bee82410aee18d4a56829b19e10b6e1c285130f7e155c1c2857b189a329c65283a10e66317c37e85771dba0dc446f81d3184e0be447c87ef06020aa441f813705b515ee1c2960b0e661c342a3857703a615a412082f48aef07d417e8371069115a6a56829b183d151e0498edd02b6594476242418aae09021dcc14b077114fe2b597470d06455a274c27d04ae14f429f85471b5a13a473d454784ae09f429e853f070a1efc2a38e7f1b5e0d5c1a48edd06e2340c18092468a8f0e1429e87bf04fa095c29f87330dfa13c41a48edd16ad14fe1c287bf193e1ccc14d8c251dba3b1498c94ee8a7b00e413e8513870a0d24287cf8f2c160dd4b3d82f905fa0afc2c084d70d7a4e9c200971f11ad13a65438a8b039639f21b6c37f06da546a273c1370a090db617f840084fb56b401c41c3880259ea01cc257000209f41b683850692139c2ab94270072070c6d48e7906ae215c1c4830119fa024c0ad847f826e0b66a178833209a0b620e1d4272fba36ac76e8cff0602509c542960b01ae0dc46af82fd05f207cc15482bd08fe04dc3f7815b1c72047c0e184911f9a3f3c46b447fa85e1fc4826883f11560b6cbaa86fd0a3e514471c42d98a061faa01cd60b284e035c2ab8c9b133a312464e873b1dba308c180803906a20bf417c81f503e60aa415e82bf09d2163445593632e420b6448694250cae04dc61b86fd02b608dc06a8735137209d216cc5570b1a22ac41e899d01ae26cc2dd8c370176358c11b847f05b113a6248848718f2524464644e79b4a29bc5398e71192e1b041c281cb1ce6509c1a441cb8ac6058c98184f103960b54658436d800209f412b84e90aae035c1b684e70a1e377c6d48d310c2e39e4180960519f90db606b855706da326c73a84950b1a22ac826942f053604dca778cfc86db035c2ab85132fba14f473b967b06ea0be41a382bd0a7e04dc0aa814f285e016482688ab0b1a120c243836d1cc2) (ReplayFast.packedGroup 6 0xf361e583cc8793042467343bf81b21c921dac10f286d07ae16381ea87671d4446143a584ce1fea086c10d12bd0e8601d8a0887331e8c5ac43978ba6281a1cac05b17a901ee02a807a87070774230432d872a0f22182c55f2c2d0bd610f97b2840f349c83a41eb840e07aa16dc3590a1509f625392a484af1d547659692848f25740e141fd828e04d20f8c3b30b91022620a87cd075a12c40a3808883df147cb48412d87320e6c240407f8b4a1e3a035c4952ece5aca02ec717089e15b43d5874b0ed61de201cc0ef139620440ac815d030a4afc17e82fb00d60dc42dc96508003000401c857d00ba1edc03f84d70aca4b74407936f0952028c39b84d905f614b417e81ff06364b92051c7b72a021edc9f884b50e6101fe36a80be80bb00e403f80a30e1a1c5c37e95ad04ae01740b18385025a07bc27883492b5a36cc95f857d1dfe582c1b88edd05fa0be468381f503e60614154830102c2072c72c81370ac221020f7d60b0afa3bfc9a487170dfa56b402e8163070a3a046da856306924afc1b88edd05fa0be468481f3030a0aa418081cb026e2102096c07f01461c5c37e80392b5a095c02e8385025a13c41a483711dba0bf40c292728397159476f81cb02b506162b284d70afa13cc07788d6825b00e403f960b0afa3bfc05193490e2e095c096893504ae00e403f960b0afa3bfc0519349025a1c5c65d8b64825b582c2be8eff26921c3437e92bf00ba058c2b284d7025a07bc0f881371dbe05640ad81a726664cbc0c241f19efa285a0f7c6fd19763b140f682a905fa0d440ed8b24825b4afc2be8eff2c1615941b88edd05fa07d40f98161025a04dc76f815902b6069c0e5d333030b0fc404d41618afa06f2051c03900fe50cc2be87350aca0f849a892bf07de135c4e986352602052c1df818504ae3b1415495ad0e661eb409b805d03da0bf41a880a309aa0c446f58a191436072c6ba40a380721cd403f856507c24d4495f83ef09ae15f44e9863503da0bf41a894332602052c1df818504ae3b1415495ad0e661eb4ae2813700ba05843d881ef01462c120b0cb6508422c92096c5630eae05ec3fb88ff0eb60a6c3c5405d825a01740958ca480bb04b4ad689a3134207c4386871b2692329c37e942511fa1fd495f856509ae15f402e81371dbe05640ad81a726664cbc1f897330136317c0f6838280bb1bf42b18757134626847be817702f6317c05d81611dba0c1402e41f1825a159426b857d26024d44a198735026e052c65383e113a64ae41df8635030a3b1462f82a903f904b609681f10e2e0bd465d8ad883e315f4096856509ae4c049a887330e6a052c3d683e125720efcae28ad8837b0f941dc822c830b3bfcb05895d07ca08b4a3a81f1065a0bea096d2bf0afa159426b812d0dfa061409b8edf02b2056c0d39333265e0fc404d8ec503da0aa417e8351037a076e2b1874c830b1c6c38686fd2c1615f477f93490ac61d5cad685651efa0614a1288fd0fea05dc0bd80bb02c206f41828adf00bb135c1b882f905fa0af40fa81f30b921d542a6841b082e00c446b814b26660ed402e41bd99763b74564418598c63b74339412d8afa159426b930126a21cd409b814b07c2274c95c83bf0c6a571476e8ec503da0aa417e835106222b22051c56302c613c498180a32dd504ae3d6974081df069cb3340a386ae06f203fc039000201fcbe980be80ff000412b803900fe028c0778e75025610d46ef8e790f620a6c1548ec519f904ae6af8edd034e49ca077c0010072095c03f80a301de04ac6ee8435025a39da095c3850692158c01c8001053602fc49f81a719aa139c0ac40ef9a72357a051c57d1dfe582c1a883570ec60bf473b81ed074101fe1c28c99193610d4051807f0691028e76e870881070bb413a407f993a316c1aa8a350ac6266c4ce829b053206f461180bf186e05f405d80831d8900e601c80ef0f565d0401c80ef0f56095c000807f0aae035c20f812b2c161ccca7b852d282e1c2ca88818501460d5c42b80bf05b20e2409b830102b2056c4dd811f023219d452c40a39a26505c3d594f72c1604ac0b1807f01ae155c99e8757070a277467f8e3914660c0428f849103b61624be080a2830b00e4077800104ae344c3d58733282e04ac0b1807f01ae155c99e8dab1b1634c428f8d712eaa22ac82696b306762272095c07f01ae107c2ab933d0f5631244ce899b030a327439994f71466505c611866b18f25444180925f0922493c030918324ae10bc62d833b1fce433a03fd33d0f561d5c1c289ad1b4a325c5388a7314de058c6898e730e6653dc519941719f21d243358e350602076c6ed80a3026e4c6403f82f905f6158413b83690d4a5d1a051c66b0f561cdc0ac815b035a047c08c89b927ba193c13a834480ff1d0c18087ab0e661bf41ab816302f6210414a87ed055202fc961884f270e419468c88b100fe0c5c3c383690a12054c09580a283b71eac39986fd14664f4415482bd16a606b468c83690ac2210409b824702b506164cd899d29e61e643088b9c81df00e412b800101de13ac227813703b60b6c0c2827d072e0b641ab8deb06763b744804397889e04dc38b827d0e6a155ca1782d9209a0d5c455829b0b1a263c24a83970c663b746e6439799e24f8467441858ada1c5c39a83e103b6113ca69813709ae06146538c4d074a)))) (q (q (ReplayFast.packedGroup 6 0x19c401886a702b6015c145c323168d090e0858001036206b40e6803904960ee42278147068a076e51c8a3b02e20dc4b1f41b1821606c40ed837d07cd076e0008199165d07360ed80388363160c145816182160004597410b82161ed40b0410b8072092c0ed812b068a073408541858262564207bc00101862ca2075c039000206140d88e1d01ee090c07540f7800238746d880391cfe090c07b805b027e1c0c5af83611cfa5cc447e889910d24dec71e40f78072092c0008e1d1cfe158c1218b5f01ee0d843468e7d1cae19840618db102c6427c1fa8305078a05fc8c8872887eb395c2418493280a38f21e2c563060a05fc09b95ff23d103de54c8a9506c203dc1dec0d1272503de73e8a99152a03dc14b8d0481ef03dc0798a2a86c3092c65f835d0699090e000849f1c3906c60b1824b03621ed40d487bb2512442402d8243162636dc6cd9787080a19846c883bd0d1a18aa121c1a9146e120c944805b22121eec3da824b027e090c34683612f0e456c1e28e811cba3904736865f0fb10f1609f83c50186563c3308304878b1c0c72d93d71c590d861258b651e2e2d3c071866121bd090e51b84832512016c88484050efa2d9478b8b4f16861c0c3308896836300040d881db84960d3a0c2c039049600040c28db11b1231443da83f4830b00e400081851946049470e4185830a11840c287b503b6158c3dd907300b604fc0d4836122ba28dc64584830186198418285292b1d076e1b08ca8830b000449c8c728073061401c83c50902358468a82431a460d640ed813307fa06820edc35903b60ba40d0974300b5090e4ef89e106ba0be417e82bd1dba07cc1ec83350342158c39d84b502b20d1c4e2814b1aba00c41218afd2f0e03cc0b88d3f0522352c30786930926196cb41875e896b069457e44af87721f34b994481878a00e40c28481096a0d9417c82a915ce134c1b282fd03ea07b417c82ad095d134e0d28b1e896b0d9417c82fd055a07b40fa849f095f299c0ac815d212a594498c81310b621cd45a98635256e14bcbb1449f834a2d7a240c33307890f4e1ac83fc878b00e40c2800102d6360c70e83d31c220f146de82e982c60ba21e2c33b078911b60c18d9287a70f1422781370e2e534c0008e1d02c60cec6de966109f21cd47dc87b10bca1fb4154817b1d8a0bec2b086031c024f8431a43c5800238746c181631c360f1420e8e10878b000470d8e1d078a1ccc37e942511e60f4c0008e1d0e661bf4a1288fd0fea158c000816302f604dc2bd8b2e878b00046c18e1b1c3a1efc1e28dbd2cc20ff64188fb90f6223cc1679424878b00042b18a3b14720f121e9cfb91b790f160b1823f0dfa509447e87f527aa058c0c181ad02f604dc2bd41cb81b25a9a01cc1850072276c3ab84a30002072cbe9812b06762c1c0b18001162a02fc174cfb908d9072e00081b1afa62cd201cc185007205863dd95d906ca259201cc00102c200e46c08b072b8a069c36a8cbb26f635f40ac815d1b0a330c6bd813705d100e60008039160d058600083c502c2072c70a813f0362387c59995c5034e32ec9bd8e0502ba338c6fc82e980ea25220e5c00100722cca0d8c0010daa2cca0b0c1630002158c0b08a0b0f6e4e3439986fd083a509447988fd1f721fd40bd813702b6593c32c8dba82c3058c0b081cb0e76158c0d8841d06d202fc32d81a70ebe12040ac41cb82c6571420e80be8363000470981b107f9058600081610072127c01c92bf0aca135cb05857d1dfe00045948b3106222cac95e961507a60ba438d870d0eaa172476e8417039615340a5822c8073069c01c42e98aca0ba42fc4161800257140b0849f893e2c520b0c57d1dfe582c0b044a7863e0c9417c448191fa04dc9ca43c58002120459a80011c4215f4ae281a71976381c0ac815d26f6339404589c71bf60f14249860f0b1600e470b416186e2058224fcfb92d9d120600086d51669107638183fda53213da1a0c4d708390c462448758830b061418883fd0682049461c43fd830a0c440008a3918da28ec1fe81b5165d0ff651d8a3909a50c463ab80010afa128c3d6949d0f6a3a7c6218c73025631ac2ae813f0676314c3a193b70e661fb437e93872b36140428e878118ca0d44998884c830b00040c2816b062230e41fac36106990c460c281a1000205ac3dd95d92c9a06a429b87bd14be30b461f8a55186d06160c28311069204946258ca118ba0d9417c82fd03da07d41fa861d192d0fd615683fd0a5e14641fa815d02b2299c98c96510e6a16c4ba743fd87ea05740ac8a67263259449dd87350b620ff431a43f5834a2b521f3d57116a50c460c28333000231b4bff8b2e830b061423080011272314c6218c710622187463543118002314c2be84d7257e0f14188815d02b200e44088075265e0fd42418c652bc251dc762835105524c642f793510e6a214c1ce860d10ee0f9a188c00106210616199837100024a340c283470623069c565418585fa00040c28aca832b0dac084819483b70e2c17c859f05520c4416a81da824b0d9c17f8583024911860d48a671111058695f84d70afa0be417e82bf0f8601c40b041b19b0a1c0c709410786e2041a07bc09301ee06c49694145828a0adcab6442181c615ac88b43f18e762c2a1e4c4ad079104a606c812887cb0264b084127ad5e049a1f1cc8308ad) (q (ReplayFast.packedGroup 6 0x25404187bb0c122f6c5d88bcf17a21e845ee873b0b3e05644798137110e4d84a00839501de2f4a0d8c0830f76182455840838106151403a82f300020bd404980952b8a069c0d887ad180a2e545f4854117e90bd617980830f5a15a2179c0830f76151403a82f505e6024c04a95c5034e1eb46718df91c0a1506307849327164d72179c08305e50bd63d680d31c290bce3dd87ad1665020e3dd854501060bcc04980952b8a06c4a5481a72b8a1e8417a845980020f3614d8b9685eb1d5c3608e1719ca381c6fd839f0cb6124c307918b231a15848c441b1834e57140d842f38f76020c3d081e58bf62cd2041c0d30106069c6af87bb0eae069cadf8545010202540458093137e0d2cb05815901aa00c40e6c2e105de08e417d8735024e07d402193ca824f55e409340d38aca5f1a041d3d30f761d5c2a2834b05ea164c2c88155010618ac0ce80d3039a174c5538ec505522b9a0e6c1e5039a2f42069c0011596073459440838afa3bfc2a2864101060b8c39a95b9017215042088519265e274c1fb83d4817302e422b40838afa3bfcb05854505f63b1414181f5050a09dc9f28083009a5304179870f0d05020e0348eff2c16587c04184dd290a14642a495c9079a02e61398458810702e4018873501a61c3c34180828c83582c17c82fd056e0b8c15c80690e6a07d4adc868308b6530474b42f58a8a15f40ac804b05c20bbc17d8ec50e6a587c17a97630a62165a31dcc6b00022dda315cb1500022aba30ecacb00022a9a308cc6500022dc22d4cb2700022aca2d3c6930b4d06c62b2814d0b5206c2305c6a708b51626b0d82f68a8b16242a24561ac86010a2a2c5610a89177617193648b171eb45ed45458b161eec55886090b161eec55885dd0f76162c56587a1166a15140ad46098b0a1e8401c45dd8f5a1eec2c587a11c462f6c2b08c7102c605742c897c71c2a15740f483371b823ee43f694188a8b04dc41893d3162902e60f982770062034c20a84590172151495c45a18f7631ba2c5c5a12b8a0e142c587570bba0d3c1a485a10afa582c77f815d02b6129c2c9837105f20bf415e82bf03ea0d04341814f2b2223122fdc001158117769e985dc8bf3000414c8aaa8bbb0e142c5875706961edc2de96110ba7000414d8aa88b7b0e1425a45a18b121e842c580010b7a16842b08ac100022a9c55a859f26c64f4c16d8aae8b7b162c3ab8385069216b42d045b385362d9a2d6c0010536169676e8aa88b430e143db84b48b3f196c189458b8f5a15a42c4c1a702b915a60008abe8ac306740ae4529a8561562289c87f11bd142e2ad89ce8a1312545944505905a0a9226ac4d50922121c6f844eb89d6259a20ec6bd004a06ec20e44f39c6638ec72984851ccd0d86712836089e31c3439744eb800228e2273c0011c1513566fa84851c1508462f3821d0421037600a801f01b9019603293250539134e08c9568896b2af40008b30893f0134b174481a5825c32236c24b01b9118629b950488bb38640008c08886f5694265441d84fe01fa066c5b90b590326064800301990ff6187878c87f31c3439943f59742121c5d143e787f24bf20d9c09d0366019440b43d387a6125459f43d39696125c59b43c58bd6536a1e0c29b17150d867148e31092639121acc49316910c4e2af972085d30c4c17491691c410c4e6378ca706aa317a174c35706b236fa121c24317522fcc3308c0e8487090c251865f17e9090e32e8af482c3058473d83131ca905860b08d5d0cb6352a02ad2db08ae117402a83c10b5e4bda0edc5b10b7e1a220e9c0010ac2158c70241cdaabe3ee447941b58ac65f220d8cedf0aca1fa20b0c65d0cc2394a085c25d213103ae83f868c80b3096447a403981d6016401c824b021603b41a641578496276c1a6410b80b203ac0d2803904960cd4b05835d02ba0564bab8347197e56c417c881f028e14f419184c9049605c4346892881eb25f40e940eb82162c3407a805902ae042c075974300b60cd41748b1e81eb042c075803901ea05840ab8b5d02c61cec5a497ed02b223f409b87f52b1d05860858b5d00b2042c075803902ae0584586415780b2042c499892f15a62b5207ac059021603ac01c80f502c606c40ab89c102fa1fdc47f8b5d16921cecaa941b1807203ac085805901ea2c345ae816182c20f4c58f416182c6107402d89b507721cec2b18933125e0d740fe82fd02c22d6c58588fd0fea05ec76e81f3026e00c43e695f302b505861ae82f9057e24cc49787b90a5a095a073d46f01cd03d60cd8ad480b3042c07580390002360c0d88e0102c203d463680590002384409f81632b1e1fc444a92e11bea073470d82e91b7a505c70c8edd052e338202cc0011c02073470d80011c02058c22781372b1e1fcc441814729a601641ce87170186158451d8a3909f2386432f8735086e1794205840d2af252bca2f40f5800238040e68e1b147628e412581b50332135cad8844f0ada051c07a8344839b000439d97ed11fa1fd4bff94a318d906c601c824b068a042c01c81cd048606c46af824b068a000422781470772076a0d8c10b000206c46368d8301d60d8470882e908da36f21b0c0390486073412583b902ba4f84b9983448487042c00081b118da07346c18a3b147203ac01c81ad048638441748dbd02e20dc417c82fd057a0afc0fa81f326e6) (ReplayFast.packedGroup 6 0x1b6c37380750226535423e8c68884f05640ae937b2e7204dc6328eed2a06319a196c435012202860b285550aea14d4ad680bf09a2146c9459629097611e445488ab115a1bf437f8701026e138c306862d00ce41349b1887702b65ce40be97210d8a01d405d80a1084e2a346f78a2d065a0fa22acc7b9101d152e186824b086a0d2a2a2c24b116e10e448a4435886a299c048449d8f8a22f2082c24b093a04140db854b0dae2d1a1ccc921297e057a0f1c1e3012108f6479869111f9078e0f6862f03c634b2048c02f012208f42ac8180847b04f40178091047a156470e82b38002303211ec091005e156422e80910ab208f40f4c2b3049607a211ec0910ab20e642a2823d005e157c57382a9053615967628b908a8b00bc5eb4399812208f42ac802f027a1efc2af8399035a20c409b87ef0a89157e01783e598da00045bc42b3805e0acc000816b066e36f2048c13d012215642af823d0ab2024417a82f30aca00041f28bcb066e0a640d0452390ba215c96193870a4a148c7d043e580020c343fe834b0536125c5ca83e517d115965ed941327a637022afce2309530004609423d805e04f42ac87bf04790246048813d005e15643df84a88ab310d41cc44a98e661bf41718f7926d110d61c7838b26961cca1ccc13d005e056477c82ef0e660e343df4091873204f460880011c420cc46f595ad024a39dc0488ca6873304f40178399070a00043df8435179a0cdc14c8bac886b00044078c070a360ffe21a8732873304f401783ff0ac215643df8bdd02d60e644078c730e66058c37e84a88ab30cc42ac855e8ac30cf419b8dc287ff04f4ad6856100b60ffcad6805b024a0cf45d68c3f01230244bb881590dfa20522b0c13d005e1efc5ee8afb1c2d157e5e68deb18c634a459281a501224b4c14b8cdc8ab3289451480f11649150619b8bc089b3203c1c789ca897b04dc25dd7832d211006a098c6e8733370c175d45d16690ace0178bc7066e2e9a0d3c00124ce2ea40a9c295172504f60d38139a30a1c3c1cc87a32ab2582c20040a582ca1cfc2ba82d92eaa58a445488ab1bfe4b0c42780a3027a04e445883170bde0294bcf81530f95069e37482b320860d2cb0282eb0b023bfc0d3873485d7160477f960b005e0dfc17582f91e5a0bf477c82b705be056c0fa81ad023218d49b985e1041112a632e807f0eb64d5c06b44858a365752240d64903fd11e639a84358dfa58a21ffd3572e010bc62aa9144834f0dfc17f871d05c616240d342eb86fe0bfc3138621034d01fe32e80c3092a533a021c07f008600920d3c36d0e1e52da0ced4650e4d060670d8001181504ae25c8b50814713442ad887a812304dc0a6942f2592016a041c24f243d01f614c8abc805f10d401740438d7a5992017c043005e42540d4802e80cf1cfc0b2889e805f00bc0338af305d5019e0178585007204ac021857d0e6e1ccc38782e305da0bbc033960b1dfe056c17c82fb043e25f49e98277069601f42a283ff01221654298848080fb4e346b188a304e900be021802f00cf415c29881a7097a019c2be87370e6632ec9cf402f95822ac403e802f008612d474f861d010611e43154083867617e203ec02f293a12a49988541008616a455b808300fa02fa041c717014500be2a0804301062afc5588ac1096a1cec2cf802f11e62adc9c389390c3a0d5c3c186932a4611642b040838a82010c55f8ac103022adc2fb84a92876067496e85a90c3a02fc0418aad27a618ac7dc88910ab21cca0c0c12b0086121425d85a900fa02fc0c0856509b2522455482f1055501f639b87330c1a1bf403e4485a5ba50ec05f85a9090a0e7c2b340838abe020a2b3ca4f24d1156637e85588a8304ac55a4529a1f617448d244d982aa5ee21c9c4d905f504ae2948001008626bc2b3839322ba415c94e85410b5218740b187330a8a1bf41a48b0702563e4c05f45618692151639982e305f63b1407a4529886a159c021915d20ae2ac42948043135e159c8ae90570a8212d45608aaf08f32b9c23c85d28a83010c4d7929d08b114a62b380430726457482b861c88b33b741b880f505f90a76000829c869f2ff40008e0e85eb387c0008c0e85e731c40008b7c80ff0dfc03f42eb8b0a00e211ec5dd0e650736b0595f105f506c632e8661190d034e3a18316812b0bb4769408b9f060a42021c7b70085020e381852911bd010e04180430002022c3d68c0e8117020c02180010116034c3ab87bb06920d3c2b285452666135c4b6896b0afa07f4253932f006208f425a8093012a57140d382f101fa046c408408b8106010c000808b14ee2af2045c083008600043dd875712da25ac2a2834906962af4049808b012a02040d395bf26e603540e6815881df3b145c940438f76020c02187b70f5a387a021c0830f7616143d080ef008600e2077c7b717b1010e07787570f6e1eec0418545147a28fc0698cbb0116025404081a702b256fc6af82eb05c20bbc9b9834b05f61cd411c812701aa07d4021827481df1edc3dd8b3101071eb404187bb069203bc2a281b101261e8400082f305362e52179c0012ffa11642d981a72b8a1cec1ab82f50956165c29982f30b3e23cc9c385a70f050bd600082f3005e0a6c5c642f380020f020d8c7bb01060d242d680ef81061eec2c280ef0eae1e6c01c858a81df06c40d395c50a8a))) (q (ReplayFast.packedGroup 6 0xec2082c04b138d034e3d58a32812b00140ec406b800a1ca2030c2e31011015626e81fe804b0b4c473401daa9e1dda002c005267a00bc002833f004a117400e8bd706860a645d3401d80c20014774802f000a0cfc012845d000232b4708855d09a20ce46de8165068605ac70e85790e86015470080c308de197c3f687f3003a227c4418e0b081610cc6fa95fd165d01560178025000a0cfc0008b2f0002001419f802f004a14d46368005067e0004012802f1c3a001419f8001004a00bc6568e110aba0ce46de8165068605ac7dc87ed012900960308005004a00041a1833900aa2e6c14c8bc880ab00147748cad004a00041a180551752304460185511a622decbff807c80ab00940028343034e24fc2fc4025800a009419f8ab1000a3ba4002833f004a32b41ca855106722f045ee8d312ffe2dba012c061000a0cfc19c80550c5605942ab8055000a0cfc1a1816b00d603dc0be904d1156038c012802f035a428c945876d0ee24f6c05f406b82ca0094002833f00aa155c1a1816b0eae1874a098b352e164a2c455904d02fa02ec0824055804a155c002833f068605ac19c80d318a636fc0b1805500d636e202ac025000a0cfc19c8c5302c6155c6568dbb251622ac826817b026e05f405d834300aa05aa069c0d3000a32b419f834302d6044c7018e13259211ba089c005067e0d0c0b5802502ca32b4069813d28263ba470381131c2d04f66378c670c76044e24a8d66820b00143a2871306da546c1bf82f905fa1a0447540d3800a32b420f80d72592001419f834302d605942ab809582fa02ec0bd813700ab00142b78cad06860ce49ef815902b61fbc3b7811f012a01545a340a589222c9a030d33d00090096002933d2ffe001419f834302d652ec5714005805e0014012843503010096002813d004a12a409e8025000a10d47114025800a0094000896f12e2018419b81a1052a2e540838abe81230d5c2914061804a00041c28005179601841798d310aa256b46024061804a0e141a58091000200144b8896f029900969e98005086a2f6c0128dc1282631c2012c005004a0cc4a2e8b32804b0014012834b1482290c0a68090804b0014048833d2ac2066c1b595652ef206540d08101004a0e64082814902be01342a24005827a00bc030800505660014017813d00c210d470e40a38cfe036425c8460800b018421a81e9086a0c341a58005005e01842758145027a0754052873b0af20244ad681cd035a044c0f18b7917ae30040b382db15ce156c428936301460aa406986b90326102c17d822b0c36189437086db2c563adc46b41e3805e00040f18c6c82271cccaf282ef05da19bc11d86a50226056a0f1d5ad005e000470885630e7620c47dc813710e61fb447987ef02b654d4a12875f1bea5ce403a86fd09c6138477687351c02183421683ec839b0244adf815902ba052417782e1039a1ccc0f1873528a257cc373812683ab0c3421a8061012200bc1a5814509d605320c9d5ad0e6a2664600414d86fa0be479682fd16aa0b8c16f82b902b607d402487351ac609d431285a2815f02bc0c9414592d2000451d40a5acc20d546364061a7a604f403081d5028a04f403080a503aa0cb42b083e91b862f740b58b3502c60aec1048e17029a22343f78e071bf6198406196b309220c12104ca4b148e4a2c455904d121a50bc703813704110fa609e806103aa0cc45928e8301210cb66318331056f2dfc0008c72841305c476041d5a7a6029403085550122075400083e916da0d5c42b936b047a0e24b90800106ae25544a886fd0d821cd4ad694510c1a18bc5e28bc3170a146c945888b0dfe085465e88ad0c72143439588770a0e12441f541d58e760294030855501220fa421381d502c64e5c1a8832d140628141a5802f05f23be417e8f2d056e0b7c15c81ad03e607d40ad8d6326e603541044427985e0cf462943e98122092c1a5832d8e761ee426c805b0a365074178431788a2017a0eac1d50a8205aa0eac33d173505160008bcc814b4e140a280a5000201845574145814a0004030895712a603c208dc3c7033902969c28091014a27540308b14814b0184ab28067a8ba280c50280f080c3018409e8067014a00041618b7f023656b4603411b86a6059c39f85550a364a2cb1488a911561bfc961884f26c64d7cba98317062a1d7c0a88ff913d102960308435027a2cd4ad6806700c204f421a8c730a9605ac5ee8a45149202440528e168227046c37640a58a3611e40b3873f05865dc494584bb014a1bf4454813706a21ccc427815902b60be437081192bb9019e030813d00ce00044b9897501e22b02033c13d086a01845258a4701e22cd2030d5ad022615540338d3106aa000421a854b0e7e0244360802f128a251c31d851b00c208f49b48479251632f4b9086b90dfe183431788a9115a14343958b7116ce4e1c43b82150f060fa41f586390852144a089c06706aa10d4186855501220d2c11e93692e421bf432b85cb2c16051477f87350c361894260837d0292075417c815b057201243454067886a155403381131a622dba089c43500ce256c4ac80f11561019e1968ea7086a00bc03381ad139618ec28d938b0975019e1968ea70a9610d40b580910aaa15d4ad6863b09a2146c94584272c5212ec23c88a90dfa04dc271862d00ce1ccc0ad8c650816) (q (ReplayFast.packedGroup 6 0x3d920c8c20f041a4162059c48f156d022607b80b3011104ae24a86a12b4e5c0a044c12b03be04ac0c881cb011203dc0bf81a5164508e69dc8318839704ac0e581df8f72545c34f8a670e6606949ba8021a6324b94010815a839704ac044819103be072c6ea8deb092a5c0c59288ab034a34ca0e5c0f7011208e414481cb07a65c0c45593630b3e2c82144c0f709ae5e1ca228b1b12262c8211cc0f702fe069458c4217892a0bba0efc0f700ce04ac56481a5047106460c882172826077c5b2423994ce05fa10bc19100ce2b640efce83011203dc0d295ad02fd06460c8808928261cfc0b285570aea077c3dc95170e661bf4a3d859d2c5223f427e851f2772228471684230b19077ea0982170e0e2d8cbc381a503be38fa10bcb4f2f0e069471681df857605620c8c08903221ee403395170e661bf453381a52c52147c5664191825603dc033819115ae072e0d2817e832304ac07b806702fe06943838ace82ff05740ac84d706ca25849ba94772632594439a85b12b5618d4bb1852f277504aead680f68237450416391428113022407b80b3afce1bca044c0b301ee1ee408d812b0a5a2c945b28941128602240bf8b4282371ee407b852d02560644591891912361cec0448b1702361cca0c8c7b901ee14b4033941315b224444878089159a05fe28f83fe82571ee40d281e321fe072c144812a82371bf428f82f0816703dc2b580670aae26d40f180b32f8e046c0bf8a2503222c920bfc55700ce03dc0f180b3023615acbe389b502fe2d945508191a95a06420bfc0f70ad65f1c4da8217032205fc5a14191834a049c0ac835108fd046e2b58ca718c632a456d89a901b252b4640851f0b0e125c21288ab115a195c9b188772d464e6c64a86fd023505fe28f84bb032258a2059c1e301ee26d42b580b328265f1c0bf8b23143e52b41b2812682ff03dc0b185570e764e5c1a8817f05f20bf40f696f905fa5a541c780f482ff069434e80f70ad65f1c4da8127834a5d5c17c815902624c6481e8a6c816703dc033855701662b246308c5f13160694a568c550a3e161c24b88ab115a4d8c43b82392e2102ce0f180f700ce155c3a183b901662b6465289a7134a0694a56975702ba056415a8c7f272630a403a8147115222b428f8497082a183c9c3887707d621acabc94dd192502ce07b856b2f8e019c2ab82eb0166069456b8ac705c62b32059c0f7077215acbe389b500ce049c56b89a113460364059412781ee15ac0b280670aae16140938acd0a3e161c24b8159115622b42128137209a4d8c43b865702fe4e6c05d86fd03be5c52093c1270a3e161c24b88ab115a4d8c43b939b04731bf439381df873a511c0ae412781b20ee42b597c7136a264c4ca80b3aeae05649c981df028e0d94abc8239024e02cc81e82750942190c35f42e38a3e161c25d9629115222ac16782e285db0eb49ce808d09661c3434a42eb8f9a4e7498c9374804300841d441778886525209cc35d12c903de0bb813913ae03da09cc05b05d6549402d928b11564d8c07b92b1027200145898b11161e0fc41998af085d7016c002806702722b1c09f80f725622b6c28d952715b21ebc17542b5994a161c63f4177866a03da09cc005014103de09c86f301ed04e609c80f682670b4c87740f780b6001407b8177026654946bc413380b6146c15a87af02660694582813f05d7383439942b580b602845829527164505de07b800500b6146c0338c4118c62b24a9381a50266318207bc00500b603dca0982ed01422c4a07bc00500b6019c05082ed158d02860d2880680cf019c092800106720cdcb8c82ea80cf019c0bb80a1024a000419c856d2af611a40fe80f7056905de050922701420ce43a5816d024a160c2ab800100ce29a4a2e840b164e2cacadb88a9110e570ca2940f7a8ba2472050c0a1024a000458a83a300cf0cdc9138339066e1d2c033812500020cf405f8b2b160e04fc19d945302d603a494588db15ee22ac37e8b31209a1eac0bb93f301ed0cf6a2e83368673019c0928001066e51745838b330d2e11ea19bc0a1024a5ffc315431989225602033c001024a0284033938516290226258856b075a4e74044870d07c5028609280a106320c3427c81d88143049400080a12ffe0cda050d7ff024a000448e831906720c6499e97ff063204940008b3501422cca19ccf8f20bd0cb624a848f146252b46fe4319affe001419681650b060cf419c813706320cfe26b871729a64ae439a433d82ca04942ab80012e261634455904d275a0ce6092832d089e000419bc165063202fc09f8b06865b0c3409281d88633155c0bd92c9017d0c169329174802b005401084c8846b18f4967823485e7135c2e742ef94b6167a0c7c36709ae160c17c951705fa063c39942ed827e19da171c84f209a4d8c18c42e181f60ddc14842df8c5a5a0216dc4bf0c5a13c46b186f08577147c25e42b989122c02044c39b0111079e00281e6840f0014103407d800201f2159c36109e50846391821082af00140ab4209800a00e20ebc25d03ad07fe02d863a83d332b445c41e3800a0d320eec00506890766002834883ab114c1e241cd8e8e17b20d3c00514d506560028d268327001441b41818b6e14fa0a6c57f077505260ee8470828b1eac290413d8f561f22096c5af0aed02ce09680b281130ee4044411386fa) (ReplayFast.packedGroup 6 0x106420d81f107a903964a587dc817b04cc87a408993b6022204ec2cd2285022614589db01120694a768089123e1ee404481a506ba247c0bf83310be601fc0d082f902720c9c26b81fb094e05fc05e8eb501d622da044d4d9066a022403f8abe8113027403f817f011203940d04089866a022407b412585a6469204ec0f72e8605fc03f8edd03422bb414b8b6081130d7417e82f902fe07ec193809d071e1cdc4258cf70111027626b817f02ba20d475a809c80ff1d5c1458125034a01fc25b4127809e0a42092c12500fe03dc0bf812716d204ec4c08bac827701fc02d928b11564d8c07b855502fe34c45cd94d917321c0cb884127930201fc093875701ee1614a6c8288824f04ec03f805b251622ac9b187910a361d5c07b89d70f725074093413b80fe016c07b8365251622ac9b18739155a1c0cb98833882730d7409c838f068d049eb889629179902f61c781fb125102760bf81e303f6129c494814320fe22da044c2f903f60c9c210849c80ff135c03f87b90ab2545c29680890b060d9c0c7851905fa01c491383d4811301fc741817f011201fc2ac87b90dbe02745d68b69129e253439986fd07f214b42d595170aaa34c40938b9a813b01fc2ac87b90b5614b434f83f90e6605fcad0853d2c161ee41b290ff013a0ad2044c07f0f72156436f80bd0eae02241ae82ff0f721ccc37e817f07f214b42d595170a7a42540d28b03024f05fc12b915314b65c4205ec757011201fc1ae82ff0f721ccc2ac817f0d3e56841fc852d0b5614f484a81a5013b17240bf8257048a038c24e407f824a1d5cad686f3024e02241ae84d70aaa05fc9ba8edd12c20aa403f809d194e313461d8c27038202f437e941d0e6a15cc042868d0362321c7af9721071e5d8c47e823918f902f6a1288f9107e0b7409b8159034a2b5a04ed5ad0de6049c03f875701120d744b08edd0aaa05fc04e8c3f017a22ac9b1859f2e2230d437e80850e6902f60bf8587158a5e1c619409dab5a1bcc093807f0eae02241ae89611dba05fc04e87350ae602140bf868d06ba0c341c281fb10ce133c1ad885910920a5c184409d8eae022437986fd0e3659a447e93b906ba0bf40f9853d03fa0bfcb8180bd092a123c04e8c8a817b15542c3835d05fa07cc29e81fd05fe5c0c10b848f013a2b3cbc38c74813b135c1dc856b006208b40a6817115a101fe3ab808906ba258476e95ad0de605fc03f809d1aca02f437e941d0e6a021419b8d4d285e413457f88ab2f0e0c646a040bd8e7605fc1788aff0a3e5e1c6a0409d80fe1d5c044835d12c23b7404e87330e6a021405e8337285d02f60b185550fda41343fb92c3270e22ac47f97552e0602f4b9085030a02147c3308187298a38ac23392bd1c8d02763ab808906ba27944b0853d05fe1bf438d85c90c6e091404e80bd11564d8c3ad8b63034a00da05ed7550a3e38fcbc38b62813b058c2aa85750e7606d4b8896c105e202f447988fd09fa140428f93872772227ca62970308ca103c447849880ff1d5c044835d05fa07cc4b08edd05fe05fc03f809d1a3604ec39a8085042e344209dc6fd0e76085c1788d1115e2147ca568d0e813b1d5c0448edd06ba258417e81f300fe155404e87330e6a021419b942f209a1fdc45588ff0276167c1084337826e0ace1c78158842305fc2c38af92f0e34ea04ec75701120d744f289610a7a0bfc2aa817f0dfa1c6c2e48637013a04ec45593630bfa1d6c09b865b02b2056c6a881a5095d04ee0bf858716065e1c6a2409d82c615542ba873b036a085cb8882f111e623f428184fd0a024b0c9c393b90fea061c44f94c52e0650bc04e8465081e04ec203407f82c6155432e807f042259a4b9086fd0e6a021414b8cf08423058c03f875701120d744f2853d05fe15542ba88f311fa4b0c9dc87f52eaa161cb81942f02fa140c27e85010906123c09b818702b203a40d282b30afe08440de8f1685672ce43e68b4484234e1c39d94c5113e1a4c2a141278b0a56b410881270e1a1bf41b282fd03e607b44b0853d26ea0bfc0bf8aab05660cdc0de857f157a59a447e93b901665c0a19bd6f900410ace0bf95ad06ca0bfc29e896105fa08443868585024e2aac38d85c903da56840bf80e30eae1a341458245168d0a2e0bf81e2824f14f438d836505fe258438685c926ea135c0d29787024e05649c988cb064a0c9c277817101e6106c1c1854d0566130c795421186ca258417e81ed0e6a02140bf82110a7a4dd43ab833705162aaa042c9b501090a2e0bf868d01c60a2c0f143378c1a0d944b082ff0eae05fc0d297872726078c191863502e203cc14885e10d2624a45d48ba1066e23ec3504339ae22304219bcba9175a167c5d040a38146184a199c039177105fe0bf8e8306650bb606c856b05d90cce199800502fe0694bc3815929da03d41c682f90faa049a07ac0f5227a1cca177c70d12b902361d6808c809f03fc02742eb87a62cf41ac8b5a82ff276c0bf42e3956a019c5a442bb954e2abc6988ac0841f16143d48038833740e480584e31e1505feae3817f005e0ccc1c5838f000a1cf4107819a856b0be439995170041066e0cd8289955e2a9c55f8abb27ee2b020bfc159000a0ccc533836526ea5a54098931916a64e740bf4219a5823c7a107c0890071077e03380388323064482882192291072e7a88eeb09c6))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc002811310ca55343f190f706460b1c8b84113810601340db919f05aa43dc071817f117e1cd2041c04d01c606dc0bf802b071e044c92f81e3010621f489b4083800a05fc06082d5058e49fc91d88650646020c86f41138056030e0bf802f02c1025689a911d0592449a026c11302fe001406089db0352560c07181b7012a420caa6980b03f200cc026815f071e437c92f824f243e064c93d822704f65e3204ac1b701c600140d48113037e02540d980c303d60e3c0bf800513b659720f5c17f000a038c42586c90ae506ce0df838f02fe00144ed958321b626e445f815e812b00140d4817f018206dc0718113037e0e3c3f18005035206dc0718113037e02541c7817f000a276cac1909e818705fc06080051612030c5564095800a06a4368860d02fe06dc0718113037e0e3c4ed9583005e17148c98281012a2c345888b09042e1e8c5894095a1d200140178121012a20d404b91590986118c0d941bf82fe001406089db2b0651bc93590df052e0104127921f24be1cc40c9c0050bce26e442588bf03c242048fe91371392018c91d807703d61f42089c53d01c6064c0bf800510ca34bc2d785b12c16181c1c6817f0182276c00282392b0a038c0c98d2f0bce02ec0d49583037e1e8c03f8d991b6e044c45488ab104a2204130852704562c4415c89b11b41044e00281a9092a05fc4ed802f0b0e54546c781131b5108e6071819302fe00144328d2f0b5e16c401782390f460cca11cc53d2c16181a0b0c08902c1038e0db817f018208e407181a512520e944c8815e856313bc2b8429385aa47c2135c2d305ae449a11cc1b7047109967aa8f570a99083e3d78dce80b333044e18059219a0b3485441f7a38a47ac16491d2837300142e697c32c6506de0bf89db0d1906266108cb682ef485485e41738cfa0302016c76f0cc500a62c1854c803714f42e1802d02e6006c01485b50b8e0e340fb4173831200ac19a817f018200b401481b907220d9c1e78173037606dc01485451d6a24a40bb87b283130bfc0bf8188835306a4626827d1b5a2eec000820f0b3236120d4c26b1776058c107817f018209946da827d1b5a1ed40d4964d0b3657648ae8db30a9e120c6d38d970cc21cec26880c31a862c3c8ad8d9e84cb09946c2827d056236b2144c33b0181083e0008d8504fa083c6d6427d84ca02246c2426b9b0a09960008bba844b0b9c11240238046020400a815e803f360c0008bb8802b14f400f801484af089cb978222847305fc06082391229090eb2287be84730e3c3d2420384d651ca0d5c4132652115a0d0c5552f7905ae048940a81f32574b9340c181f2001406080010de605aa07bc0f7041103e600280c101f200e40604113813208a4a3780e702b61024bab92bd09de51aa07cc00105b90306060816b011200bc5d340c181f22eb40608aab06ae0d545b4945d173503e60608aab129e25341848b6901f205ac1a98b9b284e041c9338ba881f303e45cd808906062e9a07cc0f9061a078a07cd359018303040d081ab02262ea40608aab0efe1eec3de9367221228dc11c829317421a3412184ab073e49ac5d19511040603e46ac8bac8357030455581ab0341044e0608113034302245d3418986be078a0a8c36303c5044e2028aaa81f3128c18886991aa608e2060c0c104ca2e9a060c1dd02a205ac06081a101f22eb40c48ba307ea044c28d82890471044e2458b9f0e762aac4a7894d2d2222a49c3878308ce044c0c68b68831305ac0a880c1034203e40c4827d2d2222d44318bad047a15542c28257000a2e6213ecaab0a3e52445cf418995562ea424a8497174232bc5cf40f982a203e4b228ba281f3122c2478b9f175218b4a7840c1929a03045d480f90f3228741fa40f981822ea402e82390f562aac07c8ba307ea122c33d82df173d03e694588a9175a2aac07c83c916d103e62418aab1116063434980e92cc65c1c5cf8491174103062418aab129e25342478495092e06245d18ba1173e2da42b7841127824f8407c827d0d2608e406083af11161acc5d641899556123c24a849717462e846558b9e82a306245d68151255606820a8c16b03122eb40a88b992e0622d44318389060258141ec415186122da477481a12e0622a445592c3109e4d8c77481a10aaa25344a7905f1752410c5cd935f02ce1cfc9cd815105360fec30b430992fe2aaa0c4caab03125ffc5b4418982d61ff45cd93d30ef616140b58b9906121444280858f115222ac45a92c326c6218c1968b690ffa06245cd852506e23b741988256865b5ffc555430982d60cb418481a11732163c45493870f021d0c5cd83711dba0cc61ec8301248e0a6c3d58ba8865b05ac5cc877b0b0a2aac4a684ff0a36147c11c8b9f295a5ffc5d08b69257a154c3fe8091174616345cd94df11562ea49b1805d04ad0c262aa953084cb09940b542dd811205aa15ac73b11ed0a265d1894d09160fd455594ad173d095e0b581a111be0e2437e83010e661cd46a383d88473016c0b58001174908463df91bc83e3224c0ac418f831e06c424484e717f506c6700800117e1063e247832d092a061e0008bec82e328f4000896a829b06eca9b413b889e16e465681f505f604ec4b041438b720bf417d813b86365942099cc1b00022d9a075c14b089d01c617f87110e96135c77f84a70a320bf453480710062) (q (ReplayFast.packedGroup 6 0x11c005820504de076401787bf07560c9419380e1220210fc7f18f6b05a23c32070c02f00161efc00680bd0bd2011c102826f03b2590c070846b035a494a070c02f0f7e056c7258736817b0034023800b040a09bc0ec802f14c64efc56e85eb2aaa1efc472400d808e002c102826903b20014b05802f02ee160405e837b07662cb40a180e102b61cd49e1800d258211dc28c40bd82ee001418780470016081413781d9005e060418d81430e6a1e540d381ad017a06ac1688aa48357460416b9142834f17fc2f0819b9c96056a0c0c2f9001606040bb411b83360b2c08d419ba1e643d416290ee817b02f487c4177808e002c102826f000a00bc3df88e50756050e2f49744808f00140a18047001605dc39a85e92e8a0be40c0c37903b105de0058047005e05be3df873682bf070c3df4143808e002c0ec960b005e050c3df87350bd209020a1c0470e6d049e92d91dd241a433c1cb809f055d030e0d681612305011e0af802f00161efc399853d008e17fc321815f0d7e0014b0585e10b92002c0ec9227005e1efcade841f026e081413782730cae1bf40a180c3024d057e29e80470bfe582c2f086430b92002c0ec895d0016076439693ae81735c4c5974047801607640af80470e5a4a7a023c04702be1bdcb1b800b03b21d4c2dc85e1040a09bc134827301720ddc002800b040a09cc13780472c6e057c01787bf01861bf420f81370cae049c0a1c005005e0fe431981430072302c6068c0117ca14742854143828605bc0bb88db180905de3ad88fd1132550c603936b03fd05be1ca848517ba142c5ed41438002035ca92848518e2549c15b4127805e002c3df9637083e044c1fc81270411030e2dc85e103f20aac31a8eb907ee041205cc02f0f7e076418682050496001419785370a9205bc0e880b9018607e47b982aa81871efc06191dd241a433c927809f045e4bbca9f40c38f7e050c1629231247e030c9024161835a0c120afc047001625740ec41438f7e08448f280c323e9049e00080d72a4a306a089c02f16ce2e1c5cb8b9526d62e4207ec7bf0cc5039e0268f491fba0b347d5404d809a24ac7b2404d858a0b4c7de40478016081413781d9000a00bcb3d87bf008e0c7c18d86632e5613bc02680fd00b73f8c7b582c51f85013629e8005009a0812023c53d00160814002960b008e14f400581d92cf6016c01787bf0bc2081413780052c16590c34387550c8e039c2b8972b0cc60c940898fe11fc64caa089c1130a9a40e41698f6882273dac169903a81cf002c0ec960b005e59ec3df820504de09a426b80e70cc60af408981ad0296049a092d1ed05a649e2089c1d928a614f4b0583c281cf14f42f086870c8e002c0ec960b2c861d5401782b101ce160cbf440e7805e0ac4b21800b03b259ec3df85e1061a08141378269049606b472582ab094e4cac7f18fa9206e3ff4061c3871035016e017800b0f7e0814137800500b6039c061972a81cf460c0929150818700bc158802f00161efc102826f03b23ce48c1915101fa0b14192917480b714f4002804dac16011e34186030285002e0bf8047071e002c02d8cb30c920e3406088b708820014026405b808e05fc1c781b90a7a016c023817f03c60e341c793ab03b60064b05802f011234b45c8886d1fa607cc0de834680b7011c3d1817f00b6002c1c780190182001407b856b01ce22da02dc047071a0e3c0bf80190c92016c34440838106433416690c481070b1416990c6801705fc0058649294e32cc39a400b82fe002c3448019008e0e341c7805b83c626d41a3400b82fe078c00282710032114c023838d071e05fc06080830186044c26b800b032a016c12681ca822714f4322801908aa190c229844d02fe0014b0581ab250e05bc089805109925672089c17f052204340af40c382fe3ad406040838a7a0064023838f02fe076c002960b005e5cac3d1808900720ef455d40478a7a05fc0ed801901820014b058047034e17a4153972b0c861914324856b03021274229976d03c633dc322817f064243fcace4047803205fc002808301860a2c0b0844d022606a402384411966192490c86cb2441044e33188e5064a0c9c19181951f5241fa023c01902c2114c226828b0186020c20f817f275600140d4926f008e19240898688808f48348de92172432011c90d41138032114c2218455136e0cacb62805b0226066c218854d2682160435f4161810605fc060849d0c9232cc39840c38032020c0bf80c104561274229845503c6030c393811382fe0014ac8891f033d030e0bf80c122f2016c12691f723ce138c885408382fe0064060800528de279c13885cd2202016c041824f21c6435c27190908107488c88a84e3242d011e2ef804704260f6c4e8979a809b212c1464037806e482c1629202806f0b4c16691fe804b14f42968d62803b2d1c5288773003a009416a88ec803301340bf802f02c201340bf80c10106001407180190226015c19a960f006d0066061817f000a038ca37801902ee016c3d780830a51030e061804c82ef0064026817f000a038ca37802f09f60582043c2510fce05dc271880c803314f404180e302fe5534c0580172106582c00c8086822707a43b44095812a044c91482cf24b9064e00282488227025416a82c72471013604181b7234245fc0bf80c10f5e078c041804d01c6) (ReplayFast.packedGroup 6 0x35a2074c0e9000a000412540e9800a00041c2822701d22ebc0ec80f9035204f49558bbe827b00043fe8d31092a125c2a88bb517664f845db40f9870a03a40ec800500022ebc1138963177e34c42a884f9176d03a6002822503520004b0580e9177a0a2409e8295170503a60028385044a06a400080f9177e089c1ab87570aaa1cec11e81ef0ebe195c1888693062a22a40c680e904d90c56b4897030a3e120c3758bb28623000400280f9177e089c9b586fd044a06a43c288a92d22147ca288bb2844b001400080f9177e089c1ab829905122ef42aa873b047a1d7c65a86c70f0903e6002800101f24fac5de40f9800a0004b05875712c64ebc1bc967b03521ad414d8b8301f207b4a2c81ab0e5a08920abc15702fd09f60448bb084975ffc5564227800a089c002802f0112312a113cc4300022daa0ccc19902b907361aa9453178d06d60d18bfb091a2f920d1c497091e2f820c0c549060d05c62db84130301024601781b1000a2f445fb8bb517160244a074167a5161c0cb3740f5839a0bec0fa80ec81e303c404480f481e3059c0788bd901e636fc07a8067080103ce07881a317b200e407881a31b0a2f641138e1f02ce05c42c280670d2e1efc6378e1302c6116439981fd0e6e5cb431386fd0e1a07c404080ed036a052c0188177048a2cc405d80f31071089e07881a31b0a2f6412586fd0e2e384c09f82268497068c0358732844f03c470988db01e9068e0b380f117b2089c63780f52826068a113c0f117b2019c07a40f182ce05c400084b501ea092c113827d179200040788b7b1a62153c2a897c7180509f60b384b504964f4c113424b80020d541ab8bc928ba2dea113c167096a03d41138001071202445bd97ff0969089e13e800106022e4c035873329de1bf409b936911b6303cba08c028327092c11340c18496064a012c025018105360a680c08147028c06041eb83d6030206dc0db018105fe0bf80c08613092c18b41d183a20302181c24b27f1037612580dc83d3092c0f442ff849652fa094c12901810bd62bd80c085db59fc06041bf837e0302174c24b2941009e125802685bf092c30f42dd849622fa16dc24b10950436125810c8597092c46742b9adae030215bc3bf01810abe39080c0833f092c0cf42a784960ed2146c24b27990a2e1258438836706cc06042759dda030202fc24b00bd09ce125946e84e3092c697426f84961942136d62d0181035606a80c084d3092ca1b426784965532131c24b0f81098613780c0839f073c06041e18496078212bc2730181092613680c08483099c060423f84d2030211dc263018108e611d80c0846f19fc060422f84961a3a116c2750181081633c80c083c7092c0f141ef849608120eec24b03b9033e06780c083474f4c6df41a18d0a030206cc0d90181059e7108001182103d601780ef88ba006c5ad40a182b253b49bd80f481030dc4b1e406b805e08b40d1806b0f2e01f40d4800108ba0bd40b184451c26143c0ec407d88ba0bd42aa81a917b201f4601850f1792059c1a981a10c2e1cfc37e82c906020c545c9885525f64ee40f78be680fb11742aa81a92c16060c47b956f0a364a2c381873f026e22ac5e4861926c605640f8813509ca1d6c0ad81ad17ce0e7432b811f010227f40508bf280d708b422e81a30f7e01ac060807d17b23044048833b17b230441ab81a917922b9c1c482a9060203ba03ec22d034600042ab8e211a620cec6df406b88ba06a4035844f046e08bc03e423780025bba117cbd9052a53bc5c9406b8496117409b84b5045e2f6414a8b93012601aa117c1a9030600042ab82d9285e5494174904d1c2622ac09d856d0e2e3b742c6873507c2021431a8e03257a588203ec07d17b108b63dd801b01122d6a113cebb03c1068e05781a3044e08b464f808918dd08b60338a4c844f02bc49c85a0834702bc5ec8b7b0112068c60440af844e00045bd800112d60df4057422780022dec1c28199096900de01b91af23760b248d842138592453a108cae900ce2aa2107c38f125107fe32780ec81f314f407c414d8a7a0532051c53d014507ae29e82ec820714f408140db8a7a036a0edc53d2e95074629e82da815f14f405741078a7a041a0e5c53d07a1052629e8148837f14f411f41bd8a7a1a9a069c53d01a5051629e8144827b14f409e41b98a7a13220d9c53d1ac506ae29e93a681e314f407841a78a7a23820d2c53d0705035629e80d4831714f469a41818a7a531a0bbc53d0459057e29e86ba82a314f483340f78a7a1d52076c53d0b9100c629e803081c72dec5b9849316e1006ebab801a80d707b412b401b81da3a0c03580190a7a3a0c00d80e3034a05fc06083bd00ff002c48a406b82a203dc0358b95005e01fc5c8401b800a006a0a8c1a50f4605fc0a8839082730c7418d8c5881c706940bf80050be5028629e860a80d70d940fc817f00d602847e9886d1d06083c071853d02fe078c002960b13ca04e42538340814306941c881f902fe01ac74180e3000a0bf4301872d010a02820a1c02f0ede1efa070c237018102f6633800116e5011e3d38df51c16123470c400d8a7a02f42f4800d00160764b05802f0e1a011c32185c902be062a023c0bd001a011c005820504de076401780e10636050c3df83aa8287002c0ec870d0bd2582c0e140e180160764a18800d09ae))) (q (ReplayFast.packedGroup 6 0x4a6094800100ba2adca2e8b748253582c008802f02fe13545e98b2b0d2e074470440eb82e603c2046c17f011a03363608495091e061c075408d805e06c4104848917f5022e021823701e2010c32182370d7e00bc0d0817f0f7e001404580cd011a00bc02340cd80e20ddc0ec408b808600bc0bf808b025600040da8643046e1afc30285ff034205fc01787bf09060014bf280cc80e300bc095805d00e2123c568408b846e08fc021864301161afc01781a102fe1efc00280fb010e023604680cc80871abc094804282572cbc2478b2a808f011c00081b482531dbc089c00d00210246017809101d602060398489010103aeb10848f1bf9024607796211c05010e98a960b0085021e017804700ba021c0778c7d09163242043c02f010e02042468c7a810f125c2478c76810300bc647805d1c1501ce0178c8500ba3802038c02f15aa2cbc02ec081061a0e140ec8081061a0e140ee807100ba02041a9800100220014b05808701e2044c0488073180e4e441808a13172d01ce04380f1027603ac227871729a6051c39a85e5009e392c094945f28fa01cc06a812282531c5ca5682b917d62ffc0d1851f131e0f1c43c819c81230174040835300020e1469887fd15ce15442a9849705360aa47628b8f01224f845c4411380ba0204186818300020e14008802f035a0aec56085510aa61ff40b58ae7017e2ad436782c90e2e06848cf407181020c34002807101a705ccb0587ab282e034c39987370a5a16bc3a482390d4a0dbc7828eb727ba0154972839280e302041868070820f1e7c0d340f98dc2050a02ec38501020c340ec960b010e00bc0008c0d0102004402e8ae706020aa42b240a3805e2aea040c07d01460004017811317220204a13829b01dd0206008800100fa00bc0898b910602028c0c18385181a0d5c04081ad28110206017800100222e441808ed703f60e14002960b06e2258404082f913ca491c90382bd01f20a2406a87bf21921b040d9924505da265c96a924281f3004400281ef03821db48e882db0e6901f60518001070a001401780f9020e4faca13807d00020a6c76e8b94820f028c76e8107014607ec07c8001000a2e545cb828906ae0a6407883710f564842083c0a301f20004008830102d6304c14a828881f303e41c2875703de028c0c18001002200340948107022604ac1e6813d86ea0be415e89e52cf61d440fd960b005e0db404081ab0be20522095c0110eae00340fd81ef2c1600bc4ae87330e6a1efc306875106ea59ec17c8693057a04ac1b68081027a3b0c26f8149845a0d1c06a81ac827b0dd417e87510b020db4b2280811d86189c11688d701b6135c1b441298eae0e14017877b285a4daa089cedd0145041e0008385000a00bc03e8c1081f3028c76e80a3030603e41a88357070a1d5c0f780010022582c017942705f22e5c0fd89e5057a0c044b080810366041c08985fb01aa0bb4b2b82f505cd044e17e8fdf0e6a51448c08fdd11ae18940d680ff0349041ea1380112c161bf43818733037e301a07cc3850eae07bc051818300020044b0580f90602509c5cb8113056a1bf45c781bf0e6503e62aa800102d60e2442f886111de4d8c9dc852b2d221d7428f86fd284e51445f540a381460e14b05808703b1028e1c281d9014600041c280112c1601c45e6816b06022e144928ec5179218ac0f6809301f253bcaf48bc30262073c11d8497009e5bcc49140f983da18ccb2a40e9837e1efa070d3290bd608ba051c001005e2f1a043c15f276101c61c281dc80bb0d4c9e3401fac1608fcb7d81b2802300440178005003e0044002802f1772055c9588038802300140748089160e03e41b88005011203e4b0580710352004402e81ef05ea07f427489e512c2052c0278148802300140448071035203a40948d89027a019c11381630aae03e42ba960b1b02134428d80111b0e07bc39d969105e222a407086fd05f2259444f895d0e6a2584193840b0c4a1b8436d865501d900460748089000a1eac6c094171a321ccc6bd80111af901c600280e9011204a4017813d00ce028c11381630aae03e436080711b024a2c455904d285e05f40fd8137017607c40ad8d7b08b2047cb9c84970f7e1db43b78289010e44c2038c6c1000a03a40448129014603e4b05810703fa330c4b082170512113c0f480eb02aa3a340384129811200bc09e8067044e03e40748005284e143c0d48d812516146c45588ad209a21dca17813729de07c40ad8cc31af601d430784972c8a5bda051c0f9014604a41ba83468253028c28780f8814704f4033822702c6155c04480f901d2001401780a30252017422781a9026e05ec82688ab131e16346bd93e1257a063a094c0e9011200146c0813d00ce089c713928a814703e46af800501d202246c38d890e7607bc10b800501d2022409e8067044e058c2ab80f90aea028c6be81291af6524425f8d7f090e1034b818f272bdd04a60b1855707ae147c18c849105e222ac52986fd209a195ca17817d026e02ec56e92fd05d9028eb0580a304ea07ac0948d7f073a245c6bd421781f202240f780e9000a36246c3960b005e06a43df82171afa07ac22c413d800a03a413e40f981d2055c002813d01f208946c494131761069e35681a72b0d0896955818d82ae076209ec22702ae03a40028067176103e600280e902ae) (q (ReplayFast.packedGroup 6 0x13bc3df803104361604943822c81e73c4479082c51e3503be003960b02fe051476e81d8817b02e40518007000a02f411d81cf2a3203bc2e280f100d60ff2077c17f01de03cc18581d881e700bc0bf828902dd03beb0597fb0e6e07643c481770d6d02f600880a3023602e4002960b005e05fca8c90692a2602343b084cd099603bc2bf8411032a036c225812f0a9a0c3c3b387bf017903be05180110236001c017817f038e0abc22d81d90996090c05ec0bd002102e605180b90e5a05643ed815d01af087c76b40b9800a1cb40518011017202f61829182817326e40ae40a58a7214540ac810502b9028e002802f02fe06b404994ef01465dec02b95e8814705fc01781ad29de029431981c70c5e188c3968629000e0014b0580b30a2e035c05e8289094e3b5c07b80a30172235c06c82b10a9a11d407880eb81d61b2c367927c81d749d43639276817b1cb405e40d782fe00bc0d680a50e5a53bc08e80b9017b1f6c76240b9800e07ec76b821d045902ce01781ad0a3214bc29d857f010e406408e88e2814b05fc01790288147143c1ba974505f1027685382c92165025e04082d90002306a046c02f017201740a183e481032d9c02e8b8680e3046c008405b855a039a021d181013a45b2003c007034208dc0894025a32a45ec1699146803f1124a08400f801e44148f582d523a5003e007913305a64492007c2d105ae4952003c00700e2010c1308011001e1b8c370801f024a495a00fd60b0dee0092007c00700e205cc0bf87370dae1cd437b81d900e2001c18d801e800f003c03880070dca0984023c3ab0021003e038817302fe0764003823f005e011c007830d0dca1b8c130825700220584093400f80e2081400384bf28be12b4007817302fe076418686e50dc61b64360823f04c2095c040808d022e016a046c191054220ac41392df25e206bc8af88c72135016eb05823f04c20044147897d0366136c02d88d6810301c436c817302fe076408a826c801f01c40bf86e5008e0984017800f0102047c372826122a102060d69150801f1b8c36c82050d8208fc1308257005e05fc04084bf28be003a040c1ad229a44fc84981911f95003e0b9817f03b20c3437286e30db21b0411f826104ae12fc8de800f25e2209c151805d0c22479c8f783df20c5003e46382310c7e42c2003c07102e61b04021823f04c2095c0bf808103b20c34046800f012e055400380a3215a46dc8e988c7042a1852051c20d054220ac41392df25e206bc90988c721a9025e13080430ec20042046c2610086446c008408180e2010c13080110e6a1b8491b407180e20044144800c808f011cb05801106fa258403889e503660032038c04702fe0762023c7730ede1cca021c097011a020402e804702fe010c0518071159e08dc56b40a3811a011c01782e30086020400080470166011c11b85bd0101010e0238043090608fc017817f01463d1c08482912e0e0ddc175817303b1028e046808100ba011c02180a30286126c56740a3811a010c0b980bc811b020402e80470086120c0bf808d01463d1c30e40a3812e121c0408001008e2ada04bc0810002011c051408d808e0204017808d00022aea046c17f092216a2040c047005e05fc0468081014a2cba040c08d02fe00bc0218047010205cc32b8097005e2f5c0ec967b0411025e0bf84832c1600442438b3316564aec9e0853303b2059c05f957b03fa040a046c17f005e010c0238081046e2ca2040c08d010202e2046cb2f092a2cc2040c081011a126c2848e02811b04ac598408181de380424d812a808f010c002802f02fe011c0408129011a2f5c0ec967b0071023602380810252010c11f817f00ba025a040c047008600bc0bf841f011a000402e80d701de1224249808101f62fecb318be48103120c01780812c6231ea06bc08d00ba011c021823f02fe05cc04bc02f03b20b841f2408d808e00bc0bf808d09aa37d424980ef000a582c0178107011502360238043090600bc0bf808d01de1224b188e0a811b011c0218483000a00bc0bf862d0dde1e7c045c03917ad011e021817f0116076404b808d092a011a04bc23f008605fc04581d905c202f4243837102fe076411f82e100220a4407f834f01ae000434b80971c11035e5e9805d16e902f611b817f03b259ec00880bd00ba2f4470281d302c611141b48e0726360d4404bc2ef003d0236b3d80f2808f05fc0458043011a5c2401786c1008e123c1a786572c1600440b394ad01ae2fe2046c08b02fe076402180cd01fe09b2045c043090605fc14481a10ede51b40758495092e03340a480ff25762f7a021c48304ae05fc021808b011a04ec0a38289034203ac0a48ab501fe025c09141498002019c6dc8e07282602f204bc49717be2f4404b83c0828f022c358811282872b3424b8ad6827702340bf8043011600140948039005e07645eb805d244e0f92094c02f02fe06840d8408d81161ac4021802f011a03bc249802f02fe08240518bd717ca0174afe818107c9023604586b100861254078408b8086022c04680eb0d26195c002802f02fe03c435586d7025206c401c8c0d17ae302c189873b00ba23cc1f28abb270e03ec0e687828253582c0bf80110252121c245813b16522f447028def0d2e07441b4413b83b2000402e8ab528ba2dca094c17f03b20d3c09481871bf9) (ReplayFast.packedGroup 6 0x2cc03e80c10142019c008802f011218740d68b332a4a02fc14481e92e8207ec3b78928814302cc060806700221dec3ab873b09ea02fc04481ef0141030603e80b301122ac203ec009061a02cc0088385000201f430e80c1157e0ad423d40c180120a2400082950b490026060862b018202cc01780c915620024a098aca8193030402e861d03b2117c02e861d002202cc2a8802f2976097c10840c1811202ce017877b015f082455d40a5ad3e0e52001d1bf1e8a000a021c04301e602cc109800281071ebc04187b90015020e107817e80f30b94b2840658092500a026c30f2a3500fe2d78170802706ec009403b818208ea01bcb47045900b60d0845a804f019c5c3401f800a099c2f88192802b05b40ee40138bfe07fa006c02705bd002659780671561000e0018009007e2422004c003002607dc82d8009239a24240268215001a0054029802d2392447c36783a5006e07bc0ee874b063a0ca418491c123860e1c00f83a0806f000c0329140805b029410a841f08a6470c2ed803b07ba0e9c43887d700f243ac1539140802b07dc82d8215031232e4091827901620a048d3828b2396018caf5831d0d964d148e08827070e0a92006c00d0006004c0fb905b042a00248e68909009a0b0c00a8083031232e44db8037015e470caa484ed005a0382057c42b0c6208a45724037936e00d4360841f0cf607bc0f18385065610fc8e185db07ba0e9c00fc86f0a09003600489090586003400ac2ff301e1da4055939d0e4e075488f400d8012000c65c802d0019004e00182c3009a242400480150026007c65b8cb90c9200dc0db8f252ca60a3201bc6e50dc61cc200fc2c3009a242400480150006062465c8037136e19ec00f832b03c500de161804d1212002400a8003031232e44db843b292a0032009c2c3009a242400480150026000c65c8121006e01961c78662806f002401681ee802b582c01b811d002a01941d2911f014b006c103406581a2112c21e844d037a447c097854d065609ba01bc2ff301e1da42238726802700240098053022209a2009c009002602c4660827905160c7417b40138312447c029844d05d1002600191cd005e242400391c90baa004c0418241006e002436086cf0d8e1b340fb91cb238e01ec8e1803f20b600ec032882b104e4b9c97889e921d604440a08473083e10da032c6cd238e01ec8e1905b0076085436391cb22820474032828721d61bd44f4406582fe088c2e9829d170d002600980831212000c0048215019100261208037239a001c8e485d50012469c00391c900ca232446892f1105e27a414f90eb070e0a0c8e04009800e472431e806511924d1497880090465019600391c902fe4a443ab81d905420c3445988268027001c05d8013045900fe0aa91408027000c00391c9239a00fc00991cb014a471c03280af11a220bc15140c9a282055482d40af8c7247342ea89090cce075c20f842d238612940fb406582fe0e1c8e791c100ca0c743d581d8814b001c8e486390baa05fc0ba88c1114a229c41786650eae13141c391c1063a0762009c0030025019602e80ae807f000c00391c90d8e472c009c013040209ec8d34013850243ac13f827b2382469c1c3806480070b4c16280b3000e2a6c2ec8003010600fc00980a52406082c36395cb247a202c402828125d220a4876829d0f9d0296003822b0459004e00180830166001c54d82c505a600fc2ec820b2b96202c97486f9002600043e790ec8027176410595cb10164ba401f817f005e1be40008387019245cc917842d002648d2001c0b3000e2a6c0bf82c505a6242412080370416000c05281d9061a033c06f80e921da043c8b940e98c2a1f1a06fc8e90b8243b2067c90902fe07640298241005e0b0cb0586c10d9e1b1c07e9241246a48f43a883b30f1203a419780cf023a04bc0dc40a585a60b1405980071536090401b820b0006029431e80530bb201343ab86650d9e490491a87650ee24a1c06f811d22e502962ec88c9119a4bc496f89e92b9e43b4ac5906a800702cc0038a9b048200dc31e820b0bb205fc20f800303b21d5c0528668800700bc16982c502fe0364074841f000e2a6c12080370c7a082c2ec830d05120ecc07e86c10cce08d4466800325be1932074c1ad22e502ce16282d3009a02cc029825b049a48e49018203136e4d54195907e804f15b4013409d813a0b4c1628fbe813b3d9c1648f448107020c04e40b99fbe0b347a540b384b2020a052c8c9119a4bc496f9285000608ca050c17f03b2582c017806901d21cca034c17f005e028c00280bd00d2076438587170eda1d9c38a80a1035a1cdc003874f01a603c405282ad0fb6056c0f8819b2b72180405940a5800e0bec17c8277050a08b408e80ea814305fc0ec8007000a582c0ac96510ed20bec17c827701ea0a14ba3822d01a602849414069814a01a49e840a5800a028c05e817f005e06b400381fb014a056c05c813127a102f6b2b849f02b502e676b81fb000e582c11681f301a9029608c822c80d30c9c15e86f7094e3b5c0fd817f000e04f4002960b02ba05645a98069009613bc74e871b006202940fa86f70512001cb05802f02fe03b47828e86814b15343e1841b01d9028e00380052c1600bc0bf80a3017203bca8c80bd0616076418d8323064e05740ac8737057a0bf41a380a5011e)))) (q (q (ReplayFast.packedGroup 6 0x36192832300890026762800380021cb40018013001a04dc0c6879701e21d943b8804303ba00e40088005005e002400a8053001e086428c863502ba0f2c1f783f3067e06b44bc82b70a9a02dc003802f045a02ec00b80bf010203342dd401780220a6c04880cb041a07da00ac00900021cb40018013001a04dc0c687650ee2010c0ee800700720014b2885b9002a005c0168e4b1d1900b6008802f035a3cd478882d31e41005e01780bf038a025a00ad6510b7218d42df8219067e4ae4aa2876912f2061400b400980021cb4001800d007206343cb80050b06077c007863520120022009c011000a016a007c011000a16e44e9965101cd003601c80010e5a000c008800512120ab400685830432056a006c04300021cb4001800500222424156818d089e1e5c07881dd007200bc0ac815b035a56e408c8219023e1fbc016857f06c2003a001c72d0002010c01c802f006a03e43df87710eca0a24006800306460c9418d80130b060054022c04d006d00560cb815b021a00da009c003064a0c8c984828901e2004c29d857f01ca3ab42ff8011000a00bc0c294d3010a01ecc07818f099e47c416982648027000c19193090026005401ec195006d005601781f08027000c2ff960b03ce2574076400385121bec0098002801b010c01780350f7e0a243b880f90e5a000401c800d002a160cb05895d139a0dcc19182fd0c063adc0e58037060e603a006c043005e00d43df87650ee203e43968001007a003417c8289008a0c8c1928037002201ac026c005032a061402f94d2808b004404e8323008a3d7c169902a808b01041288f4080830b4c12a8fa4801b010c000872d006a03e401787bf051203c4006828900820c8c2674041851200440178909026e0a5c068825d0d9e02fc5c38179026500f6144831b063a000e2678011000647c201ac0390e5a582c1234001800a26e400080452efd005e22d84030a2e0f2caad40018002005c00289b9008600e401780350c661cb4311862f0f7e1dc4a5d8289039e08ec002960b005e05740ad81ad00f204c40a785bf0a8e0ae402786bf107500d60008043007201342ff879703b2582c15f81da80030014000805728ce5dfa019c12d06de01540a74001802e0924003823b0022018c0c687570eda017404a8813013e00d4000844f0066580c40e882125e21f4c974803d00b100ce008824900ba001c04a823b1026027c31e80410066019c31992f88083010403a40338022001c04a823b102618f4124805d013e001496a977f0066019c03ac5d7085e4baa033d24d22460b3c9124035a6ca005c031818d0eda00d40028043005e1e5c227808b00ce2dbc5ee90050729019e008816500ce31ac94592ad09ed019e00895251bed018e00b830d0e5a00d61248007047600144dc801100ba0254409809f0c7a5ea440e882110464bc497387d325d2234401e8059209644a401a92cb018e448c20f842d07ce449202cc011000e025411d88130c7a092402e809f000a26e403182c92092085401a805880c71c7c01a80c7083e10b421788f107ce44ba01ec0110476204c124805d013e001c04a8005137241ec01e806705aa0b1c8359233042a4b5403b821d00c647e2033c0110492017401e8007012a08ec409863d013e019c92680c7083e10b41f388f080cf00f404f800500220b3c91292d503f2016606280012619005e0218039002200140f782dd03c209c400f876f002e02c44f18066808700e4002817f0f5e063402c8043064601cc16e8271016101ce3d7818d0646020a035c293076d010e396805902fe00e4008800500860b741388067812a097402ec0cf0da5010e021801080b31ebc370800a80a7027405c40398022179c2f085e3007205fc3d7818d01060c8c02c80530156006c23640398bca178c2f085e70b62183431486250c4e0174033803900d616c42f385e10bc6179431486250c4e183402e806727a200e60748001026e00140ee818d2ca2534c3cb803901e20be417d848527ea09dc6358c65026600dca8180b301b2319a033c5b1005e019c0408073031a534c3cb80a501e20a6c5eb8b6f17ba40145e04073a7a201ae002802f06360c8c19382fd006e06140ca94d327761efc297968d11ad019e002802f00e61efca6980e126c90176033805d00e603c403597ff0ba501ce3cb8d3703b101aebff8ab080bb0044002802f00d605640ad81ad023e0464007845b01c601749888bd680cf2b740088005005e0004074806b02b2056c0d68075023e0464007845b00ce4c44039813f2a8237d2074c00503be0e0469b93e903190386b288185064600da026c0050099010e0bf838f008502e605c8fac81bf004401781ad0ec10346000829902a502be00d82fe811307bc1c781ef000a006c36f8089015d000e16982c90005033e06790c7058e4332067c2d5059e4312058c01f002202c406887e504a2033c86e40d1803e02c400887e7210e033e16a8b8081630044127825d0161032618d943081634874058911105ba1cd2058c2d52411029e05880a7006d030620e878c817f33840008b90801b1d2c00880051fae3f548eb876d0ee2497413582cd24520c8c098832504a6017c00687272b2102ce14d80b2801300245604027835a009c67040b380122cd2057c02f015d028600481e480fb26e439b406786d2124c6f940098012) (q (ReplayFast.packedGroup 5 0x28c2c1809900025294002960b0eea05443b3870b0512005c03e801f8002011a00bc0050582018420b8054802b0004008800503de077416587730ece04e43c780a0802700240ad400f82fe003c004801f002600ac0ac401382fe0004008818d0226022409c8390801f0004a7b400d80021cca004c0010e6600240c6800d001e02240bf80a329960664050400f82ba00360008009031a035c39b4009800241b439981c729ee5294002960b29a61dd40a887730ece1da40069591032a04bc004815d0056003c532811d014652e4131400fabbe00fc9414009812600240aa93410826131c22b400d80021ccc3b38773294a0014b0581510eea41b40e394d329ee00bc0068093011e01f452b97152ef6053c01b801905d604bc09886530052037a006c005000241b439981c729a61d9ca52960b02a21dd439b862902ba00ac00680690b06066400780570392053c0b48480801f000439987670ee600dc06080a0801b1dcc00f81dd048a00da000c001001a01cc4008000801b0054000817f0026005c005838f001a00040bf801f000a09cc00b8019015e1c9c3b4400d803e00443f1800d001d005e3dc8000802b0acc000400f802a09740074015a2e2467c164917e8003004c00081ef002e005200ec46b0319005e00981ef000e0634002960b00021cd49bf9453139a3b5c15e806d08d60b9c08082ed030a036c269815a802b01a439a40138eda000439a400fa142425c164810a801b0c8c01d4009812655a2001c15b02b20fdcaef8518800300040218039000a582c008872d00061b6c370862d0c361eac0ec81ef01ee002448480530df603b40a6803300a200da004c04300061eac0ec861b0c5a18bc37086db0e5a000401c960b06463adc3d581d9064600dc18d960b0012160c9ec851919ea029c037815b0262014401840098f56076418d832303de001400497ef2c16008c0ac813101a9002601781ad005a0574032970c8007002400186330e5a000402180392c1600bc00681d91d561efc18d80c9001e4f6423b851909b6070a007c1d90192044c3198015001e07642988015002e07641918113000a00dc0c2856b0025005eb2288d680270044017822302aa024c04684cd0049003e191960b12ba062c01e81e6801b0024001872d0002010c01c876f0ee21d94006828929760054098800f2f1602a405a822c801f004c3198623001e392caf4400f800a00bc0d6802d2a322d4c28c83d505e6151a006c63303ba0c8c18d800f27b200340ad8011021a0072006c1dd0b060032007c1dd064a0c8c0088015001e14ec2bf80e5005a021ca76811d04ca3f3c0209012802b00bc2fa400f83ba) (ReplayFast.packedGroup 3 0xaac2e98026801700340ee8068800f003400480010022001424f800b000e003c03483ab0b0600343b387750e2e0014004849f2c1600040aa804b2ef6053c78e812f2f2205442a6803f0ca623a401b400f801605fc002800d0012127c0008011005e063400f815526fe030a005c009051a00244ed8089000a003424f8071000a003400c800913b6002c007849f13b6022403f400f801200140008049033e0374181809b015a5644be59716801300040088009001e1cc40ad822111c9003e004950d2c16003c0098093011e005400380a3002e06340119453014e04d40184023800a000403e40178012003c0098093002a))) (q (ReplayFast.packedGroup 2 0x276c39b80030512003c00a815a80071bdcb2882ad00060082007c0051196061401b4007800e006cbff93d10015001e9e88007000a06340ab81dd01a5001e003800f02fe276c044815c801f003c0c6800d001200bc003815b2cae000400889cd0185003e004800702b60034b2b815d2c16057c000802f01e2) (q (ReplayFast.packedGroup 1 0x1405e8003000e00bc38b877313b6002c191831b006e0d1c0c2885a8007000c003800500020074b2f4003affe0014004800d000e02f400087170ee6) (ReplayFast.packedGroup 0 0x4002800d0006063403481ef01124392002c009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40130 : (runProg 6 (evenMask 217) (s40130,get4 s40130 0) p40130).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [17] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h30 h64 h76 h78 h87 h88 h91 h92 h94 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s40130 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3467,Z6634,(R u1 Z3 1)⟩,⟨(R u24 Z994 24),Z4468,Z7584,(R u24 Z994 24)⟩,⟨(R Z1884 u108 108),(R Z5178 u78 78),(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u113 Z2604 113),Z5763,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3672,(R Z6880 u64 64),(R u76 Z172 76)⟩,⟨(R u87 Z1190 87),Z4690,(R Z7852 u64 64),(R u87 Z1190 87)⟩,⟨Z2048,Z5284,Z2048,Z2048⟩,⟨Z2777,Z5871,Z2777,Z2777⟩⟩,⟨⟨(R u87 Z340 87),Z3880,(R Z7192 u92 92),(R u87 Z340 87)⟩,⟨Z1424,(R Z4811 u8 8),Z1424,Z1424⟩,⟨(R u43 Z2213 43),Z5408,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2963,Z6214,Z2963,Z2963⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4196,(R (R Z7360 u16 16) u92 92),(R (R Z697 u16 16) u30 30)⟩,⟨(R u91 Z1617 91),(R Z5073 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5611,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3234 u64 64),Z6394,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3524,Z6680,(R u65 Z25 65)⟩,⟨Z1031,Z4548,(R Z7631 u64 64),Z1031⟩,⟨Z1946,Z5201,Z1946,Z1946⟩,⟨(R u124 Z2662 124),Z5785,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z201 1),Z3735,(R Z6930 u16 16),(R u1 Z201 1)⟩,⟨(R u24 (R (R Z1224 u8 8) u23 23) 24),Z4730,(R u24 (R (R Z1224 u8 8) u23 23) 24),(R u24 (R (R Z1224 u8 8) u23 23) 24)⟩,⟨Z2079,Z5305,Z2079,Z2079⟩,⟨Z2815,Z6014,Z2815,Z2815⟩⟩,⟨⟨(R Z400 u88 88),(R Z4016 u8 8),(R Z7247 u64 64),(R Z400 u88 88)⟩,⟨(R u94 Z1496 94),(R Z4855 u8 8),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u45 Z2299 45),Z5458,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2989,(R (R Z6256 u16 16) u92 92),Z2989,Z2989⟩⟩,⟨⟨Z812,Z4238,(R (R Z7394 u16 16) u64 64),Z812⟩,⟨Z1743,(R Z5094 u78 78),Z1743,Z1743⟩,⟨(R u49 Z2492 49),Z5636,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u124 Z3296 124),Z6440,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3569,(R Z6721 u92 92),(R u1 Z42 1)⟩,⟨Z1078,Z4582,(R Z7732 u64 64),Z1078⟩,⟨Z1976,Z5236,Z1976,Z1976⟩,⟨(R u49 Z2700 49),Z5816,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z265,Z3794,Z6969,Z265⟩,⟨Z1305,(R (R Z4767 u8 8) u78 78),Z1305,Z1305⟩,⟨Z2095,Z5341,Z2095,Z2095⟩,⟨Z2840,Z6084,Z2840,Z2840⟩⟩,⟨⟨(R Z483 u12 12),(R Z4046 u8 8),(R Z7296 u16 16),(R Z483 u12 12)⟩,⟨(R u94 Z1560 94),(R Z4874 u8 8),(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u109 Z2322 109),Z5477,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3117 45),Z6300,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z894,Z4300,Z7436,Z894⟩,⟨Z1781,(R Z5138 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z5715,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,(R Z6530 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3618,Z6789,(R u1 Z89 1)⟩,⟨(R Z1120 u30 30),Z4636,(R (R Z7768 u64 64) u92 92),(R Z1120 u30 30)⟩,⟨Z1995,Z5266,Z1995,Z1995⟩,⟨Z2754,Z5839,Z2754,Z2754⟩⟩,⟨⟨Z296,Z3843,(R Z7035 u64 64),Z296⟩,⟨(R u94 Z1339 94),(R Z4788 u8 8),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2171,Z5377,Z2171,Z2171⟩,⟨Z2877,Z6152,Z2877,Z2877⟩⟩,⟨⟨Z618,(R Z4164 u78 78),(R Z7326 u16 16),Z618⟩,⟨Z1601,(R Z4899 u8 8),Z1601,Z1601⟩,⟨(R u45 Z2338 45),Z5502,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3183 u30 30),Z6338,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z934,Z4352,Z7463,Z934⟩,⟨Z1856,(R Z5158 u78 78),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z5742,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3388,(R (R Z6566 u64 64) u92 92),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3493,Z6648,(R u1 Z8 1)⟩,⟨Z998,Z4524,(R Z7593 u92 92),Z998⟩,⟨(R Z1889 u108 108),(R Z5183 u78 78),(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u113 Z2617 113),Z5768,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3682,Z6906,(R u76 Z176 76)⟩,⟨(R u87 Z1194 87),Z4694,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2052,Z5290,Z2052,Z2052⟩,⟨Z2782,Z5962,Z2782,Z2782⟩⟩,⟨⟨(R u87 Z346 87),Z3884,Z7200,(R u87 Z346 87)⟩,⟨(R (R (R Z1438 u12 12) u27 27) u60 60),(R Z4830 u8 8),(R (R (R Z1438 u12 12) u27 27) u60 60),(R (R (R Z1438 u12 12) u27 27) u60 60)⟩,⟨(R u43 Z2218 43),Z5414,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2972 u60 60),Z6226,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4209,(R Z7377 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5079 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2457 u16 16),Z5616,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3246,(R Z6410 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3546,Z6692,(R u65 Z29 65)⟩,⟨(R (R Z1041 u88 88) u92 92),Z4552,(R Z7693 u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1955,Z5206,Z1955,Z1955⟩,⟨(R u124 Z2669 124),Z5791,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z225 65),Z3758,(R Z6936 u92 92),(R u65 Z225 65)⟩,⟨Z1254,(R (R Z4752 u8 8) u78 78),Z1254,Z1254⟩,⟨Z2083,Z5312,Z2083,Z2083⟩,⟨Z2819,Z6032,Z2819,Z2819⟩⟩,⟨⟨(R Z405 u88 88),(R Z4027 u8 8),(R Z7255 u92 92),(R Z405 u88 88)⟩,⟨(R u94 Z1500 94),(R Z4860 u8 8),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 Z2310 45),Z5463,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u43 Z3011 43),(R Z6270 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u76 Z822 76),Z4250,(R Z7401 u92 92),(R u76 Z822 76)⟩,⟨Z1755,(R Z5098 u78 78),Z1755,Z1755⟩,⟨(R u49 Z2499 49),Z5641,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3300,(R Z6448 u64 64),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3583,Z6753,(R u65 Z62 65)⟩,⟨Z1093,Z4587,(R Z7748 u92 92),Z1093⟩,⟨Z1983,Z5241,Z1983,Z1983⟩,⟨(R u113 Z2714 113),Z5821,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z271 u8 8),Z3810,(R Z6993 u92 92),(R Z271 u8 8)⟩,⟨Z1311,(R Z4773 u8 8),Z1311,Z1311⟩,⟨Z2099,Z5350,Z2099,Z2099⟩,⟨(R u24 Z2847 24),Z6096,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u76 Z499 76),(R Z4126 u78 78),(R Z7302 u16 16),(R u76 Z499 76)⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z4878 u8 8),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u109 Z2326 109),Z5482,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3139 109),(R Z6310 u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z907,Z4312,Z7440,Z907⟩,⟨(R u43 Z1792 43),(R Z5144 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),Z5721,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,(R Z6542 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,Z6833,(R u65 Z117 65)⟩,⟨(R u94 Z1130 94),Z4660,(R Z7822 u64 64),(R u94 Z1130 94)⟩,⟨Z2017,Z5270,Z2017,Z2017⟩,⟨Z2759,Z5846,Z2759,Z2759⟩⟩,⟨⟨Z300,Z3849,(R Z7064 u16 16),Z300⟩,⟨Z1343,(R Z4794 u8 8),Z1343,Z1343⟩,⟨Z2178,Z5389,Z2178,Z2178⟩,⟨(R Z2888 u88 88),(R Z6168 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4172 u78 78),(R Z7330 u16 16),(R u109 Z657 109)⟩,⟨(R u91 Z1605 91),(R Z5058 u78 78),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2358 109),Z5598,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u94 Z3193 94),(R Z6346 u64 64),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z959 u23 23),Z4368,Z7475,(R Z959 u23 23)⟩,⟨Z1861,(R Z5163 u78 78),Z1861,Z1861⟩,⟨(R u113 Z2553 113),Z5748,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3418,Z6606,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,Z6658,(R u1 Z16 1)⟩,⟨Z1003,Z4533,(R Z7611 u64 64),Z1003⟩,⟨(R u109 Z1918 109),(R Z5189 u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2650 u60 60),Z5774,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u76 Z182 76),Z3707,(R Z6916 u64 64),(R u76 Z182 76)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4704,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2060,Z5294,Z2060,Z2060⟩,⟨Z2786,Z5978,Z2786,Z2786⟩⟩,⟨⟨Z383,(R Z3984 u8 8),Z7223,Z383⟩,⟨Z1483,(R Z4836 u8 8),Z1483,Z1483⟩,⟨(R u43 Z2224 43),Z5435,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2978,(R Z6236 u16 16),Z2978,Z2978⟩⟩,⟨⟨(R Z772 u75 75),Z4216,(R Z7383 u16 16),(R Z772 u75 75)⟩,⟨(R (R Z1676 u88 88) u92 92),(R Z5083 u78 78),(R (R Z1676 u88 88) u92 92),(R (R Z1676 u88 88) u92 92)⟩,⟨Z2477,Z5624,Z2477,Z2477⟩,⟨Z3261,Z6422,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,Z6702,(R u65 Z34 65)⟩,⟨(R Z1064 u23 23),Z4562,(R Z7711 u64 64),(R Z1064 u23 23)⟩,⟨Z1964,Z5212,Z1964,Z1964⟩,⟨Z2673,Z5797,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z232 65),Z3762,Z6943,(R u65 Z232 65)⟩,⟨(R Z1278 u27 27),(R (R Z4758 u8 8) u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2087,Z5318,Z2087,Z2087⟩,⟨(R u87 Z2823 87),Z6050,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4031 u8 8),Z7279,(R u65 Z440 65)⟩,⟨(R u94 Z1546 94),(R Z4864 u8 8),(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u109 Z2314 109),Z5467,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3100 u92 92) u123 123) 124),(R Z6280 u16 16),(R u124 (R (R Z3100 u92 92) u123 123) 124),(R u124 (R (R Z3100 u92 92) u123 123) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4270,(R Z7413 u92 92),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1770,(R Z5117 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z5646,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3304,Z6508,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,(R Z6764 u16 16),(R u65 Z66 65)⟩,⟨(R u24 Z1099 24),Z4600,(R Z7754 u92 92),(R u24 Z1099 24)⟩,⟨Z1987,Z5246,Z1987,Z1987⟩,⟨(R u113 Z2725 113),Z5827,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z277,Z3817,Z7012,Z277⟩,⟨Z1321,(R Z4777 u8 8),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5365,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u24 Z2859 24),Z6110,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4145 u78 78),(R (R Z7306 u16 16) u64 64),(R u43 Z525 43)⟩,⟨Z1572,(R Z4883 u8 8),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z5487,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),Z6322,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z923,Z4330,(R Z7445 u92 92),Z923⟩,⟨(R u107 Z1827 107),(R Z5149 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2525 49),Z5728,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3351,(R Z6550 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R (R Z6847 u64 64) u92 92),(R u65 Z130 65)⟩,⟨Z1140,Z4674,Z7837,Z1140⟩,⟨Z2029,Z5275,Z2029,Z2029⟩,⟨Z2768,Z5855,Z2768,Z2768⟩⟩,⟨⟨Z328,Z3868,(R Z7175 u16 16),Z328⟩,⟨Z1353,(R Z4800 u8 8),Z1353,Z1353⟩,⟨Z2201,Z5396,Z2201,Z2201⟩,⟨(R Z2892 u88 88),Z6182,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4184 u78 78),(R Z7349 u16 16),(R u109 Z664 109)⟩,⟨(R u91 (R u87 Z1609 87) 91),(R Z5064 u78 78),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R Z2381 u78 78),Z5602,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u94 Z3200 94),(R Z6362 u92 92),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨(R u91 Z970 91),Z4428,Z7484,(R u91 Z970 91)⟩,⟨Z1867,(R Z5167 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z5754,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3454,Z6614,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R Z6672 u64 64),(R u65 Z21 65)⟩,⟨(R u24 Z1008 24),Z4537,(R Z7622 u64 64),(R u24 Z1008 24)⟩,⟨(R u109 Z1931 109),Z5197,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2654 u60 60),Z5779,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u76 Z187 76),Z3713,(R (R Z6922 u16 16) u92 92),(R u76 Z187 76)⟩,⟨(R u24 Z1216 24),Z4708,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R Z2072 u8 8),Z5299,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2795,Z6000,Z2795,Z2795⟩⟩,⟨⟨Z390,(R Z4006 u8 8),Z7240,Z390⟩,⟨(R Z1491 u30 30),(R Z4851 u8 8),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),Z5441,(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,⟨(R u124 Z2985 124),(R Z6250 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u76 Z808 76),Z4228,(R Z7388 u16 16),(R u76 Z808 76)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5089 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2484 u108 108),Z5630,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3292,Z6430,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3560,(R Z6710 u64 64),(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),Z4570,Z7728,(R u87 Z1071 87)⟩,⟨Z1969,Z5217,Z1969,Z1969⟩,⟨(R u49 Z2682 49),Z5806,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z3769,(R Z6961 u92 92),Z244⟩,⟨(R u91 Z1284 91),(R (R Z4762 u8 8) u78 78),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨Z2091,Z5322,Z2091,Z2091⟩,⟨Z2830,Z6070,Z2830,Z2830⟩⟩,⟨⟨Z466,(R Z4035 u8 8),(R Z7291 u64 64),Z466⟩,⟨(R u94 Z1552 94),(R Z4869 u8 8),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u109 Z2318 109),Z5472,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3105,(R (R Z6292 u16 16) u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4288,Z7419,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1775,(R Z5122 u78 78),Z1775,Z1775⟩,⟨(R u113 Z2512 113),Z5709,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u124 Z3308 124),Z6520,(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3609,(R Z6774 u16 16),(R u65 Z70 65)⟩,⟨(R u24 Z1107 24),Z4624,(R Z7759 u92 92),(R u24 Z1107 24)⟩,⟨Z1991,Z5261,Z1991,Z1991⟩,⟨Z2746,Z5833,Z2746,Z2746⟩⟩,⟨⟨Z289,Z3829,(R Z7026 u64 64),Z289⟩,⟨(R Z1328 u30 30),(R Z4782 u8 8),(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5369,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2869,Z6126,Z2869,Z2869⟩⟩,⟨⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),(R Z4150 u78 78),(R Z7316 u16 16),(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108)⟩,⟨Z1588,(R Z4893 u8 8),Z1588,Z1588⟩,⟨(R u45 Z2334 45),Z5497,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3179 u64 64),Z6330,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z930,Z4336,(R Z7450 u92 92),Z930⟩,⟨Z1840,(R Z5153 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z5736,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3372,(R Z6558 u92 92),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3656,Z6870,(R Z164 u8 8)⟩,⟨(R u87 Z1186 87),Z4680,(R Z7842 u64 64),(R u87 Z1186 87)⟩,⟨Z2043,Z5279,Z2043,Z2043⟩,⟨Z2773,Z5862,Z2773,Z2773⟩⟩,⟨⟨Z333,Z3876,(R Z7186 u16 16),Z333⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R Z4805 u8 8),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R Z2205 u108 108),Z5403,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u113 Z2937 113),(R Z6196 u92 92),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z693 u16 16),Z4190,(R (R Z7355 u16 16) u92 92),(R Z693 u16 16)⟩,⟨(R u87 Z1613 87),(R Z5068 u78 78),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5607,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3205,Z6384,Z3205,Z3205⟩⟩,⟨⟨Z989,Z4451,Z7520,Z989⟩,⟨Z1875,(R Z5172 u78 78),Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z5759,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3460,Z6624,Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3488,Z6638,(R u1 Z4 1)⟩,⟨(R u24 Z995 24),Z4514,Z7586,(R u24 Z995 24)⟩,⟨(R Z1885 u108 108),(R Z5179 u78 78),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u113 Z2605 113),Z5764,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z173,Z3675,(R Z6901 u16 16),Z173⟩,⟨(R u87 Z1191 87),Z4691,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2049,Z5286,Z2049,Z2049⟩,⟨Z2779,(R Z5890 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u87 Z342 87),Z3881,Z7194,(R u87 Z342 87)⟩,⟨(R (R Z1435 u27 27) u60 60),(R Z4812 u8 8),(R (R Z1435 u27 27) u60 60),(R (R Z1435 u27 27) u60 60)⟩,⟨(R u43 Z2214 43),Z5410,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2965,Z6218,Z2965,Z2965⟩⟩,⟨⟨Z724,Z4201,(R (R (R Z7361 u16 16) u64 64) u92 92),Z724⟩,⟨(R u87 Z1618 87),(R Z5075 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5612,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3235 u64 64),Z6396,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3525,Z6682,(R u65 Z26 65)⟩,⟨(R (R Z1036 u88 88) u92 92),Z4549,(R Z7632 u64 64),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1947,Z5202,Z1947,Z1947⟩,⟨(R u124 Z2663 124),Z5788,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z206 1),Z3739,(R (R Z6931 u16 16) u64 64),(R u1 Z206 1)⟩,⟨(R u24 (R (R Z1225 u8 8) u23 23) 24),Z4731,(R u24 (R (R Z1225 u8 8) u23 23) 24),(R u24 (R (R Z1225 u8 8) u23 23) 24)⟩,⟨Z2080,Z5306,Z2080,Z2080⟩,⟨Z2816,Z6016,Z2816,Z2816⟩⟩,⟨⟨(R Z402 u88 88),(R Z4020 u8 8),(R Z7250 u92 92),(R Z402 u88 88)⟩,⟨(R u94 Z1497 94),(R Z4857 u8 8),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2300 45),Z5459,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2991,(R Z6262 u16 16),Z2991,Z2991⟩⟩,⟨⟨Z813,Z4240,(R (R Z7396 u16 16) u64 64),Z813⟩,⟨Z1745,(R Z5095 u78 78),Z1745,Z1745⟩,⟨(R u49 Z2493 49),Z5637,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u124 Z3297 124),Z6442,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3570,Z6725,(R u1 Z43 1)⟩,⟨(R u87 Z1082 87),Z4584,(R Z7741 u92 92),(R u87 Z1082 87)⟩,⟨Z1979,Z5237,Z1979,Z1979⟩,⟨(R u113 Z2708 113),Z5817,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z267,Z3795,(R Z6970 u64 64),Z267⟩,⟨Z1307,(R Z4768 u8 8),Z1307,Z1307⟩,⟨Z2096,Z5342,Z2096,Z2096⟩,⟨Z2841,Z6088,Z2841,Z2841⟩⟩,⟨⟨Z484,(R Z4048 u8 8),(R (R Z7297 u16 16) u92 92),Z484⟩,⟨(R u94 Z1563 94),(R Z4875 u8 8),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 Z2323 109),Z5479,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3121 45),Z6306,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z904,Z4306,Z7437,Z904⟩,⟨Z1782,(R Z5139 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z5716,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3319,(R Z6532 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3619,(R Z6792 u64 64),(R u1 Z91 1)⟩,⟨(R u94 Z1126 94),Z4648,Z7797,(R u94 Z1126 94)⟩,⟨Z1996,Z5267,Z1996,Z1996⟩,⟨Z2755,Z5841,Z2755,Z2755⟩⟩,⟨⟨(R Z297 u78 78),Z3845,(R Z7036 u64 64),(R Z297 u78 78)⟩,⟨(R u94 Z1340 94),(R Z4789 u8 8),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2175,Z5380,Z2175,Z2175⟩,⟨Z2878,Z6156,Z2878,Z2878⟩⟩,⟨⟨(R u45 Z622 45),(R Z4166 u78 78),(R Z7327 u16 16),(R u45 Z622 45)⟩,⟨Z1602,(R Z4900 u8 8),Z1602,Z1602⟩,⟨(R u45 Z2339 45),Z5504,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R (R Z3184 u30 30) u64 64),Z6340,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z936,Z4356,Z7464,Z936⟩,⟨Z1858,(R Z5159 u78 78),Z1858,Z1858⟩,⟨(R u113 Z2550 113),Z5743,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3412,(R (R Z6568 u64 64) u92 92),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z6650 u64 64),(R u1 Z9 1)⟩,⟨(R u24 Z1000 24),Z4528,(R Z7595 u92 92),(R u24 Z1000 24)⟩,⟨Z1890,(R Z5185 u78 78),Z1890,Z1890⟩,⟨(R Z2626 u123 123),Z5769,(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R u76 Z178 76),Z3684,(R Z6907 u92 92),(R u76 Z178 76)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4695,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2054,Z5291,Z2054,Z2054⟩,⟨Z2783,Z5970,Z2783,Z2783⟩⟩,⟨⟨Z348,Z3885,(R Z7201 u64 64),Z348⟩,⟨(R (R Z1439 u12 12) u60 60),(R Z4832 u8 8),(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u43 Z2221 43),Z5417,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z2973 124),(R Z6230 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z748 u16 16),Z4210,(R Z7378 u16 16),(R Z748 u16 16)⟩,⟨(R u94 Z1654 94),(R Z5080 u78 78),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5619,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3252,(R Z6412 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3547,Z6696,(R u65 Z30 65)⟩,⟨Z1042,Z4556,(R Z7695 u92 92),Z1042⟩,⟨Z1956,Z5207,Z1956,Z1956⟩,⟨Z2670,Z5792,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z226 65),Z3759,Z6938,(R u65 Z226 65)⟩,⟨Z1260,(R (R Z4753 u8 8) u78 78),Z1260,Z1260⟩,⟨Z2084,Z5314,Z2084,Z2084⟩,⟨(R u87 Z2820 87),Z6036,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4028 u8 8),(R (R Z7256 u64 64) u92 92),(R u1 Z408 1)⟩,⟨(R u94 Z1501 94),(R Z4861 u8 8),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u45 Z2311 45),Z5464,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u43 Z3016 43),(R Z6272 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z823,Z4252,Z7403,Z823⟩,⟨Z1756,(R Z5100 u78 78),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z5642,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u124 Z3301 124),(R Z6494 u92 92),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3585,(R Z6754 u92 92),(R u65 Z63 65)⟩,⟨Z1095,Z4588,(R Z7750 u92 92),Z1095⟩,⟨Z1984,Z5242,Z1984,Z1984⟩,⟨(R u113 Z2718 113),Z5823,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z272,Z3811,(R Z6997 u92 92),Z272⟩,⟨Z1315,(R Z4774 u8 8),Z1315,Z1315⟩,⟨Z2100,Z5351,Z2100,Z2100⟩,⟨(R u24 Z2850 24),(R Z6100 u64 64),(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4128 u78 78),(R Z7303 u16 16),(R u76 Z500 76)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z4879 u8 8),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u109 Z2327 109),Z5483,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3141 109),(R Z6312 u92 92),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨Z908,Z4318,Z7441,Z908⟩,⟨(R u107 Z1815 107),(R Z5146 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2522,Z5723,Z2522,Z2522⟩,⟨Z3325,(R Z6544 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,Z6837,(R u65 Z118 65)⟩,⟨Z1131,Z4668,(R Z7829 u64 64),Z1131⟩,⟨Z2018,Z5271,Z2018,Z2018⟩,⟨Z2762,Z5849,Z2762,Z2762⟩⟩,⟨⟨Z315,Z3854,Z7071,Z315⟩,⟨(R u94 Z1350 94),(R Z4795 u8 8),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2180,Z5390,Z2180,Z2180⟩,⟨(R Z2889 u88 88),Z6174,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4174 u78 78),(R (R Z7331 u16 16) u64 64),(R u109 Z659 109)⟩,⟨(R u87 Z1606 87),(R Z5060 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2360 109),Z5599,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3195,(R Z6348 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R Z960 u27 27),Z4425,Z7477,(R Z960 u27 27)⟩,⟨Z1862,(R Z5164 u78 78),Z1862,Z1862⟩,⟨(R u113 Z2554 113),Z5749,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3420,Z6608,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z6660,(R u1 Z18 1)⟩,⟨Z1004,Z4534,Z7612,Z1004⟩,⟨(R u109 Z1924 109),(R Z5192 u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2651,Z5775,Z2651,Z2651⟩⟩,⟨⟨(R u76 Z184 76),Z3708,(R Z6917 u16 16),(R u76 Z184 76)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4705,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2061,Z5296,Z2061,Z2061⟩,⟨Z2787,Z5986,Z2787,Z2787⟩⟩,⟨⟨Z384,(R Z3988 u8 8),Z7225,Z384⟩,⟨Z1484,(R Z4837 u8 8),Z1484,Z1484⟩,⟨(R u43 Z2225 43),Z5437,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2979,(R Z6240 u16 16),Z2979,Z2979⟩⟩,⟨⟨(R Z773 u75 75),Z4218,(R Z7384 u16 16),(R Z773 u75 75)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5084 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2481,Z5626,Z2481,Z2481⟩,⟨(R Z3262 u123 123),Z6424,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3555,Z6704,Z35⟩,⟨(R Z1065 u23 23),Z4564,Z7716,(R Z1065 u23 23)⟩,⟨Z1966,Z5213,Z1966,Z1966⟩,⟨(R u124 Z2674 124),Z5798,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,Z6944,(R u65 Z233 65)⟩,⟨Z1279,(R (R Z4759 u8 8) u78 78),Z1279,Z1279⟩,⟨Z2088,Z5319,Z2088,Z2088⟩,⟨Z2827,Z6052,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z449 65),(R Z4032 u8 8),Z7281,(R u65 Z449 65)⟩,⟨(R u94 Z1547 94),(R Z4866 u8 8),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u109 Z2315 109),Z5468,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R Z6284 u16 16),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3101 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4272,Z7415,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R Z5118 u78 78),Z1771,Z1771⟩,⟨(R u113 Z2509 113),Z5648,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3305,Z6510,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R Z6766 u16 16),(R u65 Z67 65)⟩,⟨Z1101,Z4604,(R Z7755 u92 92),Z1101⟩,⟨Z1988,Z5258,Z1988,Z1988⟩,⟨(R u113 Z2726 113),Z5828,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z283,Z3823,(R Z7015 u64 64),Z283⟩,⟨Z1322,(R Z4778 u8 8),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5366,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2861 u64 64),Z6112,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4146 u78 78),(R Z7307 u16 16),(R u43 Z530 43)⟩,⟨Z1575,(R Z4889 u8 8),Z1575,Z1575⟩,⟨(R u45 Z2331 45),Z5492,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),Z6324,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z924,Z4331,(R Z7447 u92 92),Z924⟩,⟨(R u107 Z1828 107),(R Z5150 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2526 49),Z5730,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3353,(R Z6552 u92 92),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3652,Z6857,(R Z139 u75 75)⟩,⟨(R u94 Z1141 94),Z4675,Z7838,(R u94 Z1141 94)⟩,⟨Z2032,Z5276,Z2032,Z2032⟩,⟨Z2770,Z5856,Z2770,Z2770⟩⟩,⟨⟨(R u87 Z329 87),Z3873,(R Z7177 u16 16),(R u87 Z329 87)⟩,⟨(R Z1357 u92 92),(R Z4802 u8 8),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2202 u108 108),Z5397,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R u49 Z2902 49),Z6184,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4186 u78 78),(R Z7351 u16 16),(R Z665 u78 78)⟩,⟨(R u91 Z1610 91),(R Z5065 u78 78),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨Z2382,Z5603,Z2382,Z2382⟩,⟨(R u94 Z3202 94),(R Z6364 u92 92),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R u91 (R u87 Z979 87) 91),Z4444,(R Z7485 u64 64),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1869,(R Z5168 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z5755,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3455,Z6616,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z6674,(R u65 Z22 65)⟩,⟨Z1018,Z4539,(R Z7626 u64 64),Z1018⟩,⟨(R u109 Z1936 109),Z5198,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u124 Z2659 124),Z5781,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z190,Z3715,(R Z6925 u16 16),Z190⟩,⟨(R u24 Z1219 24),Z4716,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2076,Z5301,Z2076,Z2076⟩,⟨Z2801,Z6002,Z2801,Z2801⟩⟩,⟨⟨Z392,(R Z4008 u8 8),Z7242,Z392⟩,⟨(R u94 Z1493 94),(R Z4852 u8 8),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2243 43),Z5442,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z2986 124),(R Z6252 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u76 Z809 76),Z4230,(R Z7389 u16 16),(R u76 Z809 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5091 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R Z2486 u108 108),Z5631,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3293,Z6434,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3561,(R Z6712 u64 64),(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),Z4572,(R Z7729 u64 64),(R u87 Z1072 87)⟩,⟨Z1972,Z5218,Z1972,Z1972⟩,⟨(R u49 Z2687 49),Z5807,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z247,Z3773,Z6963,Z247⟩,⟨Z1286,(R (R Z4763 u8 8) u78 78),Z1286,Z1286⟩,⟨Z2092,Z5323,Z2092,Z2092⟩,⟨(R u87 Z2831 87),Z6072,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z476,(R Z4036 u8 8),(R Z7292 u64 64),Z476⟩,⟨(R u94 Z1554 94),(R Z4870 u8 8),(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 Z2319 109),Z5473,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 Z3108 45),Z6294,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4292,Z7421,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1778,(R Z5123 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z5711,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u124 Z3309 124),Z6522,(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3613,Z6782,(R u65 Z71 65)⟩,⟨(R u24 Z1108 24),Z4626,(R (R Z7762 u64 64) u92 92),(R u24 Z1108 24)⟩,⟨Z1992,Z5262,Z1992,Z1992⟩,⟨Z2748,Z5834,Z2748,Z2748⟩⟩,⟨⟨Z292,Z3830,Z7027,Z292⟩,⟨(R Z1330 u30 30),(R Z4783 u8 8),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5371,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2871,(R Z6130 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),(R Z4152 u78 78),(R Z7321 u16 16),(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108)⟩,⟨(R (R Z1593 u23 23) u27 27),(R Z4894 u8 8),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2335 45),Z5498,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6332,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z931,Z4340,(R Z7451 u92 92),Z931⟩,⟨Z1849,(R Z5155 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2530 49),Z5738,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R Z6560 u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3661,Z6871,(R Z165 u12 12)⟩,⟨(R u87 Z1187 87),Z4686,(R Z7845 u64 64),(R u87 Z1187 87)⟩,⟨Z2044,Z5280,Z2044,Z2044⟩,⟨Z2774,Z5864,Z2774,Z2774⟩⟩,⟨⟨(R u87 Z334 87),Z3877,(R (R Z7187 u16 16) u64 64),(R u87 Z334 87)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R Z4807 u8 8),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨Z2206,Z5404,Z2206,Z2206⟩,⟨(R Z2942 u123 123),Z6202,(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4191,(R (R Z7356 u16 16) u92 92),(R (R Z694 u16 16) u30 30)⟩,⟨Z1614,(R Z5069 u78 78),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5608,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3211,Z6386,Z3211,Z3211⟩⟩,⟨⟨(R u24 Z990 24),Z4452,(R Z7526 u92 92),(R u24 Z990 24)⟩,⟨Z1876,(R Z5173 u78 78),Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z5760,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3462,(R Z6626 u64 64),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,Z6640,(R u1 Z5 1)⟩,⟨(R u24 Z996 24),Z4516,(R Z7587 u64 64),(R u24 Z996 24)⟩,⟨(R Z1887 u108 108),(R Z5181 u78 78),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u113 Z2613 113),Z5766,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z174,Z3677,Z6902,Z174⟩,⟨(R u87 Z1192 87),Z4692,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2050,Z5287,Z2050,Z2050⟩,⟨Z2780,Z5895,Z2780,Z2780⟩⟩,⟨⟨(R u87 Z343 87),Z3882,Z7196,(R u87 Z343 87)⟩,⟨(R (R (R Z1436 u12 12) u27 27) u60 60),(R Z4827 u8 8),(R (R (R Z1436 u12 12) u27 27) u60 60),(R (R (R Z1436 u12 12) u27 27) u60 60)⟩,⟨(R u43 Z2216 43),Z5411,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2970 u60 60),Z6220,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z741,Z4203,(R Z7371 u16 16),Z741⟩,⟨Z1625,(R Z5077 u78 78),Z1625,Z1625⟩,⟨Z2435,Z5613,Z2435,Z2435⟩,⟨(R Z3236 u64 64),(R Z6398 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3528,(R Z6686 u64 64),(R u65 Z27 65)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4550,(R Z7690 u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1950,Z5203,Z1950,Z1950⟩,⟨(R u124 Z2665 124),Z5789,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3741,Z6933,(R u1 Z213 1)⟩,⟨(R u24 (R (R Z1226 u8 8) u23 23) 24),Z4732,(R u24 (R (R Z1226 u8 8) u23 23) 24),(R u24 (R (R Z1226 u8 8) u23 23) 24)⟩,⟨Z2081,Z5308,Z2081,Z2081⟩,⟨(R u87 Z2817 87),Z6022,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4025 u8 8),(R Z7251 u92 92),(R Z403 u88 88)⟩,⟨(R u94 Z1498 94),(R Z4858 u8 8),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 Z2301 45),Z5460,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2992,(R Z6264 u16 16),Z2992,Z2992⟩⟩,⟨⟨(R u76 Z820 76),Z4246,(R (R Z7397 u16 16) u64 64),(R u76 Z820 76)⟩,⟨Z1746,(R Z5096 u78 78),Z1746,Z1746⟩,⟨(R u49 Z2495 49),Z5638,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3298,Z6444,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3581,Z6727,(R u1 Z44 1)⟩,⟨(R u87 Z1083 87),Z4585,(R Z7744 u92 92),(R u87 Z1083 87)⟩,⟨Z1981,Z5238,Z1981,Z1981⟩,⟨(R u113 Z2712 113),Z5818,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3799,(R Z6982 u92 92),(R Z268 u8 8)⟩,⟨Z1309,(R Z4769 u8 8),Z1309,Z1309⟩,⟨Z2097,Z5347,Z2097,Z2097⟩,⟨Z2843,Z6092,Z2843,Z2843⟩⟩,⟨⟨(R u76 Z488 76),(R Z4121 u78 78),(R Z7299 u16 16),(R u76 Z488 76)⟩,⟨(R u94 (R Z1566 u78 78) 94),(R Z4876 u8 8),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u109 Z2324 109),Z5480,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u109 Z3134 109),Z6308,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z905,Z4308,Z7438,Z905⟩,⟨Z1784,(R Z5142 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z5719,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3320,(R Z6538 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3620,Z6800,(R u1 Z100 1)⟩,⟨Z1128,Z4652,(R Z7814 u64 64),Z1128⟩,⟨Z1999,Z5268,Z1999,Z1999⟩,⟨Z2756,Z5842,Z2756,Z2756⟩⟩,⟨⟨(R Z298 u78 78),Z3847,(R Z7055 u16 16),(R Z298 u78 78)⟩,⟨Z1341,(R Z4791 u8 8),Z1341,Z1341⟩,⟨Z2176,Z5381,Z2176,Z2176⟩,⟨Z2880,Z6158,Z2880,Z2880⟩⟩,⟨⟨(R u45 Z628 45),(R Z4168 u78 78),(R Z7328 u16 16),(R u45 Z628 45)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R Z4903 u8 8),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2356 109),Z5505,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u94 Z3188 94),Z6342,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z4362,(R Z7467 u64 64),(R (R Z957 u23 23) u27 27)⟩,⟨Z1859,(R Z5160 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2551 113),Z5745,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3415,Z6602,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,Z6654,(R u1 Z12 1)⟩,⟨(R u24 Z1001 24),Z4530,(R (R Z7596 u64 64) u92 92),(R u24 Z1001 24)⟩,⟨(R u45 Z1892 45),(R Z5186 u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2628,Z5770,Z2628,Z2628⟩⟩,⟨⟨Z179,Z3688,Z6913,Z179⟩,⟨(R (R u87 Z1196 87) u88 88),Z4696,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2055,Z5292,Z2055,Z2055⟩,⟨Z2784,Z5972,Z2784,Z2784⟩⟩,⟨⟨Z380,(R (R Z3980 u8 8) u78 78),Z7216,Z380⟩,⟨Z1466,(R Z4833 u8 8),Z1466,Z1466⟩,⟨(R u43 Z2222 43),Z5433,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2975 124),(R Z6232 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z749 u16 16),Z4211,(R Z7379 u16 16),(R Z749 u16 16)⟩,⟨(R u94 Z1655 94),(R Z5081 u78 78),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5620,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R Z3258 u123 123),Z6418,(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3550,(R Z6698 u64 64),(R u65 Z31 65)⟩,⟨Z1062,Z4557,(R (R Z7696 u64 64) u92 92),Z1062⟩,⟨Z1959,Z5209,Z1959,Z1959⟩,⟨(R u124 Z2671 124),Z5795,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3760,Z6940,(R u65 Z227 65)⟩,⟨(R Z1275 u27 27),(R (R Z4755 u8 8) u78 78),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2085,Z5316,Z2085,Z2085⟩,⟨Z2821,(R Z6040 u16 16),Z2821,Z2821⟩⟩,⟨⟨(R u1 Z414 1),(R Z4029 u8 8),(R Z7271 u64 64),(R u1 Z414 1)⟩,⟨Z1504,(R Z4862 u8 8),Z1504,Z1504⟩,⟨(R u45 Z2312 45),Z5465,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3089 124),(R Z6276 u16 16),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z827 u78 78),Z4254,Z7406,(R Z827 u78 78)⟩,⟨Z1768,(R Z5101 u78 78),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z5643,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u124 Z3302 124),(R Z6496 u92 92),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3586,Z6758,(R u65 Z64 65)⟩,⟨(R u24 Z1096 24),Z4592,(R Z7752 u92 92),(R u24 Z1096 24)⟩,⟨Z1985,Z5243,Z1985,Z1985⟩,⟨(R u113 Z2719 113),Z5824,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3813,(R Z6999 u92 92),(R Z273 u8 8)⟩,⟨Z1316,(R Z4775 u8 8),Z1316,Z1316⟩,⟨Z2101,Z5363,Z2101,Z2101⟩,⟨(R u24 Z2853 24),Z6102,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4130 u78 78),(R Z7304 u16 16),(R u76 Z501 76)⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z4881 u8 8),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u109 Z2328 109),Z5484,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),Z6318,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z920,Z4320,Z7442,Z920⟩,⟨(R u107 Z1818 107),(R Z5147 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z5724,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3326,(R Z6546 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3637,(R Z6842 u92 92),(R u65 Z126 65)⟩,⟨(R u94 Z1138 94),Z4672,(R Z7831 u64 64),(R u94 Z1138 94)⟩,⟨Z2020,Z5272,Z2020,Z2020⟩,⟨Z2763,Z5852,Z2763,Z2763⟩⟩,⟨⟨Z318,Z3861,Z7126,Z318⟩,⟨(R u94 Z1351 94),(R Z4797 u8 8),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2199,Z5391,Z2199,Z2199⟩,⟨(R Z2890 u88 88),Z6176,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4176 u78 78),(R (R Z7343 u16 16) u92 92),(R u109 Z660 109)⟩,⟨(R u87 Z1607 87),(R Z5062 u78 78),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2361 109),Z5600,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u94 Z3197 94),Z6350,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨(R u91 (R u87 Z967 87) 91),Z4426,(R Z7478 u64 64),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1863,(R Z5165 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z5752,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3451,Z6610,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3503,Z6662,(R u65 Z19 65)⟩,⟨(R u24 Z1006 24),Z4535,Z7614,(R u24 Z1006 24)⟩,⟨(R u109 Z1925 109),Z5193,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2652 u60 60),Z5777,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u76 Z185 76),Z3710,(R Z6919 u16 16),(R u76 Z185 76)⟩,⟨(R u24 Z1212 24),Z4706,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2063,Z5297,Z2063,Z2063⟩,⟨Z2790,(R Z5990 u92 92),Z2790,Z2790⟩⟩,⟨⟨Z386,(R Z3992 u8 8),(R Z7226 u64 64),Z386⟩,⟨(R Z1489 u30 30),(R Z4849 u8 8),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2232 107),Z5438,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 Z2983 124),(R Z6242 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R Z775 u75 75),Z4220,(R Z7386 u16 16),(R Z775 u75 75)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5086 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2482 u108 108),Z5627,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3263 u123 123),Z6426,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3557,(R Z6706 u64 64),(R u1 Z36 1)⟩,⟨Z1067,Z4566,Z7721,Z1067⟩,⟨Z1967,Z5214,Z1967,Z1967⟩,⟨Z2677,Z5802,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z6945 u64 64),(R u65 Z237 65)⟩,⟨(R u91 Z1281 91),(R (R Z4760 u8 8) u78 78),(R u91 Z1281 91),(R u91 Z1281 91)⟩,⟨Z2089,Z5320,Z2089,Z2089⟩,⟨(R u87 Z2828 87),Z6060,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z455 u75 75),(R Z4033 u8 8),Z7288,(R Z455 u75 75)⟩,⟨(R u94 Z1549 94),(R Z4867 u8 8),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u109 Z2316 109),Z5469,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R Z6288 u16 16),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4276,Z7416,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R Z5119 u78 78),Z1772,Z1772⟩,⟨(R u113 Z2510 113),Z5649,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3306,Z6514,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3595,(R (R Z6769 u16 16) u92 92),(R u65 Z68 65)⟩,⟨Z1102,Z4616,(R Z7757 u92 92),Z1102⟩,⟨Z1989,Z5259,Z1989,Z1989⟩,⟨Z2731,Z5830,Z2731,Z2731⟩⟩,⟨⟨Z285,Z3825,Z7016,Z285⟩,⟨Z1323,(R Z4779 u8 8),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5367,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2867,Z6118,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z602 76),(R Z4147 u78 78),(R (R Z7310 u16 16) u92 92),(R u76 Z602 76)⟩,⟨Z1576,(R Z4890 u8 8),Z1576,Z1576⟩,⟨(R u45 Z2332 45),Z5494,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),Z6326,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z926,Z4332,(R Z7448 u92 92),Z926⟩,⟨Z1833,(R Z5151 u78 78),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z5731,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3357,(R Z6554 u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z6863,Z141⟩,⟨(R Z1144 u88 88),Z4676,(R Z7839 u64 64),(R Z1144 u88 88)⟩,⟨Z2034,Z5277,Z2034,Z2034⟩,⟨Z2771,Z5858,Z2771,Z2771⟩⟩,⟨⟨Z331,Z3874,(R (R Z7178 u16 16) u92 92),Z331⟩,⟨(R u91 Z1397 91),(R Z4803 u8 8),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R Z2203 u108 108),Z5398,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R u49 Z2908 49),Z6190,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z689,(R Z4188 u78 78),(R (R Z7352 u16 16) u64 64),Z689⟩,⟨(R u91 Z1611 91),(R Z5066 u78 78),(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5604,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u94 Z3203 94),Z6374,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u91 (R u87 Z980 87) 91),Z4449,(R Z7487 u64 64),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1870,(R Z5170 u78 78),Z1870,Z1870⟩,⟨Z2574,Z5756,Z2574,Z2574⟩,⟨Z3456,Z6618,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,Z6676,(R u65 Z23 65)⟩,⟨Z1019,Z4540,Z7628,Z1019⟩,⟨Z1939,Z5199,Z1939,Z1939⟩,⟨Z2660,Z5782,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z195 1),Z3716,(R Z6927 u16 16),(R u1 Z195 1)⟩,⟨(R u24 (R (R Z1222 u8 8) u23 23) 24),Z4720,(R u24 (R (R Z1222 u8 8) u23 23) 24),(R u24 (R (R Z1222 u8 8) u23 23) 24)⟩,⟨Z2077,Z5302,Z2077,Z2077⟩,⟨Z2804,Z6006,Z2804,Z2804⟩⟩,⟨⟨Z394,(R Z4010 u8 8),Z7244,Z394⟩,⟨(R u94 Z1494 94),(R Z4853 u8 8),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2244 43),Z5454,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2987 124),(R (R Z6253 u16 16) u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u76 Z810 76),Z4232,(R Z7392 u16 16),(R u76 Z810 76)⟩,⟨Z1731,(R Z5092 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2490 49),Z5633,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3294,Z6436,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R Z6715 u16 16),(R u1 Z40 1)⟩,⟨Z1076,Z4574,Z7730,Z1076⟩,⟨Z1973,Z5220,Z1973,Z1973⟩,⟨(R u49 Z2688 49),Z5810,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z255,Z3774,Z6964,Z255⟩,⟨(R u91 Z1292 91),(R (R Z4764 u8 8) u78 78),(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2093,Z5325,Z2093,Z2093⟩,⟨(R u87 Z2833 87),Z6076,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z477,(R Z4042 u8 8),(R Z7293 u16 16),Z477⟩,⟨(R u94 Z1556 94),(R Z4871 u8 8),(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u109 Z2320 109),Z5474,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3113 45),Z6296,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4294,(R Z7422 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1779,(R Z5125 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2514 113),Z5712,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3310,Z6526,Z3310,Z3310⟩⟩⟩,⟨⟨⟨Z87,Z3614,Z6785,Z87⟩,⟨(R u24 Z1111 24),Z4628,(R Z7764 u92 92),(R u24 Z1111 24)⟩,⟨Z1993,Z5263,Z1993,Z1993⟩,⟨Z2749,Z5837,Z2749,Z2749⟩⟩,⟨⟨(R Z294 u78 78),Z3831,Z7032,(R Z294 u78 78)⟩,⟨(R Z1332 u30 30),(R Z4784 u8 8),(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5372,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2872,(R Z6132 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z4156 u78 78),(R (R Z7322 u16 16) u92 92),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨(R u91 Z1599 91),(R Z4896 u8 8),(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u45 Z2336 45),Z5499,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3181 u30 30) u64 64),Z6334,(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z932,Z4344,(R (R Z7452 u64 64) u92 92),Z932⟩,⟨Z1850,(R Z5156 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2531 49),Z5739,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3378,(R Z6562 u92 92),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3665,Z6872,(R (R Z166 u8 8) u12 12)⟩,⟨(R u87 Z1188 87),Z4688,(R Z7850 u64 64),(R u87 Z1188 87)⟩,⟨Z2046,Z5281,Z2046,Z2046⟩,⟨Z2775,Z5865,Z2775,Z2775⟩⟩,⟨⟨Z335,Z3878,Z7189,Z335⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R Z4808 u8 8),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u43 Z2210 43),Z5406,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2946,Z6206,Z2946,Z2946⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4192,(R (R Z7357 u16 16) u92 92),(R (R Z695 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5071 u78 78),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5609,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3229,Z6388,Z3229,Z3229⟩⟩,⟨⟨Z991,Z4456,(R Z7563 u64 64),Z991⟩,⟨Z1879,(R Z5176 u78 78),Z1879,Z1879⟩,⟨(R u49 Z2588 49),Z5761,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3464,(R Z6628 u64 64),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,Z6642,(R u1 Z6 1)⟩,⟨Z997,Z4520,(R Z7589 u92 92),Z997⟩,⟨(R Z1888 u108 108),(R Z5182 u78 78),(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u113 Z2614 113),Z5767,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3680,Z6904,(R u76 Z175 76)⟩,⟨(R u87 Z1193 87),Z4693,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2051,Z5288,Z2051,Z2051⟩,⟨Z2781,Z5956,Z2781,Z2781⟩⟩,⟨⟨(R u87 Z345 87),Z3883,Z7198,(R u87 Z345 87)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),(R Z4828 u8 8),(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u43 Z2217 43),Z5413,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2971,Z6222,Z2971,Z2971⟩⟩,⟨⟨(R Z746 u16 16),Z4204,(R Z7375 u16 16),(R Z746 u16 16)⟩,⟨(R u24 Z1630 24),(R Z5078 u78 78),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R Z2456 u64 64),Z5615,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3237,Z6406,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3545,Z6690,(R u65 Z28 65)⟩,⟨(R (R Z1040 u88 88) u92 92),Z4551,(R Z7691 u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1953,Z5204,Z1953,Z1953⟩,⟨(R u124 Z2668 124),Z5790,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z221 65),Z3756,Z6935,(R u65 Z221 65)⟩,⟨(R u24 (R Z1227 u8 8) 24),(R (R Z4751 u8 8) u78 78),(R u24 (R Z1227 u8 8) 24),(R u24 (R Z1227 u8 8) 24)⟩,⟨Z2082,Z5309,Z2082,Z2082⟩,⟨Z2818,(R Z6028 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R Z404 u88 88),(R Z4026 u8 8),(R Z7253 u92 92),(R Z404 u88 88)⟩,⟨(R u94 Z1499 94),(R Z4859 u8 8),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u45 Z2309 45),Z5462,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2997,(R Z6269 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z821 76),Z4248,Z7400,(R u76 Z821 76)⟩,⟨Z1754,(R Z5097 u78 78),Z1754,Z1754⟩,⟨(R u49 Z2496 49),Z5639,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3299,(R Z6446 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3582,Z6742,(R u1 Z45 1)⟩,⟨Z1088,Z4586,(R (R Z7747 u64 64) u92 92),Z1088⟩,⟨Z1982,Z5239,Z1982,Z1982⟩,⟨(R u113 Z2713 113),Z5819,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3800,Z6990,(R Z270 u8 8)⟩,⟨Z1310,(R Z4771 u8 8),Z1310,Z1310⟩,⟨Z2098,Z5348,Z2098,Z2098⟩,⟨(R u24 Z2844 24),Z6094,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4123 u78 78),(R Z7301 u16 16),(R u76 Z489 76)⟩,⟨(R u94 Z1567 94),(R Z4877 u8 8),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u109 Z2325 109),Z5481,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3137 109),(R Z6309 u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z906,Z4310,Z7439,Z906⟩,⟨(R u43 Z1789 43),(R Z5143 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z5720,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R Z6540 u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3632,Z6812,(R u65 Z115 65)⟩,⟨(R u94 Z1129 94),Z4656,Z7819,(R u94 Z1129 94)⟩,⟨Z2006,Z5269,Z2006,Z2006⟩,⟨Z2757,Z5843,Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),Z3848,(R (R Z7058 u16 16) u92 92),(R Z299 u78 78)⟩,⟨Z1342,(R Z4793 u8 8),Z1342,Z1342⟩,⟨Z2177,Z5382,Z2177,Z2177⟩,⟨Z2883,(R Z6166 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u45 Z634 45),(R Z4170 u78 78),(R Z7329 u16 16),(R u45 Z634 45)⟩,⟨(R u91 Z1604 91),(R Z5057 u78 78),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2357 109),Z5508,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u94 Z3191 94),Z6344,(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),Z4364,(R Z7473 u64 64),(R (R Z958 u23 23) u27 27)⟩,⟨Z1860,(R Z5161 u78 78),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z5746,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3417,Z6604,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3498,Z6657,(R u1 Z14 1)⟩,⟨(R u24 Z1002 24),Z4532,Z7608,(R u24 Z1002 24)⟩,⟨Z1913,(R Z5188 u78 78),Z1913,Z1913⟩,⟨Z2647,Z5772,Z2647,Z2647⟩⟩,⟨⟨(R u76 Z181 76),Z3689,Z6915,(R u76 Z181 76)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4702,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2057,Z5293,Z2057,Z2057⟩,⟨Z2785,Z5974,Z2785,Z2785⟩⟩,⟨⟨Z381,(R Z3982 u8 8),(R Z7217 u92 92),Z381⟩,⟨Z1477,(R Z4834 u8 8),Z1477,Z1477⟩,⟨(R u43 Z2223 43),Z5434,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2976 124),(R Z6234 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z758,Z4212,(R (R Z7382 u16 16) u64 64),Z758⟩,⟨(R u94 Z1667 94),(R Z5082 u78 78),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5623,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3260 u123 123),Z6420,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3551,(R Z6700 u64 64),(R u65 Z32 65)⟩,⟨(R Z1063 u23 23),Z4560,Z7710,(R Z1063 u23 23)⟩,⟨Z1962,Z5211,Z1962,Z1962⟩,⟨(R u124 Z2672 124),Z5796,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3761,Z6942,(R u65 Z231 65)⟩,⟨(R Z1276 u27 27),(R (R Z4757 u8 8) u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2086,Z5317,Z2086,Z2086⟩,⟨(R u87 Z2822 87),Z6044,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4030 u8 8),Z7276,(R u65 Z437 65)⟩,⟨Z1518,(R Z4863 u8 8),Z1518,Z1518⟩,⟨(R u109 Z2313 109),Z5466,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R (R Z3099 u108 108) u123 123) 124),(R Z6278 u16 16),(R u124 (R (R Z3099 u108 108) u123 123) 124),(R u124 (R (R Z3099 u108 108) u123 123) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4256,Z7412,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1769,(R Z5116 u78 78),Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z5645,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u124 Z3303 124),Z6506,(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z6762,(R u65 Z65 65)⟩,⟨(R u24 Z1098 24),Z4596,(R (R Z7753 u64 64) u92 92),(R u24 Z1098 24)⟩,⟨Z1986,Z5245,Z1986,Z1986⟩,⟨(R u113 Z2720 113),Z5826,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z276,Z3816,(R (R Z7000 u64 64) u92 92),Z276⟩,⟨Z1317,(R Z4776 u8 8),Z1317,Z1317⟩,⟨Z2102,Z5364,Z2102,Z2102⟩,⟨(R u24 Z2856 24),(R Z6108 u16 16),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4132 u78 78),(R Z7305 u16 16),(R Z510 u78 78)⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z4882 u8 8),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨Z2329,Z5486,Z2329,Z2329⟩,⟨(R u109 Z3145 109),Z6320,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z921,Z4329,(R Z7443 u64 64),Z921⟩,⟨(R u107 Z1819 107),(R Z5148 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2524 49),Z5726,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,(R Z6548 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3639,(R Z6846 u92 92),(R u65 Z127 65)⟩,⟨(R u94 Z1139 94),Z4673,(R Z7836 u64 64),(R u94 Z1139 94)⟩,⟨Z2021,Z5273,Z2021,Z2021⟩,⟨Z2764,Z5853,Z2764,Z2764⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3866,(R Z7173 u16 16),(R (R Z323 u8 8) u23 23)⟩,⟨(R u94 Z1352 94),(R Z4798 u8 8),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2200,Z5392,Z2200,Z2200⟩,⟨(R Z2891 u88 88),Z6178,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4182 u78 78),(R Z7347 u16 16),(R u109 Z663 109)⟩,⟨Z1608,(R Z5063 u78 78),Z1608,Z1608⟩,⟨(R u109 Z2363 109),Z5601,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u94 Z3199 94),Z6358,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u87 Z969 87),Z4427,(R Z7482 u64 64),(R u87 Z969 87)⟩,⟨Z1866,(R Z5166 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z5753,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3452,Z6612,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z6670 u64 64),(R u65 Z20 65)⟩,⟨(R u24 Z1007 24),Z4536,(R Z7617 u64 64),(R u24 Z1007 24)⟩,⟨(R u109 Z1930 109),Z5195,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2653 u60 60),Z5778,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z186,Z3712,(R Z6921 u16 16),Z186⟩,⟨(R u24 Z1214 24),Z4707,(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2066,Z5298,Z2066,Z2066⟩,⟨Z2793,(R Z5992 u92 92),Z2793,Z2793⟩⟩,⟨⟨Z388,(R Z4000 u8 8),(R Z7238 u92 92),Z388⟩,⟨(R Z1490 u30 30),(R Z4850 u8 8),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2235 107),Z5439,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2984 124),(R Z6244 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z776 u75 75),Z4224,(R (R Z7387 u16 16) u64 64),(R Z776 u75 75)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2483 u108 108),Z5628,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u124 Z3291 124),Z6428,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3559,(R Z6708 u64 64),(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),Z4568,(R Z7722 u64 64),(R u87 Z1070 87)⟩,⟨Z1968,Z5216,Z1968,Z1968⟩,⟨Z2681,Z5803,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z239 65),Z3765,Z6960,(R u65 Z239 65)⟩,⟨(R u91 Z1283 91),(R (R Z4761 u8 8) u78 78),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨Z2090,Z5321,Z2090,Z2090⟩,⟨(R u87 Z2829 87),(R Z6064 u92 92),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z459,(R Z4034 u8 8),(R Z7289 u64 64),Z459⟩,⟨(R u94 Z1550 94),(R Z4868 u8 8),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u109 Z2317 109),Z5471,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R (R Z6290 u16 16) u64 64),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124),(R u124 (R (R (R Z3103 u92 92) u108 108) u123 123) 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4284,Z7417,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1774,(R Z5121 u78 78),Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z5652,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3307 124),Z6518,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3596,(R Z6773 u16 16),(R u65 Z69 65)⟩,⟨Z1105,Z4620,(R (R Z7758 u64 64) u92 92),Z1105⟩,⟨Z1990,Z5260,Z1990,Z1990⟩,⟨Z2734,Z5831,Z2734,Z2734⟩⟩,⟨⟨Z286,Z3826,(R Z7021 u64 64),Z286⟩,⟨Z1327,(R Z4780 u8 8),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5368,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2868,Z6120,Z2868,Z2868⟩⟩,⟨⟨(R (R u76 (R Z613 u75 75) 76) u108 108),(R Z4148 u78 78),(R Z7315 u16 16),(R (R u76 (R Z613 u75 75) 76) u108 108)⟩,⟨Z1582,(R Z4892 u8 8),Z1582,Z1582⟩,⟨(R u45 Z2333 45),Z5495,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3158,Z6328,Z3158,Z3158⟩⟩,⟨⟨Z927,Z4334,(R Z7449 u92 92),Z927⟩,⟨Z1837,(R Z5152 u78 78),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z5732,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3359,(R Z6556 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3654,Z6869,(R (R Z162 u8 8) u12 12)⟩,⟨(R u87 Z1185 87),Z4678,(R Z7841 u64 64),(R u87 Z1185 87)⟩,⟨Z2041,Z5278,Z2041,Z2041⟩,⟨Z2772,Z5859,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z332 87),Z3875,(R Z7184 u16 16),(R u87 Z332 87)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),(R Z4804 u8 8),(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R Z2204 u108 108),Z5402,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u113 Z2928 113),(R Z6194 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4189,(R (R Z7354 u16 16) u92 92),(R (R Z692 u16 16) u30 30)⟩,⟨(R u87 Z1612 87),(R Z5067 u78 78),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5606,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u94 Z3204 94),Z6382,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u91 Z982 91),Z4450,(R Z7488 u64 64),(R u91 Z982 91)⟩,⟨Z1873,(R Z5171 u78 78),Z1873,Z1873⟩,⟨Z2575,Z5757,Z2575,Z2575⟩,⟨Z3458,Z6620,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3522,Z6678,(R u65 Z24 65)⟩,⟨Z1025,Z4546,(R Z7629 u64 64),Z1025⟩,⟨Z1943,Z5200,Z1943,Z1943⟩,⟨Z2661,Z5784,Z2661,Z2661⟩⟩,⟨⟨(R u1 Z200 1),Z3733,(R Z6928 u16 16),(R u1 Z200 1)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z4729,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2078,Z5303,Z2078,Z2078⟩,⟨(R Z2809 u23 23),Z6008,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z397,(R Z4012 u8 8),Z7246,Z397⟩,⟨(R u94 Z1495 94),(R Z4854 u8 8),(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2247 43),Z5456,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z2988 124),(R (R Z6254 u16 16) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z811,Z4236,(R Z7393 u16 16),Z811⟩,⟨Z1742,(R Z5093 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2491 49),Z5634,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u124 Z3295 124),Z6438,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3566,Z6716,(R u1 Z41 1)⟩,⟨Z1077,Z4576,(R Z7731 u64 64),Z1077⟩,⟨Z1975,Z5221,Z1975,Z1975⟩,⟨(R u49 Z2694 49),Z5813,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z256,Z3793,Z6967,Z256⟩,⟨(R u91 Z1293 91),(R (R Z4766 u8 8) u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2094,Z5326,Z2094,Z2094⟩,⟨Z2834,Z6080,Z2834,Z2834⟩⟩,⟨⟨Z478,(R Z4044 u8 8),(R Z7294 u16 16),Z478⟩,⟨(R u94 Z1558 94),(R Z4872 u8 8),(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u109 Z2321 109),Z5476,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 Z3115 45),Z6298,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z883,Z4296,(R Z7434 u92 92),Z883⟩,⟨Z1780,(R Z5126 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z5713,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3314,Z6528,Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z88,Z3615,Z6787,Z88⟩,⟨Z1114,Z4632,(R (R Z7765 u64 64) u92 92),Z1114⟩,⟨Z1994,Z5264,Z1994,Z1994⟩,⟨Z2750,Z5838,Z2750,Z2750⟩⟩,⟨⟨(R Z295 u78 78),Z3842,(R Z7033 u64 64),(R Z295 u78 78)⟩,⟨(R u94 Z1338 94),(R Z4786 u8 8),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2155,Z5376,Z2155,Z2155⟩,⟨Z2874,Z6140,Z2874,Z2874⟩⟩,⟨⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z4160 u78 78),(R Z7325 u16 16),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨(R u87 Z1600 87),(R Z4897 u8 8),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2337 45),Z5501,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z6336,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z933,Z4350,Z7461,Z933⟩,⟨Z1853,(R Z5157 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2532 49),Z5741,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3384,(R Z6564 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3671,(R Z6873 u64 64),(R (R Z167 u8 8) u12 12)⟩,⟨(R u87 Z1189 87),Z4689,(R Z7851 u64 64),(R u87 Z1189 87)⟩,⟨Z2047,Z5283,Z2047,Z2047⟩,⟨Z2776,Z5868,Z2776,Z2776⟩⟩,⟨⟨(R u87 Z336 87),Z3879,Z7191,(R u87 Z336 87)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),(R Z4809 u8 8),(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u43 Z2212 43),Z5407,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2952,Z6208,Z2952,Z2952⟩⟩,⟨⟨(R Z696 u30 30),Z4194,(R (R Z7358 u16 16) u92 92),(R Z696 u30 30)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5072 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5610,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3232 u64 64),Z6390,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z993,Z4466,(R Z7578 u92 92),Z993⟩,⟨Z1882,(R Z5177 u78 78),Z1882,Z1882⟩,⟨(R u113 Z2602 113),Z5762,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3465,Z6632,Z3465,Z3465⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40130 ok40130)
