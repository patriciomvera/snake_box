import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s26817 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440955) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 139654889193596) (lf 12282355879) (lf 12282355879)) (node (lf 128106595147973) (lf 936826793187737614) (lf 128106595147973) (lf 128106595147973)) (lf 16712016073)) (node (node (lf 9731907717) (lf 3506553) (lf 9731907717) (lf 9731907717)) (node (lf 61026049777679) (lf 1004417075643023374) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125265038) (lf 801730897383931940) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17248936173)) (node (node (lf 7600770206283894702214) (lf 116557896908816) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1098977826827436180) (lf 130856849883184) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1826967) (lf 855787287454646320) (lf 1826967) (lf 1826967)) (lf 17114783987)) (node (node (lf 12282175639) (lf 98967723868206) (lf 12282175639) (lf 12282175639)) (node (lf 69823216607263) (lf 738665108900970504) (lf 69823216607263) (lf 69823216607263)) (node (lf 843877) (lf 1153025970828460092) (lf 843877) (lf 843877)) (lf 141304358953199))) (node (node (node (lf 1089541) (lf 3457357) (lf 1089541) (lf 1089541)) (node (lf 15570616456) (lf 927851480844189768) (lf 15570616456) (lf 15570616456)) (node (lf 1663051) (lf 1153024868229808142) (lf 1663051) (lf 1663051)) (lf 15772246187)) (node (node (lf 10403029131) (lf 9663963152) (lf 10403029131) (lf 10403029131)) (node (lf 3288719377) (lf 140751649538068) (lf 3288719377) (lf 3288719377)) (node (lf 14027448521) (lf 7674701308757696561188) (lf 14027448521) (lf 14027448521)) (lf 16846332147)) (node (node (lf 1140957193) (lf 98966247473176) (lf 1140957193) (lf 1140957193)) (node (lf 1107986125593821334) (lf 134154579509304) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885013) (lf 1099008059235991600) (lf 16711885013) (lf 16711885013)) (lf 141303956283625)) (node (node (lf 118757524684948) (lf 12080382004) (lf 118757524684948) (lf 118757524684948)) (node (lf 516145) (lf 7010609499510527197192) (lf 516145) (lf 516145)) (node (lf 1876069) (lf 1153049061109858372) (lf 1876069) (lf 1876069)) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 1062972116733624328) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082885) (lf 801722101290909716) (lf 114912724082885) (lf 114912724082885)) (lf 15906676909)) (node (node (lf 112711552835723) (lf 1597498) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538930286643) (lf 1004396186532397094) (lf 33538930286643) (lf 33538930286643)) (node (lf 102762089264516544363790356) (lf 7674692302657953431590) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028083)) (node (node (lf 936828446616682632) (lf 9150404799263056248856) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94905178124558541550665770) (lf 1062972120357503038) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810635) (lf 1153049059901898802) (lf 1810635) (lf 1810635)) (lf 16980599019)) (node (node (lf 999886538786652302) (lf 14227767354) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 97926681115943859833552900) (lf 6936723446222775697420) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443547845) (lf 3490079))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (node (lf 26941189349391) (lf 1004410478438940684) (lf 26941189349391) (lf 26941189349391)) (node (lf 8707854109071898083468) (lf 1153029266679037972) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13503584176538449985582)) (node (node (lf 87420906365067) (lf 927851487487967304) (lf 87420906365067) (lf 87420906365067)) (node (lf 33538661720085) (lf 1004410480452206634) (lf 33538661720085) (lf 33538661720085)) (node (lf 680007) (lf 7674692304856976687146) (lf 680007) (lf 680007)) (lf 9298276040563618513108)) (node (node (lf 99516071190661) (lf 10603986974) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228341791) (lf 5239505895649074839560) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 1071964470836232248) (lf 6241820749) (lf 6241820749)) (lf 141304224522429)) (node (node (lf 1315079680977813508) (lf 138552156323916) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13893181639) (lf 1062926485121597452) (lf 13893181639) (lf 13893181639)) (lf 16577781927) (lf 3326251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503646887) (lf 9371729702649489375262) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 846754799298215950) (lf 128107132035269) (lf 128107132035269)) (lf 1925227)) (node (node (lf 10268844169) (lf 3391869) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971431) (lf 950349691261059092) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750412365) (lf 1153019372147982372) (lf 53331750412365) (lf 53331750412365)) (lf 17248936145)) (node (node (lf 7600842271574514024582) (lf 139647641436176) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 34638441930791) (lf 950367285460631602) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002143725928598) (lf 1062952873400696880) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 16577781943)) (node (node (lf 12282224791) (lf 112161863598126) (lf 12282224791) (lf 12282224791)) (node (lf 140200551768223) (lf 882780298319101960) (lf 140200551768223) (lf 140200551768223)) (node (lf 106994141370981130044981282) (lf 1153029269363392572) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 140204578824383))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380318601250) (lf 1004380791356112904) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15772262603) (lf 6936714443421567451156) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604)) (node (node (lf 11476787339) (lf 878297595049787416) (lf 11476787339) (lf 11476787339)) (node (lf 32439284424723) (lf 950357388916310052) (lf 32439284424723) (lf 32439284424723)) (node (lf 114912724066449) (lf 1153035864822644772) (lf 114912724066449) (lf 114912724066449)) (lf 16846315699)) (node (node (lf 5435957261) (lf 112160387203096) (lf 5435957261) (lf 5435957261)) (node (lf 66524279136309) (lf 1004407183125233724) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711884953) (lf 855781789896474674) (lf 16711884953) (lf 16711884953)) (lf 1153058410315284696)) (node (node (lf 1269787) (lf 12214288438) (lf 1269787) (lf 1269787)) (node (lf 466993) (lf 1153024867827154952) (lf 466993) (lf 466993)) (lf 7852630117) (lf 3211529))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125901) (lf 950340894631034892) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323589) (lf 9002812830075578630164) (lf 130306155323589) (lf 130306155323589)) (lf 139104127590605)) (node (node (lf 112711552835717) (lf 13825065027) (lf 112711552835717) (lf 112711552835717)) (node (lf 33538661834789) (lf 1004407181648838694) (lf 33538661834789) (lf 33538661834789)) (node (lf 134704738771093) (lf 1153029267886997542) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576181)) (node (node (lf 10134659219) (lf 954846690329395224) (lf 10134659219) (lf 10134659219)) (node (lf 4094124085) (lf 1062972120760156228) (lf 4094124085) (lf 4094124085)) (node (lf 2056415) (lf 882808885621522488) (lf 2056415) (lf 2056415)) (lf 2072701)) (node (node (lf 8191210140077751713934) (lf 17046683706) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377215173) (lf 846753699786522636) (lf 125908377215173) (lf 125908377215173)) (lf 1892455) (lf 3260709))) (node (node (node (lf 9739988966106397196292) (lf 3309933) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 61026184060967) (lf 1098994316951322636) (lf 61026184060967) (lf 61026184060967)) (node (lf 100949364644900102929465414) (lf 1153051256911921172) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16040943791)) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (node (lf 93089501971846011145191444) (lf 1071979318270083114) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 974871) (lf 97860293378096) (lf 974871) (lf 974871)) (lf 9298262528114529304756)) (node (node (lf 810731505810817156) (lf 11678351406) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 8523341879) (lf 7010393326728413020168) (lf 8523341879) (lf 8523341879)) (node (lf 16980353237) (lf 140751447654456) (lf 16980353237) (lf 16980353237)) (lf 9445872513900345131196)) (node (node (lf 12148121765) (lf 136353267253326) (lf 12148121765) (lf 12148121765)) (node (lf 13893165191) (lf 7674692288364302270476) (lf 13893165191) (lf 13893165191)) (lf 1621361843598311524) (lf 3326257)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652230) (lf 9150512888952648220702) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 128106595131529) (lf 1098956382189060110) (lf 128106595131529) (lf 128106595131529)) (lf 16040960235)) (node (node (lf 7379382255801213173892) (lf 3359103) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 105015105872015) (lf 116008409301012) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750412305) (lf 1071946878650089508) (lf 53331750412305) (lf 53331750412305)) (lf 17248886993)) (node (node (lf 26939175854093) (lf 783705503892357136) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407757334) (lf 1098994319501459506) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973385241) (lf 936856480001851440) (lf 5973385241) (lf 5973385241)) (lf 13872496543863466164312)) (node (node (lf 3825410069) (lf 138550143057966) (lf 3825410069) (lf 3825410069)) (node (lf 139650795946142) (lf 140746615554056) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876163) (lf 8781695117560772362300) (lf 1876163) (lf 1876163)) (lf 9445881521099197104318))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 129204361732267) (lf 1004396184519131144) (lf 129204361732267) (lf 129204361732267)) (node (lf 8634004080183119200394) (lf 1153011674492731412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13429788191944845590604)) (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 133602945179827) (lf 950362886474530852) (lf 133602945179827) (lf 133602945179827)) (node (lf 696403) (lf 765703199339659302) (lf 696403) (lf 696403)) (lf 68727329415221)) (node (node (lf 44533509398537) (lf 136349643374616) (lf 44533509398537) (lf 44533509398537)) (node (lf 3825639449) (lf 1004417078730031164) (lf 3825639449) (lf 3825639449)) (node (lf 761883) (lf 1098976173398360114) (lf 761883) (lf 761883)) (lf 2056315)) (node (node (lf 10671579283) (lf 116560447045686) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 7010402336126691033100) (lf 1614019) (lf 1614019)) (lf 6778560549) (lf 3195149))) (node (node (node (lf 2617368583) (lf 3539297) (lf 2617368583) (lf 2617368583)) (node (lf 846771849111306380) (lf 1004396184787566604) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306960629957) (lf 936830091722686484) (lf 130306960629957) (lf 130306960629957)) (lf 1957999)) (node (node (lf 918828891447050372) (lf 786499) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64324987412517) (lf 1062972118746890278) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 801734195918815274) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104933028021)) (node (node (lf 12013756563) (lf 95668115193886) (lf 12013756563) (lf 12013756563)) (node (lf 1423205656064114740) (lf 1044957723055947856) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 2056395) (lf 1071960072789655608) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 204817) (lf 13422559304) (lf 204817) (lf 204817)) (node (lf 125907840311429) (lf 1062926485121531916) (lf 125907840311429) (lf 125907840311429)) (lf 7449927719) (lf 3211559))) (node (node (node (lf 9740205143287027277828) (lf 3285391) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 34637770743847) (lf 1004392886386851854) (lf 34637770743847) (lf 34637770743847)) (node (lf 100949364644899552838074382) (lf 9002776810074652622884) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718415)) (node (node (lf 113811198713999) (lf 11543904272) (lf 113811198713999) (lf 113811198713999)) (node (lf 99517816152213) (lf 103359663538224) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777863) (lf 103358120001584) (lf 1777863) (lf 1777863)) (lf 8121147447)) (node (node (lf 954862087049461892) (lf 13423181896) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638576148527) (lf 6051171642093026263048) (lf 34638576148527) (lf 34638576148527)) (node (lf 794719) (lf 140753326932024) (lf 794719) (lf 794719)) (lf 9445872510601273245884)) (node (node (lf 99517413499013) (lf 136353669906516) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 738668407435853838) (lf 57729796874309) (lf 57729796874309)) (lf 1908967) (lf 3391797)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 15637717129) (lf 9150512897748741242926) (lf 15637717129) (lf 15637717129)) (node (lf 8560226109437932765320) (lf 7674692289463813898254) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16846282987)) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664260774) (lf 1044957719029415956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 53331750363153) (lf 7674692301558441803812) (lf 53331750363153) (lf 53331750363153)) (lf 140753462165712)) (node (node (lf 44531361898505) (lf 9150512881256066826256) (lf 44531361898505) (lf 44531361898505)) (node (lf 135801968418983) (lf 122608163455032) (lf 135801968418983) (lf 135801968418983)) (node (lf 8120901705) (lf 1062963868517138480) (lf 8120901705) (lf 8120901705)) (lf 13872496543862660726840)) (node (node (lf 84122774184073) (lf 109963242962996) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228358193) (lf 855758700152291336) (lf 4228358193) (lf 4228358193)) (node (lf 1990891) (lf 1153029269497610302) (lf 1990891) (lf 1990891)) (lf 17249067261))) (node (node (node (lf 11074084997) (lf 3424599) (lf 11074084997) (lf 11074084997)) (node (lf 1053937981860438154) (lf 1004406080123928584) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 59928551661581) (lf 1153014973027663892) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757)) (node (node (lf 1207006482449645572) (lf 1597612) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1089971177462849682) (lf 1098994318561935396) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728659) (lf 846767993437749286) (lf 1728659) (lf 1728659)) (lf 66528306045013)) (node (node (lf 114908697059465) (lf 6715425574329711493144) (lf 114908697059465) (lf 114908697059465)) (node (lf 34638710399019) (lf 1098994320172548156) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 9002857882564526833714) (lf 1007643) (lf 1007643)) (lf 8523833451)) (node (node (lf 4228112399) (lf 139650191573046) (lf 4228112399) (lf 4228112399)) (node (lf 46734412161093) (lf 9002677717688710758412) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3162383))) (node (node (node (lf 13355786375) (lf 3178857) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 846753701330124812) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8117504253868195217548) (lf 140747420925972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826438291503)) (node (node (lf 43432789811215) (lf 17047249022) (lf 43432789811215) (lf 43432789811215)) (node (lf 64325524332597) (lf 116009885696042) (lf 64325524332597) (lf 64325524332597)) (node (lf 9003002017000365523092) (lf 1062942977796014122) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 139104664461525)) (node (node (lf 10182981059645284720644) (lf 109961766567966) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 16912982188) (lf 1099005867393450088) (lf 16912982188) (lf 16912982188)) (node (lf 1810525) (lf 1071961172301299768) (lf 1810525) (lf 1810525)) (lf 139105067245757)) (node (node (lf 319523) (lf 113263388508236) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 9002812825677532119052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15638257831) (lf 3162411))) (node (node (node (lf 10268778631) (lf 3375481) (lf 10268778631) (lf 10268778631)) (node (lf 61027123585067) (lf 122605076414478) (lf 61027123585067) (lf 61027123585067)) (node (lf 131405532684431) (lf 846766893926055972) (lf 131405532684431) (lf 131405532684431)) (lf 140203773452463)) (node (node (lf 113810124955783) (lf 9664151568) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460757) (lf 122608700391472) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023635) (lf 127550328602672) (lf 2023635) (lf 2023635)) (lf 16712130803)) (node (node (lf 3691241495) (lf 1409120) (lf 3691241495) (lf 3691241495)) (node (lf 69823216705583) (lf 9002650693891923230728) (lf 69823216705583) (lf 69823216705583)) (node (lf 1827023) (lf 7674701321951836094524) (lf 1827023) (lf 1827023)) (lf 14093884496544365527102)) (node (node (lf 10846928735012479320070) (lf 16912449632) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99135754527527676485877828) (lf 6936741461720796839950) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16712016101) (lf 3506487))))) (node (node (node (node (node (lf 90117) (lf 3522875) (lf 90117) (lf 90117)) (node (lf 11745419399) (lf 6715398556030482104350) (lf 11745419399) (lf 11745419399)) (node (lf 110514274869385) (lf 1098956382188994574) (lf 110514274869385) (lf 110514274869385)) (lf 2040041)) (node (node (lf 110510650499205) (lf 3187075) (lf 110510650499205) (lf 110510650499205)) (node (lf 61027123585039) (lf 1044957718626762766) (lf 61027123585039) (lf 61027123585039)) (node (lf 8781650092016033906830) (lf 6936777502612443775012) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16040960209)) (node (node (lf 7600842263877932630150) (lf 9664462864) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9002857884217955877012) (lf 116010422566962) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2023623) (lf 882808885621522480) (lf 2023623) (lf 2023623)) (lf 16577880247)) (node (node (lf 10671546515) (lf 100067235512366) (lf 10671546515) (lf 10671546515)) (node (lf 105015642808479) (lf 74770549178376) (lf 105015642808479) (lf 105015642808479)) (node (lf 876645) (lf 7674728343549600366652) (lf 876645) (lf 876645)) (lf 141304358953151))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 15570600072) (lf 927853679867445324) (lf 15570600072) (lf 15570600072)) (node (lf 5302231115) (lf 7674701296663068655630) (lf 5302231115) (lf 5302231115)) (lf 9224444023324234301610)) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 167129056133136) (lf 1004393987374891044) (lf 167129056133136) (lf 167129056133136)) (node (lf 114912858284177) (lf 9002866882067200196644) (lf 114912858284177) (lf 114912858284177)) (lf 16443662515)) (node (node (lf 26939175837705) (lf 100065759117336) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107989974220062870) (lf 134155384815672) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 140753326932016) (lf 14564368537) (lf 14564368537)) (lf 141303956283609)) (node (node (lf 972861642219094152) (lf 136351522422836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094107697) (lf 7231970428395444469768) (lf 4094107697) (lf 4094107697)) (node (lf 7315726437) (lf 1153049061915164752) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 1071979315988381704) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912724082829) (lf 6936777493816350752788) (lf 114912724082829) (lf 114912724082829)) (lf 16980484301)) (node (node (lf 95117487743109) (lf 13423370312) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 122606686961702) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 8560136018197622521894) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320661)) (node (node (lf 114358941237388) (lf 7527172385566955733016) (lf 114358941237388) (lf 114358941237388)) (node (lf 94905178124558541550665754) (lf 1071979319612260414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 9003074055346641010738) (lf 2056413) (lf 2056413)) (lf 17114816755)) (node (node (lf 999903581552459926) (lf 786490) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111747322053) (lf 1153012773467504652) (lf 117111747322053) (lf 117111747322053)) (lf 16443547813) (lf 3178789))) (node (node (node (lf 13356032135) (lf 3178861) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060971) (lf 1004417075508805644) (lf 61026184060971) (lf 61026184060971)) (node (lf 1695823) (lf 9002947938064399990804) (lf 1695823) (lf 1695823)) (lf 13503584176538181550126)) (node (node (lf 96216999387275) (lf 1135017070347386952) (lf 96216999387275) (lf 96216999387275)) (node (lf 64325524299813) (lf 1004417077522071594) (lf 64325524299813) (lf 64325524299813)) (node (lf 974931) (lf 8560136020396645777450) (lf 974931) (lf 974931)) (lf 9298276040563618513076)) (node (node (lf 117108257235077) (lf 136350046027806) (lf 117108257235077) (lf 117108257235077)) (node (lf 8523341883) (lf 630578717843881992) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 1098986069003108408) (lf 8389369941) (lf 8389369941)) (lf 139104664527037)) (node (node (lf 1315106070263537698) (lf 139651667968076) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 15503794375) (lf 1098955282677432332) (lf 15503794375) (lf 15503794375)) (lf 15503777959) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 15503515783) (lf 819741997492781086) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 855761998687174670) (lf 114912455598217) (lf 114912455598217)) (lf 7449976939)) (node (node (lf 110511187435657) (lf 3416479) (lf 110511187435657) (lf 110511187435657)) (node (lf 105015105904783) (lf 1004396185324437524) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523155985) (lf 846766893926121508) (lf 44535523155985) (lf 44535523155985)) (lf 17248919785)) (node (node (lf 1187857) (lf 711647912404434960) (lf 1187857) (lf 1187857)) (node (lf 93694038668630720082395158) (lf 1004410480989077554) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510288981) (lf 1071960072789655600) (lf 6510288981) (lf 6510288981)) (lf 9372063017957968363702)) (node (node (lf 12282159239) (lf 113261375242286) (lf 12282159239) (lf 12282159239)) (node (lf 105015575691422) (lf 936823494652854280) (lf 105015575691422) (lf 105015575691422)) (node (lf 1892581) (lf 8560226102284798001212) (lf 1892581) (lf 1892581)) (lf 140204310388927))) (node (node (node (lf 2483134469) (lf 3490127) (lf 2483134469) (lf 2483134469)) (node (lf 10994736874783047434250) (lf 1004384089891045384) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13758980235) (lf 7010501419716539875348) (lf 13758980235) (lf 13758980235)) (lf 1639378441399517284)) (node (node (lf 13624270987) (lf 878301993096364056) (lf 13624270987) (lf 13624270987)) (node (lf 92487031301390908245950482) (lf 1004400584444756004) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027432081) (lf 1153049058962374692) (lf 14027432081) (lf 14027432081)) (lf 9224480056519836713138)) (node (node (lf 44533509398541) (lf 113259898847256) (lf 44533509398541) (lf 44533509398541)) (node (lf 3825655833) (lf 950367286131720252) (lf 3825655833) (lf 3825655833)) (node (lf 1117012018828214424) (lf 936846584397103154) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 1121531563521933528)) (node (node (lf 3959676955) (lf 109963377180726) (lf 3959676955) (lf 3959676955)) (node (lf 1441185969646010416) (lf 639588116121894924) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 7315693637) (lf 3227913))) (node (node (node (lf 1105927) (lf 3473761) (lf 1105927) (lf 1105927)) (node (lf 103915460010125) (lf 1004384090159480844) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724033677) (lf 1153019371074240532) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590573)) (node (node (lf 774698310208405636) (lf 13826023502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 33538661834773) (lf 1004410480183771174) (lf 33538661834773) (lf 33538661834773)) (node (lf 134705007206597) (lf 1153035864956862502) (lf 134705007206597) (lf 134705007206597)) (lf 134706483601589)) (node (node (lf 10403094675) (lf 9150539907251877609496) (lf 10403094675) (lf 10403094675)) (node (lf 8389107771) (lf 1071979320014913604) (lf 8389107771) (lf 8389107771)) (node (lf 1728715) (lf 936852081955274808) (lf 1728715) (lf 1728715)) (lf 68727329366077)) (node (node (lf 253977) (lf 112163608428616) (lf 253977) (lf 253977)) (node (lf 117111478853765) (lf 855760899175481356) (lf 117111478853765) (lf 117111478853765)) (lf 7449944167) (lf 3309861))) (node (node (node (lf 9740205138888510980100) (lf 3342701) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 34637904994319) (lf 1099000914021089292) (lf 34637904994319) (lf 34637904994319)) (node (lf 100948774286038799349235726) (lf 1153055654958497812) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718439)) (node (node (lf 113809185431687) (lf 5829855753602429288464) (lf 113809185431687) (lf 113809185431687)) (node (lf 93091568025198314593222676) (lf 1099000916034355242) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 103367511432038938879508502) (lf 846774590507466800) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9298276040562678857908)) (node (node (lf 954846693886673028) (lf 12081004596) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4228243487) (lf 8559919828922833928200) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 140753058463800) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345000124)) (node (node (lf 11611185285) (lf 138552290541646) (lf 11611185285) (lf 11611185285)) (node (lf 15503777927) (lf 1153024868095590412) (lf 15503777927) (lf 15503777927)) (lf 1621353597059760200) (lf 3227955)))) (node (node (node (node (lf 1138823) (lf 3227973) (lf 1138823) (lf 1138823)) (node (lf 11208532105) (lf 819750793585803310) (lf 11208532105) (lf 11208532105)) (node (lf 128107132035209) (lf 140747018272782) (lf 128107132035209) (lf 128107132035209)) (lf 16846266603)) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 950362885400789012) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750395977) (lf 1098968476816965668) (lf 53331750395977) (lf 53331750395977)) (lf 140753462198504)) (node (node (lf 44531361898509) (lf 7600842263873569800208) (lf 44531361898509) (lf 44531361898509)) (node (lf 105015642841255) (lf 1099000916571226162) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288969) (lf 1044942872669356080) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466164280)) (node (node (lf 31337759285257) (lf 139649654702126) (lf 31337759285257) (lf 31337759285257)) (node (lf 1144019320927797406) (lf 6936777487219280986120) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925351) (lf 1153049060572987452) (lf 1925351) (lf 1925351)) (lf 9445881518900173848766))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 129204227498123) (lf 122604673695752) (lf 129204227498123) (lf 129204227498123)) (node (lf 1679437) (lf 6567806583544469602324) (lf 1679437) (lf 1679437)) (lf 1639378441399468108)) (node (node (lf 1206973497100812292) (lf 1135014318682636312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133602945163411) (lf 1004406082002976804) (lf 133602945163411) (lf 133602945163411)) (node (lf 1745107) (lf 6936741474914936373286) (lf 1745107) (lf 1745107)) (lf 68727597867109)) (node (node (lf 5436219409) (lf 138548666662936) (lf 5436219409) (lf 5436219409)) (node (lf 8120639541) (lf 1044957721713770556) (lf 8120639541) (lf 8120639541)) (node (lf 679963) (lf 140749434191922) (lf 679963) (lf 679963)) (lf 8523849851)) (node (node (lf 10671579275) (lf 12214599734) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 7674485122781442850828) (lf 1630403) (lf 1630403)) (lf 15906709733) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3162467) (lf 9597689991) (lf 9597689991)) (node (lf 1062952877763674276) (lf 76971384373260) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 121509793800333) (lf 1062930883168108564) (lf 121509793800333) (lf 121509793800333)) (lf 69826438324303)) (node (node (lf 918828891648401540) (lf 1597536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987412501) (lf 1071979318001647654) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 9002812842170206535722) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641205973)) (node (node (lf 7748434236364146507923) (lf 98966650126366) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139100905971885) (lf 1071979320820219984) (lf 139100905971885) (lf 139100905971885)) (node (lf 1663131) (lf 1098981670956531768) (lf 1663131) (lf 1663131)) (lf 14020088509751603462204)) (node (node (lf 794649) (lf 136352864600136) (lf 794649) (lf 794649)) (node (lf 8412670172896167502018) (lf 1098955282677366796) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16040927463) (lf 3227943))) (node (node (node (lf 84122371432583) (lf 3342703) (lf 84122371432583) (lf 84122371432583)) (node (lf 25841409253391) (lf 1004393985898496014) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912858300559) (lf 1153014974101405732) (lf 114912858300559) (lf 114912858300559)) (lf 17114718383)) (node (node (lf 96217938911371) (lf 95667175669776) (lf 96217938911371) (lf 96217938911371)) (node (lf 134702322573477) (lf 122608163455024) (lf 134702322573477) (lf 134702322573477)) (node (lf 2023641) (lf 104457765847088) (lf 2023641) (lf 2023641)) (lf 8523800691)) (node (node (lf 954862087250813060) (lf 13691617356) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638576148511) (lf 639585917098639368) (lf 34638576148511) (lf 34638576148511)) (node (lf 778319) (lf 1099009158747635768) (lf 778319) (lf 778319)) (lf 2089087)) (node (node (lf 125906229502117) (lf 138552693194836) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 6936714440123032567822) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 3359031)))) (node (node (node (node (lf 1597579) (lf 3457353) (lf 1597579) (lf 1597579)) (node (lf 11141415048) (lf 819754092120686644) (lf 11141415048) (lf 11141415048)) (node (lf 8560262138234951729288) (lf 8560136005003482988558) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040943819)) (node (node (lf 2885902347) (lf 3506559) (lf 2885902347) (lf 2885902347)) (node (lf 1071952929991475342) (lf 1062965520469164052) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912858317001) (lf 8781496945983028166692) (lf 114912858317001) (lf 114912858317001)) (lf 140753327947984)) (node (node (lf 3288473615) (lf 86871619387416) (lf 3288473615) (lf 3288473615)) (node (lf 855784546461073558) (lf 122608297689144) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973286937) (lf 1071971067906097200) (lf 5973286937) (lf 5973286937)) (lf 13872496542763149099064)) (node (node (lf 119307280490633) (lf 112162266251316) (lf 119307280490633) (lf 119307280490633)) (node (lf 516157) (lf 936823494652919816) (lf 516157) (lf 516157)) (node (lf 1925315) (lf 9002947961154144174142) (lf 1925315) (lf 1925315)) (lf 17249067257))) (node (node (node (lf 13221568645) (lf 3490135) (lf 13221568645) (lf 13221568645)) (node (lf 128654404575370) (lf 1004407179635572744) (lf 128654404575370) (lf 128654404575370)) (node (lf 100344827939109294114947140) (lf 801722100888240148) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639725)) (node (node (lf 1207006482650996740) (lf 13087653934) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 133052988022930) (lf 1099000915631702052) (lf 133052988022930) (lf 133052988022930)) (node (lf 1744981) (lf 1098969576328593446) (lf 1744981) (lf 1744981)) (lf 66528305913909)) (node (node (lf 114908697043081) (lf 9150395792063801491480) (lf 114908697043081) (lf 114908697043081)) (node (lf 33539064487979) (lf 1004410481794383934) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 1153024870645727282) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8523833403)) (node (node (lf 86441664369572064459407374) (lf 13422362682) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 55531042054213) (lf 6567779557548658819084) (lf 55531042054213) (lf 55531042054213)) (lf 16443613413) (lf 3293455))) (node (node (node (lf 10134610055) (lf 3211625) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 1004406080392364044) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 7010609506107596963860) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 69826438094895)) (node (node (lf 43433863553039) (lf 1135014320695902262) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638464533) (lf 122606955462698) (lf 31339638464533) (lf 31339638464533)) (node (lf 729159) (lf 1098971775351849002) (lf 729159) (lf 729159)) (lf 139104664461493)) (node (node (lf 99516071190675) (lf 112160789856286) (lf 99516071190675) (lf 99516071190675)) (node (lf 1564735) (lf 1071986468652433516) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 1098982770468175928) (lf 6510321749) (lf 6510321749)) (lf 141304224719085)) (node (node (lf 352291) (lf 116561923440716) (lf 352291) (lf 352291)) (node (lf 8412670172895966150788) (lf 846753699786588172) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577847527) (lf 3195179))) (node (node (node (lf 110511187370119) (lf 3408249) (lf 110511187370119) (lf 110511187370119)) (node (lf 61026049810447) (lf 1004406080526581774) (lf 61026049810447) (lf 61026049810447)) (node (lf 8781650092566125297862) (lf 936838887815643172) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 140203773255855)) (node (node (lf 113811198697607) (lf 109960827043856) (lf 113811198697607) (lf 113811198697607)) (node (lf 846776247694688404) (lf 114354779979824) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728663) (lf 129749620293680) (lf 1728663) (lf 1728663)) (lf 17114800375)) (node (node (lf 10268893331) (lf 16644407416) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705567) (lf 1152999579059339272) (lf 69823216705567) (lf 69823216705567)) (node (lf 2089183) (lf 8560145037491505184828) (lf 2089183) (lf 2089183)) (lf 14093884494345342271550)) (node (node (lf 10847144912193109418018) (lf 17046683744) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 99135164195684672269221896) (lf 78069084061710) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1908965) (lf 3522871))))) (node (node (node (node (node (lf 155653) (lf 3326269) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 783713200473751582) (lf 15503581351) (lf 15503581351)) (node (lf 114912455614601) (lf 140747018207246) (lf 114912455614601) (lf 114912455614601)) (lf 1908937)) (node (node (lf 10268778629) (lf 3219847) (lf 10268778629) (lf 10268778629)) (node (lf 105015105904807) (lf 1062972117136277518) (lf 105015105904807) (lf 105015105904807)) (node (lf 1712209) (lf 7010564478907416199204) (lf 1712209) (lf 1712209)) (lf 17248936169)) (node (node (lf 7600842271574581174410) (lf 136349106503696) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1098981675319459988) (lf 122607492333618) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1630359) (lf 936852081955274800) (lf 1630359) (lf 1630359)) (lf 17114783975)) (node (node (lf 12282159251) (lf 11677417518) (lf 12282159251) (lf 12282159251)) (node (lf 140200551833775) (lf 846751500763267080) (lf 140200551833775) (lf 140200551833775)) (node (lf 942181) (lf 8560172059089269456956) (lf 942181) (lf 942181)) (lf 141304358887615))) (node (node (node (lf 2483101701) (lf 3408207) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 1117009263874277460) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 6567779561946705330196) (lf 5167996939) (lf 5167996939)) (lf 1941613)) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 1004396186398179364) (lf 1466419) (lf 1466419)) (node (lf 14027448465) (lf 1153029267752779812) (lf 14027448465) (lf 14027448465)) (lf 16846348531)) (node (node (lf 44531361882121) (lf 10201022488) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825655861) (lf 17181597752) (lf 3825655861) (lf 3825655861)) (node (lf 16711885001) (lf 140753863868464) (lf 16711885001) (lf 16711885001)) (lf 9445854497302812360920)) (node (node (lf 118757524684936) (lf 138550545711156) (lf 118757524684936) (lf 118757524684936)) (node (lf 499769) (lf 7674692286165279014920) (lf 499769) (lf 499769)) (lf 7047258181) (lf 3350935))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 103915460059277) (lf 1099000913752653832) (lf 103915460059277) (lf 103915460059277)) (node (lf 130305886871749) (lf 7010564470111323176980) (lf 130305886871749) (lf 130305886871749)) (lf 16980484269)) (node (node (lf 112709673787525) (lf 13691805772) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 122606687027238) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704738771141) (lf 8781496947082539794470) (lf 134704738771141) (lf 134704738771141)) (lf 136905641320629)) (node (node (lf 114358941237384) (lf 7600959361861928157208) (lf 114358941237384) (lf 114358941237384)) (node (lf 94905178124558541550600218) (lf 1004417079266902084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810587) (lf 1153055656971763762) (lf 1810587) (lf 1810587)) (lf 17114816747)) (node (node (lf 999903581552459918) (lf 16643981370) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 125907840344261) (lf 1153014972490792972) (lf 125907840344261) (lf 125907840344261)) (lf 15369543845) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3195245) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 34637904994343) (lf 1044957718492545036) (lf 34637904994343) (lf 34637904994343)) (node (lf 61028331806735) (lf 1153035863748902932) (lf 61028331806735) (lf 61028331806735)) (lf 17114718443)) (node (node (lf 113809185431691) (lf 927853686511222860) (lf 113809185431691) (lf 113809185431691)) (node (lf 64325524299797) (lf 1044957720505810986) (lf 64325524299797) (lf 64325524299797)) (node (lf 974919) (lf 8781496949281563050026) (lf 974919) (lf 974919)) (lf 9298276040563618382004)) (node (node (lf 117110136316053) (lf 138549069316126) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228309039) (lf 630578718380752904) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 140750642249784) (lf 8389369933) (lf 8389369933)) (lf 139104664395965)) (node (node (lf 1315106069256880132) (lf 116562057658446) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13490512007) (lf 140746884055052) (lf 13490512007) (lf 13490512007)) (lf 9076870068535266164902) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3506497) (lf 1138821) (lf 1138821)) (node (lf 100617059360903) (lf 9371765731446508404766) (lf 100617059360903) (lf 100617059360903)) (node (lf 128107668906181) (lf 936826793187803150) (lf 128107668906181) (lf 128107668906181)) (lf 7315742763)) (node (node (lf 13490069641) (lf 3441021) (lf 13490069641) (lf 13490069641)) (node (lf 131404458746027) (lf 122605479002132) (lf 131404458746027) (lf 131404458746027)) (node (lf 53331750412361) (lf 855774093315080228) (lf 53331750412361) (lf 53331750412361)) (lf 15906709713)) (node (node (lf 9346855575561) (lf 9150296708473952649232) (lf 9346855575561) (lf 9346855575561)) (node (lf 93696104730989123407855654) (lf 1062965522482430002) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973385289) (lf 140750105313328) (lf 5973385289) (lf 5973385289)) (lf 2039929)) (node (node (lf 1253401) (lf 11677728814) (lf 1253401) (lf 1253401)) (node (lf 139650796011694) (lf 1044909887320358920) (lf 139650796011694) (lf 139650796011694)) (node (lf 1925349) (lf 8781587031169715273788) (lf 1925349) (lf 1925349)) (lf 9445881521099734106334))) (node (node (node (lf 4630618117) (lf 3539279) (lf 4630618117) (lf 4630618117)) (node (lf 10994736881380117200906) (lf 1004392885984198664) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772278987) (lf 7674584206371291693076) (lf 15772278987) (lf 15772278987)) (lf 1639370194860933196)) (node (node (lf 11476885643) (lf 900827138058944536) (lf 11476885643) (lf 11476885643)) (node (lf 92487031319405306755432466) (lf 116009483042852) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 14027399313) (lf 1153051257985663012) (lf 14027399313) (lf 14027399313)) (lf 2007157)) (node (node (lf 3288473609) (lf 116558433779736) (lf 3288473609) (lf 3288473609)) (node (lf 8120639543) (lf 1004410481660166204) (lf 8120639543) (lf 8120639543)) (node (lf 761931) (lf 1062947375842525234) (lf 761931) (lf 761931)) (lf 1153058410315186392)) (node (node (lf 3959644179) (lf 112162400469046) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 639588116658765836) (lf 1597507) (lf 1597507)) (lf 7315693605) (lf 3293449))) (node (node (node (lf 1006706695) (lf 3490145) (lf 1006706695) (lf 1006706695)) (node (lf 130303739076749) (lf 1004392886252634124) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301325) (lf 846758097833099284) (lf 121510062301325) (lf 121510062301325)) (lf 130307497500845)) (node (node (lf 918813498284261508) (lf 14228676692) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64325524299827) (lf 1004417077253636134) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510330671253) (lf 846770192460939306) (lf 121510330671253) (lf 121510330671253)) (lf 139104933028069)) (node (node (lf 12013707411) (lf 1116976278525444120) (lf 12013707411) (lf 12013707411)) (node (lf 68723570860085) (lf 1098994320709419076) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056403) (lf 1044938474622779448) (lf 2056403) (lf 2056403)) (lf 14020088513050675216444)) (node (node (lf 253969) (lf 113263120072776) (lf 253969) (lf 253969)) (node (lf 125908377247941) (lf 936825693676109836) (lf 125908377247941) (lf 125908377247941)) (lf 7047274535) (lf 3326245))) (node (node (node (lf 9740205143286557491204) (lf 3162479) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 61027123601455) (lf 140746884276236) (lf 61027123601455) (lf 61027123601455)) (node (lf 100949364644900102929465358) (lf 6567806592340562624548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040911055)) (node (node (lf 96217938927759) (lf 684626314640162832) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915996995733) (lf 122607492284464) (lf 103915996995733) (lf 103915996995733)) (node (lf 1777875) (lf 1098976173398310960) (lf 1777875) (lf 1777875)) (lf 2023543)) (node (node (lf 954862087250813074) (lf 12215222326) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 8523341871) (lf 9002641686692668473352) (lf 8523341871) (lf 8523341871)) (node (lf 138553297895628) (lf 1071986461069115448) (lf 138553297895628) (lf 138553297895628)) (lf 9445872513899808129212)) (node (node (lf 15369347237) (lf 139651802185806) (lf 15369347237) (lf 15369347237)) (node (lf 8486430125394151096454) (lf 1153049057351761932) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712016103) (lf 3326259)))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 1204359) (lf 1204359)) (node (lf 15637733541) (lf 1144009971319914542) (lf 15637733541) (lf 15637733541)) (node (lf 8560262142083443769540) (lf 7010609502809062080526) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726091)) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 131403384938639) (lf 950367283447365652) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535388905489) (lf 140748494667812) (lf 44535388905489) (lf 44535388905489)) (lf 130857723298000)) (node (node (lf 1140973577) (lf 9150368766067990708240) (lf 1140973577) (lf 1140973577)) (node (lf 105015642841239) (lf 140752455090226) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120967257) (lf 140750642249776) (lf 8120967257) (lf 8120967257)) (lf 13872496543863466033208)) (node (node (lf 3825410057) (lf 100067638165556) (lf 3825410057) (lf 3825410057)) (node (lf 1144019320927797406) (lf 9002812823478508863496) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990887) (lf 1153052359107919932) (lf 1990887) (lf 1990887)) (lf 9408965512754617893054))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 95669055742090) (lf 846751502306869256) (lf 95669055742090) (lf 95669055742090)) (node (lf 59928820162629) (lf 765693304271880212) (lf 59928820162629) (lf 59928820162629)) (lf 16980484331)) (node (node (lf 9887797105876965343236) (lf 1144021517937393688) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 100067639189650) (lf 1004407181514620964) (lf 100067639189650) (lf 100067639189650)) (node (lf 1728707) (lf 846767993437683750) (lf 1728707) (lf 1728707)) (lf 68727597867093)) (node (node (lf 79724190736521) (lf 139648178307096) (lf 79724190736521) (lf 79724190736521)) (node (lf 66524279119897) (lf 1062972120223285308) (lf 66524279119897) (lf 66524279119897)) (node (lf 1007691) (lf 7010609522600271380530) (lf 1007691) (lf 1007691)) (lf 8389615675)) (node (node (lf 86871821664394) (lf 136351656640566) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663171) (lf 6567707499954620760076) (lf 1663171) (lf 1663171)) (lf 16443580645) (lf 3293453))) (node (node (node (lf 10134560903) (lf 3195235) (lf 10134560903) (lf 10134560903)) (node (lf 1062944631225090188) (lf 122604942131212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 1071938082557067284) (lf 130305886822541) (lf 130305886822541)) (lf 69826438324271)) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 116009885630506) (lf 33538930286629) (lf 33538930286629)) (node (lf 9003002018649834406036) (lf 846770192461004842) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 136905641205941)) (node (node (lf 1220629) (lf 100066161770526) (lf 1220629) (lf 1220629)) (node (lf 12685050028) (lf 1062977070374420584) (lf 12685050028) (lf 12685050028)) (node (lf 2056347) (lf 140750105313336) (lf 2056347) (lf 2056347)) (lf 141304224768245)) (node (node (lf 794641) (lf 138551887888456) (lf 794641) (lf 794641)) (node (lf 7822338331541218279556) (lf 140746883989516) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16577798375) (lf 3309863))) (node (node (node (lf 9731907719) (lf 3482023) (lf 9731907719) (lf 9731907719)) (node (lf 61026049810471) (lf 1004396184921784334) (lf 61026049810471) (lf 61026049810471)) (node (lf 131405666967695) (lf 801730896981262372) (lf 131405666967695) (lf 131405666967695)) (lf 16040714415)) (node (node (lf 113810124955787) (lf 98965710602256) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573461) (lf 122608297689136) (lf 134702322573461) (lf 134702322573461)) (node (lf 1777815) (lf 107756703383600) (lf 1777815) (lf 1777815)) (lf 8523800679)) (node (node (lf 1237015) (lf 13825835086) (lf 1237015) (lf 1237015)) (node (lf 69823216705591) (lf 6936615357632695353352) (lf 69823216705591) (lf 69823216705591)) (node (lf 1040479) (lf 140753461166136) (lf 1040479) (lf 1040479)) (lf 14093884496544902529118)) (node (node (lf 1026919682631049348) (lf 139652204838996) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 57729259970569) (lf 1153011674090078222) (lf 57729259970569) (lf 57729259970569)) (lf 16712016103) (lf 3408183)))) (node (node (node (node (lf 1597587) (lf 3375437) (lf 1597587) (lf 1597587)) (node (lf 15570616484) (lf 9150404814656219037748) (lf 15570616484) (lf 15570616484)) (node (lf 8560262142083443769480) (lf 8707709957593427836942) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16040943787)) (node (node (lf 5033517067) (lf 3539327) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664260750) (lf 1062972117538930708) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027448525) (lf 9002857874867945439268) (lf 14027448525) (lf 14027448525)) (lf 7852679219)) (node (node (lf 5435957263) (lf 11543969816) (lf 5435957263) (lf 5435957263)) (node (lf 1107989974220161190) (lf 129756532932664) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8120901657) (lf 140751447654448) (lf 8120901657) (lf 8120901657)) (lf 141303956300021)) (node (node (lf 84122707067016) (lf 113261777895476) (lf 84122707067016) (lf 84122707067016)) (node (lf 4228325425) (lf 1098953083654176776) (lf 4228325425) (lf 4228325425)) (node (lf 1990851) (lf 1153051259730493502) (lf 1990851) (lf 1990851)) (lf 17249050873))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 128654538793098) (lf 1004417075240370184) (lf 128654538793098) (lf 128654538793098)) (node (lf 100344237589254090412032012) (lf 81367618945044) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307900154029)) (node (node (lf 95117487743115) (lf 13087703092) (lf 95117487743115) (lf 95117487743115)) (node (lf 133053122240658) (lf 140751649669156) (lf 133053122240658) (lf 133053122240658)) (node (lf 64327135043605) (lf 140748628885542) (lf 64327135043605) (lf 64327135043605)) (lf 68727329300533)) (node (node (lf 79724123619464) (lf 819738698957897752) (lf 79724123619464) (lf 79724123619464)) (node (lf 34638576115755) (lf 1004417078864248894) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827037) (lf 7674701316454277955634) (lf 1827037) (lf 1827037)) (lf 17114833147)) (node (node (lf 105014032031887) (lf 13690830906) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 738667308461096972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906676933) (lf 3277077))) (node (node (node (lf 11208351879) (lf 3228009) (lf 11208351879) (lf 11208351879)) (node (lf 26941189349415) (lf 950363984375562252) (lf 26941189349415) (lf 26941189349415)) (node (lf 8707854109071898132620) (lf 9002857866071852417044) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13503584176538450182190)) (node (node (lf 43433863667727) (lf 1144021519950659638) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 1004406082405629994) (lf 64325255864357) (lf 64325255864357)) (node (lf 974937) (lf 140748897321002) (lf 974937) (lf 974937)) (lf 139104664330421)) (node (node (lf 117108257235091) (lf 113260301500446) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228341815) (lf 1099008065611399276) (lf 4228341815) (lf 4228341815)) (node (lf 6510321741) (lf 140750239547448) (lf 6510321741) (lf 6510321741)) (lf 141304224719037)) (node (node (lf 417827) (lf 13690994764) (lf 417827) (lf 417827)) (node (lf 1630279) (lf 855760899175546892) (lf 1630279) (lf 1630279)) (lf 16040911047) (lf 3244331))) (node (node (node (lf 13490004103) (lf 3424633) (lf 13490004103) (lf 13490004103)) (node (lf 34637770711055) (lf 1004407180038225934) (lf 34637770711055) (lf 34637770711055)) (node (lf 8191291231262545068174) (lf 1098968476816900132) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 9372022478413690945710)) (node (node (lf 113811198828687) (lf 112159850332176) (lf 113811198828687) (lf 113811198828687)) (node (lf 1098981675319574692) (lf 122609505796144) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827015) (lf 134148203675696) (lf 1827015) (lf 1827015)) (lf 16712130791)) (node (node (lf 10671562903) (lf 16912842876) (lf 10671562903) (lf 10671562903)) (node (lf 34638307647519) (lf 6936642379230459625480) (lf 34638307647519) (lf 34638307647519)) (node (lf 1826975) (lf 8781505966376422457404) (lf 1826975) (lf 1826975)) (lf 141304358985967)) (node (node (lf 10847144907794593103878) (lf 138555109113976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 846754799298150414) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16712016101) (lf 3359035))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 9150368773764572102686) (lf 12282290311) (lf 12282290311)) (node (lf 119311039013061) (lf 801718802756026382) (lf 119311039013061) (lf 119311039013061)) (lf 16712016073)) (node (node (lf 110511187370117) (lf 3375485) (lf 110511187370117) (lf 110511187370117)) (node (lf 96218744414351) (lf 1071979316391034894) (lf 96218744414351) (lf 96218744414351)) (node (lf 44535523156041) (lf 9002812838871671652388) (lf 44535523156041) (lf 44535523156041)) (lf 16040927441)) (node (node (lf 7600842271574581174406) (lf 138548129792016) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1499191) (lf 950362887414054962) (lf 1499191) (lf 1499191)) (node (lf 2023575) (lf 1044938474622779440) (lf 2023575) (lf 2023575)) (lf 17114783927)) (node (node (lf 10671546503) (lf 109962840309806) (lf 10671546503) (lf 10671546503)) (node (lf 140200551833759) (lf 855758700152225800) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 8781532987974186729532) (lf 876647) (lf 876647)) (lf 140204578889919))) (node (node (node (lf 4630585349) (lf 3440975) (lf 4630585349) (lf 4630585349)) (node (lf 10994520702000933650442) (lf 1004379691844468744) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893214411) (lf 738671706507608084) (lf 13893214411) (lf 13893214411)) (lf 68726792478797)) (node (node (lf 10403045515) (lf 13087473688) (lf 10403045515) (lf 10403045515)) (node (lf 32439284441139) (lf 122606552743972) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 9002947946860493013028) (lf 14027432137) (lf 14027432137)) (lf 16577880243)) (node (node (lf 3288473613) (lf 109961363914776) (lf 3288473613) (lf 3288473613)) (node (lf 31339772813337) (lf 17181696056) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564270233) (lf 846774590507515954) (lf 14564270233) (lf 14564270233)) (lf 1153058410315284712)) (node (node (lf 118757524668552) (lf 139650057355316) (lf 118757524668552) (lf 118757524668552)) (node (lf 499761) (lf 8560136001704948105224) (lf 499761) (lf 499761)) (lf 7047258149) (lf 3514795))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 130304812884139) (lf 1004380791624548364) (lf 130304812884139) (lf 130304812884139)) (node (lf 112713566560397) (lf 8707664924895688933396) (lf 112713566560397) (lf 112713566560397)) (lf 15906480301)) (node (node (lf 112711552868493) (lf 13825064995) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 1004406082137194534) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311307415701) (lf 1153024869840420902) (lf 119311307415701) (lf 119311307415701)) (lf 139104664576213)) (node (node (lf 114358941221000) (lf 7600977376260437671960) (lf 114358941221000) (lf 114358941221000)) (node (lf 1548349) (lf 1044957722250641476) (lf 1548349) (lf 1548349)) (node (lf 1827019) (lf 855787287454646328) (lf 1827019) (lf 1827019)) (lf 1144052860663513322)) (node (node (lf 999903581552427150) (lf 16912449594) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 112713432342661) (lf 76969572433932) (lf 112713432342661) (lf 112713432342661)) (lf 9003074085041038983332) (lf 3227941))) (node (node (node (lf 1122313) (lf 3244397) (lf 1122313) (lf 1122313)) (node (lf 26941189316623) (lf 1071979316256817164) (lf 26941189316623) (lf 26941189316623)) (node (lf 43435743043599) (lf 9003074038853966594068) (lf 43435743043599) (lf 43435743043599)) (lf 16040943823)) (node (node (lf 87420906365063) (lf 1144052856904466556) (lf 87420906365063) (lf 87420906365063)) (node (lf 64324987297813) (lf 1062972119015325738) (lf 64324987297813) (lf 64324987297813)) (node (lf 581655) (lf 1153024870108856362) (lf 581655) (lf 581655)) (lf 9150688575524852891828)) (node (node (lf 117110136283269) (lf 139648580960286) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228309023) (lf 6936606350433440595976) (lf 4228309023) (lf 4228309023)) (node (lf 14832804045) (lf 1098992666072973368) (lf 14832804045) (lf 14832804045)) (lf 9445872513900345131228)) (node (node (lf 10773348927598900822020) (lf 13825212494) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 7010609501709550452748) (lf 15503843527) (lf 15503843527)) (lf 1908841) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3522881) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 1144001175226892318) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 1071934784022183950) (lf 119310502109321) (lf 119310502109321)) (lf 7449960491)) (node (node (lf 13490135177) (lf 3506557) (lf 13490135177) (lf 13490135177)) (node (lf 131403384971407) (lf 950357387842568212) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535523123217) (lf 936838887815708708) (lf 44535523123217) (lf 44535523123217)) (lf 17248919761)) (node (node (lf 1140973581) (lf 6715398548333900709904) (lf 1140973581) (lf 1140973581)) (node (lf 93696104730989123407855638) (lf 1071979318806954034) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 1062953972912341040) (lf 8120901717) (lf 8120901717)) (lf 66528306077753)) (node (node (lf 1677893641) (lf 136351119769646) (lf 1677893641) (lf 1677893641)) (node (lf 139650796011678) (lf 1098953083654111240) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 1153035866433257532) (lf 1990885) (lf 1990885)) (lf 9445881521099733975230))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 1004393985495842824) (lf 96218878664843) (lf 96218878664843)) (node (lf 13893197963) (lf 9002749779680795328532) (lf 13893197963) (lf 13893197963)) (lf 1639378441399517260)) (node (node (lf 13624500363) (lf 918841536568459288) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 122606552809508) (lf 100617462112403) (lf 100617462112403)) (node (lf 941365585509941392) (lf 1153055656032239652) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727597867123)) (node (node (lf 5435957257) (lf 10201333784) (lf 5435957257) (lf 5435957257)) (node (lf 66524279136281) (lf 936852082156765244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1007709) (lf 1071954575231483954) (lf 1007709) (lf 1007709)) (lf 1153058410180968664)) (node (node (lf 3959644171) (lf 113261912113206) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 6936615359831718608908) (lf 565315) (lf 565315)) (lf 7852564517) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3514795) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884109) (lf 1004393985764278284) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323533) (lf 855765297222058004) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965)) (node (node (lf 918828891648401546) (lf 786467) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 29140480991253) (lf 1044957720237375526) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 140748897255466) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053)) (node (node (lf 12013723795) (lf 11544018974) (lf 12013723795) (lf 12013723795)) (node (lf 8389107765) (lf 1099000917779185732) (lf 8389107765) (lf 8389107765)) (node (lf 1728667) (lf 1062952873400696888) (lf 1728667) (lf 1728667)) (lf 14020088513050138345532)) (node (node (lf 794655) (lf 116561655005256) (lf 794655) (lf 794655)) (node (lf 117111747289221) (lf 1044912086343614476) (lf 117111747289221) (lf 117111747289221)) (lf 7449927751) (lf 3162407))) (node (node (node (lf 9740205143287027277830) (lf 3244399) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 61026184060943) (lf 140746884374540) (lf 61026184060943) (lf 61026184060943)) (node (lf 100949364644900102929432590) (lf 765702100364902436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16040911023)) (node (node (lf 113810124972175) (lf 86871082516496) (lf 113810124972175) (lf 113810124972175)) (node (lf 134702859460787) (lf 14965735472) (lf 134702859460787) (lf 134702859460787)) (node (lf 1827033) (lf 140749434142768) (lf 1827033) (lf 1827033)) (lf 8523817079)) (node (node (lf 7822230218758660702340) (lf 1409082) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8523341855) (lf 1152998479547695112) (lf 8523341855) (lf 8523341855)) (node (lf 1826911) (lf 1099008059235991608) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700)) (node (node (lf 12148056197) (lf 14227865684) (lf 12148056197) (lf 12148056197)) (node (lf 1646665) (lf 1153051256375050252) (lf 1646665) (lf 1646665)) (lf 15638257865) (lf 3375413)))) (node (node (node (node (lf 1597575) (lf 3342661) (lf 1597575) (lf 1597575)) (node (lf 15637733513) (lf 927837187193028654) (lf 15637733513) (lf 15637733513)) (node (lf 7969930299079227113608) (lf 7231970431693979353102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15906726059)) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 131404458745999) (lf 1004410478975811604) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750395921) (lf 7010609514903689986084) (lf 53331750395921) (lf 53331750395921)) (lf 140753462198480)) (node (node (lf 26939175854089) (lf 9150404794865009737744) (lf 26939175854089) (lf 26939175854089)) (node (lf 135802505322675) (lf 116011093688376) (lf 135802505322675) (lf 135802505322675)) (node (lf 6510288921) (lf 1044949469739221040) (lf 6510288921) (lf 6510288921)) (lf 113643491687329514818043960)) (node (node (lf 84628054252196339615170568) (lf 12080070708) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4228358201) (lf 846751500763332616) (lf 4228358201) (lf 4228358201)) (node (lf 1892547) (lf 1153055657642852412) (lf 1892547) (lf 1892547)) (lf 141304359002361))) (node (node (node (lf 10000343173) (lf 3359063) (lf 10000343173) (lf 10000343173)) (node (lf 128654538801323) (lf 950362884595482632) (lf 128654538801323) (lf 128654538801323)) (node (lf 59928820162573) (lf 9002776801278559600660) (lf 59928820162573) (lf 59928820162573)) (lf 15906726061)) (node (node (lf 1207006482650996746) (lf 13087522846) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 133053122248883) (lf 1071979317867429924) (lf 133053122248883) (lf 133053122248883)) (node (lf 1990867) (lf 140748628820006) (lf 1990867) (lf 1990867)) (lf 68727597867061)) (node (node (lf 114908697059469) (lf 711652310450946072) (lf 114908697059469) (lf 114908697059469)) (node (lf 8120639513) (lf 1071979319478042684) (lf 8120639513) (lf 8120639513)) (node (lf 614427) (lf 7231970451485188653106) (lf 614427) (lf 614427)) (lf 8523833459)) (node (node (lf 1302559) (lf 138550679928886) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 666609714423037964) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3326221))) (node (node (node (lf 11208302727) (lf 3342691) (lf 11208302727) (lf 11208302727)) (node (lf 1062952877763674252) (lf 950357387305697292) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 8707854109071898132676) (lf 1098959680723943444) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 69826438291535)) (node (node (lf 25840603766799) (lf 16913031292) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538930286613) (lf 122606955397162) (lf 33538930286613) (lf 33538930286613)) (node (lf 9002984002601856041108) (lf 855777391849963562) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641074869)) (node (node (lf 46732801155093) (lf 10603675678) (lf 46732801155093) (lf 46732801155093)) (node (lf 16912982196) (lf 1071984269629177960) (lf 16912982196) (lf 16912982196)) (node (lf 9224371956932425629850) (lf 1062953972912341048) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 141304224768189)) (node (node (lf 303139) (lf 139651399532616) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 801717703244398604) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257863) (lf 3326247))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 34637770743823) (lf 122605076348942) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717199) (lf 90163711967268) (lf 131405532717199) (lf 131405532717199)) (lf 140203773485231)) (node (node (lf 96217938911367) (lf 100065222246416) (lf 96217938911367) (lf 96217938911367)) (node (lf 103915996881045) (lf 116011630624816) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728711) (lf 114354578456624) (lf 1728711) (lf 1728711)) (lf 8523800631)) (node (node (lf 3691192343) (lf 14228488276) (lf 3691192343) (lf 3691192343)) (node (lf 34638576082975) (lf 7010402333927667777544) (lf 34638576082975) (lf 34638576082975)) (node (lf 778271) (lf 140753863868472) (lf 778271) (lf 778271)) (lf 14093884496544902398014)) (node (node (lf 1368103) (lf 16643981408) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 6936723447322287325198) (lf 57729796874249) (lf 57729796874249)) (lf 15638257865) (lf 3424567)))) (node (node (node (node (lf 873778601320824964) (lf 3391821) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 127554490237064) (lf 1144014369366425654) (lf 127554490237064) (lf 127554490237064)) (node (lf 8560262142083443753096) (lf 8781496933888400261134) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16846250155)) (node (node (lf 9597722763) (lf 107212584542232) (lf 9597722763) (lf 9597722763)) (node (lf 1071961176664227982) (lf 1098994317488193556) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 114912858316945) (lf 1153024869706203172) (lf 114912858316945) (lf 114912858316945)) (lf 16577896691)) (node (node (lf 44533509398543) (lf 95667712540696) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974220161174) (lf 130856849883192) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 140753058463792) (lf 14564368585) (lf 14564368585)) (lf 136905775554793)) (node (node (lf 972861642219094152) (lf 116560312827956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 516153) (lf 140746615619592) (lf 516153) (lf 516153)) (node (lf 1089999768121016514) (lf 1153052359242137662) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 141304291885304))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 1044957718224109576) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 846758097833033748) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484325)) (node (node (lf 112709673787531) (lf 13087719478) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 140752454975524) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 7010609516003201613862) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 68727329169461)) (node (node (lf 936828446616682632) (lf 819738701508034584) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 94902964506261946789871642) (lf 1044957721847988286) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810643) (lf 9002866889763781591090) (lf 1810643) (lf 1810643)) (lf 16980599027)) (node (node (lf 105014031999119) (lf 13825065018) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 9002749775282748817420) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906676901) (lf 3424537))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (node (lf 34637904994347) (lf 1004407179904008204) (lf 34637904994347) (lf 34637904994347)) (node (lf 8707854107422429315212) (lf 1153024868632461332) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13503516619794991923246)) (node (node (lf 81604190059559036492267526) (lf 918844288233209928) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864341) (lf 1004407181917274154) (lf 64325255864341) (lf 64325255864341)) (node (lf 729111) (lf 7010609518202224869418) (lf 729111) (lf 729111)) (lf 134705544077493)) (node (node (lf 117110136283283) (lf 116558836432926) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341807) (lf 1099008066416705644) (lf 4228341807) (lf 4228341807)) (node (lf 8389402717) (lf 1062957271447273528) (lf 8389402717) (lf 8389402717)) (lf 141304224653501)) (node (node (lf 1351717) (lf 136353133035596) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 936825693676175372) (lf 5302198343) (lf 5302198343)) (lf 16040911015) (lf 3309867))) (node (node (node (lf 84122371432581) (lf 3449251) (lf 84122371432581) (lf 84122371432581)) (node (lf 61027123585063) (lf 1004410478573158414) (lf 61027123585063) (lf 61027123585063)) (node (lf 8781650092566125297806) (lf 140748494602276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16040960233)) (node (node (lf 6420178585566483398790) (lf 113259361976336) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1098981675319574676) (lf 129757338239024) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2023647) (lf 17180327984) (lf 2023647) (lf 2023647)) (lf 16712130743)) (node (node (lf 10268893319) (lf 17047060606) (lf 10268893319) (lf 10268893319)) (node (lf 69823216672815) (lf 9002677715489687502856) (lf 69823216672815) (lf 69823216672815)) (node (lf 12986944728738600517712) (lf 9002866895261339729980) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 141304358985919)) (node (node (lf 10847144912192639614982) (lf 139654620758136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455614661) (lf 855761998687109134) (lf 114912455614661) (lf 114912455614661)) (lf 15638241481) (lf 3391803))))))
set_option maxRecDepth 524288 in
private def p26817 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5c784c6fb0e513c1e3fb83109d771b7475d44d5896615a426a4f05811612b40a24835909e20d2411c89310453c0e2bd8f029d6312cc7584e9f89663a7a2f1c4b30bc53c0e3cc86730f213c0644587f105d13bfe2b586430ecd3bf637e85ed0e4913461e484d09df715ec3cb86fb0f1d3ac63678eb09df31e7434b4ebb896615a475d4ef382fa15f40e081a5034203847794ef78f3a39f277ac56b0ed93bce0ad8ed695f3128457c4ef18c8615ac3b7488989663aea36fc715063b0c7444446cb9db21c5217fc16705fe1b2c36f859e82cf059c0af801e9ddf109c2ab4eed8aa6117a775c26517ed3ba6363859e863b222c43d431b8636141c18e4ee78e6a1adc772c34d0e993b8e0c08ee18a46068276fc4b10d6a130a76ec5231d453b6e0458dbe9db336ec43d4ed780fe01cc00f4ed586663b4e35d87149da31bbc7384ecf83563b361878ecb86861fd4764c88b0ffd3b1e25883b9097d1fce44987f29d8b19dc7604e1f9c3e1fca761ce7f10f120de449883709d53b0638087050b3d135629184d4901f20444074ebf913220a643a88289d7b1adc38a4a1d8de20ca450e4ebb82ca135275cc0a5003d3ade39f876a9d6b12942404eb38bf2167c31a87410ecd3ac62b484d49d5f15543b547f790fe1fda3dfc87f0f7d3ab637e86f90b3d398673088909d571d143a1859e9d5312dc3a186aa9d4f09ec6854ea581de11f2751c4b30ace1352750c4b309a93a7e1e184d09d3b12cc268484d909e213274dc14d05693a662bd83890ce61e4a735c5f91cd53a5e33b86790b3d1b5636286d50b3d3a463cd86fb0af61b04366873d1d213a5639a834b0e993a4e1538d349d231e34747c6650cd6167a746c52903410c9e193830e9d1714a47344e89836603840e047fb90221fea743c34f1cb93a162928e838c021cb2417ce6f105d3a064228e7f9126224273ec56b0c861db273dc5750dee0da43bb4e798dee0da47384e7791162222418c8310e9a21fc4464e75854e0d0a736c5291cd939ce43f88309ce315d43998e5d0eee2224737c88b112939b60be81a09cd71bec2bd85ed0b3e1d14332878c9cd306040d04e6789661b4c6e1859e9ccb1b04366859e8f83213c3e04e63909a213c4404e619126202272fc1810e0e0c7a72ec7330e99396e37d8e598dae395e29087289cab06cc0e141e5806607922f1c5670786134a2f0c5e30bc21422729c7070f1d39462cc81510575393e01e80d09c9b170426786ea9c971f144428e498fca0a8a705c1d7067a382a723ce43044508ee30b80a3049208ea721c5d91c85034e0568556819f033c00680d29c8b14a40d14e4380ba08423edc50703451f46307827b013208aa3e7c05104e6075c3e781fd0b02161c0f18e3b0f911f3e0eb87cf0fa2220c44287c30fb6078c2c187c89c83016c2844871829a0bd46f347c9813209cc11547bd8f7a21c43e44e3f8a4a181c3954e3d875e10e41e04e3b8fb21f0a40ac843102938e63e987c29c6f0f8c20e4e35829a00f40b4445388a6155a719c60d0c6138c62ea859e9c5f0f9400f422784c202641134e2d8b2616641088015057909e630782789c57004c00c82110b2a0af2714c1d70b5e0b8c0f1422783ae089a713c51f0a11389602284cf02e137160228dc49c471a8c15b472f85260842393c72709e61cba42ec87710b936b62ef805d1b5921ae2d5886a8f6322143d84e218b320ada70fc89310f138763ee87a31bb92e6e5cd83a91715386e30e86949c33187c2ab4e1790ee219a1edc3b108aa0f6a70ac451088a155a709c55108b91dc630585cb0c561624431888310a51da63b485430ee1384601481270165383e1d883da9c1b018c28448659c1a2192435c60d03b6025c21c886a9c1b22143f24de3815236ca435cde3045511e623c85088f4b1e9443547d391061f3a3d1c7a30fa5215e2c487a510ad07d62e181f49c17183411446138c2618542ab4e099bea05c2703c7cf11061f8a702c7e30545380e35186e29c031d7439086e29bff1f446fec8850fb537ee3ec87ae9bf30ec402385c507ad37de1d880470b8a0f623ecc8830fb137d60c084618a46069222dc4610a82116a6f9c42b08b937c631880b91bdf21a43dac8430f6937b63d98deb90ee204a6f4c8670f8f21dc3e34de78d460aea6f2c28f0d29378e3168de18fb2220c4314ddf8b9617a26eec1db00a209cc0fe41078b7a1d9a082c1050026041a6edc6a305e61b9a6ecc04f0b9a07f26ebc0af0aad375635185b50dc1374e27784ed014e02ac2ab4dd18152373e30b823c9b9b177c308867c901721f443f880a903721d440d4af98af236da206c40d0802142257bcaf915ee142252eca5d14be14226e5c5090aae1a942cf87450e1537266d781c91b8f06cc00f441f87c60f941084419883e13c420c4dc58762133c2e083da9b87186c30c85569b83149c0d14dbf8a4e06926dec8471b77222c417482b884610f23c3c57b0a121e1c2ab47a78f4e20aa6dcc165034536de1f084809b6b109c22b4db38c3a08f26d8c7070721069e29481a4833b069c27a819c9b5f060c0d881c89b5b0a5410846398c7219242cf463b8c76192c2cf4dab864a0d7450ec2a7061d250628184f3011e106a49dca1d12820c9449d4a1d86620cac50e40a5814202942ab427983b609e419c82289b53053415c4da783ae07926d2c03d0199) (q (ReplayFast.packedGroup 6 0x120a802c73b06f21dda11cc0a30471400e33a9001893a11fa7ffce8f0f193ff6338847a9dcb1afc7724ffb9d561e327fcc6ef0e2917fe100821c8bef17dc2ff859e9fef080c10d4ee58e6a3b9240bc8170f993fd62de83d69fe706cc07a81c09fe30fb42844fef8f4222027f6c5950dc53fae215845e9fd31a843714fe78c8618fc1eb4fcd8ad21b3c7e64fe586521c527f1c50308393f861f0847a9fbf06040d24fdd9c2e21d27edc07902fe067a7ecc08f0339391603c817f1c8918d631f86349faf108c41d47db89e61f6a7eac64309561a6a7e9c04107a93f462a9845c9f9f01042e083d89f9b14a47aa4fcb87be3ad27e4c5291f8f180c3964f758ab6142c24983b91ee93f1630187269eab1e747aa4fc381e603dc00f4fc19f421dba6dac49d1b693efe3cd86fb0e591b1637d86c49f7b02240ce4fbb8f2e1cf47dcc6fb0f193ede04481a49edf1bdc7b745fd8bfa167a7dac5c51c1d375617d8dd506093ece28381a4909720a44254fb182fa06927d7c4891d6919e637c82b68cef19e433b8e649f5b0e1c0e14fab8aa21dba21ec3b708793ea636584c29f4f01041eb4fa58a0e070a7d1c1890e0e0e1c18f4fa18aa2117a7cfc2090e1217927cec707070e1e527cdc05301213e6600a81689f2f3c942ab4f9589d21c527c9c3831e653e4621484569f1f1c0c15886aa9f1b14d43ba4f8b8b3e3e26216866708f53e1e00c81689ed716543704185830a3daa7c2c73b1f071bbc3bb44779b8611dc2184f81885611627bfc3df08d53df62f4883d10b503460468605028e051420c8041013e034243fc18b10fd36f66de84be9ef7071428385550f293de63f98a1c9ec7156c35d8f629eef11bc75f87789eeb13046dd88470ae13dce0c1801e9ee31bbc7b7c7330eed3db61c681c69ed70abc0a94f698b820f5a375c3df08dd1b96375858f0dc93d9e211846a9ecb169c6d34f638ae236f42614f618306054a7afc5df04213d0e3e38da69e7b16dc1eb4f3384020c8a797c71109ca0fe2795c6711e271cf43c64f119e861e3275ac42308d13ace178821506413a262f382229ccf3a7471ec04507ad3726077842708f936e6100831a801300243d948938dfe1caa445c3e10829221601b803b09a5220e02c850890ff061400f487d8bda3aca43bc6c31ccd1b163cd86c490eb148c74448738a523cca436c55f1e5521867888f1290ab15f46e448538a4e3cba427c2e51e7920462bc8eb483cb16c40f247c983b21f222bfc5ab1c790ab62918db883f307640fc42ab83ba0aaa115c1dd055907f60ec81fc83f707640fd41db83b608aa116c1db045908a60ed8228877b0ebc1de43bf875e0efa1e0c3af0781078e0eb81e288d715cc23544c38962130a25fc4b1097d15c62b8857e8eef15d43bb41bb8aee06ea3bcc5750ef11dd62ba877488e315cc238446f8ae611ba234c57308d111b62b9846c83cf075c0f341e183ae0782401c811100514ee427853a8f43213c3d0400990ee00223d5c8770f5520f6442883c8f8b22143e2482190ea2082275c87f09d5210e43f887c9073222c41c481f9116207a3f8c88b0fe120ee449883a8ffb224c3fe4807900e21ca420c80710c1205e40388168f77210c3dd47ad90861eb22c4c8830b1120fe441886c8f73220c3dc458990a6162241ec8550b1114ee420853a907720f429d4839907e14ea275c83909d51e8641d84ea80131e840044f5d8b9a07fe0ec81fe9c0316d47004e9f8a3e159c74f4f5b82fa070a3bdc5750ef513462b484d09e2f14a478b4f1f8a4e3c7a6dbc4a11b6d3c0e39e8f029cab15f472a47d183b61f426edc5c31bb50f4e1d883d287b30ec41ec46ab896e1aaa0a9c4b902a5136625984d889a712cc26944d78966135a218c3b508610f561d883d487af0ec41eb447d8af211f21f6c3b307d911fe2bc847e88f715e423d44818af21202241c57909051e562bd87948f1b15ec3c647918af61e427acc181034d071e2be81c6838315f40e041c38afa070a3c7c57b0f1d1e4e2bd87929df71cf477d4ea98e023aa26d7c57d1b5d3d5e0bd819e9eab1ca43938efd0df23aca735c7450e8619ac73586d50e4d3d4e0c48383039315f40e44d5f9ade12f46af4f5187c614227a7c3e1094610727a6c6010e493d2e70b801e838b15f40e24f499d861c527a3c55f0e661bbc7954f4582ee0c42268c4b30db213427a1c6d90d8e3a3a31ac6351d813d0628381a09e7f1ccc3a686010d5a1caa79ec2df05ce322a744c1a1034a057476b4e178afa3a22409ce1710253cee0458f3982fa36fa79bc835111d3cd60c081a29e671bec362c7290e5a1b147354f3181c2039c00f4f2f895a022c0cf8f2d8a0a1072795c5150dbe1d32794c1651dc53c9e2468f0c9017202c1d54e619cc20eaa792c7410e7e167a791c5450aaa1dba40cc87f10313c8631f86350b3d3c7e0be808b033d36de33a8db69e3b1cf41c48f029e371b2436d8e8e9e331c6443c8891912615d444887768fd721dc3f54e6f8e7615d41ba86f70eed1ffe73787fe9e2f1bfc3964f1582fa15f40768145038201cc03f81b11b8d3c4e2bd86710f1a1e442818707071603c475a4ea58afa0f842518ea49d77148c75d4e538afa0e1c7294f118afa19c4077878d0a063ad26dbc57d1b6d3c3e062801e9b6f03f46db44c189621302786c3df07f93ac62908eb09e17) (ReplayFast.packedGroup 6 0x16842de804108aa0f5c010860f0f861f640ed8093019a0bd608582a280432b9417a80209457169c2e5906503c51fae2e585ea8b4315e42be825b04c609a41378585958229d4208c05d013e042217ac40915c604c4151427982160332115c5790afa2b8459682630fa2076c13c8a7f0126001c59d90f1159601741488108804328c42088ae4800b16bc2d385b10b0a160c2d082bf0042000c0028025005e298413181db0fba1fac5158b2d152e2d3c17a8b0b067608aa515c45507ae28ac6e28b5921562912515ca2b08222a623f3c1d70fce1f8c3e387d903ca07840f18003004a00bc2d085830b4e16bc2d68a4d0492298413181da94c32b845458aeb08aa133c8194a4d949a2d5252dcaa5074e296a516c1e1145a078a525c25b04d209bc52784e9148d28b62d78a6b0b4e29942d88a61004a00bc5138a2d14952d7e028828121e12d262bd857d07212ade55b8b0105260a5c56187cf14ed2ade12d860f0fa2076c53b800705222ad68788ac2954b2bcc551c3a515dd2a7612d81fb03f217440288b01051e29da538caf3072e2bba526ca41153a2d7c5a48a2d899e42f23d5c1e9149a439c8748ab7156a29c4553865104b62a942bc857d053a0a6404f805d0202042c09a8a2d21960a8c00180070fce1eac557819500d129c655a8aa5154e2a8c14890eb14e12a8e55a8aa70ca2096c2bc857b0afa2a8c14d85d1013e0e3c18381fb0fa61f8c151810b0202014c0968a2c956b15ec2be8aa721ea2acc1cc8ab4a1eb0d4c2bd8abf21e7180c3cf50f18ba207f2874c1e921d22a9c2bd857d07422ad61c88ab4a1df0e4418f50ed955e0ea455350e983d243a2875c0990236432a31ec63d0b3d43a62bd857d154e43a42ff838ea1d32ad41ce8aaea1cf07a48738a4c956f2adc3428abea1cf09145598aa707462aba871c5790af6438a872c11b2191438e30e85df0cf943862bc857b0c3a174c33e50ad8dae42b286fc8410fad43760298100a1b700ac0f044e98af215f4054805d02110c3616b82db19390c2e18684e9061543660128da6a1af37a431650d58b964342869c097219543462d39065219f00ac6d350cd881637e2865c60f04c60a8c6fe81daa19301442e68e0784ce0a8c70381fc8b0316042c3862ca18f025c12e81da9883431c62082e11901431e16582c9184d431632d8778a11b0f7c246846a995300d409a908c98cb319465482db1ad1430e29085690d9e3a72860c66d07ce11ea85fc3cd08ad3e5e2b58f96a17b10442db803b07b142b629481651d4642b426b50bb8a2612342b850b98296029c00f50b78a2642d62af85708ee3168c3b850b3909611a2858c899113620a4426846909b615c2857c52300fe058c0cf4237846e08f40518258a15b1bfc0c0872b034642ae01d85b708220f5a83ec6ef20f942a62b4856b1c1d429e2de85c10ed108e630e8238a14b0c14851c14d0579041e2b486d9020e3a72811d0230e31428603c801ea13f26d44e282a71345427600c81708197029483880caa137426c84e8c8705be309284ec2dd05b6312284dcd3118820b9c6404d419a6635143878d40a13300f40b850978ad218fc36c8766a12b1e443c987051d55424e2ae8570a1231574249857081eb03e407a801ea11f0104846c09f0199422e05180cca113010c26c50878086011c2694f118eda3c443b550819d3a420475050858c761db2841c2b70d521a9c3c75081808a05a283fc4ad0c0a107283ec7151d861dd283dcf251fd141e62f0821090ab36bc83b81c910aa154c1f4847ca0ef14140c3847d20eb10bc00f5073890211fc28285530391178e28f85e28c2b18542185071807a01042694f31a0ae3cc2788c73d0c6a3c42798cf311b8f415c0e381c5030e371a6cfc65b1b3d41be7608792a0db038c074801ea0d7020403a801ea0d31cd43a65067813e040a762c78f1d8a1e42832c5eb20c721043e650618e76224282fc55108ad3f4e0a2813d089612b47e9505d87d203ac23e505b8b321b9a82cc6ef2055407e0bc8e6f0ff6407a82bc1b10306070a187c6f7061d415625681469ec306c47b04a1d83560d3439a8a1c8ea71c5418e8752a0a715ac828c64f0ed9413e2f5806b10bf1eb442f40d1895a0342826c1b10aad412e01a80cca0931224823c42308d93dce322876c9d97061c7b94a1d854e0dcc7658a1ca08b1bc437789b89fdf3fbc38c504384b2374412850418ce61a4a50ec179143940fe2188556943b0dcc50e503d8abe1b7a29dc53b111d40ee37890208dbf1adc36f50398c8a096281bc5950dcd0df61be837106fe283a0b7c00d003205ba4a4c515129140d63228252a067011470750318ef63b0c38c49498a1e14744a445d78bae17542844a258ab6130a4a5c94b0a2e28922d9c5b50b6540be37b8891912215c2816c0ef03810e562be857b072940ae2ad8fa8a053143c35d85611f51409e1dc84c09cbb3cdc72e4f498e663d243bb50258e2a408e73185708ff71fec44e50218a1e1ad42b18fa88fdf39bc73f87eea03f0dd450e501d9d8639ba36fc6df1dcd37f66fe87e4a037023c0c08dbea0331b6c3b450178f4a18b280ac6730f25404e3218db49123224442241738ad6190c22b416d82e6003c0b650118d6a1c52807c5250c021052735c6fb0f1e39ac3c9500d8bb20842805c4ab02814026054801e8b6716cc3b4500781fa))) (q (q (ReplayFast.packedGroup 6 0x2d02034c57b0afa091c093806915d20a8c12d826d07222b7a034c2a30af215ec2be825b0722373456f82651581012e15f800521b61f143f2804b00d2097c01240698162077c1128255012e436c3e287e5024e432c2bc857b16860a8c12d825d1b9a2b22025c005057e436c3e287e50af615f41c8825b004b049c1514005857e15ec2be87ab000a009417a824f048a0ce43e187d30fb2012c04d806914822b9c5a0809d07222a143e787d115a20a4c5ad409b95ae026c57a4069849e0ce43e287e50f9a1e943e187d9048a089c1c9860d03b6026404985ad054618b40858433019a002c01a806914510e4e518809d0546046c53a404b857e0e84025433983ae07940f081e3005e169c2d78a22809728cc57f8ad7013a16b43068a7703c638ec02542f5945a1f143f28a5509fa13fc2bd85010afa13bc1d08a5d0722096c15181f9839a01b60ea896080d315e42be8093000604040f0810b1c95012e13b809903b500960258a5500960afc3d5802503c21f0c3ec87d3000a15e42be824f048a2bfc56b809b15ea01a413b825b04e229dc2088ac280d318342d682bf004a07843e687a50f961eb43e187d90af2076c003862d0866382c57682ed151a2bbc0c9806d00d20fbc08583bf095e2bf204dc57b0afa2adc1c8404b857e1eac01281e10f8a1f943e187d3000a012c0fc809b044f15e42bd857d04b60e44113825f04d609942c2422b8af615f41b6836b06be283a113c25b0af215f456f826104ba29f42088ac883f313f427f857b0a0215f42778a51025a0a8c12d825f07222972025c2450096299c525809a809707e40258a650546438408b828f148d07e62bd857d04b6438c1c88a4f04ca297a002c7ab03d20afc2bc857b154a0014115802503c21f0c3e687c50fa61f6442087e503f2089c12c8a670c2e19fc53285a70096096c33e86830b9209245314227954a001411582bf0f5600940f087c30fa61f143f281e90fb207e404d85a1044d07fe02781fe84930fdc2f54227954a00141d38b3683f3075c129825104920bd411381f90cfe0ce41518117150637645394339854615e42be810b0262041414b8683167a0e6459841f98af615f459b8ad3009e07e40fe83070b0e08a419c838f1685089e2bc857d044e027c02e8109052a0a4459b83991685089e2bd857d07262cdc1138a8687271a0c151811702622a0217ac5790af62b74574867f15ca37645608dcd05260e6456f424980ce15e42be825b05ea027c084805d072609741248ae887272b4c124c67f043d08ae0028aa50f5607a415f85790afa08ac12982510492096c17a809f013a0424518805d04ba28ba17ac25b0af215ec17a8dcd072629d412e8a72872709841338ac085eb2ba41308a86849309245748b371486027454387cf15a615ec2be821716ae169c0f187c30fb2089e113833b06722c3c5a18313071d02762bc857d013909262bc857d0cfe09245728a3f05ea027454142f58cfe2ccc2bc857b0f9e2b3c6e6829305ea2cfc3f183390fb2089a124c5790af6169c0f187c30f8a1f643f28249146228e41c98a290f9e089c51783391b9a0a4c51d43938af215f41518399021628ec14b8104849315e42be86830492027604f809c8493169c0f187c50fca092217ac5790af6373414a868304932054151422b800a2a943d582bf045609245338a270cfe29942d381e30f861f4c17a804b8096293c14490e2809715e42be85cd03fa012c0288a4701520a3c08442f58af215ec2be825b1b9a293c1338a4701520bd2115c005154a1eac0f48259014608ac1c985a10fcf0e8c58f45a18146096c6d9456f8af215f417a439384b615e42be8b371472438c563826714f60bd6029810884570afc2bc857b0afa0e8411583a7166a2cdc59485ad0c3a438c33e839303c62b1c2e483070f861f4c0fd422b87420e9c59b828d1651001655287ab057e15e42be8a5b0fce0014051856f0b420bd4115810502020a2c0298a3b073228e2115c2bf0f562a9452d8005049215bc2d0822b14420e841d38a2b958e0a145944a21944228f471c8a2a947b19442bd857d03ee17440fd829f060e0e3a115c7ab154a296c15f8005049208ac1d38a209457075c0f281e103c638a401785a7144716b45264a21966a29ec2d68b5f1c72078a40ac3a714f6047c598422b8f562a9452d82bf0fce00142d082a3154a001408d822a8b9f0e641ce8b188adf15bc2d0c25b04d209bc115c22b09d20e9c563456f857e1f9c04dc12d054500862bc82f5095d001615f87ab154a296c3f381e904a600143e187cb0fa61f6441f88150042026c2b785a10af215f42e782a30216045c0988a81013e0404025805d21e22b3240ec60f03b5173e17a881c8adf019c27e84ef082e1a3420d422b874e29ea04dc22b006616c431287e70136173c1de85cf0b4215e4151810b103a15bc24784990c8e288a40ec579089e12ba2b7c5790afa15ba2e7c5a10af215f421982a3021612bc1df856f95c628f430787d103b62a0404990dc877f15e424b848b092a288204ec13521b9026e11583ef077e0ef425885610b4228ac30787d10452076c04e809b0ade13f427785cf090a181420a45cf887e2074411883b0e76198432e85cf08d528ae56e83a315b508ae115860f15c1008600282bf008211542de83d707de28ac0104005857e078400281e28043) (ReplayFast.packedGroup 6 0x121c24989e68137024c04d4a8d9aca35c421c8be4951713b427d819e950f05ec0a94a8589e63d02541c17f00c928860c08a21034929fe53f83a50752343253fccff074e355253eca7d074a0e7c1d48d0094fb29f467983a71a8d29f61d0839b19e128361b08a0c94f716dc7074a798e7a19cc3cc878c94ef143c7694a7594821cec1a482a714e722547648342907312c42b08838917f233400f471b917e007a038c1651f7901be037800100e11c4e38984dd0e3529c637785650d6e0d3c7384a6b90f2299e73f8a4094cb1dec75f904694c706047db4a61870a1c1c0c08f3294bf0c1417d86a305791b2e28c856107721aec3654a5d8e7a0e243c741078e7a1e3c76284f3020d296e2b283b9147129561b1835d137129460c48383038d293e2a981c0949b15848134a0d86ba0d8c506493783a223b60e9890291d723ac0e681cf11d923ae49b81d511d5292e28a9058948f14547b148738f3621ca197c51d065d29160c181c0861b0b7c186494b9292252a515c57b145514e62ad8538868317041a04a438e6639ea0f2c1891f59075e0eb81e48aff00b42bf44d18a3e1342520c73b06c63e0a51fc48108fe0fa483a4a3d8e0a1c047558e8f0f2128ee2598e2694731ad4365c6cb097d28ce24683df08d111de2ab80ab08ed28c602c840307d90cbe378832f0e2d28be0be81a51c2e3b5a516c423211928ae25a83b30a521bec2844a299af20e746a54a279a9e2f6c21c8d4894471b443b44a2189e60c82418c6bf1061239628585630d6a20c641884c291c3066428448df8e66157c28a86ef1121222e3779060902b426c62b82c3185d1f9e2aa876c8fa312b43dc47cf846e094a2d7c7070b5d05ce24e81728f9712142fe81730f96122424988e08f97239424688de82e70ec41da81728f730ec41d9808b0a4e105a3d6c4a5076a0ecc7fe47ab8c8a0d4c3b445fd87620ecc80745cf8a42134a2e4c529096a0ecc37f85af830214222d0c189064516160f482228adf0394217847c8a7b1e6c7dc45398a1615c2274c4a11115104e2f386928683133c1ec433f868214e419f44118bea17f21edc5d30c32167a1dfc5711d021de21d1c0410b7a0f6a1ccc66f0cd2167a1c9c39104020c821bec201071d0ce60288e06861307646ec4301814608d2002c0050afa253c17ac1cf12f109fe0e5894e84db051406642658a0213bc0d0425f83962582127c24f074e2a8a127caf307522c62123c6450edd08ae189830083ff18340ed404b82b60612012c60b0c5900862a4853d1ee50016010822b048e07a4010800501620afc128804b050a0a34145802504be07fc1d18ab314f6093c51541ff954e07fc71c90da84bf2abc53c8ac5049f436c71c8b5e848f00845a4804b0457173c53841b98402080c851859d003d0276049857d013725840ea88ee812707340e7890280d30dbc1b483631415012e0108af516520e8c58d402b8af615f41c74025966e1f9c580402183d243b401082bf000a436c3e287e503be02c412a8025009601a2012c2bf21b61f2c3da87c30fb21f4c0158ad70136091c04b80b28043008415f800521b61f0c3dc87d303be0094049809d160207fc57a8227158606e453b828709d106e604a804d021a06e406f4227809e43c20ffc57b0afa0e441c78285060e2a74561409d8af615f404e8af5051a0e4204ec09300ce0274147828914ee2b0c04a804d021a037c1b38a9c813b4384871821e812715e42bd857d04b60e4457a837d01262c0430e867d21c617240ff8ac28127096c141827f14ee13a4561402580420afc00290db0af615f40918e4b04b60e4412d822b004a2d0c6d990e121c602a459f8ac9219229f2012c25b04de09a453e84e91591008615f800521b61f143f281df01620274312822704aa093c0108093012a00942bd857d04b60e442b78db314fa09b4543424f8f8a1f94127812704be392c51d825b04da36cc521425f8af615f41c8825b0545093e2bd857d015208bc51481270722097c51d4021800a02c40ef809d0c4a00ac15f90db0f961ed412a82270f8a1f942bd857d049e08bc1c880b9086610dc21c812704ca097c59e8b3b0816008212fc26b054500862be857b045e0e44010826b167642ac12f426581522a0453f90ab0816097a127c2bf21b61f2c3da802b01720afc86d87c50fca14f42778433086e10e41278b45076242ac01d8b5104ca0fbc1ea83d70b1a170411e8ea104b6059c151805302222a02132d0d521a22d4c2e68db305122b32127c4390866093c1f7841308162d1c86a90d1169617346d982891595093e2bc857b0afa0084257825b02720e446d9822b14fa09bc5a14227800a00ac15f90db0f961ed404e82270f861f4c2bc84fd09fe14042778a3315ae093c05c8433086e10e457e8af7081612bc08580b284bf0d4c2bc84ff0af613bc0068233045e0f5c2c585c10cfa1a4c395879e849f024c003809514ee15bc12d828f050e2ad458042278c4a077c058822504a90276002809d044e025c11282bf21b61f2c3da87c30fb21f4c015809b0166091e04b87d90fa615e42be810b021e29dc082825b03b6161c3078b01052a2b0c577830903f5089e57f824715ad027615f800521b61f143f281df0162012c0348255024e1f143f2809d16b60a8c2bd857d04b60e448718b4104ca2b4204ec57b0afa0a8c12d826d0722)) (q (ReplayFast.packedGroup 6 0x1cec3e04dd38e7a1e6473e4b458e7a1e6477f8f1b0f1929e6058910a947b1cf47f64a13811a441a26ccea109b2147c6fc493f947a1e3a41cc5bd1c1d0df62918fdb09a60f3c00f41e38b5a078a1b3c32d066e24fa1a0c04506810bb61968337124506ee1b38a1282133a540db8109065a0ccc85180891f7a073c4d089b305da02247de818114c613cc5a2837d037629f2176c73d0f3229fc17b82f905da2a8c4d982231d521c1c2fd8ffe86fb298c27981811f7a0bb47d690f683770df41c84109839e428c0dd8519036e042453c838f1072270c4d089b3203e27ea41cc1cf01123ef453e883905ee3a2253cc1092146022474a81b714f221862798fb28213073c85180891d2a06ec28c8a631f7a13cc2918e490212270c4d089ef1d8627ea084ce950376146485180891f7a298c2798e490a4606040e781b70e7a1e645308a7f10c226844f7898d0d76438c6bb8c130eca21c46e98321040e0422724c181039e06dc72488390bce0884111820105e243ba724c7990aee29fa5a2c2211d66086a403c8070fad29d60c0838e907b20f4724483993f62d144e147c18dde3c622bbc35312f1119e1968333132901262938163009106ee8518e950aee44240458527039e270c0d58361206627ec377873b1482225444b889b10861f0487e89b302f20cb453a81bb13423aec4f784b10a1e13ac38c83dd0bce3d3c20e89e70952119c41c89dca067428c88490fd1d2a06dc819510b827a051c06a848508d53b0e3778a411d8629da819d03314f128361b78a0ca213073c4e851078952419277fc7990e7a3bfa882c0f10cea2042881c1551f7944063238258a1ff0f7c24383faa1fb060476d50fb8f1e1e34339838a887b108c21e4e418112051a587cf71105e2c3a02fc05f1c814046029801e9d2b28748134e738a1e404252dc51914b528768518e73039e26cc50e89ef0a1e158c35a8e3b10f639dc74a50f98696270a50ec1b7013601c450e50e98956051a739ca1d21463ca40e78e731f7a024a739d0e913de39cc2b186b5111a3a5674a89c2a1ef3ef404482f7043543d600f8a9d01c604f2806c089034a088c10d817f201943c60428161033943b603990eb953a050a874c155161e27ba873c6b51d290e4e1c9831ea1c7035406e8145094a279a509c36b142543862558142a1b714140d250d583d22472868c0a50861221604681468797017407f404987962214838908700913f2e2438fcaa1670804383838506452c3e2b18b0ea14b1b946bb50a38396073c49750758ac63a52832c0c7028d416e04f81468b771b942a885431fd20f342dd8456a0b30f7c24690b2a0ab157c812c51520493cce3398f32a02b1aec3894a1da0aa024c0e781cb202a270c4fc892f143a148c53189b2a0ab073c4d05047895a1a6a819c5071db53d5e26f8f56a04f073c4fc5015a066409c38686e506ae267c19986b7202940ce4f99027839e268438686e5039e27e435a8357066640561a78d5292730cb4199833712713d9e2448f66a01f0ee48074f4188463d02807c50f0ac212fa50bc6710ce6285a7a8c7091ea1206e28c881a9fef19fc3b34fed8f32218253cc73d0f3229e41c5878e8ea71bc43a94fe59dae06727dbc1811f6b023c6e04fad863e08041c84fa98aca3a527cac6db0d92167a7b9c3b91ac92086410843a9e5f19d423f47b19bf21ec41eb481b897e20cc6dd881b10f63cba7b1c62108613d5e4218f949e83122c2354f3d89ca3ad2717c3b31c5d1ec62de82528c773c9431d47a98f621ea2799c707070a1e5276fc707070a4052769c201043539ee33a86949c971c1c3c64e478c0a1a5271dc6f1065a1c5271cc1e9166138a621188389c4f1ad43a64e0b8406087a31ac73d0f3218d453c483b8ce61e52325c6d90c961dba3b5c73d0f323dca31dc76d0ed61b1c31d44e18846208c41d84e11d69381e2c68641047a09525afc08116bd3766100823c9b9b162c7f64dbd9aa60b846494c419882322c69382cf18992d7e12a868f028d2d6e2ef822096b3391c10d4b578a1e3ea25aac4830d1211f25a9c09f16a3014c07f4b4f811641525a5c0471f690f4e1ea83d31bf200ec2db8222968f429c1e94b458dde1cec1bd8f1896870a2c6e84b4183d20c1259fd0a505f92cf604f80fe966f053415d4b35815e08f2599c0751fed2cc603a820704352c7e39d8b1e965b33c41658ce8965313cc27a8320963f3b0c7c14b1988123cf2587c50f1dbd2c2e27984f5063d2b8627a84f315c20c82580c58d0b321b8a57fc58d0b321b8218bc0411c1d0c5618b83150a112bf6383879295ef13bc2ab4af58d462b32579cc59031e2e7a577c4230912196c858877a95db12248494aeb81d60512574c68f02852b9e252847e95cb094c3a0823695c719d4078847e947715e41f08a3a95c3081c00f4adf8a2a157435d8ace95bb0de44484adb83e2096256bc6370b3d18d631a876c95a71ccc4484ad18de23f92567c493077236f42b84acd8b861b8a565c58d20b52b2635d84c2958f22140cf4a1f863a1c4a506c36706c2287a034c069141a283a562c34f0d6e1d32561c51d066e1c62560c5f10bf63aaa19dcd4f19b20cec6964ab783d2086a55ac3b3096a1422559ca9709122732553c8a503aa234a552c57b096615a439e80a4954722dc0e788d2953b02f4061801e9533148c0ae8f56952f) (ReplayFast.packedGroup 6 0x3e92749c35d1d253b3e1538ece9e2315a439e8f10a373184c3b347d581be1eec3ea51b7a27a04128dac44b163146ce2db8fa69bbb17342f590df1bb946c62918e9c9027204c3144ff580763fd2374c5990dd146be47a86b7120d46b61f78090a35702240d351a9a1e2007a741c5250dfe3a0a40bc81703ad42260239088a34f07942aa8f9ca34b03b452851a39d96142253cc3df084629e4415446f87be123c2374f778cb63dda8d0c73b0ef1423628a848d234242344118829108a22642b8852f1f05468628a86ef0a6a14b44484f498d6a1bbc7a44f8f8e7e3e3a7c6d0bb0cb621144118e7f1f1a28ca8cfcebf1d69467636b910aa337004c066518d8c0e46328ccc5690aad465e2948ef2834702140d1516582fa385c8b28ed6a32b0edc3568e2c8cef19dc7dd519386da2bba418c5630a1a20c28c8c61b086145d62ae848922e9463e0bd8e8c9f8315ac3278fc0a31b149420e508f8896423a178c2f11d351f263e987d91bba161c3e4518b83fa437c2f451898dde1dea818c36d0cb61bbc81851878ace0f0c22b51859b2a339c13a8cc689070e2407e87950aa21554241850503912d5e19986ef0d762d5a768c5630d6a3b428c1c6030e5528763a48a1c9b53443c6d486a90aad3de60478dbe9eaf05ec0ad8e8c9d9b3f0c1459056941715845ab480182fa070236fc7350d6e0d3c19982a70de220042988ac50dbe221c26f8f7890031bc41a18ecd1eae200248bc333064a245a501cbd302422e3a0ddc1bb2306282c1af8a02a3070d741b28a04a30304540878b62979f2f3c0908b8c8b5f15ec2d7436182fe220a0ddc361037543468688556880b101402c83eca2ff2dcc0908baaa23f06040be838a9d2b05ec74a4a778dde29da79cc08f1e7136f60d981c0909f447c4278dbc99030b8c6405019859a450a645cc8b058e0b746414c8b99160b44693463f8c7e40627f0c6671fc145f62948e828cbf09a432f517b904639fc75a84e50ee93756042816103de37528bcce8b1eb200dc0b851778dd21caa8a8d151038d29ce39d8375054e29cc737516f912a225c44e8ec90fee203c19f916f061545d632d84232162431289ac6450f3a44d28b9ce5322e315540f2516f84ba0eaa8aad155224545b63788a0ca26705fc03d8dbe9c930304064801e9c3b06240e14d3986f2392264ec489212644cc4224c879c3a1f223c9c6fb0f250c5e2db8316845b025c306822c98c3191c22d41e79bd2079a489c11f08ca244a624cc8718c234e417182c91891321e8b68c87193a0b4c6414c8785960b94643516d984a30a41668c2e9a73318462182d118b9318617382e1059e34e23ebc033005e3182155c69d0555001e3eb87e103fa001c0ed516b831244ac8b4c5550391459e2938e2f003e01ec20b514981de12948a4506780a6419a8b2c13922c706c40e04f8182fe039c0e040498116149c2b383c30bc612a4024841702ba38bc05f8f809897312c16d82cf1a65312e62c82c318951b8e2da871f0dc545862168482a2bf005400c8102a2bb0ad474d814f033d456e0a581b4a2b3156c2ae89daa047094c3b7874104792bae28a90228947128c5755157815208f2416c6b720a9200e401882c80af088c10e80570421455685c81c2a2a7223c4268538a2a314a485cc1a50342014c01b90b8a29f02a411a514d897212cc0b84ac78a46058c563514b818a051a8a4c17d1c2e07040a281b11dad425e39e87991ca53ba62b490971dd21d9a8a3c04d0046043403542498b4617341245145801a040a444c5231111450e8a18c871a720b546985143a28632741618d52a2870b041648c929d033a0452051418a3a0cdc38a51078dfa1be42cf8e65220d44fe3388fba9e7b39fc411865b1e7a1dd289ec47b08fe0fa407f47298a521ca289dc05104ce07f2613cc2705a6324a49dc5e11fe124e649c893aa2731bdc188513787321a4a89ac353144544ce2b9855d1fad44c62b4873d0ecd31ae6358d7705b632ba897c14b02d144b625984b70dd144ae3838794a2531c1c11e861f0f19449e28281c0a24b1dec75f8470a24705f40e35121856a0adc00a85950421447e6268c5705c6309a779cef3036228ba81ec6fb0f363f227f6c5630d7e20c426e8e70941b145481e4069941a01a2512c50b144938b62858fec949b14345264a458362291259ac621166938ae18982851c5638b411e40cb8966032a43ec79d10f906e60a681b8a0ef060c83b502b8a1e40aa735c79b1cd544762148622a2370bcc35186e89433036406b8a18a23342f401d83d90b821caa88bc6910d16116a88ac647094e1172889c3e3082944462af850b10611d3e399874e97672ecc0918c00a21f12e425b82b8a21b1ccc3bc4f3f8a4a3cfa885c5211d45441e2fc8726959314545644f3d89123cf26eacdd5044544162af8ee6a1fb191c22e8429166a095a87bc55f0e9d3d3e3388f4ea1df06041c950e38b221674373503380f23cd280fc643094e115a801c4b70dcd4006213847e9fff193c3b74ad18d762b42564c55b15913eae22d845d099e3eaa49ec33712793fb62ad84be9f67080c5414ebd86663af27d6c427093a11727a7c42720013bbe2bc8eee9e370f3c2694f19884e400a761c2050439126e213849b1fc13ae61f388109d670f848824e9589f605fc75c4e8987ce1422525c6bb14952bbe2ae8aee9c93)))) (q (q (q (ReplayFast.packedGroup 6 0x9bc4894b4582e62d1251cc56314712ede3a291be976b01e47d94b95865245b2251c0770945194e2d68e328b63157432943c18b620f025bfc137211d2d4e09a8b5295bb10b47f046e38d3e1b8a568c7991e5502be0578f628f5b1eb4008417382e600421bec56706f92b3e531900c956b15a47d544e18ae6138251cc50f147128b606391009457143c56848e78ad6407a237c08d20fd0bde17b804302d10f0601983c0872b3afc2374061872a08440308e0c91c705f48578f3091bb16b46d348db84c202640ff48d585de23360a88de69197159c78d46e98b1a1ba200dc00d003602a46e348c5973a2dfc1628b9491872edc5dc82c7176922fe2d690d8917b0a3c6f148bb859e0b9c16d8ce91c4633f245bc3ef07d919ee851891b03a62582241c67b090522d639e87990f2122ce2948fb0916305c400f817f10e90ec61d886ad0d6e1ad445e8c9311990426084809a915f22bc1cf83a91a1d22be67d83a11aad20de3788177106d1dee32d836d0ef522b61b68ed08777158c1a783ba89bb12242ae84dd09ca15c44258eb49157019c2f38f0c8eeb157421190b122f61dd442284dd0ae122a62d28f7c8023004446045cf8ace173a38dc6ef0a2a1cec56e45978e36439a008c59700211f462448c4c8b2f165c3e88aa68e370c74739459791a6074c453446b831242ca1d6c3631da1005e07688008023230c46988a911960eb446a8aa30a262bb44228e7f148223644118fcb0ca228b406a88491086211c73b80110b36007400d8597002e1f2c38d8e3b1156235c78e823d08d622ea455c6ad0762004400e801b002e441435a81d3117a22fc64988a691532a9c1d888c51172205625580c718c116be25a83b30a4616ba235c211090e108c1ef8fcb102a11aa44fc4a70c8e461a40ac28104de09ec65847cb870e45aa3dcc3871ca606248b446538a162b3a314c81521360b1c1688c268bfb048c8694589a28616246408c8a8b13450c16c8c8a89bf15543b343bb8d7e39e21d6c8d3075a073c45b43ada3ba1f2c8ee88cb075a229c39a857d0a5205f455a83bb108a39fc46e8e6f11b10eee2af90bb077614e424288c30f722a9a1ddc55f217615f42e4855f06960ec4008801d0036005c46c88cd0e36230c73c86ad19263a7c45e84df11890eb62be91dd075a239c45985c911b639bc44d884d0bfa14e48f143ada3ba232c1d883ad2186238c44f88b511621cec1b1850b0ab617f429c902f1122211445586f50de639fc7938779218a149432988a9115a1e741c18d9907720eec45785890c86218c3148d9c91c7232c2be85c90022007400d80170e360ec48618011003a006c00b88bf06ba142c2ad8aa711b21cec8178485091a1ee446147cb914e05f451545fd9196123424287cb0bfa238a46ec6ed0dfe23741b18776a3c70ec4008801d0036005c45f90c311ad478637d879b1d31477e153835d1a5147760e988d2a3b71b5c64951cb8a46134a649c5232395205684d8815058a0b3c6494f278dfe15f40c48ab49bd315342a485088fcf144c79340838106051a331c60b0b5a18ac6f490d88cc315143f345878cc2161c33151d98ad23a7256bc64115ad454e09783f700dd3cb66df85271e59446e2e1911aa18f18348634ee58abe454c77251d782ca178a8a2cb852243046c5ba4ff782e2002c8a24ee182ca3b827c7c6030d253136356902496fb07642e88856832b121472041918c8e1a5a0c7c18f189a06545be418f8322063c5cb4f8d82fa46aa79ec56b1ddd21f665e91211a650346068897d12f221f48dd4dc992ea12344b8487d90fa385c45c8dc910ea25da6e4cdc912d63cbc4bd897f0d761bbc28a83330e2a21e473f8a4112dd37264bf8f2f12f61bbc43e84ab1172074c48e8ebb1e2a25dc4b4855b11723bcc76d84f112e23e346e489749e5f12ac321879d0e4d21f60be91ba8ff70dd43fd47278c061a6a068c97d01a225e445c897b12fe25cc3ce91d712d6465c368891d0a2e3cf44ba80ef094a1c9c43e84f50a0a141c408847d0e4a15042a88ff690fb07040e385531e5e0e32393c6d10f3a06247c781c10e4e151443e51d783a6247429491d714c625b28ebc97f03a6247445c896f09be45244ba47fb8dee1fec7374f3d95da211473f91d712da46944b4896f0e763cf28ebce6f12dd2bbe1bf8aee89bf39bc44d884d112e1fdc37b8aed09be36aa068c0d112f225b44bf89730a2a46940c486ef0aba25a44b7873b06f245d44488975092603bc4b88ea58382154c75240d192f225fc4b789730aba1454378873b06ea224424980d112e147560ba8310a3a722644148fcaa3a30f7c89251cf82da316278cc0fd1e313e3e3648f8e9f8f1bfc7e351cd8aa6115a3fdc7fb064f05dc1538326a397059426b502b8d761bc4194902aa3930e240769122a33b05948ce4009801202ca8e3c17d03860704076838c8ea7143c35a8752a38b1bdc3bd4a79890e43fc0338a789f27062437f8f92a3730e1c57e41f5a10e07d249dce0d12753d5686183b11ea9413625c904ca02715ac8094dc182fe06922f6c6fd0bda1cb24a0c5071282023c6e28dc09caf15a425990c30d9e3ac43938e57076216dc02284ff0dfa1be4897859f1e4a46e27aac5690a421b3c7aa51c39bd2075a8e0c701056d46fe332862284e732d45fe8273199946f62aa81c2a377074c48e4fa58aaa) (ReplayFast.packedGroup 6 0x2d1659b8320846b374c1a98eff0d921b6c39e857b02e6190c2b58b45127e3a3c27c8ec104ea10a488e8557036608d28ccd19904a914f60f2853ca3e312ac78a51ef8bf62b04747912aa35305f472a91a8a29712ac798807f229547b60f7918c95b7032456d518d810a086a832c4a7011e4632723c4a71c8d3c3e254808b20c902fe05f8f0ea3d7141c27a9182a3d3112c12c50bf8f3639ac85f51e78ce60e243c851e5890a2baa40bc0891f610f0640b83c09d7319b475c4e31869e38c26ffcdff1349478e7328768949f03bc71484a5149e051401a8142a3bf38a48358144a3bb313c64682cf1a5146fe338912781de129423f88110aa6449a527c0ef003e41dc527905c9c9f1bc45754d458d3e1c2a644c0a31c9d242e4858d3319120b746a24d779d3631aa485c90b192a0b446bb504f809e17348274ce599ca09bc5fc4e29876a38a2883c3b3076a11ec00850e3854e34ca427c561109d387e1cc8db2864f387c19345d38d2e174c34d4e298766441c00843998cea00441cc4c3f8ae638a261dc5c3042a438c5658ddb10fe309c1904b2d965a30ec61e4b2d965a30ee61d82d7058a33aa61dcc3f058230ea8ccc141117a1a5a8c5c55121823c928bdc267196545c62599198a20f129423e47298a5217b473291070e5123860cd914d11c145b600a800b02e145ae7e18dc6a2d300f401f862895cf03bc573514f846a453c8a8c0ad038130de09a81c0986b109c8604c33986630d466d82d319a130ce6198c37058a334a619c2df058e30ca360cfc50ec61b02749c1510369312e6258e9318610e061c08984a13b003484e5143858e2aa289dc03702d1434e64590d298d731ac880d10105ba0b7c618510198b20b9c64a4c459ab6313c1738c8c8d831b043668603226d30ae1bc837b12a11df6615877d188930ae16182c51855436669682d11add434e46a8556a18704c408b8bb29ed7162c7b5503f9cbe44bc81f50518aaa15148284fff8ad63ffa62dcd47192e430c16e82db1afe21c462d50c39a8e325c1618d34a17f1bec0f2878e9fef05f48a88f5a989b191c40a80c7095628b412b8df7166a313209fd15f1fed03162a98545018a127c0778459007604fa859c0ef028542c635a85b09d233a447a6509b8f321eaa817c369205d24ee49d8320902716ac409909a99db268c1a489c4995f0c948ef490b85860b1c65748eb91d607444854c7d83aa23c2324c64908bd31d68588c7519da0b0c63e4c7585ba0b1c63a50b199fa31dc1688ce89e9b149437d879b1e99242e47581d30396242a23ac28f00a611d409c908ea13716ac01683bca11f02a4081508193ba074c494507f8d821aaa837c56b08b937f629083d8929b159c777494b8a4214224a4c11704c2236c6fe82a28a23252c4a4850b0a222532813c2870279407e840816c9f6715442a190be9d2f1d0c3a28e9720dd3e661868b370b113e1e3a187451d1e41ba7a5c00b1f313c6e32380c708b93a4e64a82c519110c8e10483229cbf00347c34db182fa3e047a54c5793620a9c4e04789866a055c35d8c568efb0b6c64241e58e7a36c44d28db103ca26043be8e930aaa0e247ad477d9b623b1c4d041e58e7a0d5c6d88dff03ca1e243be825b1d261d142aa89a11d8e05f472f877f1b2a07048ab8ce704c63432763c1cf12a53a4e6d889211b62286e0e989a08f130d7c1b28a1a83cb15540f287891b62268c50e89528f131e242aa81e51f6619ea3c4c5550efe07943c4867a9bc701442e68267231536c678d8db1069e1cf41ab8de30666407c6a34de38e7a0d5c6d88e931d8e1d0c2aa81e5056e27146f189b4a03f1dfc6aa4ec79d2636c41a7873d06ae3b1c3bf9019039e258c1998d549d8f3a4c78d8db10e7a0d5c763901993ee3f8650e89609d8f0d3c0e789630666351a749cdb1069e1cf41ab87431fc2404433d8ec70f120adc74989b3039e2552763caa30cf636c41a7873d06ae1d0c3bf8ec7056e40640e78d3b054e255280cc34f13660a9c69d501192ae403e0e789c29fc33f844e181d303aa40364928f8d11f13f863a1855503ca0adc6d8834f0e7a0d5c7f081d303aa40347498f5b124540362aa81e50efe34ec15389231f1a23da7f0c7430aaa079415b8db10e7a0d5c6f189b29f6715ec2e48ec69f573b5c0cf4f6382ae24ba795c96f06be25a278dc35b1cbf1cf41ab8a7c9b5b36b466347898e8614a40c08e5f166e06823bec7890efa36026d8c73d1c620d5c3a189c71e360adc4db83251b613c9e3fe88089e3745c439e902712c93b1e3a1874508223c5a75fc1d5120d38c61a489c69bff0d2c4cb4de3864a0d2c6d8c2a71a4d079e2d681e70c59369e7de867a996309a46584d9d84de0a8a6ccc55b2049355e0098db29a1f0444864472f8bbe1cba5dacbb5003d32c62e881fa903b098c40e4c8b896e12e415d4c8189f613b40d24c618b9a44ea56cc03b1071089e134822695ab2b641d48ad480d7013408b806a98bb16042f44a37807a453225ac035096a12e404f901083272a4c0c98a3695ef13b457b4c4d8ace1172427c50d1d8d1e2e281878b08f5183e1c58e4b07210c36427860f061a30a416e8c5c8b1316246459142985f06041904589a0321622307c84f061a0b5416c8c2e84eb36c41c541db8c1e09d41138dff03b5309e3818e30926f24dc49781d511d12ee635a900e9227)) (q (ReplayFast.packedGroup 6 0x24ca919c5cd0bd148c608c8bfca387074c4e84b2ba3862caa917c1370d35468e2be91a28473090411c52199d9607228bdd17b17f209745fb517b84c245ea8e1c13102462fa26f0cde1174a047c5ba5147843a177c02b51218c3a177c90c4b398d42485a43fc87f06410dce4a880d711e5033e2e880ce817700fc023845e816f02dc00180ba82f305e41b94afd870a2bf21e5c0a907952cae5b3812b173512f659c8b2b097a2a4a86fc12d22413396672826304c2307a012d1c30049330e08d82a28b97172c2e88cc2917f16b486b88be804b16b4012501787de0f5a013c3f5004d0f2e14383ca9bc304c408b8c1881ff042c07f40b9812e02e2432cde10049201e2e183988fd7183412e9017000d160608f826706720a8c43285808f53008c04a9147016b1ea405a43098612437c124465f92e612244ba406b8fb22072013c0270b4a01ac42f87ea8bd709742e685eb1082001a113c227100e197a6cec1171b3937ee6fd80b2a45348a46c94ac5863a2b12916c3ef095d48ae7688900a453318466352278c4a1d3a6abcd570e5d260e52a89c906d226a21b2c365130a0d744c15225a44a0d7c1b689c8a44b26141b1899286cb0d7c1b289a886ef187c8ab40d986ee264a06bc0d701b2262a911c3b9137536b612e826104c636b2069c617166a034c11e52219ca2155a90fc10912c1287e35a8a1ea43b15943a74e19966a386290bc61f0e8d3dbe1bf8f6ea41b053484c51fd815645c2138c2711999438606390e0821306dc08451f59752048c5f551ef806e04f28edc37924153e2e2508f8b1475299632d848b01b62992191c7090645474e103821ea37307a410f51b583da46e26d6cd951b5a30828cec6f1065a1c628ccc07903393f3e0f28f329e0f07dc783449b8ad6190c809849b1f5a3f3c3b75187802203bc7144bb582b60abc7b041fd802e06c4076817d1c2e205c87884f11769033e0fe88070cb9032e0678567019545be34886870f19459e3488222a27f483443c51078956190c34a480390060d12874c0c721d1429e0c48e17214d24f6196893ca1db43b40a250e78c8e47d4063919890170cb44058e3a8a771cd429d8ee68eeb12243ba45978ac6165a32fc5d10cbd28fe8838a3e9e2b164478a4e319c6237fa324c56b0c9141fe2b190e69e93143c7a4459187661642644c24519112bd637c907e85e70bcc57a50fb8b4e433a31ec5230c79421e02091b495bb128456e4fd78cd6199433880110b3d3b3e7dd86650cd644fc0088e6486e70dcc767437186e245ba45dc2bf11751d4e2b187529d2b140474a48378a3a20da36fc35d0dbd38be717841c9f17140c3818f8a943305f477044e18e0243ea13dc8090ffa208c270834504f6232a508c25904a218dc11e4a079432281c06d8a108ef7196c8e9877a89c7138c7eb507183020e0c8fe50078c86129c7d591869d1315e43848e889fbb41c484382549f5710ac2f183c3094e05748b348cb8846232a2cec17d1c2e3eaa2c8c5910b3a401a788c38723dd3b163cc8f109d2f05f47ee41078712041a747ce971d891dde90a8a5089c7138c3bb453d8f361bec2fc86d70d863a3c29e418b8316081c1904fff9ab632341688d28950b0d4c7928ffe8da714a436b8165233a476c0ce8a85242d17e629086d30bf21c92733c623223a15047338ea09e3712ac78d48cb890e3dfa31ec163119507d62b3911d0c7a07d290dc6d51f894866144867c9e83208c7a05217a1561caa90ac15d02c63f0a8c1c6ff0a42460a2b7c56f149d482e32d91d32189464e32d84dd232548262e48874a3d70574543519588fa00428bcc5210d9e3c2a836c01120d93f5e2b98fd6a2c7458c527514b9ffe465480942478a8a155412350658ca2449a816c08923d6069a2c2c0890b092b5e37e86f915ad2506281860320ca2502803c399076a401c008436182fa15f47f9920906c2007a49dc17d0afa14a4517893b036240b21b0d20b06c140066de801e9c3b03f4800493b82fa14a437f914b1d1645e479d84b9029a24ea3ddc3831c39037e3dd80dea4273974261521184120872906c7f30ffa4832907c605208d2b860c08387038e03bc0088ae095f319c457c464d86a6414a31ec64d0c7946e62c585fb00ad068e0b081a2a14f0c7c85382228b431c1c1c385a0a2a30e243c89057002245aa3c8c389090603f428381c68e8b1e443a291569d4f2ff47538ccc889b36cc45e91508887110c22685569fe300540bd8ff0a17f1e6c1c391b9217e19c4008520d8616097419f520b8a9e0702793c3251e4d43d60bf90f4a4133fcc07c801ea0e712940779072a40f191c34a4ae194c613c47de80890302385c878815b1e622b8400f831301ce0192902c0890441480e2168622a4031c0c18f519b8c0607a402b508ba116094a82dd05b02892b8e2528ae2a31707a456750eb8016466a577c6f715dd429e157906a894703bc2518a4521d53e1e24e9013214e462a1cac65b01b60e5249fcf87127d3c9e1ae8349054e3c9c1d551ff939e42344f24f279e4e0d0a8a5c57d0b92465a3d6c7ad229547f682b8fc3038d47ee06481f1207147de323817d095620540638edb23f647da723c6470956031c62682570112391c45e81409fab1e747ea51fb828e050c85e88bd0d2947e60d880c5003d47de6fb8254a3eb12ac3238815217a1a6a8f9d099028d) (ReplayFast.packedGroup 6 0x1d3c31284bf124e12b430086950ca2020c798838d0a663acc870892b0eea4202041c0c3010512fe2af8573216d05661ac87350abe00bc37f91a502b248940e9891f125a142c25f89270b0a211473f8779218a1944893892a8b0b15cc29c44bf868e18042928f3f1c7e221c44786ad1cfe20d425f90c5076e13a4495457383a642ec249892b0ae642020acc60302b115ce07790e08ac739bc7c289b48a670a5c34a4083895a020a275c4850bce39dc913869a890f3b844f7446f8a8a3bb21d8c8f301fa23fa188c1d31245097e0ea890882bf074c49a4153839e259a017c31113f20c444e1802f0622234c439892f04be0c4401783590e6a47841d8815f13de158c3cd86fb068e054c8cd86031d0a1ab433589d10d26189432387511d7a27720e6c1e90a520734049402f862200bc4fb43b19f460bbc0a94311862240f449b83110df61e6c0e98fc51cb23a14356892d124e07842d8908086cf074c4924311805e0c4418ec1d512090c4601789fd12f60c44909855f1e7628644e989f10a260c7442288471092208c40f881923ee46fc4ef89e9077229e218ec5130ae2124c8fb89de862300bc13dc1d3126107360448f5721e246ac87a8ace82bf1e6c72d41598dae148444941538f363f12017c15902a6057c01788d304f6240c0e685a112c109ee570921e805f25e44fc89b313860d94378832d0b2e27bc0b2802f223e3b820afc15312f2057c383815302b207a44c688d3125e270c19b835f039625841c38fa305623c448538cf30542240a0afc15312f2054c1b3815913f224bc1b28937131a26cc4e181d10de2165c4f781cb12c207a41a391bf02be279c4e8827b0622277213dc3df0ae61cd437881770a3a159413d85331fde20dc27587a11012209c3fc88cb0756432479b427b890e0c7413d83aa863b0c7479b826704ba200c465431d8fea1fe476487a7068a098c7e543118956031c323856704aa2cd422e415f8a3e057a0f0c4ab21cd057e046846f0c0a107c8dc415382b2054c4be81cf03a607544b28933120e2b8450c89b713e61bc4196855b03d202241118b590bce47940a24153868e054c04d867b0212255c39a815f12aa3ca43de895e82bf255c1a3831c82a7074c0ea8a610e6a0d640a9815f03c223dc45285a083c30d1c5708a190f7a26c20afc17d0de20cb42cb815f1dc224020afc34714321bc419685970e6a21b41d8855f23ee45244ed89e509122bac2f3858482a705640e981d514c20d6449b891f114e054c0f0892282a70d7c0e988a7126e1cd42af8515068e1bc4196886d0b2e1ab449691bf1256178c428880f075643540a9815f0621178e57690bb12523a7c4934311865a1bc442288490fe6210c8ce85e70446087483581f723aa385a0a9c32d0de20d7c0e988a7126e14548df892b0bc6211442487f31046210c8ce85e702a613d40ba8ea30622420413382692091054e3fe83471c2e2d7c0fb825d068a0cfc0d482a502a646e22f1caed217624a42f1892696bf1fcc411830b06220a942738f6120d643a48408faf04de3d9a530c92511f2286457089c113521bc41969103204116861c385a1176a081c8d447bda20623920f0c3870312469c8b98f31089a030c0f88b5e82b320ec530810912c900be0c682bf03d23234627802f02b21ef40f0483b8712415c3c8883b002203dc07691a9126d20ee1c481c5038e1554283883a94c33f8433d834712ae026c5308955063b0cb4378831d00e2257a7f0c1cf1fc106462558190a46f073c4b2523193ee484e0e78962a06f162c81b51dba3b6248419289229cbb159472e51db86560cc44ca51958e661cec4e34e5d8772143435f8e5d097d4606764917e985f1bfc61750e786b220546fb90e6863b1ad42b18e73063a41a28bfc73b0689054e0a9906a943f287c713516b8e76476a5b0cb61230245fa5b0c12d0236049c5b04f8b9f16049c0968b689f172f2c0908b8696cb3e2c093812d16c92e765ce812d19f93e2e5c18121178d3d062728f409e8b415c8b54f378de23d121e4c3c91f153af679b884e958b1ccc3778ac51d790eb649683ad124945ee28786b5228b158c9094bab823e04ac5b04125824a2eaa713c5631c4d437e456898697d3263c4ff865b13d122b64eb89d313aa22b44e74ba397462fa2833c1c70135161e3f1883f0b0d361627a8d849ff704d48334d83829e0ad25f4cd8b174a0fd46c14b2b97d22cac7fd47258a421b0c39243b387660ed48ca4be997d22eba3c9d23705161e4a7fdcbfd022634125f4cbc9023e2fa2595c12b022230623c5cb2b170a2f240928d0487cf11ec3c583e71ff53a9e301821c92230a9c4884de18b26455a6abc2851aad2b3634f8acc860309041804ce599ca3a9a319cde121be2e12317d16d1c8911d634d84750d25160e31785830c650a06140860b019d414e8299144809f013c06750dfa4623412829d0df022a2ff2441c73d20a5015602a888284e745ec13951cd8a8a4732867d0cf175e04545b3476d9f421db27e8c5210a4a37da709c5431c253e862a18fa09b0b070433d4c83833a19ea58bc5451fa1114e22384528327064c58b4ba780ba423a475c57d11d52e8e5d38d8507ee2e8a5d3c3f107e62e9a614cc4319060b146144c4385860b6c62150cf821e04845ba50638b9a169c2f49063219d48de1bb8fb8929712cc4a5523583a6))) (q (q (ReplayFast.packedGroup 6 0x159c8d8401d801e00740a6887e8ea303c483643b3876643b21b9ce231d6e0ada160cc410ea20b5c1608c2481af0dcc06b80db12b918ee2b4863a942315342a485d71e4922a679290848c0332a45ac459b859a33a21fec59b0c010fee1fe88a907f525362ca85f50dfa45da4a0ce19047923862c48e9b0619236603c8dc087030c140a682fc855f056c15782fa86f70dec1c048d78a1e1f02469c42716a923062a68f250bba468a45ac55d20491ea62c681ed0f5122c65c8811b16f522b66d68ce682f31cec0bc48a7810600340f880c3142105e637b8178914b147469c489f8aa6151422c824d08ad22463779020910f11248f448739cc61c4a15cc2b90b1118062c685930c0121b6063885589563902156c523055a068c85041ef82c207ba41ec4892049032e8eb80ca906f45f44a08fc48b7710542818e3e876b14a40b9cecf1e11032e2938173094e159c1e18e9f076a11642dd889f019520d60418ada902705f470b8bb5230e3f92401d08b04b117260778ea48b4305f470b857d0b42172449d47f98016005435747f589662532336c66d0cce478a2b7c4a50fea14140c1856e8feb03bc70b91628f9f151475742b1856248020f9c0830b1a07cc3d4c6410f9d07be0f783048c033aac895861d0c22094a2f1c10d0f510ed61da860082e705cc2f145918b2239f23f9c083167d1ef60418a5e8f4f0ecc83b4793876621523bcc10b126d1d4616a8c428e9f1e6c3c9472981062d02392cafd22511bee1438ba68df31be4392463f810618fa36bc0831c010c0e0418302860b020c18242fd81060bf217dc08305f50d56041835486af020c1ab46d38e7e2bd2360c083146d07d62c981f48d67453481f46af916205a2326c79d0d810bfe04182fe8c7b16347334627a0ae46a2300c63d1f55178e31e90068b430604904459182e63e1a2c2c4b91fe115de01b88e08ae71e7439442ef85de434a017c02f1ba9158e04191fa89d716448f844b18872204a008c0fd00223f0a216c0830c9e2b943264083805e020c2bb4379884e127c82e8eef036647e21acc37922fd0d4e1ad8f0306c908d62858517125907368789150810700bc04181cf06a6253a041c02f06a607544788083039a07f60768e2903f908ae33a9126839b00bc1a981cf129e0754017835311e200bc04181d5039a1e641a98ebb1e7625dc4b8823512e6440c7ba41cd805e0d4c478802f06a61d2406841598f321cf430788b4810700bc1a991ba805f020c4fc802f02b2020c5004159810648dc0418159039a264475f808311ae07f20e6c08306b2235c0ac802f068e07544838f8d1e7628648fb914913fa22b44f089eb0dde1dea0acd235010700bc04189fb02b2020c80c80831386020c0ac834713ee0d8c76889ef039a286449b41cd81060d1c0ac89f706c63b444f78a41113a203c44b87f71086225473b86ef11a2233c1ac802f0f3e042c50c892f066e450456183ab0d5a1abc35985e7039a096c07691a521c226cc8408f37243a1734313883c839b2864497833711a607a40e689b3071a3cdc79881f70102087a0e6c1e9031238e470b821d1aba059c115415981060564216835911a607344b0415982b210b4294808302fa0d6446984b10c06068c0f4821d04060a4425fc17d1eae4002258c8d31fed05660ac84b1013505662168529010600bc4698159071a0be60be915482b33a2c17c8158896310b41ac8529231510b649b842d0c06020c017892f130626cc1ac86f714860cac0bb81e9112e3c1c10e442d8cf6020c46986ff0e6606244e1836309621ab436b82ef13de0c7c83a8383110e263473f8779218a19444f38ae701de3ae421686d48963469437f8e3f13860d8c1ac818911a626340f486032306429c111821d010208ac0b58019036207044e880ef026a279c703920b07b220544ee44a3894a42ca0f0c1cf129d020e0f08083075b073c4ab41e183c2020c12fc1d511f107860f08f3b1432020c4e08359118226ec8fb9197137a42c44e241e186ce020e01783ad02a6020c50c83ad005e097c01784a3075a020c79d879f13fe27d44eb81e12162278a251c3ad005e054c0418529075a00bc46c8ef304bd0eb601784a30f3e0eb404184b10abe073c1b18735068e25542b189630dee0cb444a8515112213ac3e044b1868e073c1b189631da23ca44af44a3875a026c1d684a30106157c0e7834712aa39e4356902c8947020c85683ad039e0d644af90ad0dfe06042948e8d034a3b6c0aa911912b23dd440a895a875b020c25183ad02fa0d8c1a381d51dc248ac48244a3875a020c0178f3b097e28643cf83630e6a157c1a384a303c2005c0d4855315c612c44f889b113b6273c28a8493205d12c6258850b1da2277c64e89e8897f020c79d83ad005e469479484a3a30e1e7c1b187350abe0d1c0f090df0a26128c3778ed11122124c4ed44a3931e277c8a4916b13d10eb604183590a5205f439a855f068e07543698f571d1a3ec40aa816105f205647c688a5120223dc2858e6f205e22542428dbb1cee13043a783b7086a189447e845b018242820acc5290c06224a041c67b010600bc0af4083926e020c1ac83630e6a157c1a381d3114e24c43778515075a2904738889111361ab4242884d097e178c49384a31255020e49b83590e6a157c017834702b2074c49188a71cde225444d8e77109a) (ReplayFast.packedGroup 6 0x221e44380d09cc3426c06841f383e60342216c42d01a106460c880d09107220c0684e59a1c20342123c24701a1392687480d08e531ca406843b387660342723cfdd01a12a1654280d09c73452c0684ad795ae0342714ce4701a1158e2b180d09c3347dc0684c4d989a034240ac81501a1381e7e080d09c03408c0684a2d945a03426ead0fd01a1284e50980d08ed71dac06847b18f62034255bcab701a12a7654e80d08f571eac0684021804203426e5d03901a1093612680d083d707ac06841f183e20342125c24b01a1090612080d0848b091406840c981920342121c24301a108fe11f80d0846308c4068422f845e0342119c23301a1030606080d083d307a406846378c6e0342323c64701a1095612a80d083db07b406846418c820342128c25101a102f605e80d08187030c068464f8c9e03426e4c1891ea122a645480d089c739fc27140c7818e03426e3cc210f0a3052187c369061d068e399834f1fd900460be81a3034223640ad80111b7b36f400f4dc198ce1caa638c9c3054e26ca637cf63134131b647b82a711f125fe4bf8c6d18e20b1c63748f181422002445c88b11e128464458a108c77222c31d48a9911622a2460c88b118136c64458e4881eb222c07a42ad91160ab2336c88b0cd912fe44584be86f3222c1bc4d7791163d121e4c88b07910f9e44583e69a9f222c84a487f911621fa6a1c88b234534b644592189a13222c90d41f5911607d2542c88b15091676445859c99a7222c838477791161dda083c88b020d14f6445853c99a3222c74b436191160d82646c88b24292b5e4458ad69277222c49d40bf911602fa63ec88b23c5189e44586268ae7222c2b94c6791163ab2326c88b0c99314e4458e90927f222c49f4c4f91163a3a471c88b11c5309e4458c268d5f222c3574c4791164522621c88b1e4130ae445906a9853222c7624c2591163e52606c88b22c92f7e4458eca974f222c7664b7b91163a525afc88b226d2d1644590b886fb222c1be4635911618d2560c88b15812a764458a9c87b7222c1ed441191161042517c88b145d2d064458f96967f222c83d4b2791163cc258ac88b1b8d17de44585f69623222c7354677911619da581c88b1f9921d6445887495fb222c79246c591161b1236ac88b0da92bd64458ed695cf222c73241679116059a17fc88b05fd21de445887695cb222c7604ae191163aaa569c88b1b9518e644586388b3f222c2cf401f9116007a562c17b034d2afe0bd8e24957316dc4b74aad82d205b402291d885ab35dc485425984b203420f0cc5b03c20b6416a8ca2954f31fc67f82c319dd2a8e5518aad16420b445814aa39546450c55c4aa385860b745884a2b964e2afc1618b149447060433d4a158a521caa507ca0f17c60b445eb4a0f85860b745ec4a05991648824bfc97f19b60b0c669497f85ba0b44668497d92fa25fc69682d31add25fe4be82df058a350a4becc67188e0b1c629497b9ec20042322c64501a125e62af8515158925de81a80d087db0ffc1f64975a0a203424b9c3490666398452042c1858230a2129c25301a125c60e9892092df150c82f496d911640224b5c0730ff206724b4c871166e1aa43b747f99116004c3fc494f8a460be644582f8923b26d44e28e6f13fd20be4178bb891bf0db47b848b986da3e0a456c8ad074e0ea46a748ad9a120e9467d488b954e461c551480d8a264242405d13501a1095e12b80d08c2710a4309845686d70dac502836f14290dae1b5836d141d202619282a706921aec515913f1015197e3a8813c8923145444542f59da20e947a4427f8dde3b520f0cc8d05c6356a068c1e1123a09fc06882f512da0d744b742f581a225d48d28f2a83c307844bf80d106c625ba0f0c0d112ea0bd44a791c91e5503464bc80d103c225ea1aac79d0c86288a0f0c97503a6073c48e8f8d129d03464b780d1090a25d445c835503c225b40e7832d0de2253c32f81d30b2e24744bb8f150922238c8df838c8cbf25f432f8ae483c303440e9891d1012078232fc975147a374c32f480992ea22e48a4901b1b9103460e9897112fa03444bf88df12d624744ba81cf129e47240be896f06aa453c1a4897312f61454199880912da0e1c6a34809869225a418382a710120eac3cc88ac9013202440687fd109a15c4298852f068525ce7c6897492e303444bf88df12d624744ba88b9039e253c4b78ee512ee238c1c3896d172a2b9a46fc91d03c2020c4ba88b9232e2b8479d897b12de25b44b886f1065a237c4be8ebb12ee1e646e98b471ee625ca46fc59700e225da068c97511721dcc56981cf129e074c48e80d1232e237c4bd4ae595ca25d2569caf512da07844ba8ad30dde25ec2d091ba95a725d457e8ad303a6145448e85a112f52bf63b980d112e92bd64b5877312ea1bdc0e98325123a073c4a780d1105a2b9e7c6897a95cb03440f04ad38abe2b4a571c6710f3d25d663e897891e336c40de8f30892325d4248848d0cbe23c4024897095b7100c20785088b5f08242d7873d212e1e6479981591d8a19941aa86451dd1192e2b4864a959f1c242ca8b44841308240c087090b2a3aec1908b371dc52b0e5618111023e2f7a561cc0d02562eb253cc56903022b1a530cb291e690dee35a86bf134503661bd896701b2272226bc2f309ad0dee615837b12ad297e2559206946f)) (q (ReplayFast.packedGroup 6 0x5cc4d08703017e26543cc879b134a268c3788467132e074c2cb84eb124105ce4d08173134614542748703017e265419b89970e1e269c7378897108638ec35687cf238e25c2387c0bf02e6268c23389950de213a44d08703066e28f46e98c29133a266c8ac8489204a1ab4322876882e726844b884e90a5205cc2748703017e0cdc8e386450cc113a638184e91342074c7c6892089d302fc4d18467132a1bc44d284e90e1e267c2cb89968e1f334438140c582fa17244d080c513311c0e47a81d5134113a650d8920817f0cdc05f89a71f9e26840ea8abb11e9127e3878d7a817f26844b88e710e061dcc274899d093e06248d288e30b42265c4c09225133e2c9c0e1905713461e7c39d91750ab6002c248899b017e12143218b168e071dcc274899d093e1c0c0ea88f5234a26049128d9e8e07127c0c491bd0ca213a44ce849f066e1c0c6c08337132e37fc39d8e7d0eea266a381c363132d13a64d08189093e39c407781c91b5e06cc52743c995ba12cc28f8a3b1d121c0c1e485f709d1127e24f89991342074c0ea89211e7623d2268c3c31d3e239c26886c7179b10a42cf449f870e269c4cb873b070626041ad89a1093e26745e3c65b218a226444d8829109a28cc29690ba893f15bc73840c59fe6075440688f5133603bc24f84270382291482e80c5003d2efe0408b2691c30e044704bab8b1a3902567c083159d007600c801c96e70afc7cc40d78216035a11bc23704a52c4e1998b12961f17d4908497386c625ca581c6a9242d281e351859e82e71e640b9435386a6260a1f3c3e71a9d246691189c0921b06a47a948919c7623da06eca071232243406e8914872f2c3c8bd83971121186630c867c824b03240924ac3884228b2509d15f1645044e5618bc717f6044c67b482f80a625b2098c82f1ee104960f58258823304645cd813116062dca08cc119024923867cc88e1056616222dfc5bf14252d8e327845a9647027c02e801e96270c944da4b03a1862eaa29ec53d1e992aee0c4838722e6469c5939057089a1a040058a9d04ad2abe37f8a1495570ccc198893091bb1eec4a047c78fc6330a3dbc3a918e91ece21b812b016e1ecc3db885d0f4a317216ec7c711b90b0e55582dd05862c4a555cabb058e2aaa3beca0f16c5197e59182d1155d19363be91dc871719ec294809b14c6197c1ab852901061e74581864d0bda0e2a5ddc523236238f47504bb38312360a5b1cbbb058e2efa504cae10f29251e2be8dc8928b004c0318d4292871a047ce879e8263047c0898b62823304645e64125976604c4092436b83a60dac4a1848d128d0dae249848912890d7e1b5836306be024c5044c5183ca394a616c05d20f1254e6458aa2929b25346168ca705be323a4a6c94d18c60b74628494d85b60b9c6b3493b85a2359a442cd9b19420b4469e4497892e124c47d486d8c8a0d5a3e0c09312b919de04988ee8c5f19cc14e4093839e024a0bcc6ff0f3a3f22049c62f02f226cc0e5892f0a52298c049462f821227da0bcc1cf02f10e2e317821082f30e2c19b8325068e27ec0bc89c28cbf180c90245f982ba007a1c5c1b7039e428c08489f706ae14a41838efb071619dc785459d8112197a290c58b12990cde041833713410ed62568884866f0d5c19b808313461e7419b8083134616740db87c1076a1b3c29085690c8a3bf43b3855515fa17e40e981d512421bfc8e388f48f8316740db83370106268c8bc83b489d733444cf433786ae020c0ea88f50b3a15bc4ce81d3124205f443689a7066e14544cb83631f0a1cec322889b0f8221342f38aed1336031c210910709d6113412a486d8b3a0cdc28a808303a6075449088f5212e26543cc8645147a2674436899b0aba2bb424488451c9e208c2f38693208e19447e58998866f020c7388083066e24842ce8f3b1f7a33444cc8155133e3dd470c899a8b3b073c4a943b592a6020c1da81d511ea24ec4b843b5810616744d383b5010625c21dac3570f2e0ed22cec083132a265c4cf855b0a161dcc39d81d3205e0754490848511ea471c0be85291c2e06c42ce8af523e539c60ea88f4873f157c3778e71073e3d1a4a9c08312a52f368618bb3021a2f32755d0f913f13a5e1b189c29c6716ac7194e95a0b214e2731cbdf03810cae4d9832b125d39660c2838c9c83164c2148b408843108472c4b5b8d2a43cc34b4a138b721a522f2c5e50b3d10862108567102a284c6fb44218c8e12ac2108e950d2918662f88b5a8843194407080e703d6007c30c866b0842415a30dc73b138910860638e630842186c07780d509560d6c7208a131d2e057e0af89fa9d2f3a5c4fb89d113ce1bbc8e84e979d463a5c752c1d3124d3a8e0e9892a9d2f423413d46198c8e12ac30c869b1d2b086472446198956186407680ef0cfa031c3cc83571ba9186e32380ef01da038425586030e4e1a543cd86190cfa177437e8e630a9620540f58fd11a85186607080e70c36186422c4e91923e074c4c64e8f82b63ef222cc57d209a007c05f804708b13a164ad81cf13b919e62948a15112619e2325c3831aed034632580d08c7718ec0684e799e1e034252fca5f01a139ae88a80d08f531ea40684e67a36a034244fc89f01a1229e45380d09ccb410c06843fd87fa03426d8cdb101a120d641a80d09cc73c6c068486d90da0342401c80301a1) (ReplayFast.packedGroup 6 0x52434287990c0a18f42fec5fd0cf518f659483210c7a309a2fec08312720d4c4a38cf317322f7466b85fd1ab1251e1c6829b01da24ee5b2817891af415c33d48c584f627da32fc5fb043208fc436806b042a1d743ab86850f32181451085f10cbe148c31e859f10c21aaa32fc3371626024c04180430c0a1a440aa824b0432179c0b88df70d62197c0a59117238e411416281792052230e0ea89ee8cbf27dc0ea814712090b164ef89bd13c6276c1b1873b11ad01ae1ab879d00d5076e01685ab087237c2035c33706ae1d7411f8c3304960b143a482190d221a1410a833700d62c4c5308aaa80d7025c19b886d12fa197c03588c51976076c6b948658f320d5a169c219190501ae30685a905a618ac61e8c5500d6218a32fc09719d234c46958d2f0b5210dc432881c858b0b1446142c38586197a490c33706661f0c80a88a910f321e44fd8a6713851f0e3e189f51d022702454d0151db22b22451c33712ce2584525895e8fcf074c4f747c3939e27bc40681d513b62054480465f8cbe2c12329d0d918ea089412a81d70f861f343ec87a511b6194c21a88a3026e1f9a451cc1105a2301a408c7b7066d1ace40a833701061d843cc8757114215f48e3816d0d663a7407784f1102122861c780691ffd1f9e49d8d2a8fc333d467c83f517050b163f08bd9058a2f8a3f0c2df05a62f5a3efc15711d102b60568dd68e8f2e9c522472d81261ac619b896112be258c81589548bdb14a42f646778bea3c5a2cdc767128e2bf2171ce7d0c9e3e82164c2c919460b3464242c985c60b2469f42d98b360b641638cea8b37166c67846118d5a1eaa25ec1d5097917ce60e8435182d16ee16082fb85f602fa29bc6a1167e082437341b38eaa1d1a079c1b301e6070215cc381057202fa261c50720cd12fe5708bb715ca1e321f5c3eb150501660ea8058897b241c02c890885fb0bf405f42e18dde36620bcc17912110b3e2e18c4e85830b0462042cb859e0b2c54782e115510b2e16582c915110e7e10c872c873708dc1bac61d0c22094a167cb0715620b3c54942f5869623e207dc2f50d6a0e6c1cf40ab80a6007a02cc1cf0abe1ccc451893711de02740be805911ee1bdc1b48a43112a225c44c8ec91cee1fdc41480ab017e0d3c4bc83251d0e43dc35686b10d7a03ec12d88f918da36ac539830b067e139c0d48537035e18340ff81c10fc203541d88b7d08e103ee47b83bb120212cc4828529064a0d3c45081791146399c46c86031b8241e46a68609197217347be40ab8156286448040ab91ee290c44d884d112a36ec1b4855f015624141968f48815714e4242850b02fa1dcc2948e8d1eae0be40aa81610986130435683b70156070425f838d0aa644cc07d88fb217623fa055c48501ea23fc85d88fb0c0616ea02cc73311f20d2c1b18059176a3ca4480850b1da224142948e8b1eb21bfc17c815502c2019c1b08383228a23fc47986ad218a2abc44b85e710321f9c71f88fa80b323e41b1834b02fa1ccc05f8979120a14a47458f590dfe05542bb803722220f7427b805919a62404479815d06c2007c47f81b3232643140e088fd112a035404f80ab0ace39dc7bb855721ee12143128e128357319c50a417991f205e419b8347035623bc47b8c6d0dee1fec7378a7306ea23a444a8897113a06a429b81af1d921fdc407833f1b560c941b884e70756200406a83b1219644920d5c8f902f20cdc1a381ab14e623da0bcc8f9097a0d5c48181d302f223a225ec4bd12022414481850b066e13ee535827e897b19dc49b89030afa12cc19b852306ae24141b1856914f2082428a83331f0a225c44d8843109a3fe4734901b0d5a057447d88d92362203400f88fd036610ac1e68b40896318743494459895e1a5a20dc0a3003d064e22c841b032612cc5a584b10c0a0882258c54b097214fc205807d1b62117222cc19309662d2c2a5853f074639aa20dc1930426011c20d8a8b03d2453220dc4b3032611645a540df83d202fa026c26111b6045c02680df0fbd064e0f48193011e0b5e04689368327248427d83ef032608fc56a84b109da13dc20d85b9096e12cc30386e6832713b427b841b0b7212dc259853f097a2484545819305ae02fa25ed12d0dce1c842f988a885af12f454f82d7164112f616c82e51521064e25984bd032624b2258c86d066e12dc25c835705761d244b88981132a18342584995949229a41698a5693032a6c5ae82d3161925c65a68a9505a62c2227dc4f709da13ec302841a89f713dc2768219082a04ec04789368953023c0cf44598a9e15342a584fb0a7e24dc33d84a91c2e070407384589243010c8a648f5925e1224495404f84d2013a3bec77d141e2ef21c0c305070205342c480be91cf125c4e5849911f922ce1fb904e86070c0c62480be861b05948e54305860a0c3405f488382ce1ef242fd05701ea2c52124c24910be454a24fcd7f093e351a07dc3e901f611f2032c4f109ea01923e7cbf1022a2e02138c2711a011c3e01a803d03391c0e346825889d7164c2cc88a889d302bc30a825282e71914301879d0d2503163cb8882817f26847638a1b124213a44d380bf132a265c737889b109a1c0c0be91c7018a385c2aa81b1133a2bd40b988b3134505ce44d884d112e210c2748173134202fc4ca83370e1a145471d879f15da1ab4778899a89d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb3c6388d32864f21b41ab9131064e1444462835d066e0a9c041816d1a82420c1c4832f125a202448f432f866e074c3c489ee864f020c0b68337136a248c3c489b0859f020c7118311066e2aac87142c380d6179c0ac80831272388c19b88c5058624948718922858708fc0418e230d5a0c9c19782c306ca0b3c4c1432f935234cc66e833d1ab90c9e1ad82c303a626ca161c33703a60cbc37883271385075e259900282b3075c035835f06ae0b0c19b88710cf628ac3ac876502aa21b4041809b0ff202246408861015a456c13a85570e5a3b4c0c08393166a056412a41d780d60cdc1af8357058621c451587590eca020c2ec86c1014a2a9c218816d155612ec26781d688630cdc035835f06ae0b0c43885d9154e1b0451587650eb20294218827508c201e410d443186be1764360806b066e0d5c161887114561d943ac80a50b6a020c37390990b2a1a7c0a5843104360c6c0cd808f1e7a1612218c35f0bb21b041ab82c30eca01ac19b887114561d6404190990296155c052824510da085c2188ed3002e2c4c6d28c951ae233745cf84330c1a22fa218c2172132052c5658801027e39246238430827f42640a58da51e7a04fa2ecc40d0bb201ac19b835f06ae0b0c4388a2b0eb21d944368083043600dc8a680ad0bf2007c03c81688bf3020c01b914d0eb21d940a585570e8e2cd22ecc33700d60d7c1ab82c310e22a9c04185b5042e11842fc84cf0bb117e684e86e7159608f434f8a5d1da60a1458989831ab9176619b806b06be0d5c1618871154e28ac3ac876510da12ec25980ad04ea2aac0eb446181060cdc1af82c3002600548b682071c4a12ec58981d6881b21b412a42c386be01ac19b890b029a020c1ab886d166e1aa43b3856902e200dc74d920d213a0b0a0acca3d018e10c48c88acb02b22ccc33d827582c617e20ebc86d00d632546b88d650782075c2198a8d086a1f146d28c891ad21f940858cdd0d0e04dc13a82a286bf01ac19b8c6b06270d7c2da80830d460adc3738ee30cf621b41af85b50106380c3b286a3056e23542be86e719160aec0a78ee30032237412a875905de003c00a840d09a6147c189862301210c4e04186a30576053c15b88d504360c4c0e1440d888e3da4855840d0632086a1afc06b18960cda18dc089209502de2d584390c5a37bc05b42d386c629043ff833e82571aec4f7409d93e247fc4fa406b825601ac35186d680d70d5c0958083013a3a6c169812b013a197c0358083056a0cdc3cc8b1306a631141c7838d01da2912169c12b013a020c32f806b066e3a6c3488799129a05e4589813318ee22ec61e409d80d60c6c095809d06be17f47bc8936813b01ac17b831b013a1d5c3b0875f02560b4c2cc82b308c202b605280ac88c3184c23085d9003d184e103821b00f224da2ecca79126d118623089370e1e46346ec825488c3020c0b8801f233224da169c06b05ee0c6c3ab87610ebe04ac2fd8083166e0aec169893709aa0064007815107b206842778af70d2217c42cf86130c42033412a435f8a4e24da18dc4610eae1d843af812b00d6020c19b82f716620d7c18d867b05a615f43cc85d90c462a7461580ad815a0952311c57d0032054446e8c3704a9176610d8ed306264894622435f80d61d7c095869101060d7c7de44618ebe04ac32f806b01061a441af8fbd15560cda1afcb31029a2cdc18d8a9d0b32022412a81411da6455a18dc14d1c6a2cdc72f913b058709542cc8ed30479052619b839106be3ffa095c3570f321a143488757066e01ac3ae8aa305861d84095875f04aa029431485fb0be205246d2911d0b3e1aac61387b7066e31d40bc833703aa04cc6388d2a858b052c89788d91b6105262f8860506ae1e6434286910eba0cdc095806b0ebe09548b486290eae1d843a4865f0bf6020c2f380c7236605242cf86ab09e6309c8ec88112132052c359414984aa031c19b8aa3058602948b48c7512fe18a40aa80830c46480c2a986af02920c6c044887510c2051423080ed07520b1449089f713fe27a48c9898e86370cdc314814918ea19ec46b81c106b62aac06a80ed02be0c6c1318c910ca6358218dc98f131a262c846898684eb09841318c0e8307052c84c412b866e01ac1ab875d0eae1d8432f85fb10ca1a4413a86ab03060c6c2cf812b1616221218dc3370bb20c6c442418384ea1aac12283370c52020c4a989470b3e17645678b29042a060c33d4947866e31d4122877d05862a8c118862112d60e4213ac33718ea09143be82c31546251c4a98c270462188413a896b8aae06f40a1812702f1254e19b838d05162c4c089814302f1251e27983370256309c442cb1306a63ffa095c33718ea09143be82c3154618a404182310c4208cc2ab814b22b6407c5178179244a04ac442493b95ca1e52450c96b1539197e3ce83568bfb053c04182d31b060604556446187261edc45042f7866e020c4a942d3866e18a4041865e842b05f453a4183830605f480f406b8c06219410a81eb00d6092c10c83370d220b4c17b819d1556051c49d42f78312020c0a682f708c205c2169c21503d601ac041821905a6053470482f6842b01ac4328215049608fc10c86030f3e1a14178819d0bf9197e6c18bb3144518f63ca912b238101ae1ab879d0eae1d74041806b042a17ec125886d047e086432f82f702da) (ReplayFast.packedGroup 6 0x14c41ab417586e205d4041816d00d60cdc1b5833118b10dae0ba808306e205b4035836b23b631621b5c38b06e224bc035836a82eb0e2c1b8806b08c224bc496817506d73a0c1ab8371126e15bc0b98f2f06d61944268417581060e2c1b8892f02be24dc19b91db12460eec49981750c0615bc7ea8149210105d619b834701da14441538a731cde06a444b81c10fee05d4187446188c20cda298c06b1cad145e2ca858f15fa3bc227fc4f31fc512c6258825689bf1e643b444d99b4e026a251c0831c4511de9178254876b151426f437186e239b41c5437186e221841ab837100d617b40428fc509fe13e4041806b0e3e1b3c3b28ae70ec605c40a58dc30d250dc60358fc886871b1c36c859e86232ca4734430b80ba2cf217bc2750a4623620edcf4310cd070e04989608087010c12a419589ee12dc2f2414983a6057c48f892b15de248a05ac0970c1a076a04ec489091a3a1473c858480d70d5c3cc81c30cf6070c04e8245047e08943af875d00d60cdc1a38093016a255c4b383630f3a258c199819505a60c440bc82a5090a050c19b81490a663ffa0e1c09d047e1d5c3b0875d00d60cdc04187990386260c17b821d06160ad47ff879d16250bde035809d047e1e640e1838d050a08720e1c7990afa0274122823f0ebe1d5c3b0875d066e020c0e18383166a0d0c71582f718ea18a43be80ad0aae049c0d881bd02f247bc3574343813a08fc035821c8623290424888950a624602185c57d097206c46d78557050e2cd20e1c1890386154c04e801b20ae15f411f87570ec21d740418337061608f45028b0b0c520be4556430b8f32469449b819502f108d637d821e82d30a2410e4157847a164c02b409d82ae24dc04e815702d2092c3af87570ec201ac33d80c7046a2cc454e4169926e031c061808304961d7c3ab87610eba01ac19b867b046a05a415a862882af1e64049809d0ebe1d5c3b0875d00d6055c4b38195061605e20cac1d50169055e04e81570126255c05a875f0eae1d843ae806b0621055e05a809d0ebe1d5c3b0875d00d6055c0ca83118616167211ac57d097208d2185c0c70afa092c04182f7114208d60d88a45026e11da0cac181155e024c19b89630a2a13ec04d85d9017a21d20abc363016a024c125806b066e055c4aa8325054e39bc04d88971136031c3fb884d1d0a0c2c40681f70b0a022c10f4157816a055c3ce8337136a145427d81d5136233440bc4157866e0d1c53981d5032902d63ae80b50f3a27da05ac9fb13861cec1b1809312c20cdc1a3833312e63e1444a88971d92210c53b89ef09aa02d463889b306860dc40d4898d191a200205ac523012625843bb898d0542298c0bc409d8ebe1d843ae806b066e09540ef80b501261e6404e89c313f625841b1823502ae2abc4fb833312e63e1444b884314ee27bc26a815d21121ddc4c682a109b205e20abc9c3066e0d1c63889b3064a055c737423593f6270c0498961066e24bc3fd89b3126e4694210898d13ba024c4b089fb1386128c4f3916b076a274204ec799016a1d7c12a81df013a08d43ce8937062219ec0af81d32102128c8d289251262157447a922509210c46049842103a6246a174c5170a2a24c211ac08323b614441888337068e0a9c0e982e90fde24d204ec79d01261d843ae8337046a0ccc2ce85f9013a46c42e28855169e2eea04ed225066e0ccc04988a3188e2d3c0448147027a121406a8a47013917e62fc88a301da3c54606813c8bf346c426a815d211217143a880890286402c2568bba846b024c4b1823513e213540ae908909b216760ea817889b3148c4718a630b3a0e3211ac09312c607540bc8421169e277c7ba89d282af3c0444a40b58ebe095405a83370106136463781570f3a249425d8235066e24c427d87991269136604981550ec21d7426c892d0bfa246a26cc75d0ec205543f3809309b2074c2fc89608a230d9c4e1412b862226ca05ac1550eba0cdc1a384d50f3202d4049812b136227044fa88c312be29cc0cac1790352471a095c79d0f3202d419b812b138627dc4fd89b30a1e407413f412b816a1d7c12a879d0f321d740aa84d5012601ac285855b03aa05e44298df7102a04ac4ff89b512c6277c6238ab30c3640ba095c799066e2c4c0ea81790ab6411435d8195204902d63af8255016a1e743cc875d02aa13547db8df70c4604ac7de817882570cdc09583330d762f8c66d8cfd1ac60a84435412b83aa27da05ac1550ebe1d74041806b066e144405a867912f902d63ae875f066e04ac1d480b482571444309875f04aa18843ae815509aa0cdc329879902f2075409589f68ca71e643ae815509aa3c7c3af8df71abe188e3e189f08c431d7c3ae8d6e8c271d740aa851109aa1d7c19b85d9012625844ab89630a160ccc35d8d2107421e644b38b1f1ff11446288867a8bfb13642fcc421126d144619b875d0ebe09540aa879d016a15f43ab876100d62aac58e8cd917c224dc45780971c221ebc3ec881d1ada1a24210814309b22d2c0de8510816b348416f8cfa80df048c05a806e8bb3024c4af458581262562288c45b08ef11dc34a44d1925a249c497892b1252108c74a446182ae1f9a1bac1e901060dd43cd866b1a110cf6253833c88630a34696433d8a3e13441e185ef22250cbe1a48e74864f074c4e142cf81060cdc55583271c46)) (q (ReplayFast.packedGroup 6 0x31440ba842106ae2aac3a48be5016a483c6fc40438062092c0168155013a06dc43680930216001c11f806b066e020c021893919fe35c45cf8cdd17ca013460980ed15e6248c09f891f054e097443e40438062092c04e809300d6020c21083570e92395c5a591db016a2f92018c09d012602e405e808301862f7c016815510da08fc0358337189631ac46a84a318a205d41af8477038100b604e806b010600b41b8817518a20d5c8ed80ac805b02740358083013221b4049810b047e0cdc0168aab1ae233745928c5902da12ec018824b08422f9404b80b31aca0d5c2e284cd1b8a131c2cd8df8805b001c0168093013a3cec6688043049637dc1d480b6808702740358083013231440c4886d0126001c19b814b234a385c6688107033a010c007814d148a33bc55380ef058e34945658c3b0c321a4a0a5c3371556041e0358cfe8133041c19b8b13013104fe04b80231bf608b204cc09d036e21b40498007047e01ac4c18d71173e33746ae838d01da33fc609804d81320132021c23f010642640218170820f0d5c19b8b13013a21b4049808300d6316474d8d33213e31c4083913119a20b0c1678366820f01ac049809d06ae316408383651aba0cdc0418e9b1a6631c40038b9f10da35c40f2816d22da06347d884f30f1a1cbc65e8c57148e09244544107810601ac08391c902d902b68bc91ce813b0e2c33d806b10da48c40e18515015a04fc1ab89570296024c003809d212605620a5c845109239fc4218a4112ce44c42d786ad1c76255204eca99033a058c24281c3013a416c0a287c101d6007a09fd231066e02b4199806b0106257c35d867b214a020c05683372462070c28a895f12ae13ec4b381e50d76156c1998093000e01ac09f86b112aa0554378835d204a202424287db12a205143c682970f1d04fe04180ad066e48c40e1851512be255c27d896703ca1aec2ad83330126001c0358e4b0ca204fc3e0814b02b33924742414b89121374812413f815a257c0e19231066e14544ab84fb12ce28f404940ad821248c2055c84b1019024e04980b90156001c0358337126e026c0bc837122e6245c636819d05e234ca055c00700d602ac0938121172102ae049800700d62dbc0968bd4812724dc12583710063001c016c1590445001e04989370126001c018886d005a01ac19b80ad1216026c0a6835701560ed440040ad8126026c00380ad013e23c2056c0070062020c0cd8093006a369416280070062020c0cd82f9005a0dc40ac80930d82200402982750dca1d6409f82910439024e0038031005a00d40358337010604d406380bd0d5e052c0a68a45121619ec74286ad011647ac04989590bb216c44b04031805a001c01a806b066e31ac62588d5006204d405e80ad019b398c33d40ad805a01ac19b8007006204d46358c4b11aa200426c4031835e01ac19b802d18d621b411f803119ba2c9464a81db1ae100c6436802d00d60cdc0188cad05b631a2018c1fb06ae00b40358c31000e31fc55e823f18e60cdc6358c4b11aa21b401a87490eca1d6417780ad019a10cc221844718ca329401885ab1c66218c43387d91bd6236c1de8bf507de0fc47cd8cab06e20c4a0fdc06b005a0cdc635823f05b630e455081db8c1a0d5c3ac85ad00d60cdc0168c4b18d621b400380350e921d9417780ad019a10cc22386310fae076a0d7c26511d500b61258007805a08fc035833714da29bc5e28be5017208645ea8bed10da2fbc00382131785001e2d1860d04ba17340fd80070fd607fc11487a5108210940d7862b2466159429d40ab806a027c05540b590da08fc0358d7119ba02d46b2402d805a02c405cc23f081900b6058823f00d6091401683a9199d00b60588245042621b410c806b066e0b4c68f8cb71a461734306802d0b460954316886310ce21a43e9885d0f6a17a41948f5d000202e20fdc7dd0f460c940fd42d381620ea412242558c1a10cc21b8df9219a0fbc6d18ccb0bd63472016c21900d60cdc109802d1a2a368466485a3218e1f7442e8333246500b630685ab005a10e431688690f6a02e2122c23f00d633fc66e886d04aa08646b58d710b4618341098cbd0b9a17ac3f583ef086637e454640b790da08fc0358d7117ca33746b2860d024e02da11fc2d306e208fc0ac82d3048a05f416a84d0848b0b4c1b8823f048a026c044813d117a056426842d5917a071c146844c85a70d5c11f886d00d60b4c39e82d51f72056434942d585aa19ec035808305a63144230823f066e36cc72f8c4a85ab0d5c33d806b01060b4c6288461047e0cdc083816d18950b4e16a81750cf6089419b83470a3a270c4fb89fb05a624dc8d28c708a3b074c16a81750cf6089419b83471262249449a82d3054e24dc8d2892285ab05d419b8aab05aa13442f3851d05d2074c4988925123e34e449a451d931a270c4fb892f114a27ea16ac33702ea2aac16a823f00d6194429889c313ee24bc4fd873b0a3a440483e453182be489416a83670ca208fc112806b066e0d1c8d088951d920cfc1528c4a89a321b4035869285ab0d5c041816d02ea0b5436386d91cbe08fc436806b02b2387c34942d586ae020c0b685690966397c33d857d047e21b403583b511ba0b52230c23f0106388c16a40b3805a15fc6f680b285ab01ac19b808305a90dae27e85dd10ed05d6041837102ea) (ReplayFast.packedGroup 6 0xb1e0038d7c858b001c6a842c3800e327a15fc007192d0ad60038d00855b001c6bc4281800e317a13ec0071a4d09de0038d3484e7001c5c94271800e28d2135c00715e109960038d0684c3001c6a6425d800e354a12cc0071a09095e0038b6684ab001c5d24253800e32e2128c0071a95092e0038bc88493001c5c24245800e305211fc007175d08e60038ce6846b001c66a422d800e3022114c00719e1089e0038bda8423001c5cb41ff800e351a0fdc00717f9079e0038bea83c7001c6c741db800e364a0e2c007198d070e0038d54835f001c6cb419b800e34ea0cac007184106360038d0c82f3001c6c04175800e2bf431c8ef482e3001c21390c10686126a0b7c00704a2113c1294163800e09420abc0c7126d04fe4c681d511e503e600384270b220fa407c8b54823f031c04d40cf8c9e02da048c74309c101be57e8ae10f3d00c6011803106ee01741e58f9d009f3784108403180461d3c05480010ee6041c0188219004a013c082830100de07a405f89170e4a1a4459a913c809f041c3b98023000200c410c802506ee1d3c7ce804f017e245c180806f800e1e2c34891f51a1900960038d5119e232e40128b96809f07a4000403186ee008c05480010af61a4c34a8799044200e4027805316a2128424e847301ea02447ce84b90362155c01881e91c42455a018d1eb0ad9008e3398665019e455c00380010ce619c401886850d121e140678239023e2cac5148673000208e4011806f000e19cc083843711e604fc7758dc6827f001c2c0826b197d008e0038673000208e40378023074235ea037c00717b60e745f34023800e041c2d180010ce6084c21b81e90f6602fc479816f000e02541358ba11a8e008c1fb833500dd047e00381071a0e34146808bc9086e047c5fe8b2b027e32d41098b8507ee178a09fc27d11e5047e00381070b462f2468286fb009e32d45c2878b004622ca067c00700621e1434486850ce219cc000810704ae00fc08f8d071a0a168c09f8a13009e033c65a8309170904fe0038ccd1a0234145fe827711e618cc1098cb51bba123c24c8a16823f001c0ab80310f0a1a24342879b0ce6000408381e9017e047c1098633027e058c0b7cdc7073a30220b1c00704c2252448a8333172d04fe0038cdf073a335208fc007027e338c5fc8cb319c2047c864413f800e09cc12b803f020e058c660813f12922fda09fc007027e047c48a83331971058e00381631b16306c08f87c91c09058e00381070c1a168c2e685eb0fd6321c1f7843318321ec42f94157800e19c4339825700621a14000803f1426013c1104031800e19c433586730002041c68681ed03d22b8405f803119ce0374610810522be013c7298ba91b5a0ad4096890f122234ea06ec00711b625243ee8ba90f46084c10c92288063001c0f480bf03da3f5c3388673047222f45f58c21022200c46aa89170f720ccc06e4031800e02fc3398603207a1be40188c5f02de36ca09fc00717ee084c5ba40cf800e09c465a404f800e014c7fd908f04ad0096305804e800301ac01280010067001c129828b050e19cc11880cf043e00cc01a9150819f17ec560893a8067001c1298287014619cc34a821f21ba12748254001800e0094129867304b601ac3b9810700660a140ab80011a16307c66280cf21ca3642067c0070c0a17ec3488d8d0b0210cc21a8fa71b0d0006003860b027e2fcc5fb85d1019e197400082dd10dd04fe003860b027e32d40ac8cc10d22172c32e883f0f8d056608f84650b0e0a8a0abc0071b2a3084663813f80a20a02019c0250ce6130c3ca8555038a026a012c0070736001c0358253014604fc012803301361f2c0ab40339ff608d2012c06b027e041c3028033000e1a4484384af193e36546c48433004900ce003825300d6028c09f809b047a18242cc8ac11f3a17c4019815908660ae40038107057e05c40b18c9a82b3001c6d283048297001c26f4033800e052c035813f02b217c43028ac100661e646e984588067001c12980a3013608f43048f9d020e00cc0ba82bf02e2363464d8163092e2a5c4e84175960208f20b8c007020e182c12982bf02e2058c21990eb100608448f6893682e3001c63c8c9912262fcc7fd86fb156d058e2d690d703c500ce0038691210e12bc64f8d950f1a3624219860b0dc600cc15f81e682b3001c035809b04a6028c11e85930c3e3e7402b414b8f363e3a09fc00700d604fc0a58253014619c411e8b350c3e458423f850322ce1e320a5c00704a6028c7a7904a827f001c129806b013e19c41bb8b35027e2d4c18591b7043e1a443078744827f001c12991570c1216642c983770ce21d3c035809f08c603e47ce82110296003c01e8035057a087c181813f0ce2121434b8f890f32141457f8b01055a24da0a5c0070ce2094c3a7857b01ea200c25c81b117561fd457f8380827f04fc3488d0d1b2a2ea41138cc6827f001c5d28d8d1982089c68240dd800e041406e8c20820f001c45640b9812a014413387d518c102de0038252816b0fbc1a040b38b6a281a056ca450cf5027627c8194804f001c34786830d1a04ec6c48d0d1842364c6ca8027175102660038a7e8127001c1824083800e162417e406b800e0962021c00704ad00c63ef8900805b385441c4007800e00b40aa819d0062092c04e886d012601ac19b80830086))) (q (q (ReplayFast.packedGroup 6 0x3ad44e080d504de0a0c47187cb127a0eaa147c55f0456194433889bf091a0f7c85d884510463ad407bc5891379036e06d8673071200cc140822b01ee1f2c89182ed03a6248c1ae81fe81ef0a3c2af90bb01ee03b44238e771dce02fc1c481d303aa189c474428f8f220e2412d828f01da07541d8428f83a6448c49540db8f2226fc140822b006619cc06d870713520cb438086ed091a20b482a80bf0d5a1ad44e083671112324c04b85671bf1036e1c4855f09061e544df85430e62079485d88471cee1d3471386ad138222241b3403384560a041a780bf069600cc1c3838913520754378832d05ea229c2c481f3137a0f5c2498a5b20aa27043568c9306cd00ce1a780bf06960a3c4df803303aa0a8c17a40338abe08ac85d88491086211441183df069e02fc1a580db01aa03b47b389bd0c8e07a4019806a81b70a0406d834f017e0d2c3e5862f1b5e0a7c4d4822f0de20cb473989c103d2080c441428f8f220d3c05f81d505ea229c07784a50f25036e1a586510ce619c42af822b130a26fc24683df217621144118faf0dd626f406d858905e90a062f5824284f70ad43c2818c848727dc18e89f70486472413d42438456076c140824313ee144c0e98931051e12348df89e8851f27144fb855f216a211c73b906919a227c41bd808903d209648b3818c8503263c0ed89f70abe08ac8df89e9091a0f7c85d8589108a277c41188cb04de3ad2121c34b1389076e0ed89f713f2090c48181d1207a24ba121c9c31f1a45e47dd879706ea27bc05f816d18de0d2414041db8456074c0ea81db0bd224cc7c6890683b727f43cc83770796277c4f885b103b61ab43d58cec845708ac121903d0571090e88489d3051e2754121822b13a244244ac81d5237e23ea147c22b0796273c287910912b2425c4d5832d0de20ddc4e585611e3a261c1a987991376202405f863f13a216043d585410d5a1b248128fd7090a0f9c559422b93ae27440e981cf124e256411589d30ee60a3c29485a1145e06c48e3422b93a2073c386822b0dde274428a89bb13aa2564520889710860da405f84fb0666074c4e7871503aa249c2b486ad11f605f456384d52362385c7f3827508ca3e021b4c9bb1482226c42689d12386249c75d89cf03aa14e447d8e19188e2acc4e542a3914e2c9a115c77313a21d24121879f137625641b1834b03a612f40bc892704560a8c1c642e783d2088a161c4a50f3a19142618ef88573470c49342939ca63e744a18022848727444ac8ea513a2090c14989ab0547275c4bc80bf0e9212f47948813139e05541cb42938486275c4e88749065a0da47a484bd19a2273a121c9d10486273c14989ab03aa23ec4dd8b9500e202fa149c38711c60a3e0ea88fa848726ec35a89d10a2a273483f888f111a0754426884311f62bb471d89cb13560e1c3d641e793ee074c0e789311e76258a0edc3ef08660ee41af8300835f096412483f305e1037601a803900d5025e3f982b88007180c00180970d2619bc334844d1c61025e00186451c61000e3018097017e1c34161818d03b6037456b86370c823f240f3823900060b3c33783990df205b46258281140e0b9c0d740038b4e377c42c885b0fb21f1440e80031ec9079e2d3823b03ce43ec83187cd038a21041448ddf059d03760ed82c30b4e063405b869305120a3c0e28de30329025e04b86030d261a6c3378669089a090c02181ed18ce3f24718818d020e08e449b80dd026e0652121c24105120a3c718818d03b6079c0e28d0f0329025e3228ad7049a090c12d85eb1f9238c40c681e7126e19ec11c810b1f2603b44c1809721960a8c0ca8179059e1f8c3e48293038917e610e8289016d17ce3018fbe8bd71e6c04c45e98c8a3b3c0a545e595ae12c463345e386920e340bc45d9839e27da2e8cacb0f3a1ba22e6c17f1c19104628784fa87d740dc1f58274858305b416041ab882206aa28bcbd317a21d2c1254007800e145a2e5c007174516ee003876c8963001c2584355800e0d5216cc00705b10b2e00382ca8703001c1c045b3800e16ea1cdc00707350ae600382b885c7001c1714303800e0c0a2d7c0070e0504960038124818b001c062449f800e127a274c00709d116b600388e089d7001c27545ab800e2b0a2d1c00712e916760038e7c8b37001c6e34591800e372a2c4c0071899161e0038dd487fb001c1fe4585800e381a2c0c0070ed515fe0038e288adf001c5164565800e25da29dc00712d1078600381e081a3001c0684373800e0dca298c00716e51476003863a89f3001c77844e1800e1ea226fc0071cc91376003880289a3001c44344c3800e19b2251c00719c9126e003878a892f001c8294477800e433a239c0071b5911960038f22848f001c1234461800e38e222cc0070b2111360038c7c886f001c5964425800e316a206c0070b110fa60038660831f001c0c743cb800e30a21dec00723090ed60038a26873b001c700438b800e2ad21bbc0071ba50dc600386348583001c160435f800e2d1a19dc00706750d5e0038a7c849f001c1274021800e008211bc007046d0d1e00385b28683001c77b4337800e2cba19ac00714b10ca60038bc08627001c6bd430b800e35fa184c00717cd0c160038d488603001c6c442f1800e340a177c0071a6d0b76003876e85b7001c3b442d3800e3062167c0071b29) (ReplayFast.packedGroup 6 0xcb43788809017e013c73087d111fd05e647c89030002241c17a89370e6a05f481e8527002e23940aa84a882d7448452f86fa82b3281c2d9413f82ba159c13a8db11be504ae2928dfc81ef1a8407b869b07b61a5a07bc7550f3d036e25981931bed034e2a681d7068244b2065c0cb126e1e7432282db01961b341f4806b0086034c10c85e508ea36141cf40d38c8a1e7440582c30bd6000c301817309621862065c6450f3a180c2588572812f022c1154091917a1874218823c80e3106411540599e7224da02bc08f0455005e00b89e913ee07540e781d3120a258c49880ef02fa20042e481c7138a15142a78555045600041ad837913fe277c40688451cfe41948d0404f80021e645688add0c7e2b92019caf90001005e2ec80170066258c2318be913ee013c000403392c600cc02789f680930124065403393ee005c4c7822b0002123428989ff06da00cc51985350a5a0efa019c8231052211444c90bb0a5e431200bc033118a17644b1801700ae07f425e89f680af005c2ec8963039a231200bc9c500ae26d41ae85d912c600cc4fe834b118a27dc05f801713fe0e248e481e5195e05e4011863c802f0d2c53980590352005a02bc9f70bb2258c8d2831c809f079c18e403393ee271432280330f3248c44ff873b00ae27c42ad850b009e277c048822b0b62124c40686ad205e211423289b5104601c47a94091938a27fc1b189f71b6e02444f480d501da1224576890520c23d04422404f93ee013c9184057938a00cc3cc89ff0e7627dc3228569012e08ac02b86510cd219d4337868913d20d0c3ba82dd13be3ecc57e409780661e6491889ff13ee0cf44ef809101da0c72048c55d1b6e27a424489c506c60244422857103aa0ba478289048123271439d8e7f09c6243448e4057938a00cc3cc923113fe1cec4fb851300ae277c2ae8493101a40bc42289b510460e0c0c4807103920a7c14e8247041e08c41a1407181aa03f446589e880af27dc027c5ab063900ce32282db006200cc334866f184a48c44e289ff19da0d8c0bc83831c46427c0cd4033806219141f489f70d2e121491889ff006608ac02789df03220c72027c9f70a26271439d855d205e1eec4da403393ee12b418e40318c8a19cc76f8f131e3a0dc482080910e0a15041a3859f046212fa000c001017e07cc2f58243066608ac28c8071006638c4017802702fa00c44db835d0de20a9c0ea890701124724623899113d6202424689f309c215fc29190af13c245741eb855d05de09cc1fa8aea80631b7c2af9105111e075442688f72176311c4d7402f93f21b7c4d94027a46a1b7c095400183e60d5c1c48001004e3a4445381e90ade00c40278a45005e015c05e8ae900d5015e615916723bd013e30084de80630e6c33f9146805f07cc52287bd02d6396c12182ed19fe35d41378c12804f07a440b808909e6088c5ac8e8f07662b048b74001800200cc0388eab06963afa000c027126e013c013802f071207cc09f80010062015c0f484df0c8e2d6404f904a80af07a405b40319ba200c2000c38906b606542cd8000809f009c017838903e624dc09f80d50712015c3c280018efe128c2bd88010a8a153c0f480d30001009e017838903e6013c06a80271d22015c3cd878501b5015e0c6847304de099c11c82cf1aae0712013c817011213cc291813d028a20047e98555004e07a4111839b0d221e32027c02f012e013c04490f11d1e385c44591df032a1a44173404f805e0e240f98e9100ae039c07b824305da070c1148785058a098c1348235009e094a07bc79b06ea0634239874f0471015e0f98056812f0e240f9911f037e025c02bc19500ae08b204bc1f30712447c748818709ea025c36280db84860bb4114826f0589025e1ad87851ebe09ec13381c480af1e6c1768242805f07cc03880331622090c01782ed03fe0d9407b89b301b626da017c07103e6025c588894f02b23dac01781e900ad00be588802f22a1056603881f3012e2c4412181ef093e45441b240978bf6180c3b98ac1127e1a44342868b0f2a1c040f48097016e000403586e1177e028c12f836516b20ab416382b5048a09bc0ac425f9666415c44141f383e60a04038825f070e07946288f9d0d0a09941d08312850308ac03890bf04be0e1c2f381f303ca3f3c6288f9d0526250c3448bbf0736172c2108df883e706241c381f284bf0e1c0c48e3103e711ac19181e903e60ac41fe859e83b719c48d340f786ba0cb40ff40718e92076c84b879906ee0f2c1af822b00e20c0412f80f71361097e84b83770f320ee44d680f7865a070a038c071212e0ddc3cc80330456456412f849301ee26c41a486f1065a02fc3d586ad1169097e038909706ee1e6401989ad06921bc419680bf0c8a1eac31f86ad0d9240947eb84850d2d03de3cc83490b62184405f407184563c7484b803306ca26cc4c686f107960ddc4ee85190f320cb44f78809017e18fc32287ab0d5a1b244278fd71b7621ec209871680670a0401989c7212e26a4196879906ee0f2c4de83d312323592019c9c30066097a011c681004500ce019828101b60e1c14789a900e2449c4df4071865a1bc4115848d105a415405f86b51382074c03889248067036c147822b20e626fc24682810456146485a8851101e211c6dd8845104600cc06d828f130a03dc1ef8bb91196)) (q (ReplayFast.packedGroup 6 0x254011822a868f08ac53d82d0814f0764053433d804611f2085c10b2359051e085922c8203042c08041038216040a082c10b0209000e0a380028287050c0014145828a000a0b2c16500050236046800280ef01dc0014097812e000a063c0c700050cbe25580028653129400141398272000a09dc13b00050206040800281e303c400140ed81da000a03ac0750005039e073800281d303a400140eb81d6000a077c0ef000503860708002817b02f400140c38186000a039c073000501fe03f800281cb039400140e381c6000a191c35d065d0c7629b8fe8822f06c472c411186fe045a05cc11101710c4e2b585ba83671a840d9427f8a1e09fa185c64f07150a3e29f828e8603003c3a342f58c9e41ba0a5c64502950bbe1f7852a85d30fbc1ec42d987de0f52115c41d04550b5e20a822a85a3105c11542cf894208aa166c40904550b26205822a858f0f0c11542c3878e08aa15fc40304550ae6200822a856b0ffc11542b18c0a08aa046c08d04550ab62f7822a85470f141154293880e08aa140c40f045501de03b822a80f701ec1154087810e08aa10ac51f045507d61f2822a83b30f8c11540958a4a08aa028c59903e9002602881d9012a002209acfd90455048e303822a822f196c8e2410d85020002044c0890005033608680cd022e048c5d840cd96d204445bb40a595fa310c16e406980d218146fc40698b8a2d2c034851d011608842ef86450d2501a62e28b4b008e42a46fc851f01b6022c09a86c70dba1d6c3aa822100d238dc20e84ff068613f406680a51c5e1a5427e85051b8639440d883cb07260e6420f40cd9c36010a034cdf900d2033209ac08b008e2d2c6fc85c5215201a43228134823304640a0c141000504d628f82dd15fa38dc066c4ad126d01a60458069033902b6021896d0279029e2bd87050a1101a65a58df90a3e2364034408f825a049c5b54069969609d475d80470b8a42a46fc851f011636fc280808f00d204f405391fc80d336fc2808fb1203615442aa87410e7a1cfc6d485f7042a01a479684ad1f16000a047cb4b1bf2022c6df8275154a08541ab408b815a022c0478df8811702b401d808b011e3da2045c0ad0076033475d83d515b2022a066c0ad019a023c7fa40cd815a00ec066808b81161372066c03b07ae163c29880be815b191401d82a3052602f409a80cd1ed201dc05640cd80760332149c2930b210a8e322829300761372149c2d71bf10a3e2a580db08ad0a0e2f88b5e841f10641158283051e083c5c5428f87e20fdc5c44283883208ac68b8b8d07e6344a140c137002d07260e4821e84f7165425b8b4084ef126424a89dc800327e40ea8003039e25942d581cf12ca074c49981d50006311c4f589e10aba122413b822b0002144c5009193132246944db9195205d09de0e7896503a624cc0ea8f3b000509ce0f48e3084ab0b2418582bf05a209da10cc23104a9026e06e8139043202dc1458d77013505662f885fb02b20e02134cde5008501a61ad80d91b7201a2133c349202107863268dc503c1098e3e7812d02362dc208ac263025a0454601426396f2046c5c74173825a0454602413781961e7432283e904c61b440b980c3017a1c9c09d81371cc619ec56288a082e7099c2b586450f3a180c0b9869b098612bc41b893684cf1e7413186cd09d615cc49b42638f3a191416d425f8a4e08aa0f1cd1d074e078a12bca990cf5095631b80b6848b08c405b4243984a1eaa056c0ad1539033623280cc8473042400b42359ab607fc1668d28841f34441fa8d1683fb073c4ad41f3894e08aa0c8c24903220992090c12d0242092a0f7c249024e095a086cb87179604345ff41e7874e0ca20e6c06b1686058a0e2c79f013104f609e81c48393409c14381c596c2000a0e1cae50f3d06560be80f8831b26340e78950830f04740c38258823b04cc08e81fa825f0634097419397be03e20c8c3f505e104be12c812f04910636099812d04a9061e08d82d282f30c1412883f104c10596256822a81f329146de407d85b233f202cc17f003d012603e822a80470f8411540038046240c25e80231212240c47c8363009202fc47688e900b223f42ae81cf11de05f400180170a2a13ec248890111ce12242b48ac711fe217c6db83c90719000e47c8023009202fc47688e912120d8c294879d00063f1c2f140598046242447c83630092016400b80bf0f3a0d04321893700061d042f18677089901660118049017e242447c89030a2a13ec52083331202225c49b809b10863fe43568edd146e0f3432184f908ca2bf47ad8801041232341c640498046242447c83631206026c02489010ab605942b5805904560d5400b8a41092224dc44a848d1b7623fc78c864301f236d47d68461008236c42aa885f02b6396202cc0590135059647c80491202026c49b8059004623f4481850b0ab6242439d83630456239c7ba8491205e055400b8e8b11ed012675d89368047026c48180010af623e40bc8901079614f44838017126e0bd428a804911fa063401181651f5222348d3818682cb05f400b851f096615ec35691af1112324c0b28545033e3d6c3c18ada831b14f42bd804911fa05f400b83cb120e06348d781651f69063628a8fa9111a45cc0c3c843112105e647c89030002156c285817906ee425c78e8c5311fa0d4c47b88f3002e) (ReplayFast.packedGroup 6 0x97418282c503ba1a741d7877080a30aec0b48779036602fc06785c3005640dc57e86e70d3e075c028816903d61ab40f980190ad62dec2c0849d05de062c18f8321040222dc5a4850885df005c28c8b13208a1c540ea88788377290405341b380a2033c2e1802b03e607ac17480190da61e740f585c30c9e16740ba85ed062617d437e80c10d26230433d405182d20144294877880a3033c01585c3206e2bf401581f309de13b400c864f0086110c05f8183002e0bbc2b5858100a1017e1a480a680a3193c021819d00f204246d880a71ec2257c2088966805700ac29181b28057193c01591d90896010a015c56b0966033c2e186c70d9e06cc15d80c10896134c13a807900be00ac348831880571d5413a864f0ad6391c05f86cf019e1b1c259820b040e080c1a18b1300a2018c2e68d43037600ac58d4319836615ac15d80c10896134c13a807904410146385878100a1017e0bf864f0b3a05d42a48a110bc20fac34985db00bd0aee327804283671de40b4c64f018e010a036cfdb0ef100660f982bb119a006415d856b0c9e01b43a0873d036614ec7118de7002a053c0b484d308b204dc81b8ddb016622dc6f48319043905a603682bb1bce053c71187410e7a06cc00c86a30b8205d450887091bd21774327869280db0aec0368441016a05a48b8857d09b105a615d85c105d2011c26840d3811219ea036c01905760cbc03684b90966152c069910f0c9248346d890330ef101b61a0832f0576193c00b81691bb601ac221857d021201b20b4c56b10e2134a00cc2bb0d460f6c00c86e70a46055e3bc832e80330aec00c875509de13b42e188cd0c9e110c035401987b613bc27686a30ad6193c2d183731756379c00c81570b6a170c067823d02d21a4a0abc59d0c9e1b9c18e84c502ad0f6e32787230d9e1b342948de7001e0ba40abc15706250aee2b5864f000e0b6c15d82b707c20f6c05284f10d221a247cf43e183e615ac327853b1d42001c15d800f002a0adc1ed82e90b0a031c1f08f350ef10f86734810a87b702fc1ed85b90b590f6e0f6864f09a2171a1e3c03f04f1021e04383c687b30ac402b82e687af37140ce43d5811a0ac417343d38186000a1e6c0ed02850f2607a82e4878f01ec00f43c5845e09e20d2c123142905867ab801f02c201fc0ce405980b2069216ec5410aa20b72018c79900610f0e24c89e6877f076411543b38892405a1d8c0971eb10e7e80b80c3073d09ce13981cc875b03bc0a243a1816e11540b1439f8006023404090168733028c13c4397917a11ea1cac34b014d0dfe0f9837b8c8e1a521bcc023059e3ff21b3c2d7011608aa1afd189221a0432172c4270679029e4e181d3014d0b7e0768a50830303b41af83891ef5029e05389c282230e5408840a7924a07540c082df02c2056c05389a901122adc0f4820706d20d9a16fc089033906064cb80a7135202244e182df05ca27041bc89bd03023d640d2801715be097a1bcc32f0112000a172c089014e37d44d442df932e0de404480c7137a02f40f681eb014e26a44e1837b0442081c1bf89c11c1e0e2c7ba83b90b620b9416f830487170594038437f8a4609d479a437b9386022406389bd014e26a430182b1002e2b7c6fa89c086f302244cb80a71352270c10d8223040e179c1b380c7018602f44de801f0b5a1ab430182b1002e2034199887286cf0d9c04484df02790dd619986ef0aba2d5c365815506e10da605e801e86cf403c4ab80ed14a2029c4d44327818e0bd2123c0ef01f103ee039807f02fa03b407c40c58b820ba2053c9c303aa0c1c4e180a7138203140008327124a091c4e480fb039e005c4ab83690a5205f45a281a500fe01cc07c4247864e249406280011386029c4e0855b048e005c0e7832d0de2255c81d8e7302fa05544408371109a42ec4df82e181de00ca123c327207a2492062c9c306ce031405389c105c2270c0e7895702fa091c4de83711eea16c435682e50e52265a1b8c25f012e067a123c9c3039e255c18380c706ee193c1b4832f162d03164e180a71382142c183815503a62494123864f018e073c4ab83710d5a28946dd887b108e38ec29c8017090a031458b836886e3193c77f846506d1091e4e183ad014e27044de815513863dd4068c09704be3ec2053c2e1060e270c1ba856903a6073c1d2892512ae148c75d817d158e0dc400b85150de2029c3568e3b110221340d0815d1c4a03444de88b515da203424289bf012e008c16840d18c9e031c7f5845f003e154c0738800814f15a40be8ac71d76148c25984d523623a6c123873d1dfe3aa40689017014e0292123c24706d10dd64e182e11c62074c0e789251432255a170c9c303aa404417085110a4605f404481a485c3270c1d689c303aa0b844e181d320190dc60be83658112069a170c9c11386142c1838017065a07540e9892506ca272407d800106d2091c35682e11ff2121443d8dbb1c5a0edc3228107239a10d44de436982fa3d6c0e080ed07190d964e189c1065a07540e989250de2156c1b280ef137e0da4000814b06ee1ab441e89bc86d3270c4e0832d03aa1bc435a8a390ea641541db8625090a12244de80c708b50d9637889c3006620044df85450b02000435a8a390ea641541db8625090a12248e689bc86bf0e241af4363812e05121afc0ed038d0d76011848086ab)))) (q (q (q (ReplayFast.packedGroup 6 0x4442e2804700de0ba405a80af1dba04fc05d88d880df0ac40f480570222031405a8015015e171402380bb00d2036c11584fd03ea1a6c1bf879f00de3f5c754812508a6032c02140c5815e171402380bb018a015c09181a50a0608aa062c111016a02bc2e2804701760ba476e88d9027d02d63238110815f044432381e900d202d472686e505e6044408285c5008e02ec7ed80af018205a2057cb17015e033a05ac1e90222011c2e280c505d202d42b386c31c8a05448c78db0818b171402380bb00ae048c0624151802a2f3422e4125962e05446d8411183d2171402380bb202e015c7ef8069000202fc088801716261adc0ce8dc502270d3c12e411180ae048c43083d7142901a60038068820b02240fc85c5008e015c80b82e900f202ec0be8195034205746d8896d0c8e010a07fc3cd01da02f4522814500ee007a07bc72b0572142206bcc2509f1033e8f5801e8197090445e8118818b436c11540b398ce070a057c04301520462052c3950001024610883a71705023e19980be80b71a9490b4051815e1854021403f966a0e5a010c68f04420a1c021401980b603fa00ac5950b16001c2e985f10d2a3f5c33785dd0f3e006422d806b008e005417485670b0d00662e980070b2a162c2f886951fae1e7c2ef8ea70b1630d42f886950cde174c00385951fae1e7c2ee85db0b260a3c01f80c7018200540368779016614a428486191a86066426c4015800e025416b82c70a41001e00385f10032193c34a8019000e005409b864f05ea0b7481b8b63098a0c2c1e7842b0a96176c2ee8d4309b1005600c8007186a162c2b5864f018e032400a82ad011e115c02880210ef1023e0038019186a00540ec82ad026e193c16e8447206e085416b40158032001c32780c9018e162c09b856b0b0201b400a903703ae03dc3bc8b7b0a46023c2f88694811f19bc2ed85dd0166142200ac0c700da032406080070b1615ac2c080190c9e13e44b785f10d2a19bc2ed80151182014605d8778802b489408280d70722308a003c0bf003215ac3278015000e13e416e8465014a384c4b7832707a217142db80c1019e1a5445e809104ce061a00ac0190c9e00540288b6305ea10a41a180c5008e01aa028c015026e02fc00c864f018e005c0288695011e199c03680a706660d2412840b38afa041406b8a80811f006402880c9002a0d0c09b8017017e029c0628333069205e2028c5b515fa16743428051011e193c118911c811f01442da8137002a179c06480c70d5a15ac2c080bf0032193c05983430b3e0ba434f91cd011e005c06480c11aee192c7318b13051625ec38980cf02aa21ec0ef87f100be0baa047c137017e1de48778b1306a60e3c02f81fe80a316d457e859d0d0a04dc00a80c90182031c2b58581017e0064327805101b20e44047834302e208dc08280d718762c4c605408f8ad60064327842908ae02d426c406d891e0f0a028c5b515fa04dc0eb8015019203042b585810c9e01441a1823718760e341ab40518afa167406380190ad6193c2e884291756115c0d880b5098a01b46d8402b93ce04444d940158562006432780150d2a19a41a1802b018e193c00c869500a2033c14481ab043d014601580c9018e193c00c869b0eaa15ac147877900ae097c5bd80710456111c27e85570306067a015c137017e006432782690232023402b8aab022500562b585810032193c34a869b00560d0c33e857920263eb421382e505860a8c503859f018209ec0c18051002a031a028cf61079100560da801501fd00ae00c856b0c9e17441638f908043015c1df40198ad6023c19784d1036600648e58778803306cc00c808f0c9e04940ba80210d2201443aa84d1093a0cbc065802b0ef2132425d864f00d60304092856b0b0210cc5bd827500f2087c70591d302d6082c0318d4504c63db41c685090782036459d41b38032023c327812502ea0084028875500d616cc0c1824f088505d605f914d05950086047864f00d603042b58581065e07cc06580bf00a21ab401585a30b3a00842a6873f128205d437382ef0b6a17fa0bac6d9050614720b4ca9906f9032e3ce80510d9a006436986cf011e02fc0ba85ed0581023e197802b0482032c028808f0c9e00ac120856b02d2117c21385530a8e3fac0f585c300321de403c801f150e057481b86e7080a1a7c2bb41ab80ae1de2047c02b048205a4327856b08be109c04785e70b0204f40b5822083170a844c6408f805609040b482e30d22023c5e7416983d600ac12080510b8602fc00c864f02d206ac1748eb1098a07ac120818b0ef210dc10981eb04820c440d08b1302f620bc093811b1759062e327818a83570a4c164818b8ef202b67ed819f02f602b20b4c051016a07ca05dc25f0a460ba203ec8b70a1101460f9832f017e006420684f90e82193c16e8eff000e00ac00c856b048202ec0f68585014a0ba4028822f00fa05a426a877882d3489405f8e5f04122c4c1c6823480fb442c0d58e5e80a315ac32782dd017607b401582410b0a0ba40288f55002d0146003856b03da029427c85490056153432784651282081405f80a700321d242198e1f06660d24083858310c601f413e82c504a61f4c1538cb0805700642b5864f0e92033c0f9802b00a20b6c16e80a7017607b417480bf026e1a44344801706660d2419d826104fa) (ReplayFast.packedGroup 6 0x16c227800703d209140238ec3184a171c54240698be21a4412140638db6001a02dc069093a00743bc81f900b6011c323846f00860484400806303dd01a600e877903f201a4023864708de3d6c13988008097012c878801e80d3016c023864f0ad6117c59a804280b7011c02d864f0ad63fac2378007003a158c021806903f101be0fc801c80b700740fc805b0c8e01aa02dc047003a016c323846f008608bc718806900721de423b828b1eb501a65d38e6280b7011c00e81f10ef2191c2378043174e2002006c00d02050076197801c80ab014c0709057003d012603f867a8077191c00a402d84be025c168401d8c8e031c00ac0a908b5004e02a810a800b008410c8013000a0a6414f8015043600ec85e882f0702133c0ac401580260072002c0050026008410d8047018a008410c803b002a12cc02490ab011600b480b8163042a0afc34c822f0166350a024c4b3007615f402380c5004208641d08e1d045e2f7c00e807d0bae28c42cf8d430d3e1a9c041401d8042087200ac03b0afa011c0628021043201bc85e82e91c1e08bc34a809d05020afc0248451088a193c5ef801f0362016a002c013008e0314002801d00760ba400a401d8042087c00e811f062d0076023802100d600740b140058026011c010800500d20e84145811f023101a60108005008e0284145801d00d20512050c1630536010404f827901d219ec049ca99003d007611d828b0231001602380c50076001480b801580ae19ea002c021002a058c117806b008e031410c821d0c9e11142b3803b096601f4049915b01420e3c613887f003a2c0c00f855700f200147a540a1896615ec57280551c2a059c0f2409380fa159c01d84b31d42024c1c7857b15ca015400f85b3029e175c50340938c9e0e14613887f16723a4c5038e15161e00146e64015808e03140108219005a0e8422a844705161a5423f801500fb13142638092802b0b1c0608455007612cc023807d071e309c43f8e93002a36c41278054802b00740c282b3002a167a03ec0c70af62b9402a8db1021605ec2eb807c805b00ec02380c5202e32a404683c50535004e02380c5004202d40168291050a058c1d090170142023400982788143008402380b5005a02841488047004202d414280470042058c06581f90179032e1d0826d02c502d6020803b02c60a1c08c402d8142032c02380c50042086410282030b3e033c01680cd01b608bc05a811f003e053470781e102ce02fa06dc06f053a095c59140cd808e085c34a8455047632a414e402d80420864102859f096e080c0358163045e02d48ad81b9005a02fc0668424805b001417f802c819b02fc718864f03c102d60498a070c9a0bea050c0cb008e03140108219040a167c066828502c60e8406d80bd01421a8407b40a185220a140b18041018a0e8480b835d00de08142cf84b70afa02d405040f7840a167c354808281b7010480b804704f203fa066c047004235dc020803b02c60a1c0668140819f008435486a104aa0bf2065c047018a008410c835b040208144c18ae5141103162de85b70d2902ee14680b68143010413c80a121a100665ef8018816b132c2668092815f0c54041406f816e0e8c0b14047801e0b3416480458042088a007c021001e011403780b6808b003c010804102c5003e0238021008a003c05a8301001e01bc01084d100d602bc16c813b04ad02d611e858d09a2405a022c04700420114020803b0b5e07246e7806a808b011c022802100de007c268806900d6405c58c813b0b1a163c2e0821f047a083415e83028027003400980b50ef1011e0068046816b06540fc404780de008402380bd00d5011e03780ae808b01140378047015f00842688068808f00840579087008d02be022806f01530084035406f8b7a0eca034c06b016e01041cc4063815201860298102808f04ec111402780a6042a010c06f0ef201bc057802100c207a403480bb16b6009c30182210bbe02d402385c50256036c06380bd1696405c11585050a0613f403180f7003e1b0c265859f100e0dac7af81b11ca20e4a05dc021015e01bc12680b58ef2000a030c027008e171409585f2804f02640f480bf00de01a42e280170f3e2aac0308e031c6209f433d8fa3014e009c6384061817e2aac00b8001017e1adc718825c804302bc04c81e900d2000405f806f016a476c01080170f3e1adc34886890442044c0f2806901b61b945668dcd098a1e5433d838900c1008606d806f015e011c2e2812b00420264390867b0afa1c743bc8221128a02ec5ef8d430bc2091c1f640bb817a038409e402180de19ec2be80af00de07a405a91db0122011c2e2812b0e1a02640348001017e036c348868904421cac2838e3104c208a412e82c50d7a377c42087e91b3a08b45bf8021185902d602385c503d201a40378099017604ac06d867b031202d42be81570a12405c15a40bb8f3e1a240f28f9d0cf502d637f87070f3d02be03780af02ae4332057c5c500de011c3bc808d202e0ba42b3867b018e0f342c340ad82e622c202dc5090aae1e1c02d406f80de07a40568105034e2afc0ce406f815a0444037844b0892171402380bb03e6180c02182e91b82442c11982f6815b07a40348001017e005c35b811100de112c22485c5008e02ec19781f305d2041405684cf140604b40938b6c80df)) (q (ReplayFast.packedGroup 6 0x12343754027800e456485d80d0803b001c00681fc8023001c006801101de3a12008c329001a050c0a28035002100563d380f88023001c84080591d090036008800d065200540698144802b00440a98011001a03c406c80eb01ca0ca40e7867b031a007440688451cfe005200ec00701d60394011809704be00b4001822b0082024c18b401586be19444248843002a005c044806c802b145437788df0002191434a85e70e221c648ce86ad011e2554232804a801b004400681cf12b90046006855d002203b452880a7002a27b400e89af0e76124c289902e802b03b45228329003219d40a18035147d004600a8011065203bc00c8a45006a009c406884503a639fc026805980e60652026c15f123e28fc1b6865106bd009e0778329067a154c2178e6280230054006898b13da0db4008801d013e039c0e9892b02fa0dc40aa803d04ea007c4f2815b017e068c1ba810c803b00ec7514011801a27b44c5836d002a1574249880d108a1ff473f835f0ca20074053871b002e04dc000801106960894251401d800e124c1b6855d1952074c4958027003a26ba013c0a71eb21c6c00b40158afa00342ae801501de039c4c588c9118e27b41b68027060e029c0c4873b009a124c289880d20c21c6c42288470dda1bcc37a80170ffa39fc73b813706be000432a834b1f5243dc31285a90086215c11291570fda0d1419f8593035a22dc155894b0d7e2792026c1650006025c7514027801a005407789ed13160db44d7801d02ca000c04b8148803b1bdc2ae84930a2641840534015801a050c19489ed02860ca44c5836d02ca20344228e7f06be196432a88491032144c46388c9027a019c242855d014e401438d84e50de60fea008cf6f135e029c0c4834b038206a41ac400d801a0054013801101aa007409e806702860594289880d1092206487f84891e1a211473f800d14a2029c52a804d1482057a026c5a501aa050c0b2880d108e39dc00b813700021cd41a58fa921ee1ab431284390086145c18482851bc6079a013c00d0cf50076006867b001a007400ac1d3002900760db84230aba1224058800d0022035400e8165101a211c40f843f0c4a21143fe8513027629440538a55018602f473181a9009a000409b8465002e1ab4176904520490076013814503a619ec01a80ff002900460068489003a05940e9867b002a03b460083a705a50036244855d001a035400e8165012e000c05880590ae2136c28a8f67002e2094008881f0879016600e84890aba21144238823103e3d9c41583dd076e00b2006c4890846157401d8513101a00741ef8845108e21243fe88231cfe207c4218469004e018c415843f076e0ee4312805d0276073c02c817d1002071c05381a906b60134000813708ca0fa400b86ad0d22290471d89f513723aec1c1800d1325013639a834b193a0d14138804d04d501664af8a990a46030c05e805880db04dc7ac800114862552031c0b100bb022409e40278a26050c0588026807705941b14027901a212440c8847103e211441184930aba108c00e8fcb087e03543288625028a22ac34a401d8156232a00cc3290759005648f91931269004e04b8123008a0046091838a801b02fc13783490321001e00880070075002e005800c800f00743bc801d000e004400a8647019207e400985331aed004e0608063003a0174003867500da01bc04381f902f601ec06480f8800f018c00e800700da01bc06080c90ef2018403d808702f603e40fc400780220054323869b000e01745718667186a01bc03180010182032400e80130a5201c438e86d5003202fc1a7811c8027004400a86470d36001c02e8ae30cce15e403780c10192007401380710e3a006446982e509ee004a00cc579003212d423c4027803a13c404a802711a501c600a88931cce3702037c015008a018c323801500220074107807100da126473d818a80c7004400a801d00c6088c0108b9b025a083a031c0630022007432380150d361de402e8785000e1e7c037805d002a001c1cd838d0042084c6178aaf10e2173c88d406f80220074323805d00c6030406481f917be0a5c05d8021113e0702031c01d03f2191c3bc80c91aee0174008839b0042227c7ad405d802a00441bd405b83a224ba00ac603056201bc00e801503aa001c0088eab04a20ea412c4015802e001c00e849902663aac1148357038a0cb41c389b2800f0044327800700b6005402e82450be2035c55c8afc80bb07a40034015800e07a4008864f002a001c41a805b018215ac1ce8063000e1b74327856b002217c41588c2505d23e4202dc0110c9e001c34a81e9073607a42fc402ba07a005a008c05b00560324060801d093a00440ab805d017e00040ce82f722da42640bd81a7002e1b9435b8b9d022a2c4c081864b020101760ab805b0182113c0648079003e05ec25c8011017e07cc24e802b000200740fc857d01f2415c0d884431ff6026c14b873103ca029c349834d0f3e3a340aa82f71062230a008c05b093a0324060801d03d205bc0f4877903f2004403e8ffb0206017455b407d832a01e41118691015900465d38d770022065414284f100f22a0a034c1d5131900ae02d8007018207a4034842d0192007424e81f306ee1a440158223043a081c00f82af021500ae0ea89fb00562632034c00703d2016c227824500d2) (ReplayFast.packedGroup 6 0x3c1e5814b0d5a00744ee89b313de1bc41968a0b02aa04d200ec1d50005003e00181d5014e004c017800e8033003400480a7002605f42bd80030ce200cc00c825f059e008c1bc803f0a82152c2a98581185a14247ad80010f060d2c1de80688033001c053800304ee00640ea801b80020024053801302fa00bc4d980bf0de20cb42cb8486803300243cc814b0b022b4402786ad0ab21bb438080bf08ce0adc812834918e2066a009c7790005003e1ec80be801b000c0fc800d0f36005c01880010ce60e2441d80bf03ca3f3c19987950dda029c506802e801b002474c91e707123e92004c1f90007000c0698099000e029c00482e1000615ec3cd879900020d2c006877f07121e140078013039a04e402980e1037a00e42df8051003e12e42ab856d0032025c8f582750a46405c26b4019800e000c0098139014e00243cc8001069600341c3879b002e0b84176825121022a5c0464013800e000c05380090f3200041a5800d070e0e243c2800f0f36005c0a1868f01ba01ac8668075032a0bb41da9080801f001c6548035148a022403a8e910836128a006c007000600346548035162900360018009001a00e402a8b14801b01ac0b186170d02006c0c0823c8007000c1588003008a0e2a001c003001a004c00782f107520c12007c007001d004e003800d0006004c007c00f0b6e0f4c80b4013874e002468a87990149003600983a7074a1f84010800d043d004e001801305e20994124800f07ee0962009c3a900060884182800d800e003c010839f001a051432082950735000e1db8003002606441d4826107ea0242009c003076e0e9c1d287e0800702642f383b700121e6c3cc86910d0a005c00081450006042404f8395035e0ea40538735143e004c8d3867b12be0bdc26c401380121a4434281450d161e6c00b81090bce1e640008395020e0edc0d783a90ee6004c0768e430049004e003895b12c225542ae84351c9d002600c80090cf5003600380c5073d0026006801912c208e40068029004e00244fd801912c20dbc009801d131a00b407580e5003e2a644f781371eb2058400089b3077602fa016c00713ba279c54b83df0cb6004200ec0070052009c009800d13f600644b0836f13ba002406a80f101c603a44f38a97003e108c1ef88cb02f62a640088825104e20a44f78651103e36ec40c88990ac2143452683b902aa10ec1fc819f0c4a179c294801d0f3e1a4a014c089003219ea013c0190092001c009800d13f600644b089dd001203541e9832913ce232c4148899039624bc00e8001143a290c00b8f591365007609b80a71482005a009c00d0032258408480170026428a00cc007001a27744fd800901aa03bc07080ed01ce279c4c6842306da196c1af8899105211b446584850032030c00f9057000e002406a800d13ba03bc4f389fb01da26341b6865b06be226441488cb003a009c05f8331064a0ccc49789b30762005a013c007001200344fd80ed131a0db407789e70cb60d7c44c80d513ba20a446583d4803b001c00480e701c2003400f81bf13f603b44c6836d01de279c32d835f112e226406a89dd1052232c211846d090a11c427384db003232a41ee87f7112a36ec00e8027022e059c4f783470ac2130404a83b7002e0e2c2f39030804f001c006800901da27ec4c6836d01de279c32d835f01aa277444c88291196108c23883dd037e039c070801f097211b42428019037a32a405f802700520d1c12f816c8053001c2be82151a860b4411585d50b6e00842668dc5024613a40578ad2804f0dc449780a70692063a00ec4b90afa27ec0aa8371022e3d8463782a513de0c3c10a8315136500660468002801300344fd8007001a15d44ee88d1004e3a5c00c89e70846007452880a7136639bc37b8895112e226444d88190f7e1fdc414802d090a05947bf83df1f96194432b803b0082019c09d80fb125e0cac0bb851b22720c3c3d081970552294c01480088083001c00e8a511366029c73788951136225c40c87f70aea1bdc0168165113220a44ee801913ce108c2428f7f1f96194432b803b113a203c39d8e97148a04f40618005017a398c00f8545035230fc79389ef017e0c34497832b02ee44e41d581f71d56019436e91d88077001c0b28ec9014e1cec52889b30032279c74b89dd007604f40618005017a398c2a281a9187e0c8c4f780bf061a24bc1958177067244e201dc3df090a26cc37b81b70aea019c09d80fb125e0cac0bb851b22721e8478680b9074e0cd2016c00714a226cc00c89e713ba051407d892f02ee00b454b83df0a361e8419b83a715f500b60a28143006a03fa00ec0070032279c74b89dd131a00740008733241600b200ec137002e1bbc00e402d82ca050c0a28035017a01dc0c9401d800e277400e877b13ce00661948019010201d400a4027801a25848518109002e02241b2813d02f605fc38783688023467c1af400d800e00347428007001a0044840401d82ca02340a24011800e0074006801113b2278c0be803b038e029c1ad873b004e0b7c5e38988804f001c00689e3003a05f4053873b100206a42a2803b0a2600444ec848d1eda26b407d8e6f205e051444a9159008e3b241868323017d0076003800d002227644f180d5003a038407680e713120db432d835f1132226c414884d210205f4013827506e2))) (q (q (ReplayFast.packedGroup 4 0x5c09b8001003a277400489fb000607e40be8ff3001a0d3c72e89ef05ee3a32006c00303f205f400b8529000a096c00480bf034e3a347ab82f9006e0e3437f83608017007400489fb0a32002c4f781bb000e001400e800913f60db44ee8003112e210c02380130a4607e40be800d1ff21ab48ec8c93000229c405f400d86663b8405f400b8016001c00e800913f62774002836d02620ee42b0848511a2233c00182a1148222e41af85350e721cdc32c800d109e206c41987711041003602386b90d76215c402835105e1002e003801d001227ec4ee8895112e36ec421884f149a09fc35681550e5202fa002c005003a2632002c003003a07e43bc80051d56002c090800f04960924094800d00ad003e09383a9044d003600382590496051c08780fd03f5002e00381f90ef205f40798279006a00f40978497033e03f40a3825e800b001c00181f90ef205f407980050e1e09e2002c01d001227ec0018137002e07e43bc817d01e6191400582d5000a164406f80a70ef207e44b984110692049c08d89ef047e148c2b48c8d09a5002e00380b7078e010a004c0130056001c0068009014e004c0be8003001e0e1c84b81db234e45cc0e38e5500021a24005806104f20d2c24d400f800e000c00c800f04ee051c0ea801b0f32078a007c0070026) (ReplayFast.packedGroup 3 0x964000805f017d000617380070006003413b800b000a0a8400e800f136600041968cf680030034002801d001227ec1b680010059003e04280790016000c00681f9000a007400489fb06da00b45da80f500290036003800b003a2774001800d0916279c011800f00260ac402b822a801f0074001825f00b50036003800f003a00344f380230016000c00282a1001234743cf877904be0ac41b3400f803a00344f3800b0006048c0d58354801b001c002801d001227ec1b689dd001a000a005c007000a007400489fb06da2774001848500160b3c4f3800d8cb6299427280108017000c3bc80070016000c0a38001800e)) (q (ReplayFast.packedGroup 1 0x240008603002e347434586850f3e346468d8749001e31ec2b285910cc6028c18d8b8a801f07a405f833319ed00060038003001a09dc00580050542) (ReplayFast.packedGroup 0 0x61de40038003001a09dc00580050542))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26817 : (runProg 6 (evenMask 217) (s26817,get4 s26817 0) p26817).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h56 h64 h78 h81 h84 h88 h92 h93 h112 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u96 := (R u32 Z1625 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26817 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3593,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z967 84),(R (R Z5192 u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1866,(R Z7112 u88 88),Z1866,Z1866⟩,(R u120 Z2671 120)⟩,⟨⟨(R u84 Z179 84),Z3863,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1167,Z6148,Z1167,Z1167⟩,⟨Z2047,(R Z7434 u92 92),Z2047,Z2047⟩,(R u120 Z2868 120)⟩,⟨⟨Z348,(R (R Z4762 u14 14) u78 78),Z348,Z348⟩,⟨(R Z1357 u92 92),(R Z6484 u88 88),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2237 107),(R Z7652 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u107 Z548 107),(R (R Z5102 u14 14) u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1592,(R Z6781 u88 88),Z1592,Z1592⟩,⟨(R u49 Z2490 49),(R Z7775 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3242⟩⟩,⟨⟨⟨Z35,Z3675,Z35,Z35⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R Z5797 u112 112),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1890,(R Z7144 u64 64),Z1890,Z1890⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z225 65),(R (R Z3977 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1209 32),(R Z6230 u64 64),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u120 Z2081 120),Z7462,(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u16 Z364 16),(R (R Z4908 u14 14) u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1410 u92 92),(R Z6562 u92 92),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2271 107),(R Z7683 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3089⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (R Z5122 u14 14) u78 78) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1633 16) 32),Z6848,(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨Z2522,(R Z7826 u64 64),Z2522,Z2522⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z6016,Z1127,Z1127⟩,⟨Z1970,(R Z7238 u92 92),Z1970,Z1970⟩,(R u120 Z2773 120)⟩,⟨⟨Z283,(R (R (R Z4148 u14 14) u78 78) u93 93),Z283,Z283⟩,⟨Z1308,Z6352,Z1308,Z1308⟩,⟨Z2177,Z7533,Z2177,Z2177⟩,Z2973⟩,⟨⟨(R Z402 u88 88),Z4999,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1488,Z6616,Z1488,Z1488⟩,⟨(R u109 Z2315 109),(R Z7726 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z772 u80 80),(R (R (R Z5142 u14 14) u78 78) u93 93),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1756,Z6950,Z1756,Z1756⟩,(R u113 Z2556 113),Z3465⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1151,Z6076,Z1151,Z1151⟩,⟨Z1995,(R Z7277 u64 64),Z1995,Z1995⟩,(R Z2811 u56 56)⟩,⟨⟨Z328,Z4596,Z328,Z328⟩,⟨Z1324,Z6424,Z1324,Z1324⟩,⟨(R u43 Z2216 43),Z7599,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2993⟩,⟨⟨Z499,(R (R (R Z5068 u14 14) u78 78) u112 112),Z499,Z499⟩,⟨(R u32 Z1575 32),Z6713,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u45 Z2334 45),(R Z7751 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3200⟩,⟨⟨(R (R Z904 u20 20) u22 22),(R (R Z5170 u14 14) u78 78),(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨(R u107 Z1815 107),(R Z6997 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2616 113),Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z971 84),Z5234,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1875,(R Z7128 u92 92),Z1875,Z1875⟩,Z2681⟩,⟨⟨(R u84 Z184 84),Z3874,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1187,Z6174,Z1187,Z1187⟩,⟨Z2051,(R Z7443 u64 64),Z2051,Z2051⟩,(R u120 Z2874 120)⟩,⟨⟨Z352,(R (R Z4767 u14 14) u78 78),Z352,Z352⟩,⟨Z1365,Z6506,Z1365,Z1365⟩,⟨(R u107 Z2241 107),(R Z7656 u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u107 Z557 107),(R (R Z5107 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1618,(R Z6822 u88 88),Z1618,Z1618⟩,⟨(R u49 Z2505 49),(R Z7781 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3252⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1064 u22 22),Z5960,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1924 109),Z7193,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2755 u56 56)⟩,⟨⟨(R u65 Z232 65),Z4068,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1266,Z6306,Z1266,Z1266⟩,⟨Z2088,(R Z7478 u64 64),Z2088,Z2088⟩,(R u113 Z2937 113)⟩,⟨⟨(R u16 Z368 16),(R (R Z4913 u14 14) u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1417,Z6572,Z1417,Z1417⟩,⟨(R u107 Z2278 107),(R Z7689 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3101 u92 92)⟩,⟨⟨Z618,(R (R (R Z5127 u14 14) u78 78) u93 93),Z618,Z618⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z6855 u64 64),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,(R u49 Z2527 49),Z3352⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨Z1131,Z6034,Z1131,Z1131⟩,⟨Z1981,Z7246,Z1981,Z1981⟩,Z2777⟩,⟨⟨Z292,(R (R Z4163 u14 14) u78 78),Z292,Z292⟩,⟨Z1312,Z6372,Z1312,Z1312⟩,⟨Z2197,(R Z7551 u64 64),Z2197,Z2197⟩,Z2979⟩,⟨⟨(R u65 Z434 65),(R Z5042 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1520 32),Z6640,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u109 Z2320 109),(R Z7734 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3158⟩,⟨⟨Z776,(R (R (R Z5147 u14 14) u78 78) u93 93),Z776,Z776⟩,⟨Z1771,(R Z6973 u88 88),Z1771,Z1771⟩,Z2575,Z3493⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3816,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1155,Z6094,Z1155,Z1155⟩,⟨Z2017,(R Z7289 u64 64),Z2017,Z2017⟩,(R u120 Z2817 120)⟩,⟨⟨Z332,(R (R Z4733 u14 14) u78 78),Z332,Z332⟩,⟨Z1328,Z6440,Z1328,Z1328⟩,⟨(R u43 Z2224 43),(R (R Z7633 u88 88) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2997⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5088 u14 14) u22 22) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u32 Z1579 32),Z6723,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 Z2361 109),(R (R Z7758 u64 64) u92 92),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3206⟩,⟨⟨(R u84 Z920 84),(R (R Z5175 u14 14) u78 78),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u107 Z1828 107),Z7003,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2650 u20 20) u56 56),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z988 u81 81),Z5295,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1879,(R Z7135 u92 92),Z1879,Z1879⟩,(R u113 Z2708 113)⟩,⟨⟨Z189,Z3880,Z189,Z189⟩,⟨Z1191,(R Z6194 u92 92),Z1191,Z1191⟩,⟨Z2058,(R Z7450 u92 92),Z2058,Z2058⟩,(R u120 Z2883 120)⟩,⟨⟨Z356,(R Z4815 u93 93),Z356,Z356⟩,⟨Z1385,Z6526,Z1385,Z1385⟩,⟨(R u43 Z2246 43),(R Z7667 u88 88),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u16 Z577 16),(R (R Z5113 u14 14) u78 78),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R (R Z1622 u93 93) u96 96),(R (R Z6828 u64 64) u88 88),(R (R Z1622 u93 93) u96 96),(R (R Z1622 u93 93) u96 96)⟩,⟨(R u113 Z2509 113),Z7788,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3261⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1072,Z5980,Z1072,Z1072⟩,⟨Z1939,(R Z7201 u64 64),Z1939,Z1939⟩,(R Z2759 u22 22)⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨Z1284,Z6314,Z1284,Z1284⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7489 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2953⟩,⟨⟨Z372,(R (R Z4918 u14 14) u78 78),Z372,Z372⟩,⟨(R u32 Z1425 32),Z6580,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u45 Z2301 45),(R Z7695 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3105⟩,⟨⟨(R u109 Z657 109),(R (R Z5132 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6893,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2532 49),Z3373⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3764,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1142 u88 88),Z6052,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1986,(R Z7251 u92 92),Z1986,Z1986⟩,Z2787⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4171 u14 14) u78 78) u112 112),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1316,Z6388,Z1316,Z1316⟩,⟨Z2202,(R Z7578 u92 92),Z2202,Z2202⟩,Z2985⟩,⟨⟨(R u65 Z449 65),(R (R Z5059 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1544 u14 14) u22 22),Z6656,(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u109 Z2325 109),(R Z7738 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨(R u32 (R u16 Z794 16) 32),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨Z1776,(R Z6978 u88 88),Z1776,Z1776⟩,(R u49 Z2588 49),Z3500⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3823,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1159,Z6112,Z1159,Z1159⟩,⟨Z2022,Z7421,Z2022,Z2022⟩,(R u120 Z2821 120)⟩,⟨⟨Z336,(R (R (R Z4753 u14 14) u22 22) u78 78),Z336,Z336⟩,⟨Z1341,(R Z6457 u88 88),Z1341,Z1341⟩,⟨(R u107 Z2228 107),(R (R Z7643 u88 88) u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z510 u78 78),(R (R (R Z5093 u14 14) u22 22) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1583,Z6733,Z1583,Z1583⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7765 u64 64) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3210⟩,⟨⟨Z926,(R (R Z5180 u14 14) u78 78),Z926,Z926⟩,⟨Z1849,(R Z7070 u88 88),Z1849,Z1849⟩,(R u120 (R u84 Z2661 84) 120),Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1031 84),Z5569,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1886,Z7139,Z1886,Z1886⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1196 u88 88),Z6216,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2067,Z7455,Z2067,Z2067⟩,(R u120 (R Z2891 u88 88) 120)⟩,⟨⟨Z360,Z4886,Z360,Z360⟩,⟨Z1401,(R Z6536 u92 92),Z1401,Z1401⟩,⟨(R u43 Z2250 43),(R Z7674 u88 88),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z593,(R (R Z5118 u14 14) u78 78),Z593,Z593⟩,⟨(R u32 Z1627 32),(R Z6840 u92 92),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u113 Z2515 113),(R Z7802 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R u120 Z3292 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3719,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1091 u81 81),Z5996,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1962,(R Z7226 u64 64),Z1962,Z1962⟩,Z2768⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R (R Z4132 u14 14) u22 22) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1304 u81 81),Z6342,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7522 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2960⟩,⟨⟨Z386,Z4979,Z386,Z386⟩,⟨Z1468,Z6594,Z1468,Z1468⟩,⟨(R u45 Z2311 45),Z7703,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u16 Z732 16),(R (R Z5137 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1742,Z6915,Z1742,Z1742⟩,(R u113 Z2552 113),Z3382⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3793,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z6065,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1991,(R (R Z7256 u64 64) u92 92),Z1991,Z1991⟩,Z2805⟩,⟨⟨Z309,(R (R Z4188 u14 14) u78 78),Z309,Z309⟩,⟨Z1320,(R Z6410 u92 92),Z1320,Z1320⟩,⟨Z2206,(R Z7593 u92 92),Z2206,Z2206⟩,Z2989⟩,⟨⟨(R Z485 u14 14),(R (R Z5064 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),Z6684,(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨Z2329,(R Z7745 u92 92),Z2329,Z2329⟩,Z3191⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5165 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1781,Z6990,Z1781,Z1781⟩,(R u113 Z2605 113),Z3517⟩⟩,⟨⟨⟨(R u84 Z175 84),Z3858,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1163,(R Z6132 u92 92),Z1163,Z1163⟩,⟨Z2041,(R Z7425 u88 88),Z2041,Z2041⟩,Z2831⟩,⟨⟨Z344,(R (R (R Z4757 u14 14) u78 78) u93 93),Z344,Z344⟩,⟨Z1352,(R Z6468 u88 88),Z1352,Z1352⟩,⟨(R u107 Z2233 107),(R (R Z7647 u88 88) u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u43 Z531 43),(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1587,Z6746,Z1587,Z1587⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7770,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z957 u20 20),(R (R (R Z5185 u14 14) u78 78) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1858,Z7098,Z1858,Z1858⟩,(R u120 Z2665 120),Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3596,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z968 84),Z5223,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1867,(R Z7116 u88 88),Z1867,Z1867⟩,(R u120 (R u84 Z2672 84) 120)⟩,⟨⟨Z180,Z3866,Z180,Z180⟩,⟨Z1168,Z6152,Z1168,Z1168⟩,⟨Z2048,Z7435,Z2048,Z2048⟩,(R u120 Z2869 120)⟩,⟨⟨Z349,(R (R (R Z4763 u14 14) u78 78) u112 112),Z349,Z349⟩,⟨Z1358,(R Z6494 u92 92),Z1358,Z1358⟩,⟨(R u107 Z2238 107),(R Z7653 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u107 Z551 107),(R (R Z5103 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1615,(R (R Z6819 u88 88) u92 92),Z1615,Z1615⟩,⟨(R u49 Z2491 49),Z7776,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3244⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R Z5818 u112 112),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z7146,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2731⟩,⟨⟨(R u65 Z226 65),(R (R Z3979 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u56 56),Z6296,(R (R (R Z1224 u20 20) u22 22) u56 56),(R (R (R Z1224 u20 20) u22 22) u56 56)⟩,⟨Z2082,Z7466,Z2082,Z2082⟩,(R u113 Z2928 113)⟩,⟨⟨Z365,(R (R Z4909 u14 14) u78 78),Z365,Z365⟩,⟨(R Z1411 u92 92),(R Z6564 u92 92),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),(R (R Z7684 u64 64) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3090⟩,⟨⟨(R Z615 u92 92),(R (R Z5124 u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u32 Z1636 32),Z6849,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u49 Z2523 49),(R Z7836 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z6020,Z1128,Z1128⟩,⟨Z1973,Z7239,Z1973,Z1973⟩,(R u120 Z2774 120)⟩,⟨⟨Z285,(R (R Z4156 u14 14) u78 78),Z285,Z285⟩,⟨Z1309,(R Z6356 u88 88),Z1309,Z1309⟩,⟨Z2178,Z7534,Z2178,Z2178⟩,Z2975⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5021,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1489,Z6620,Z1489,Z1489⟩,⟨(R u109 Z2316 109),Z7728,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1768,(R Z6958 u64 64),Z1768,Z1768⟩,(R u113 Z2557 113),Z3488⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3810,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1152,Z6080,Z1152,Z1152⟩,⟨Z1996,Z7281,Z1996,Z1996⟩,(R Z2812 u56 56)⟩,⟨⟨Z329,Z4616,Z329,Z329⟩,⟨Z1325,Z6428,Z1325,Z1325⟩,⟨(R u43 Z2217 43),Z7600,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2994⟩,⟨⟨Z500,(R (R Z5070 u14 14) u78 78),Z500,Z500⟩,⟨(R u32 Z1576 32),(R Z6719 u88 88),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u45 Z2335 45),(R Z7752 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3202⟩,⟨⟨(R (R Z905 u20 20) u22 22),(R (R Z5171 u14 14) u78 78),(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨(R u107 Z1818 107),(R Z6999 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2617 113),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z972 84),(R Z5247 u93 93),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1876,(R Z7129 u92 92),Z1876,Z1876⟩,(R u49 Z2682 49)⟩,⟨⟨Z185,Z3875,Z185,Z185⟩,⟨Z1188,Z6184,Z1188,Z1188⟩,⟨Z2053,(R Z7444 u92 92),Z2053,Z2053⟩,(R u120 Z2877 120)⟩,⟨⟨Z353,(R Z4779 u112 112),Z353,Z353⟩,⟨Z1381,Z6508,Z1381,Z1381⟩,⟨(R u43 Z2243 43),(R Z7657 u88 88),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3047⟩,⟨⟨(R u107 Z558 107),(R (R Z5108 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R (R Z1619 u93 93) u96 96),(R Z6823 u88 88),(R (R Z1619 u93 93) u96 96),(R (R Z1619 u93 93) u96 96)⟩,⟨(R u113 Z2506 113),Z7782,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1065 u22 22),Z5964,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u109 Z1925 109),Z7194,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2756 u22 22) u56 56)⟩,⟨⟨(R u65 Z233 65),Z4076,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1278,Z6308,Z1278,Z1278⟩,⟨(R u120 Z2091 120),(R Z7482 u64 64),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2942⟩,⟨⟨Z369,(R (R Z4914 u14 14) u78 78),Z369,Z369⟩,⟨(R u32 Z1419 32),Z6574,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R Z2294 u112 112),(R Z7691 u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R Z3102 u92 92)⟩,⟨⟨(R u45 Z634 45),(R (R Z5129 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R u32 Z1647 32) u64 64),(R Z6889 u88 88),(R (R u32 Z1647 32) u64 64),(R (R u32 Z1647 32) u64 64)⟩,(R u49 Z2528 49),Z3353⟩⟩,⟨⟨⟨Z88,Z3761,Z88,Z88⟩,⟨Z1138,Z6036,Z1138,Z1138⟩,⟨Z1982,(R Z7247 u64 64),Z1982,Z1982⟩,Z2778⟩,⟨⟨(R Z294 u78 78),(R (R Z4164 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1313,Z6376,Z1313,Z1313⟩,⟨Z2198,(R Z7556 u64 64),Z2198,Z2198⟩,Z2982⟩,⟨⟨(R u65 Z437 65),Z5044,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1523 32),Z6644,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2322 109),(R Z7735 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3176⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R (R Z5157 u14 14) u78 78),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨Z1772,(R Z6974 u88 88),Z1772,Z1772⟩,(R u49 Z2576 49),Z3495⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3817,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1156,Z6096,Z1156,Z1156⟩,⟨Z2018,(R Z7292 u64 64),Z2018,Z2018⟩,(R u120 Z2818 120)⟩,⟨⟨Z333,Z4734,Z333,Z333⟩,⟨Z1333,Z6444,Z1333,Z1333⟩,⟨(R u43 Z2225 43),(R Z7634 u88 88),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2998⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5089 u14 14) u22 22) u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u32 Z1580 32),Z6726,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u109 Z2363 109),(R (R Z7762 u64 64) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3207⟩,⟨⟨(R u84 Z921 84),(R (R Z5176 u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u107 Z1830 107),(R Z7008 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R (R Z2651 u20 20) u56 56),Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3635,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1018 84),(R Z5521 u93 93),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1882,(R (R Z7136 u64 64) u92 92),Z1882,Z1882⟩,(R u113 Z2712 113)⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨Z1192,Z6198,Z1192,Z1192⟩,⟨Z2060,(R Z7451 u92 92),Z2060,Z2060⟩,(R u120 (R Z2888 u88 88) 120)⟩,⟨⟨Z357,Z4819,Z357,Z357⟩,⟨Z1397,Z6528,Z1397,Z1397⟩,⟨(R u43 Z2247 43),(R Z7668 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3074 u64 64)⟩,⟨⟨Z579,(R (R Z5114 u14 14) u78 78),Z579,Z579⟩,⟨(R Z1623 u96 96),Z6830,(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2511 113),(R Z7790 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3262⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1078,(R Z5984 u88 88),Z1078,Z1078⟩,⟨Z1943,Z7216,Z1943,Z1943⟩,(R (R Z2760 u22 22) u56 56)⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4116,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1296,Z6316,Z1296,Z1296⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7492,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2957⟩,⟨⟨(R u16 Z373 16),(R (R Z4919 u14 14) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u32 Z1426 32),Z6584,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u45 Z2308 45),(R (R Z7696 u64 64) u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6895,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2549 113),Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1143 u88 88),(R Z6053 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1987,(R Z7253 u92 92),Z1987,Z1987⟩,Z2801⟩,⟨⟨(R Z299 u78 78),(R (R (R Z4172 u14 14) u78 78) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1317,Z6392,Z1317,Z1317⟩,⟨Z2203,Z7586,Z2203,Z2203⟩,Z2986⟩,⟨⟨Z455,(R (R Z5060 u14 14) u78 78),Z455,Z455⟩,⟨Z1563,Z6664,Z1563,Z1563⟩,⟨(R u109 Z2326 109),(R Z7739 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u32 (R u16 Z796 16) 32),(R (R Z5162 u14 14) u78 78),(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1778,(R Z6980 u88 88),Z1778,Z1778⟩,(R u113 Z2602 113),Z3501⟩⟩,⟨⟨⟨Z172,Z3825,Z172,Z172⟩,⟨Z1160,Z6116,Z1160,Z1160⟩,⟨Z2026,(R Z7422 u64 64),Z2026,Z2026⟩,(R u120 Z2822 120)⟩,⟨⟨Z340,(R (R Z4754 u14 14) u78 78),Z340,Z340⟩,⟨Z1342,(R Z6460 u88 88),Z1342,Z1342⟩,⟨(R u107 Z2229 107),(R (R Z7644 u88 88) u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5094 u14 14) u22 22) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1584,(R Z6736 u88 88),Z1584,Z1584⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7766 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3211⟩,⟨⟨Z927,(R (R Z5181 u14 14) u78 78),Z927,Z927⟩,⟨Z1850,Z7073,Z1850,Z1850⟩,Z2662,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3656,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R Z5587 u93 93),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1887,Z7140,Z1887,Z1887⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z211 1),Z3885,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1197 u88 88),Z6218,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2076,Z7458,Z2076,Z2076⟩,(R u120 (R Z2892 u88 88) 120)⟩,⟨⟨(R u16 Z361 16),(R (R Z4904 u14 14) u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1407 u92 92),(R Z6540 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2251 43),(R Z7675 u88 88),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z606,(R (R Z5119 u14 14) u78 78),Z606,Z606⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z6842 u92 92),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2516 113),Z7806,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R u120 Z3295 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3722,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z6000,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1964,(R Z7227 u88 88),Z1964,Z1964⟩,Z2769⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z4136 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R (R Z1305 u81 81) u93 93),Z6344,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2155,(R Z7529 u92 92),Z2155,Z2155⟩,Z2962⟩,⟨⟨Z392,Z4988,Z392,Z392⟩,⟨Z1471,Z6604,Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R Z7704 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u45 Z3121 45)⟩,⟨⟨Z750,(R (R (R Z5139 u14 14) u78 78) u93 93),Z750,Z750⟩,⟨Z1745,Z6935,Z1745,Z1745⟩,(R u113 Z2553 113),Z3388⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3794,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z6068,Z1148,Z1148⟩,⟨Z1992,Z7257,Z1992,Z1992⟩,Z2807⟩,⟨⟨Z310,Z4508,Z310,Z310⟩,⟨Z1321,(R Z6412 u92 92),Z1321,Z1321⟩,⟨(R u43 Z2212 43),(R Z7595 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2990⟩,⟨⟨Z488,(R (R Z5065 u14 14) u78 78),Z488,Z488⟩,⟨Z1572,Z6692,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R Z7746 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3195⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5166 u14 14) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1782,(R Z6992 u92 92),Z1782,Z1782⟩,(R u113 Z2612 113),Z3519⟩⟩,⟨⟨⟨Z176,Z3859,Z176,Z176⟩,⟨Z1164,Z6136,Z1164,Z1164⟩,⟨Z2043,(R Z7428 u88 88),Z2043,Z2043⟩,Z2833⟩,⟨⟨Z345,(R (R Z4759 u14 14) u78 78),Z345,Z345⟩,⟨(R Z1354 u92 92),(R Z6469 u88 88),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2234 107),(R (R Z7648 u88 88) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5099 u14 14) u22 22) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1588,(R Z6747 u64 64),Z1588,Z1588⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7771,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R Z3236 u64 64)⟩,⟨⟨(R Z958 u20 20),(R (R (R Z5186 u14 14) u78 78) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1859,(R (R Z7108 u88 88) u92 92),Z1859,Z1859⟩,(R u120 (R u84 Z2667 84) 120),Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3604,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z969 84),(R Z5224 u93 93),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1870,(R (R Z7117 u64 64) u88 88),Z1870,Z1870⟩,(R u120 (R u84 Z2673 84) 120)⟩,⟨⟨(R u84 Z181 84),Z3868,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1185,Z6156,Z1185,Z1185⟩,⟨Z2049,Z7436,Z2049,Z2049⟩,(R u120 Z2871 120)⟩,⟨⟨Z350,(R (R Z4765 u14 14) u78 78),Z350,Z350⟩,⟨(R Z1359 u92 92),(R Z6496 u92 92),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2239 107),(R Z7654 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u107 Z554 107),(R (R (R Z5104 u14 14) u78 78) u93 93),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1616,(R Z6820 u88 88),Z1616,Z1616⟩,⟨(R u49 Z2492 49),Z7777,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3682,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5854 u112 112),Z1042,Z1042⟩,⟨(R u45 Z1899 45),Z7191,(R u45 Z1899 45),(R u45 Z1899 45)⟩,Z2734⟩,⟨⟨(R u65 Z227 65),(R (R Z3980 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z6300,Z1254,Z1254⟩,⟨(R u120 Z2085 120),(R Z7473 u64 64),(R u120 Z2085 120),(R u120 Z2085 120)⟩,(R u113 Z2930 113)⟩,⟨⟨Z366,(R (R (R Z4910 u14 14) u78 78) u93 93),Z366,Z366⟩,⟨(R u32 Z1414 32),(R (R Z6566 u64 64) u92 92),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u107 Z2276 107),(R (R Z7687 u64 64) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3099⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5125 u14 14) u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1637 16) 32),Z6850,(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,(R u49 Z2525 49),Z3328⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6024,Z1129,Z1129⟩,⟨Z1975,Z7240,Z1975,Z1975⟩,(R u120 Z2775 120)⟩,⟨⟨Z286,(R (R Z4160 u14 14) u78 78),Z286,Z286⟩,⟨Z1310,(R Z6364 u92 92),Z1310,Z1310⟩,⟨Z2195,Z7536,Z2195,Z2195⟩,Z2976⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5022,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1490,Z6632,Z1490,Z1490⟩,⟨(R u109 Z2317 109),(R Z7732 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z774 u80 80),(R (R (R Z5145 u14 14) u78 78) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1769,(R Z6970 u64 64),Z1769,Z1769⟩,(R u113 Z2558 113),Z3489⟩⟩,⟨⟨⟨Z139,Z3811,Z139,Z139⟩,⟨Z1153,Z6084,Z1153,Z1153⟩,⟨Z2006,(R Z7282 u64 64),Z2006,Z2006⟩,(R u120 Z2815 120)⟩,⟨⟨Z330,Z4624,Z330,Z330⟩,⟨Z1326,Z6432,Z1326,Z1326⟩,⟨(R u43 Z2222 43),Z7602,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2995⟩,⟨⟨Z501,(R (R Z5071 u14 14) u78 78),Z501,Z501⟩,⟨(R u32 Z1577 32),(R Z6721 u92 92),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2337 45),(R (R Z7753 u64 64) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3203⟩,⟨⟨(R (R Z906 u20 20) u22 22),(R (R Z5172 u14 14) u78 78),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z7000 u64 64) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2626,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3618,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z979,Z5257,Z979,Z979⟩,⟨Z1877,(R Z7131 u92 92),Z1877,Z1877⟩,(R u49 Z2688 49)⟩,⟨⟨(R u84 Z186 84),Z3876,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1189,(R Z6188 u88 88),Z1189,Z1189⟩,⟨Z2054,(R Z7445 u92 92),Z2054,Z2054⟩,(R u120 Z2878 120)⟩,⟨⟨Z354,Z4781,Z354,Z354⟩,⟨Z1382,Z6518,Z1382,Z1382⟩,⟨(R u43 Z2244 43),(R (R Z7659 u64 64) u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3052⟩,⟨⟨Z565,(R (R (R Z5110 u14 14) u78 78) u112 112),Z565,Z565⟩,⟨(R (R Z1620 u93 93) u96 96),(R Z6824 u88 88),(R (R Z1620 u93 93) u96 96),(R (R Z1620 u93 93) u96 96)⟩,⟨(R u113 Z2507 113),Z7784,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3258⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3688,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1067 u22 22),Z5972,(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1930 109),Z7196,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R (R Z2757 u22 22) u56 56)⟩,⟨⟨(R u65 Z237 65),Z4088,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1279,(R Z6310 u92 92),Z1279,Z1279⟩,⟨(R u120 Z2094 120),(R Z7485 u64 64),(R u120 Z2094 120),(R u120 Z2094 120)⟩,Z2946⟩,⟨⟨(R u16 Z370 16),(R (R Z4915 u14 14) u78 78),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u32 Z1420 32),Z6576,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u45 Z2299 45),(R Z7693 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3103 u92 92)⟩,⟨⟨(R u45 Z637 45),(R (R Z5130 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1678,(R Z6891 u92 92),Z1678,Z1678⟩,(R u49 Z2529 49),Z3357⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3762,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1140,Z6044,Z1140,Z1140⟩,⟨Z1984,(R Z7248 u92 92),Z1984,Z1984⟩,Z2779⟩,⟨⟨(R Z295 u78 78),(R (R Z4168 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1314,Z6380,Z1314,Z1314⟩,⟨Z2199,(R Z7569 u88 88),Z2199,Z2199⟩,Z2983⟩,⟨⟨(R u65 Z440 65),(R Z5048 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1526,Z6646,Z1526,Z1526⟩,⟨(R u109 Z2323 109),(R Z7736 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u32 (R u16 Z785 16) 32),(R (R Z5158 u14 14) u78 78),(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨Z1774,(R Z6976 u88 88),Z1774,Z1774⟩,(R u49 Z2579 49),Z3496⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3818,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1157,(R Z6097 u64 64),Z1157,Z1157⟩,⟨Z2020,Z7412,Z2020,Z2020⟩,(R u120 Z2819 120)⟩,⟨⟨Z334,(R Z4746 u112 112),Z334,Z334⟩,⟨Z1339,(R Z6452 u88 88),Z1339,Z1339⟩,⟨(R u107 Z2226 107),(R Z7641 u88 88),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2999⟩,⟨⟨(R Z508 u78 78),(R (R (R Z5090 u14 14) u22 22) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u32 Z1581 32),Z6729,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z7763 u92 92),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3208⟩,⟨⟨(R u84 Z922 84),(R (R Z5177 u14 14) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1833,(R Z7030 u64 64),Z1833,Z1833⟩,(R u120 Z2659 120),Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1019 84),(R Z5541 u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1884,Z7137,Z1884,Z1884⟩,(R u113 Z2713 113)⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1193,Z6206,Z1193,Z1193⟩,⟨Z2062,(R (R Z7452 u64 64) u92 92),Z2062,Z2062⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨(R u16 Z358 16),Z4823,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1398,(R Z6532 u64 64),Z1398,Z1398⟩,⟨(R u43 Z2248 43),(R (R Z7672 u64 64) u88 88),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u16 Z582 16),(R (R Z5115 u14 14) u78 78),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1624 u93 93),Z6837,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u113 Z2512 113),(R Z7795 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1089 u81 81) u93 93),Z5993,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1955,(R Z7217 u92 92),Z1955,Z1955⟩,(R u120 Z2762 120)⟩,⟨⟨(R Z269 u14 14),Z4120,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R (R Z1301 u81 81) u93 93),Z6320,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7503 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2958⟩,⟨⟨Z380,(R (R Z4920 u14 14) u78 78),Z380,Z380⟩,⟨Z1429,Z6588,Z1429,Z1429⟩,⟨(R u45 Z2309 45),Z7697,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u45 Z3115 45)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5135 u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6906,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2550 113),Z3378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1144 u88 88),(R Z6056 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1988,(R Z7254 u92 92),Z1988,Z1988⟩,Z2802⟩,⟨⟨Z300,(R (R Z4180 u14 14) u78 78),Z300,Z300⟩,⟨Z1318,(R Z6402 u88 88),Z1318,Z1318⟩,⟨Z2204,(R Z7588 u92 92),Z2204,Z2204⟩,Z2987⟩,⟨⟨Z459,(R (R Z5061 u14 14) u78 78),Z459,Z459⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),Z6676,(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2327 109),(R (R Z7740 u64 64) u92 92),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3185⟩,⟨⟨(R u32 (R u16 Z797 16) 32),(R (R Z5163 u14 14) u78 78),(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1779,(R (R Z6981 u64 64) u88 88),Z1779,Z1779⟩,(R u113 Z2603 113),Z3505⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3830,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1161,Z6120,Z1161,Z1161⟩,⟨Z2032,(R Z7423 u88 88),Z2032,Z2032⟩,(R u120 Z2823 120)⟩,⟨⟨Z341,(R (R Z4755 u14 14) u78 78),Z341,Z341⟩,⟨Z1343,(R Z6464 u88 88),Z1343,Z1343⟩,⟨(R u107 Z2230 107),(R (R Z7645 u88 88) u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z512,(R (R (R Z5095 u14 14) u22 22) u78 78),Z512,Z512⟩,⟨Z1585,Z6739,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7767 u64 64) u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z934 u81 81),(R (R Z5182 u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1853,(R Z7081 u64 64),Z1853,Z1853⟩,(R u84 Z2663 84),Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3671,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),Z5595,(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1888,Z7141,Z1888,Z1888⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z213 1),Z3886,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1198 u88 88),Z6220,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 Z2078 120),Z7459,(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u16 Z362 16),(R (R (R Z4906 u14 14) u22 22) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R Z1408 u92 92),(R Z6554 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2252 43),(R (R Z7677 u64 64) u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3079⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5120 u14 14) u78 78),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u32 Z1630 32),(R Z6846 u92 92),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2518 113),(R Z7814 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R u120 Z3301 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1094 u81 81) u93 93),Z6008,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1965,(R (R Z7228 u88 88) u92 92),Z1965,Z1965⟩,Z2770⟩,⟨⟨Z276,(R (R Z4140 u14 14) u78 78),Z276,Z276⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z6346 u64 64),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2175,(R (R Z7530 u64 64) u92 92),Z2175,Z2175⟩,Z2964⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4991 u93 93),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1477,Z6608,Z1477,Z1477⟩,⟨(R u109 Z2313 109),Z7706,(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z764,(R (R (R Z5140 u14 14) u78 78) u93 93),Z764,Z764⟩,⟨Z1754,(R Z6936 u92 92),Z1754,Z1754⟩,(R u113 Z2554 113),Z3417⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3795,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1149,Z6070,Z1149,Z1149⟩,⟨Z1993,Z7263,Z1993,Z1993⟩,(R Z2809 u56 56)⟩,⟨⟨Z320,Z4512,Z320,Z320⟩,⟨Z1322,Z6416,Z1322,Z1322⟩,⟨(R u43 Z2213 43),(R (R Z7596 u64 64) u92 92),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2991⟩,⟨⟨Z489,(R (R Z5066 u14 14) u78 78),Z489,Z489⟩,⟨(R u32 Z1573 32),Z6694,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 Z2331 45),(R (R Z7747 u64 64) u92 92),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3197⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1784,(R Z6993 u92 92),Z1784,Z1784⟩,(R u113 Z2613 113),Z3521⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3860,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1165,Z6140,Z1165,Z1165⟩,⟨Z2044,(R Z7432 u88 88),Z2044,Z2044⟩,Z2839⟩,⟨⟨Z346,(R (R Z4760 u14 14) u78 78),Z346,Z346⟩,⟨(R Z1355 u92 92),(R Z6472 u88 88),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2235 107),(R (R Z7650 u88 88) u92 92),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1589,Z6755,Z1589,Z1589⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7773,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3239⟩,⟨⟨(R Z959 u20 20),(R (R Z5190 u14 14) u78 78),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1862,(R Z7109 u88 88),Z1862,Z1862⟩,(R u84 Z2669 84),Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3613,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z970 84),Z5232,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1874,(R Z7118 u92 92),Z1874,Z1874⟩,(R u84 Z2674 84)⟩,⟨⟨Z182,Z3873,Z182,Z182⟩,⟨Z1186,Z6160,Z1186,Z1186⟩,⟨Z2050,Z7442,Z2050,Z2050⟩,(R u120 Z2872 120)⟩,⟨⟨Z351,(R (R Z4766 u14 14) u78 78),Z351,Z351⟩,⟨Z1360,Z6498,Z1360,Z1360⟩,⟨(R u107 Z2240 107),(R Z7655 u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u107 Z556 107),(R (R Z5106 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1617,(R Z6821 u88 88),Z1617,Z1617⟩,⟨(R u49 Z2495 49),Z7779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3250⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1063 u22 22),Z5956,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 Z1918 109),(R Z7192 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2742⟩,⟨⟨(R u65 Z231 65),(R (R Z4052 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1255,(R Z6304 u88 88),Z1255,Z1255⟩,⟨(R u120 Z2087 120),Z7477,(R u120 Z2087 120),(R u120 Z2087 120)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u16 Z367 16),(R (R Z4912 u14 14) u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1416,(R (R Z6568 u64 64) u92 92),Z1416,Z1416⟩,⟨(R u107 Z2277 107),(R Z7688 u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3100 u92 92)⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5126 u14 14) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u32 (R u16 Z1639 16) 32),Z6851,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,(R u49 Z2526 49),Z3337⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1130,Z6032,Z1130,Z1130⟩,⟨Z1976,Z7244,Z1976,Z1976⟩,(R u120 Z2776 120)⟩,⟨⟨Z289,(R (R Z4161 u14 14) u78 78),Z289,Z289⟩,⟨Z1311,Z6368,Z1311,Z1311⟩,⟨Z2196,(R Z7538 u64 64),Z2196,Z2196⟩,Z2978⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5029,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1519,Z6636,Z1519,Z1519⟩,⟨(R u109 Z2319 109),(R Z7733 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3153 u93 93)⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5146 u14 14) u78 78) u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1770,(R (R Z6972 u88 88) u92 92),Z1770,Z1770⟩,Z2574,Z3491⟩⟩,⟨⟨⟨Z141,Z3813,Z141,Z141⟩,⟨Z1154,Z6092,Z1154,Z1154⟩,⟨Z2009,Z7288,Z2009,Z2009⟩,(R u120 Z2816 120)⟩,⟨⟨Z331,Z4732,Z331,Z331⟩,⟨Z1327,Z6436,Z1327,Z1327⟩,⟨(R u43 Z2223 43),(R Z7604 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2996⟩,⟨⟨Z505,(R (R Z5072 u14 14) u78 78),Z505,Z505⟩,⟨(R u32 Z1578 32),Z6722,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u109 Z2360 109),(R Z7757 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3205⟩,⟨⟨(R Z907 u20 20),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u107 Z1827 107),Z7001,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2628,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3619,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z980,(R Z5267 u93 93),Z980,Z980⟩,⟨Z1878,(R Z7134 u92 92),Z1878,Z1878⟩,(R u49 Z2694 49)⟩,⟨⟨(R u84 Z187 84),Z3878,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1190,Z6190,Z1190,Z1190⟩,⟨Z2056,(R Z7447 u92 92),Z2056,Z2056⟩,(R u120 Z2880 120)⟩,⟨⟨(R u16 Z355 16),Z4814,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1383,Z6524,Z1383,Z1383⟩,⟨(R u43 Z2245 43),(R Z7663 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3067⟩,⟨⟨(R u16 Z576 16),(R (R Z5112 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z6827 u88 88),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u113 Z2508 113),(R Z7786 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3260⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1071,Z5976,Z1071,Z1071⟩,⟨(R u109 Z1931 109),Z7200,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2758 u22 22) u56 56)⟩,⟨⟨(R u65 Z239 65),Z4092,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1283,(R Z6312 u92 92),Z1283,Z1283⟩,⟨(R Z2097 u112 112),(R Z7488 u64 64),(R Z2097 u112 112),(R Z2097 u112 112)⟩,Z2947⟩,⟨⟨(R u16 Z371 16),(R (R (R Z4916 u14 14) u78 78) u112 112),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1423,Z6577,Z1423,Z1423⟩,⟨(R u45 Z2300 45),(R Z7694 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3104 u92 92)⟩,⟨⟨(R u45 Z638 45),(R (R Z5131 u14 14) u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6892,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2531 49),Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3763,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,Z6048,Z1141,Z1141⟩,⟨Z1985,(R Z7249 u92 92),Z1985,Z1985⟩,Z2780⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4169 u14 14) u78 78) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1315,Z6384,Z1315,Z1315⟩,⟨Z2201,(R (R Z7577 u64 64) u88 88),Z2201,Z2201⟩,Z2984⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5058 u14 14) u22 22) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1532 32),Z6648,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2324 109),(R Z7737 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u32 (R u16 Z787 16) 32),(R (R Z5159 u14 14) u78 78),(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1775,(R Z6977 u88 88),Z1775,Z1775⟩,(R u49 Z2587 49),Z3498⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3821,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1158,(R Z6099 u64 64),Z1158,Z1158⟩,⟨Z2021,(R Z7413 u92 92),Z2021,Z2021⟩,(R u120 Z2820 120)⟩,⟨⟨Z335,(R (R Z4751 u14 14) u78 78),Z335,Z335⟩,⟨Z1340,(R (R Z6456 u88 88) u92 92),Z1340,Z1340⟩,⟨(R u107 Z2227 107),(R (R Z7642 u64 64) u88 88),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z509,(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),Z509,Z509⟩,⟨(R u32 Z1582 32),(R Z6730 u64 64),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2382,(R Z7764 u92 92),Z2382,Z2382⟩,Z3209⟩,⟨⟨(R u84 Z923 84),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1837,(R Z7033 u64 64),Z1837,Z1837⟩,(R u120 Z2660 120),Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3641,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1025 84),(R Z5567 u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1885,Z7138,Z1885,Z1885⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1194,Z6208,Z1194,Z1194⟩,⟨Z2064,Z7453,Z2064,Z2064⟩,(R u120 (R Z2890 u88 88) 120)⟩,⟨⟨Z359,Z4846,Z359,Z359⟩,⟨Z1399,(R Z6534 u92 92),Z1399,Z1399⟩,⟨(R u43 Z2249 43),(R Z7673 u88 88),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3076⟩,⟨⟨Z589,(R (R (R Z5116 u14 14) u78 78) u93 93),Z589,Z589⟩,⟨(R u32 Z1626 32),(R Z6839 u92 92),(R u32 Z1626 32),(R u32 Z1626 32)⟩,⟨(R u113 Z2513 113),(R Z7796 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3291⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3716,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1090 u81 81) u93 93),Z5994,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨Z1959,Z7225,Z1959,Z1959⟩,(R u120 Z2764 120)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z4124 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R (R Z1302 u81 81) u93 93),Z6340,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7511 u64 64) u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2959⟩,⟨⟨Z383,(R Z4932 u112 112),Z383,Z383⟩,⟨(R u32 Z1432 32),Z6592,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u45 Z2310 45),Z7698,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u45 Z3117 45)⟩,⟨⟨Z724,(R (R Z5136 u14 14) u78 78),Z724,Z724⟩,⟨Z1731,(R Z6907 u92 92),Z1731,Z1731⟩,(R u113 Z2551 113),Z3380⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3774,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1145 u88 88),Z6058,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1990,(R Z7255 u92 92),Z1990,Z1990⟩,Z2804⟩,⟨⟨Z308,(R (R Z4184 u14 14) u78 78),Z308,Z308⟩,⟨Z1319,(R Z6404 u88 88),Z1319,Z1319⟩,⟨Z2205,(R Z7589 u92 92),Z2205,Z2205⟩,Z2988⟩,⟨⟨Z475,(R (R (R Z5062 u14 14) u78 78) u93 93),Z475,Z475⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),Z6680,(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2328 109),(R Z7744 u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3188⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5164 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1780,(R Z6982 u92 92),Z1780,Z1780⟩,(R u113 Z2604 113),Z3506⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨Z1162,(R Z6124 u88 88),Z1162,Z1162⟩,⟨Z2038,(R (R Z7424 u88 88) u92 92),Z2038,Z2038⟩,Z2828⟩,⟨⟨Z343,(R (R Z4756 u14 14) u78 78),Z343,Z343⟩,⟨Z1350,(R Z6466 u88 88),Z1350,Z1350⟩,⟨(R u107 Z2232 107),(R (R Z7646 u88 88) u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u43 Z3018 43)⟩,⟨⟨(R u43 Z522 43),(R (R (R Z5096 u14 14) u22 22) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1586,Z6740,Z1586,Z1586⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7768 u64 64) u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨Z936,(R (R (R Z5184 u14 14) u78 78) u112 112),Z936,Z936⟩,⟨Z1856,Z7086,Z1856,Z1856⟩,(R u84 Z2664 84),Z3575⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3672,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R (R u84 Z1038 84) u88 88),(R Z5662 u93 93),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1889,Z7142,Z1889,Z1889⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z221 65),Z3898,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z6226,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2079,(R Z7460 u64 64),Z2079,Z2079⟩,(R u113 Z2921 113)⟩,⟨⟨Z363,(R (R Z4907 u14 14) u78 78),Z363,Z363⟩,⟨(R Z1409 u92 92),(R Z6560 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),(R (R Z7681 u64 64) u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3080⟩,⟨⟨(R Z613 u80 80),(R (R Z5121 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R Z6847 u64 64) u92 92),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7816 u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z6012,Z1126,Z1126⟩,⟨Z1967,(R Z7229 u88 88),Z1967,Z1967⟩,(R u120 Z2771 120)⟩,⟨⟨Z277,(R (R Z4144 u14 14) u78 78),Z277,Z277⟩,⟨Z1307,(R Z6348 u64 64),Z1307,Z1307⟩,⟨Z2176,Z7531,Z2176,Z2176⟩,Z2965⟩,⟨⟨(R Z401 u80 80),(R Z4997 u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1487,Z6612,Z1487,Z1487⟩,⟨(R u109 Z2314 109),Z7710,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3137 109)⟩,⟨⟨Z767,(R (R (R Z5141 u14 14) u78 78) u93 93),Z767,Z767⟩,⟨Z1755,Z6944,Z1755,Z1755⟩,(R u113 Z2555 113),Z3434⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1150,Z6072,Z1150,Z1150⟩,⟨Z1994,(R Z7264 u64 64),Z1994,Z1994⟩,(R Z2810 u56 56)⟩,⟨⟨Z321,Z4592,Z321,Z321⟩,⟨Z1323,Z6420,Z1323,Z1323⟩,⟨(R u43 Z2214 43),Z7597,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2992⟩,⟨⟨Z495,(R (R Z5067 u14 14) u78 78),Z495,Z495⟩,⟨(R u32 Z1574 32),Z6696,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u45 Z2332 45),(R Z7750 u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3199⟩,⟨⟨Z883,(R (R Z5169 u14 14) u78 78),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z6995 u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2614 113),Z3524⟩⟩,⟨⟨⟨Z178,Z3861,Z178,Z178⟩,⟨Z1166,Z6144,Z1166,Z1166⟩,⟨Z2046,(R (R Z7433 u64 64) u88 88),Z2046,Z2046⟩,(R u120 Z2867 120)⟩,⟨⟨Z347,(R (R Z4761 u14 14) u78 78),Z347,Z347⟩,⟨(R Z1356 u92 92),(R Z6480 u88 88),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2236 107),(R (R (R Z7651 u64 64) u88 88) u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1590,Z6762,Z1590,Z1590⟩,⟨(R Z2456 u64 64),Z7774,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3241⟩,⟨⟨(R Z960 u20 20),(R (R Z5191 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1864,(R Z7110 u88 88),Z1864,Z1864⟩,(R u84 Z2670 84),Z3591⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26817 ok26817)
