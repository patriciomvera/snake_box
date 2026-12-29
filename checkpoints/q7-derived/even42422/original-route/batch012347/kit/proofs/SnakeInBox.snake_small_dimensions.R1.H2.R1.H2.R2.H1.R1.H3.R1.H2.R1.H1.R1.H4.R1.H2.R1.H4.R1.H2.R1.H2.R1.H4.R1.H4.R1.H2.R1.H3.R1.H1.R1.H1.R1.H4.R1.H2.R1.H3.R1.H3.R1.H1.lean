import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private abbrev L (a b c d : Nat) := node (lf a) (lf b) (lf c) (lf d)
private abbrev N := Store4.node
set_option maxRecDepth 524288 in
private def s36258 : Store4 := (N (N (N (N (N (L 3589 219457 3589 3589) (L 7612489329617032 12526297312272 7612489329617032 7612489329617032) (L 16543263 24452822070 16543263 16543263) (L 24418845 16792285669390 24418845 24418845)) (N (L 4758336132710927364 211321 4758336132710927364 4758336132710927364) (L 30781295237 14588962711576 30781295237 30781295237) (L 28104298121 14519711049742 28104298121 28104298121) (L 119401 14319999819844 119401 119401)) (N (L 7189451020506244 51167260 7189451020506244 7189451020506244) (L 14642600485 32555036 14642600485 14642600485) (L 14918915655 7328125834763272 14918915655 14918915655) (L 65924851 15967659282474 65924851 65924851)) (N (L 3898878469 27400372259 3898878469 3898878469) (L 15717393941 14178781265960 15717393941 15717393941) (L 42519 24738076684 42519 42519) (L 209815 31726819396 209815 209815))) (N (N (L 83603 215375 83603 83603) (L 19528687039500 10878086297624 19528687039500 19528687039500) (L 100933 14592989243446 100933 100933) (L 117443 23929578516 117443 117443)) (N (L 22722978441 51147811 22722978441 22722978441) (L 15828072088710 22565376028 15828072088710 15828072088710) (L 8177645701662856 16383594257428 8177645701662856 8177645701662856) (L 28628555 43016228 28628555 28628555)) (N (L 27824823943 14591099700776 27824823943 27824823943) (L 16540199 7260371382986782 16540199 16540199) (L 16383071587470 8174062599686152 16383071587470 16383071587470) (L 32946899156 25549634608 32946899156 32946899156)) (N (L 28635900549 26894712904 28635900549 28635900549) (L 16792295924900 12530047020076 16792295924900 16792295924900) (L 126615 36724748 126615 126615) (L 208149 8389849006002238 208149 208149))) (N (N (L 51712645 218459 51712645 51712645) (L 25677346447 10878103600152 25677346447 25677346447) (L 8036632260609156 32555066 8036632260609156 8036632260609156) (L 27576869 22858981418 27576869 27576869)) (N (L 44898955 21917368344 44898955 44898955) (L 22726658697 24442858524 22726658697 22726658697) (L 14649955853 55397414 14649955853 14649955853) (L 12814616116631596 11704603792422 12814616116631596 12814616116631596)) (N (L 10884489741 26219672628 10884489741 10884489741) (L 10629947431865358 14589757521950 10629947431865358 10629947431865358) (L 28105872017 13074970468360 28105872017 28105872017) (L 50496858216 15970863194160 50496858216 50496858216)) (N (L 40185491 10877012555792 40185491 40185491) (L 25683650215 14591639726124 25683650215 25683650215) (L 29180924056 11428945218574 29180924056 29180924056) (lf 220447))) (N (N (L 39657095 202089 39657095 39657095) (L 85667 7471614250740760 85667 85667) (L 14112034373 14595397822536 14112034373 14112034373) (L 60132005 25549684798 60132005 60132005)) (N (L 10342373893 26220194844 10342373893 10342373893) (L 15488523 27669331996 15488523 15488523) (L 28105345677 55418960 28105345677 28105345677) (L 122575 26350225446 122575 122575)) (N (L 11014615144584 42762298 11014615144584 11014615144584) (L 7933290003 7190003980462120 7933290003 7933290003) (L 6128138514200037396 6909211901459464 6128138514200037396 6128138514200037396) (L 26130208839772 13494567077950 26130208839772 26130208839772)) (N (L 21649239701 10877037198352 21649239701 21649239701) (L 8471209515 24184389684 8471209515 8471209515) (L 108235 11426504657934 108235 108235) (lf 219445)))) (N (N (N (L 69253 200005 69253 69253) (L 8141339 14587878470672 8141339 8141339) (L 42966744112 14180660314166 42966744112 42966744112) (L 49759 31175790606 49759 49759)) (N (L 4758337233298133508 217465 4758337233298133508 4758337233298133508) (L 8034428933981316 21221620764 8034428933981316 8034428933981316) (L 31329718981 28368247822 31329718981 31329718981) (L 27576873 16248977021032 27576873 27576873)) (N (L 73231 21918941214 73231 73231) (L 31855040165 11566103679006 31855040165 31855040165) (L 6020685853485732878 21510512648 6020685853485732878 6020685853485732878) (L 125557 26351274026 125557 125557)) (N (L 7121152517 27691621440 7121152517 7121152517) (L 21181182010388 7473128226723880 21181182010388 21181182010388) (L 36375 16376747056140 36375 36375) (L 206089 31729965136 206089 206089))) (N (N (L 5509637 211285 5509637 5509637) (L 10069194215795726 20417886232 10069194215795726 10069194215795726) (L 5840189336935760900 27669332026 5840189336935760900 5840189336935760900) (L 118467 32787982356 118467 118467)) (N (L 5921439234722948 13424763366416 5921439234722948 5921439234722948) (L 6587436581 14591099686940 6587436581 6587436581) (L 20223499 48316499 20223499 20223499) (L 62248651 23933772836 62248651 62248651)) (N (L 14177456430730 12392634017836 14177456430730 14177456430730) (L 29130289 12528166399006 29130289 29130289) (L 10892384785 22315813896 10892384785 10892384785) (L 32943220916 32797419568 32943220916 32943220916)) (N (L 7471476828873860 27700033614 7471476828873860 7471476828873860) (L 16792295917716 14179318133804 16792295917716 16792295917716) (L 23374409 16374054805516 23374409 23374409) (lf 218393))) (N (N (L 43330181 213345 43330181 43330181) (L 13078217176206 11565298372632 13078217176206 13078217176206) (L 20745735 26868748352 20745735 20745735) (L 30722597 16240655521834 30722597 30722597)) (N (L 53288587 14594741413912 53288587 53288587) (L 31317118601 14592978742300 31317118601 31317118601) (L 14649952781 42544 14649952781 14649952781) (L 62245549 43540518 62245549 62245549)) (N (L 9575653213215752 26219675700 9575653213215752 9575653213215752) (L 17064493 13765134290974 17064493 17064493) (L 54893201 16373517934600 54893201 54893201) (L 50496327768 48325682 50496327768 50496327768)) (N (L 41758355 19342571536 41758355 41758355) (L 8668024526163094 12531120761908 8668024526163094 8668024526163094) (L 47643 13490529536014 47643 47643) (lf 207141))) (N (N (L 52252295 199021 52252295 52252295) (L 7125357093 14039194301464 7125357093 7125357093) (L 10890807817 14596203128910 10890807817 10890807817) (L 27577895 31723700332 27577895 27577895)) (N (L 4830535838627795972 42762268 4830535838627795972 4830535838627795972) (L 31452124834 14045636759580 31452124834 31452124834) (L 31867640517 64071284 31867640517 31867640517) (L 122601 31987391526 122601 122601)) (N (L 14315164081288 27700010042 14315164081288 14315164081288) (L 24609384083 12529510149160 24609384083 24609384083) (L 32941386389 11014211902476 32941386389 32941386389) (L 126703 16381590428740 126703 126703)) (N (L 21649238665 11564231970832 21649238665 21649238665) (L 11056284949042202 7473129837336628 11056284949042202 11056284949042202) (L 104091 8314938333350926 104091 104091) (lf 214327)))) (N (N (N (L 99973 206151 99973 99973) (L 8140299 14038120562704 8140299 8140299) (L 83919408 7472855227863094 83919408 83919408) (L 12391577405141072 7331837491841038 12391577405141072 12391577405141072)) (N (L 22722974343 201607 22722974343 22722974343) (L 14437895 14177439071260 14437895 14437895) (L 29180138121 16383592684558 29180138121 29180138121) (L 61197993 12666706873380 61197993 61197993)) (N (L 8134155 21231601182 8134155 8134155) (L 31720821924 11840971626526 31720821924 31720821924) (L 28105870991 15964429144072 28105870991 28105870991) (L 32827989 31988440106 32827989 32827989)) (N (L 4974933052512019460 28476212800 4974933052512019460 4974933052512019460) (L 32931932851 12392606492716 32931932851 32931932851) (L 111303 8314800625960972 111303 111303) (L 206093 32004693096 206093 206093))) (N (N (L 9705989 221525 9705989 9705989) (L 5155429569463331854 20426274840 5155429569463331854 5155429569463331854) (L 30791799493 26868748346 30791799493 30791799493) (L 120483 43073572 120483 120483)) (N (L 7048439728771718 19352536592 7048439728771718 7048439728771718) (L 14105727527 23100676124 14105727527 14105727527) (L 61709003 82015 61709003 61709003) (L 62772907 25544391716 62772907 62772907)) (N (L 2285640201 23103045676 2285640201 2285640201) (L 29120039 12528183700510 29120039 29120039) (L 13040392777 22852686856 13040392777 13040392777) (L 60983 60870704 60983 60983)) (N (L 6565395 32555043 6565395 6565395) (L 10915272581735446 13766999703596 10915272581735446 10915272581735446) (L 49753 26343409676 49753 49753) (lf 217373))) (N (N (L 69127 220075 69127 69127) (L 21650550928 11840167893016 21650550928 21650550928) (L 60658375 27405621312 60658375 60658375) (L 64344805 26348652592 64344805 64344805)) (N (L 72205 21918923804 72205 72205) (L 31321313929 26862449692 31321313929 31321313929) (L 5984586550283110412 55403570 5984586550283110412 5984586550283110412) (L 122479 16240104988710 122479 122479)) (N (L 28089589389 24470388790 28089589389 28089589389) (L 17064465 14589768017950 17064465 17064465) (L 42515 15967650369544 42515 42515) (L 32831035 32795846706 32831035 32831035)) (N (L 48049799 14175560022032 48049799 48049799) (L 24878344857 14180391875636 24878344857 24878344857) (L 63051 16789064443918 63051 63051) (lf 210223))) (N (N (L 9804452359 209261 9804452359 9804452359) (L 5263726381305709572 20433630232 5263726381305709572 5263726381305709572) (L 5911824443228325896 28355616776 5911824443228325896 5911824443228325896) (L 61198023 51462212 61198023 61198023)) (N (L 27552717451 27423184924 27552717451 27552717451) (L 88621 14183613110300 88621 88621) (L 8318658068976836 11013942417416 8318658068976836 8318658068976836) (L 62247633 8601364335746086 62247633 62247633)) (N (L 40708755 28505319482 40708755 40708755) (L 12531150963858 13766462829608 12531150963858 12531150963858) (L 8600134121530516 12663479344140 8600134121530516 8600134121530516) (L 64872127 26356516926 64872127 64872127)) (N (L 29173822101 11839109879824 29173822101 29173822101) (L 17071675 14180403944500 17071675 17071675) (L 25475669 37249038 25475669 25475669) (lf 215355)))) (N (N (N (L 99975 216393 99975 99975) (L 21247108234 19359891472 21247108234 21247108234) (L 38467 7473267544726582 38467 38467) (L 6381115388755739682 8389842563551246 6381115388755739682 6381115388755739682)) (N (L 22720877189 215421 22720877189 22720877189) (L 31052354215 11842310131740 31052354215 31052354215) (L 7614145052117128 55388180 7614145052117128 7614145052117128) (L 61182633 11704335356964 61182633 61182633)) (N (L 27821153931 26216526888 27821153931 27821153931) (L 12867111 11840988928030 12867111 12867111) (L 16383207118022 5851894024521736 16383207118022 16383207118022) (L 16807930421 8317003675764778 16807930421 16807930421)) (N (L 28635900563 32538659 28635900563 28635900563) (L 32931932837 7471479496140844 32931932837 32931932837) (L 126675 12667237454860 126675 126675) (L 220433 32811575406 220433 220433))) (N (N (L 18106885 221527 18106885 18106885) (L 21650812559 10878093638680 21650812559 21650812559) (L 28642216581 27674057786 28642216581 28642216581) (L 117349 24739659814 117349 117349)) (N (L 11278859 13422886408216 11278859 11278859) (L 14103628297 24174422044 14103628297 14103628297) (L 61707915 14525353983012 61707915 61707915) (L 121453 31718430756 121453 121453)) (N (L 10876100105 26217594924 10876100105 10876100105) (L 16535055 21238936606 16535055 16535055) (L 11827525788405776 8174474916549640 11827525788405776 11827525788405776) (L 126647 14319978842160 126647 126647)) (N (L 8138259 6062176698642448 8138259 8138259) (L 24878343847 23110647852 24878343847 24878343847) (L 45593 31980575756 45593 45593) (lf 213279))) (N (N (L 37556871 207203 37556871 37556871) (L 18979 12389923711000 18979 18979) (L 60657287 27681397824 60657287 60657287) (L 62245573 31985818672 62245573 62245573)) (N (L 3896777221 26217568284 3896777221 3896777221) (L 15967659052168 25195548 15967659052168 15967659052168) (L 27567950477 55409726 27567950477 27567950477) (L 122603 14318390779942 122603 122603)) (N (L 21647137417 24452820003 21647137417 21647137417) (L 8737018385 11842323765288 8737018385 8737018385) (L 108179 31174217736 108179 108179) (L 13378667733375068 60911720 13378667733375068 13378667733375068)) (N (L 9857674860046344 6344063994313744 9857674860046344 9857674860046344) (L 24878082216 13768073445428 24878082216 24878082216) (L 113363 6907426000357390 113363 113363) (lf 197939))) (N (N (L 9804456457 199029 9804456457 9804456457) (L 24337795717 14588952215576 24337795717 24337795717) (L 28104298181 16383591111688 28104298181 28104298181) (L 62770855 62472302 62770855 62770855)) (N (L 27560059533 28496930844 27560059533 27560059533) (L 6051088909 27674057756 6051088909 6051088909) (L 8318657665534092 11014210853896 8318657665534092 8318657665534092) (L 30729779 16240641859626 30729779 30729779)) (N (L 76309 51167290 76309 76309) (L 16654588003474 22573773864 16654588003474 16654588003474) (L 61017 8383657542163468 61017 61017) (L 203659 31993683006 203659 203659)) (N (L 29173822089 12388865697808 29173822089 29173822089) (L 17071647 24444433462 17071647 17071647) (L 24422989 48307214 24422989 24422989) (lf 211265))))) (N (N (N (N (L 5637 220481 5637 5637) (L 7612490269928584 12526304652304 7612490269928584 7612490269928584) (L 50163359 24460162102 50163359 50163359) (L 32815645 25538624526 32815645 32815645)) (N (L 4758337232222555140 213369 4758337232222555140 4758337232222555140) (L 6345029317903492 20433649688 6345029317903492 6345029317903492) (L 31325523593 28361956366 31325523593 31325523593) (L 27577929 16244145182788 27577929 27577929)) (N (L 14041896524426 42792988 14041896524426 14041896524426) (L 14642600461 6344753068134430 14642600461 14642600461) (L 14918913551 8383657005292552 14918913551 14918913551) (L 64874163 16242537191466 64874163 64874163)) (N (L 7121154581 27423184960 7121154581 7121154581) (L 15717386773 14591099699240 15717386773 15717386773) (L 48711 42014732 48711 48711) (L 198921 31995255876 198921 198921))) (N (N (L 99987 216399 99987 99987) (L 9998687764228108 11565283686424 9998687764228108 9998687764228108) (L 11428729413 24460181558 11428729413 11428729413) (L 117411 48310292 117411 117411)) (N (L 27017945737 51150883 27017945737 27017945737) (L 8104935117636742 13766462820380 8104935117636742 8104935117636742) (L 104011 28363538470 104011 104011) (L 28628523 15964957597732 28628523 28628523)) (N (L 10877042234502 22573778472 10877042234502 10877042234502) (L 12865039 7471477617092638 12865039 12865039) (L 107089 5992768952880136 107089 107089) (L 32946899124 27965562928 32946899124 32946899124)) (N (L 12389946041476 27431583820 12389946041476 12389946041476) (L 16792295924884 12530055408684 16792295924884 16792295924884) (L 16934037458070 14312462639116 16934037458070 16934037458070) (L 211225 8389849811308612 211225 211225))) (N (N (L 39131781 221531 39131781 39131781) (L 25677344399 10878110940184 25677344399 25677344399) (L 8036632797480068 14045636759616 8036632797480068 8036632797480068) (L 30726757 24740708394 30726757 30726757)) (N (L 53287563 26212335640 53287563 53287563) (L 31317118629 24444431388 31317118629 31317118629) (L 14651005509 16383598976038 14651005509 14651005509) (L 62248653 22860551206 62248653 62248653)) (N (L 10884489737 24175994915 10884489737 10884489737) (L 10633247847371814 21231599646 10633247847371814 10633247847371814) (L 54894225 13487288901640 54894225 54894225) (L 50496858200 16248963387440 50496858200 50496858200)) (N (L 41759383 11564209944592 41759383 41759383) (L 6697699689188502 14591647066156 6697699689188502 6697699689188502) (L 47699 21512085518 47699 47699) (lf 198949))) (N (N (L 43851399 204137 43851399 43851399) (L 87715 12527371054104 87715 87715) (L 14114132551 26876100680 14114132551 14114132551) (L 118375 26354991172 118375 118375)) (N (L 10346576397 42759196 10346576397 10346576397) (L 28079659 28476211228 28079659 28079659) (L 31867642573 60925544 31867642573 31867642573) (L 62773993 27960844326 62773993 62773993)) (N (L 7329364009621640 51150906 7329364009621640 7329364009621640) (L 15450533427 12392079583272 15450533427 15450533427) (L 6128983214411523092 7331424369671176 6128983214411523092 6128983214411523092) (L 128759 14319200804926 128759 128759)) (N (L 21649239689 11564214669328 21649239689 21649239689) (L 11052161375425562 24191729716 11052161375425562 11052161375425562) (L 128723 12666701106190 128723 128723) (lf 220469)))) (N (N (N (L 71301 202053 71301 71301) (L 7616011 19352548368 7616011 7616011) (L 83919422 14592978747446 83919422 83919422) (L 48719 31712663566 48719 48719)) (N (L 20573393543 219513 20573393543 20573393543) (L 8034429470852228 21223193628 8034429470852228 8034429470852228) (L 29178038921 37266958 29178038921 29178038921) (L 27562537 16386415975528 27562537 27562537)) (N (L 8135183 26213908510 8135183 8135183) (L 31855040141 11566111019038 31855040141 31855040141) (L 6020685853485730830 24738074632 6020685853485730830 6020685853485730830) (L 32828019 27961892906 32828019 32828019)) (N (L 11416119813 27700010048 11416119813 11416119813) (L 21181182003220 14591102855208 21181182003220 21181182003220) (L 60951 5992632050796556 60951 60951) (L 208137 31998401616 208137 208137))) (N (N (L 9703941 212309 9703941 9703941) (L 10069198377858070 14039194286104 10069198377858070 10069198377858070) (L 28642218693 28476211258 28642218693 28642218693) (L 118435 11429486808100 118435 118435)) (N (L 7047339141565572 26210235408 7047339141565572 7047339141565572) (L 5513169417 22573764636 5513169417 5513169417) (L 28089931 55406752 28089931 28089931) (L 62248619 48318500 62248619 62248619)) (N (L 14177456430726 26217575468 14177456430726 14177456430726) (L 29123087 12528167971870 29123087 29123087) (L 13040393801 6696456399899656 13040393801 13040393801) (L 126583 49839152 126583 126583)) (N (L 14592727393412 28479367203 14592727393412 14592727393412) (L 93751 14591636567084 93751 93751) (L 45653 16242529327116 45653 45653) (lf 211229))) (N (N (L 51718789 215393 51718789 51718789) (L 13078217174158 6345027140737048 13078217174158 13078217174158) (L 27037191 26876088384 27037191 27037191) (L 26511909 16378094476330 26511909 26511909)) (N (L 44906123 20426278424 44906123 44906123) (L 24874666633 24452819996 24874666633 24874666633) (L 5984586550283113540 108080 5984586550283113540 5984586550283113540) (L 62233261 13078997000230 62233261 62233261)) (N (L 9575653213214728 24184391220 9575653213214728 9575653213214728) (L 12868113 14040004859934 12868113 12868113) (L 54891153 23926432776 54891153 54891153) (L 128635 25548061746 128635 128635)) (N (L 48049811 19344144400 48049811 48049811) (L 8668436978551958 12531129150516 8668436978551958 8668436978551958) (L 42571 14315163262990 42571 42571) (lf 208165))) (N (N (L 6977933276680327 200045 6977933276680327 6977933276680327) (L 5262036981152760836 14176633779224 5262036981152760836 5262036981152760836) (L 14112033289 27681407054 14112033289 14112033289) (L 29150759 31992135790 29150759 29150759)) (N (L 4830535840239196682 17596444 4830535840239196682 4830535840239196682) (L 16103487915146 14183076237340 16103487915146 16103487915146) (L 29715958413 14527778299972 29715958413 29715958413) (L 62771921 32792700966 62771921 62771921)) (N (L 14315164080264 28476208163 14315164080264 14315164080264) (L 32662973107 12529518537768 32662973107 32662973107) (L 32939281045 5780013988191244 32939281045 32939281045) (L 126655 16793907292228 126655 126655)) (N (L 24872563349 11839092578320 24872563349 24872563349) (L 11056284544029722 14042957649972 11056284544029722 11056284544029722) (L 128667 11701382566926 128667 128667) (lf 219447)))) (N (N (N (L 71303 211273 71303 71303) (L 15482395 14175560040464 15482395 15482395) (L 99907 13768348176438 99907 99907) (L 24202299619416 8176262428264462 24202299619416 24202299619416)) (N (L 27017941639 211325 27017941639 27017941639) (L 27029031 14589757504540 27029031 27029031) (L 31327621769 14521860114452 31327621769 31327621769) (L 31333388969 22323153956 31333388969 31333388969)) (N (L 8134151 26213924894 8134151 8134151) (L 16241060825228 11840973199390 16241060825228 16241060825228) (L 27836386959 16239307053064 27836386959 27836386959) (L 32827957 32793749546 32827957 32827957)) (N (L 4974933053048890372 28505319488 4974933053048890372 4974933053048890372) (L 24340417173 12392608065580 24340417173 24340417173) (L 126681 22316862476 126681 126681) (L 208141 32810002536 208141 208141))) (N (N (L 18094597 210263 18094597 18094597) (L 21650814615 20433614872 21650814615 21650814615) (L 28641168005 14595931543610 28641168005 28641168005) (L 124611 14315704852516 124611 124611)) (N (L 7048439728771716 19352552976 7048439728771716 7048439728771716) (L 14103629321 23102248988 14103629321 14103629321) (L 53843595 27959273040 53843595 53843595) (L 65918635 26349701156 65918635 65918635)) (N (L 6581132813 26217578540 6581132813 6581132813) (L 16537103 21223207966 16537103 16537103) (L 10891858449 6696731277808648 10891858449 10891858449) (L 126707 61921328 126707 126707)) (N (L 8139287 32555075 8139287 8139287) (L 10915271640894486 14041878659116 10915271640894486 10915271640894486) (L 25473561 27954028556 25473561 25473561) (lf 218397))) (N (N (L 3936775 221537 3936775 3936775) (L 42286232 11840176281624 42286232 42286232) (L 52792967 27412961344 52792967 52792967) (L 61196997 27959271472 61196997 61196997)) (N (L 3896777227 26213891100 3896777227 3896777227) (L 12667110115464 27400369180 12667110115464 12667110115464) (L 28105348805 94291 28105348805 28105348805) (L 29152847 16377544466470 29152847 29152847)) (N (L 21647138441 26220199990 21647138441 21647138441) (L 8737020457 21238956062 8737020457 8737020457) (L 109267 25537051656 109267 109267) (L 32298555 49901630 32298555 32298555)) (N (L 78361 14587878455312 78361 78361) (L 24878338713 14592710308916 24878338713 24878338713) (L 38427 5851894829828110 38427 38427) (lf 201009))) (N (N (L 3359904261 197999 3359904261 3359904261) (L 24338846373 13764315349016 24338846373 24338846373) (L 5912387942937561096 35694088 5912387942937561096 5912387942937561096) (L 61197991 54607952 61197991 61197991)) (N (L 27560057483 27431573532 27560057483 27560057483) (L 6588487205 14595931543580 6588487205 6588487205) (L 7754883078391948 9638992943112 7754883078391948 7754883078391948) (L 121553 24740651050 121553 121553)) (N (L 47000211 25195555 47000211 47000211) (L 16654588274338 14041341785128 16654588274338 16654588274338) (L 8599858840176788 19095624716 8599858840176788 8599858840176788) (L 33619041470 27967135806 33619041470 33619041470)) (N (L 24872563337 12388848396304 24872563337 24872563337) (L 8740697631 14592713467956 8740697631 8740697631) (L 25475661 14312731074574 25475661 25475661) (lf 219451)))) (N (N (N (L 75403 212301 75403 75403) (L 19520230533132 14038125811728 19520230533132 19520230533132) (L 101059 14180665039926 101059 101059) (L 118501 8390117441460238 118501 118501)) (N (L 27015844485 219517 27015844485 27015844485) (L 31048683143 12392068042780 31048683143 31048683143) (L 8177095005538440 14526155098132 8177095005538440 8177095005538440) (L 16042568028328 22860026916 16042568028328 16042568028328)) (N (L 21378702983 22565376035 21378702983 21378702983) (L 16540203 12390727444510 16540203 16540203) (L 14321487285390 11288260397064 14321487285390 14321487285390) (L 6705727163172169780 8177090820087850 6705727163172169780 6705727163172169780)) (N (L 24333593221 42793024 24333593221 24333593221) (L 32931932821 12392616454188 32931932821 32931932821) (L 108183 22853735436 108183 108183) (L 198933 7331843934292030 198933 198933))) (N (N (L 37032581 210267 37032581 37032581) (L 25677872791 10878095211544 25677872791 25677872791) (L 8036632798268098 27681397818 8036632798268098 8036632798268098) (L 28627557 43597862 28627557 28627557)) (N (L 19667467 12391423174680 19667467 19667467) (L 14105727497 24175994908 14105727497 14105727497) (L 8247326714725514 15971281588260 8247326714725514 8247326714725514) (L 16805844557 31986867236 16805844557 16805844557)) (N (L 10884489743 23128242220 10884489743 10884489743) (L 29130279 13765120655390 29130279 29130279) (L 28105874121 8385581150655496 28105874121 28105874121) (L 64868023 15969252575280 64868023 64868023)) (N (L 8138247 10464703033360 8138247 8138247) (L 25684176551 23117987884 25684176551 25684176551) (L 56994505 8387368393934860 56994505 56994505) (lf 215327))) (N (N (L 39654023 209251 39654023 39654023) (L 20003 12389932099608 20003 20003) (L 8106588688450694 28479367232 8106588688450694 8106588688450694) (L 62245541 32791128112 62245541 62245541)) (N (L 6047408653 24201947164 6047408653 6047408653) (L 15967659051144 32535580 15967659051144 15967659051144) (L 31863445133 51422788 31863445133 31863445133) (L 62772943 15967658233894 62772943 62772943)) (N (L 28089588361 24452826678 28089588361 28089588361) (L 10700453749739536 12392069621800 10700453749739536 10700453749739536) (L 109141 31711090696 109141 109141) (L 26130210416748 61960300 26130210416748 26130210416748)) (N (L 19253271211028 10877019896848 19253271211028 19253271211028) (L 24878082200 14042952400948 24878082200 24878082200) (L 113355 7329638468569102 113355 113355) (lf 207155))) (N (N (L 9808650761 205173 9808650761 9808650761) (L 30783394469 20426293272 30783394469 30783394469) (L 31325523653 28361955340 31325523653 31325523653) (L 64868007 64045172 64868007 64868007)) (N (L 27560057477 28505319452 27560057477 27560057477) (L 14641550885 27681397788 14641550885 14641550885) (L 8318658068973708 9776431897608 8318658068973708 8318658068973708) (L 64875251 48321578 64875251 64875251)) (N (L 3898878483 51181626 3898878483 3898878483) (L 92725 22581113896 92725 92725) (L 45591 11428944694284 45591 45591) (L 204035 32798992446 204035 204035)) (N (L 6484940155332744 12526287350800 6484940155332744 6484940155332744) (L 16545335 14043220833334 16545335 16545335) (L 32815701 13081433897998 32815701 32815701) (lf 213313))))) (N (N (N (N (L 5639 222127 5639 5639) (L 7612490269927560 19344159760 7612490269927560 7612490269927560) (L 50162846 13768341880886 50162846 50162846) (L 58043085 26343933966 58043085 58043085)) (N (L 4758337233296296964 214393 4758337233296296964 4758337233296296964) (L 8034429471640226 11566088993820 8034429471640226 8034429471640226) (L 31327621829 14521858541582 31327621829 31327621829) (L 27577897 15970877886544 27577897 27577897)) (N (L 14041895736452 51181596 14041895736452 14041895736452) (L 14641547789 11566093717534 14641547789 14641547789) (L 6020685853485732934 11291504691208 6020685853485732934 6020685853485732934) (L 65922739 16792293009450 65922739 65922739)) (N (L 11416121877 27400373824 11416121877 11416121877) (L 21172725499924 22573776936 21172725499924 21172725499924) (L 61023 14315162738700 61023 61023) (L 200969 32800565316 200969 200969))) (N (N (L 6836920372497540 221519 6836920372497540 6836920372497540) (L 19528687036428 12527360030744 19528687036428 19528687036428) (L 5840188786643076100 26862452794 5840188786643076100 5840188786643076100) (L 120551 25540197396 120551 120551)) (N (L 27022140041 13420736819216 27022140041 27022140041) (L 15829951136902 14041341775900 15829951136902 15829951136902) (L 20748875 41985584 20748875 20748875) (L 62773995 16239836553252 62773995 62773995)) (N (L 7258857692533894 26216546344 7258857692533894 7258857692533894) (L 29123111 12390737405982 29123111 29123111) (L 10892384841 11425699351560 10892384841 10892384841) (L 32946890932 31186800688 32946890932 32946890932)) (N (L 14588969297028 14596229081166 14588969297028 14588969297028) (L 8597655513548948 12530062748716 8597655513548948 8597655513548948) (L 111193 15961736372236 111193 111193) (L 213273 8390129521055848 213273 213273))) (N (N (L 43326085 207763 43326085 43326085) (L 11016497343630 11565288411160 11016497343630 11016497343630) (L 101959 14183076237376 101959 101959) (L 28625477 44646442 28625477 28625477)) (N (L 40705675 14039194289688 40705675 40705675) (L 24874667657 14043220831260 24874667657 24874667657) (L 10891856397 55399466 10891856397 10891856397) (L 62248621 8596691411293222 62248621 62248621)) (N (L 9575649051678728 24201953332 9575649051678728 9575649051678728) (L 10633247847369742 21238939678 10633247847369742 10633247847369742) (L 54893257 14311925768200 54893257 54893257) (L 25854391406680 16386402865200 25854391406680 25854391406680)) (N (L 40185479 12388846811152 40185479 40185479) (L 8668436978558118 23118004268 8668436978558118 8668436978558118) (L 47691 24738077710 47691 47691) (lf 199973))) (N (N (L 52240007 207209 52240007 52240007) (L 91811 12527378394136 91811 91811) (L 14112034313 14595934693452 14112034313 14112034313) (L 29151847 27965603920 29151847 29151847)) (N (L 4829408839209325572 51147804 4829408839209325572 4829408839209325572) (L 31586604683 25198620 31586604683 31586604683) (L 29717011085 61974124 29717011085 29717011085) (L 122605 31182082086 122605 122605)) (N (L 14313150027912 26894700602 14313150027912 14313150027912) (L 5516420680164066322 12392086923304 5516420680164066322 5516420680164066322) (L 32941386437 8175849306094600 32941386437 32941386437) (L 128751 16243346167870 128751 128751)) (N (L 24872563351 11564216242192 24872563351 24872563351) (L 11056284949046314 7472854959427636 11056284949046314 11056284949046314) (L 108187 22317386766 108187 108187) (lf 210231)))) (N (N (N (L 75397 206149 75397 75397) (L 15481371 19359888400 15481371 15481371) (L 42966744112 24452825142 42966744112 42966744112) (L 48671 31981100046 48671 48671)) (N (L 22720877191 221561 22720877191 22720877191) (L 85543 13765120637980 85543 85543) (L 31325522569 55385102 31325522569 31325522569) (L 12673603213496360 16799538145390 12673603213496360 12673603213496360)) (N (L 10611335695 21231584798 10611335695 10611335695) (L 31855037069 6345027946043422 31855037069 31855037069) (L 6020685853350202382 42012680 6020685853350202382 6020685853350202382) (L 30729813 31183130666 30729813 30729813)) (N (L 11422415381 28476211235 11422415381 11422415381) (L 24877819557 14591110195240 24877819557 24877819557) (L 6165082517612825622 11288797267980 6165082517612825622 6165082517612825622) (L 199949 32803711056 199949 199949))) (N (N (L 18092549 214357 18092549 18092549) (L 10069198377858062 14176633763864 10069198377858062 10069198377858062) (L 30789702341 25198650 30789702341 30789702341) (L 124651 11704364717092 124651 124651)) (N (L 7048438653193348 21915271184 7048438653193348 7048438653193348) (L 14103629349 22581104668 14103629349 14103629349) (L 20747787 82003 20747787 20747787) (L 65920747 15967657709604 65920747 65920747)) (N (L 14177456166022 23102248995 14177456166022 14177456166022) (L 16537127 7471615056047134 16537127 16537127) (L 10892382737 8174200038640648 10892382737 10892382737) (L 61043 51415088 61043 61043)) (N (L 14592728181380 28479367235 14592728181380 14592728181380) (L 10911423350197270 23110644780 10911423350197270 10911423350197270) (L 23374361 16379968281612 23374361 23374361) (lf 212253))) (N (N (L 51726981 217441 51726981 51726981) (L 13078081645710 6415395885439000 13078081645710 13078081645710) (L 5876288089845695494 14183613110336 5876288089845695494 5876288089845695494) (L 6417214692226533412 48316464 6417214692226533412 6417214692226533412)) (N (L 53302923 20426294808 53302923 53302923) (L 31321313957 24460160028 31321313957 31321313957) (L 5984022775292528652 48688 5984022775292528652 5984022775292528652) (L 31869737645 14315952300070 31869737645 31869737645)) (N (L 19499129481 24470385718 19499129481 19499129481) (L 17064489 14040012199966 17064489 17064489) (L 14390073069712 48304136 14390073069712 14390073069712) (L 32831091 27963990066 32831091 32831091)) (N (L 41758343 13763241588752 41758343 41758343) (L 8668436843023510 24175998004 8668436843023510 8668436843023510) (L 63059 15964430716942 63059 63059) (lf 197927))) (N (N (L 70153 203117 70153 70153) (L 5263726381306497570 14588952212504 5263726381306497570 5263726381306497570) (L 14114132489 28486713428 14114132489 14114132489) (L 62771943 32797442164 62771943 62771943)) (N (L 4830535840239196676 51150876 4830535840239196676 4830535840239196676) (L 16103487915146 26868748316 16103487915146 16103487915146) (L 31863442061 16798746208360 31863442061 31863442061) (L 122577 8389845784776742 122577 122577)) (N (L 6040083 28496930874 6040083 6040083) (L 32662447763 12529525877800 32662447763 32662447763) (L 8600134121530564 5850382732893196 8600134121530564 8600134121530564) (L 122559 16383201041488 122559 122559)) (N (L 29167530645 11839094151184 29167530645 29167530645) (L 97855 14042964990004 97855 97855) (L 17209452237978 22854259726 17209452237978 17209452237978) (lf 210235)))) (N (N (N (L 75399 213321 75399 75399) (L 41760403 14587878473744 41760403 41760403) (L 35395 7473130105772086 35395 35395) (L 24202299619408 8387368662370318 24202299619408 24202299619408)) (N (L 27022135943 212349 27022135943 27022135943) (L 5299825683971458054 21231582236 5299825683971458054 5299825683971458054) (L 31329718921 14522128550932 31329718921 31329718921) (L 61197001 8174203796737060 61197001 61197001)) (N (L 20725263 21918971934 20725263 20725263) (L 31720821900 7470927861274654 31720821900 31720821900) (L 32132404879 16376746007560 32132404879 32132404879) (L 30722645 7331841249937450 30722645 30722645)) (N (L 24333593235 42778688 24333593235 24333593235) (L 32930883237 7049267027929132 32930883237 32930883237) (L 111255 8385306809617420 111255 111255) (L 211217 32005741676 211217 211217))) (N (N (L 9710085 213335 9710085 9710085) (L 21650814607 6062590089247768 21650814607 21650814607) (L 30788651653 27405621306 30788651653 30788651653) (L 124579 11704633152550 124579 124579)) (N (L 71179 26210254864 71179 71179) (L 6587435529 23110637596 6587435529 6587435529) (L 61710027 32804520052 61710027 61710027) (L 61707947 27960320036 61707947 61707947)) (N (L 10876100109 23110637603 10876100109 10876100109) (L 29130283 14589757518878 29130283 29130283) (L 13040392721 6907837511914504 13040392721 13040392721) (L 64874167 62446640 64874167 64874167)) (N (L 6565383 51181664 6565383 6565383) (L 10915272581729302 14179318136876 10915272581729302 10915272581729302) (L 45641 31175266316 45641 45641) (lf 220445))) (N (N (L 10228231 197987 10228231 10228231) (L 42286224 11840183621656 42286224 42286224) (L 60661447 14596199980096 60661447 60661447) (L 61196965 31180509232 61196965 61196965)) (N (L 6047406603 22591328284 6047406603 6047406603) (L 15967659052196 27669328924 15967659052196 15967659052196) (L 28105348749 108216 28105348749 28105348749) (L 29150799 48319526 29150799 29150799)) (N (L 28089589385 14182432414774 28089589385 28089589385) (L 6588486161 11842313803816 6588486161 6588486161) (L 108227 26342361096 108227 108227) (L 128755 51474500 128755 128755)) (N (L 3361483273 19352533008 3361483273 3361483273) (L 24877814425 24184386612 24877814425 24877814425) (L 63003 22048950286 63003 63003) (lf 203057))) (N (N (L 9804452357 205711 9804452357 9804452357) (L 23264053893 14039194304536 23264053893 23264053893) (L 5912387943877872648 55382024 5912387943877872648 5912387943877872648) (L 64872167 60899432 64872167 64872167)) (N (L 23257750149 27691621404 23257750149 23257750149) (L 6588487181 27405621276 6588487181 6588487181) (L 8317833031813260 12663209859080 8317833031813260 8317833031813260) (L 119505 44589098 119505 119505)) (N (L 47003283 42778682 47003283 47003283) (L 8527149196461202 14178781262888 8527149196461202 8527149196461202) (L 8600133718083732 7328126371634188 8600133718083732 8600133718083732) (L 197891 31188373566 197891 197891)) (N (L 29167530633 12388849969168 29167530633 29167530633) (L 17071671 14592720807988 17071671 17071671) (L 32817757 15962004807694 32817757 32817757) (lf 220475)))) (N (N (N (L 83595 216397 83595 83595) (L 9998687764228108 14587881629712 9998687764228108 9998687764228108) (L 102083 14180672379958 102083 102083) (L 120549 42018836 120549 120549)) (N (L 22722974341 221565 22722974341 22722974341) (L 12529537205382 12529507520540 12529537205382 12529537205382) (L 8177644761352328 15971277393940 8177644761352328 8177644761352328) (L 120427 8315216164049956 120427 120427)) (N (L 27824824975 22591340584 27824824975 27824824975) (L 12867087 12390729017374 12867087 12867087) (L 16383207117966 12666431096840 16383207117966 16383207117966) (L 32947153589 8601364872617002 32947153589 32947153589)) (N (L 28628560517 32540224 28628560517 28628560517) (L 32930876053 12392623794220 32930876053 32930876053) (L 126663 8315212942824460 126663 126663) (L 205077 8176268870715454 205077 205077))) (N (N (L 39129733 212315 39129733 39129733) (L 25677872783 7188490004479000 25677872783 25677872783) (L 7473132551373956 28479367226 7473132551373956 7473132551373956) (L 30724709 14315973287974 30724709 30724709)) (N (L 37558923 13424765463576 37558923 37558923) (L 10421727417093128 24184383516 10421727417093128 10421727417093128) (L 105037 16246159497252 105037 105037) (L 16805829165 32792176676 16805829165 16805829165)) (N (L 6581131785 26217609260 6581131785 6581131785) (L 29117967 14039999610910 29117967 29117967) (L 54894285 24731738120 54894285 54894285) (L 31255145 16244131530800 31255145 31255145)) (N (L 14433815 10464704606224 14433815 14433815) (L 24878337687 13767013339180 24878337687 24878337687) (L 56994457 8388193027661836 56994457 56994457) (lf 217375))) (N (N (L 43848327 219493 43848327 43848327) (L 26147 12527361092632 26147 26147) (L 102985 28486707264 102985 102985) (L 64342725 46743602 64342725 64342725)) (N (L 10342375949 26219669532 10342375949 10342375949) (L 87595 26862452764 87595 87595) (L 29717011141 55412804 29717011141 29717011141) (L 122599 16379975097382 122599 122599)) (N (L 28093784717 26220216374 28093784717 28093784717) (L 91699 12392071194664 91699 91699) (L 15725791765 31979527176 15725791765 15725791765) (L 26130210416732 62484590 26130210416732 26130210416732)) (N (L 19253271211016 10877021469712 19253271211016 19253271211016) (L 24878076056 14180391878708 24878076056 24878076056) (L 128733 8174063404992526 128733 128733) (lf 208179))) (N (N (L 9808654857 207221 9808654857 9808654857) (L 24338844293 20433633304 24338844293 24338844293) (L 27030030985 28356665356 27030030985 27030030985) (L 60657319 14319194513470 60657319 60657319)) (N (L 11839114384516 25183772 11839114384516 11839114384516) (L 14641550861 28479367196 14641550861 14641550861) (L 106063 12663478295560 106063 106063) (L 65923827 13493758101546 65923827 65923827)) (N (L 7121152531 26886312000 7121152531 7121152531) (L 7126927893 13766462832680 7126927893 7126927893) (L 42567 11703822603276 42567 42567) (L 206083 27968708676 206083 206083)) (N (L 7610840062175368 12526288923664 7610840062175368 7610840062175368) (L 8471211551 14180660311094 8471211551 8471211551) (L 24422941 14318384488462 24422941 24422941) (lf 215361))))) (N (N (N (N (L 4650039322884967428 198981 4650039322884967428 4650039322884967428) (L 79387 13763241604112 79387 79387) (L 42966744112 14043220836406 42966744112 42966744112) (L 58042572 27954552846 58042572 58042572)) (N (L 4758337233298133510 215971 4758337233298133510 4758337233298133510) (L 8033879178167428 12528165338140 8033879178167428 8033879178167428) (L 28104297097 14522126978062 28104297097 28104297097) (L 27576905 16795511613520 27576905 27576905)) (N (L 14041896524420 26213905438 14041896524420 14041896524420) (L 23264578189 11566095290398 23264578189 23264578189) (L 6020121941324106766 11428943645704 6020121941324106766 6020121941324106766) (L 8813030826419378 25545964586 8813030826419378 8813030826419378)) (N (L 11422413333 27431573568 11422413333 11422413333) (L 21181182010404 22581116968 21181182010404 21181182010404) (L 60999 15964430192652 60999 60999) (L 201993 31193092176 201993 201993))) (N (N (L 3412485 203089 3412485 3412485) (L 81439 20416313368 81439 81439) (L 5840189336398889988 27400372282 5840189336398889988 5840189336398889988) (L 124647 27956125716 124647 124647)) (N (L 27022144137 26210220048 27022144137 27022144137) (L 86569 14178781253660 86569 86569) (L 28088907 55394352 28088907 28088907) (L 65919723 16377276031012 65919723 65919723)) (N (L 14175577117830 22581118504 14175577117830 14175577117830) (L 16540175 12390744746014 16540175 16540175) (L 13040393805 12666699533320 13040393805 13040393805) (L 16868812368052 31992110128 16868812368052 16868812368052)) (N (L 14592728181394 27700019278 14592728181394 14592728181394) (L 16791892478100 23102256172 16791892478100 16791892478100) (L 25473621 16236615327756 25473621 25473621) (lf 214297))) (N (N (L 51714693 211297 51714693 51714693) (L 13078217176214 11565289984024 13078217176214 13078217176214) (L 20746823 14595394670656 20746823 20746823) (L 28625445 15965777612842 28625445 28625445)) (N (L 44899979 14182424550424 44899979 44899979) (L 31321313959 14180660309020 31321313959 31321313959) (L 14651005453 55406640 14651005453 14651005453) (L 62245581 24739602470 62245581 62245581)) (N (L 9575653213215756 24176787508 9575653213215756 9575653213215756) (L 12868137 13765126950942 12868137 12868137) (L 28105347729 15961199501320 28105347729 28105347729) (L 50496852056 16386939738160 50496852056 50496852056)) (N (L 48050839 12526286288912 48050839 48050839) (L 8668436978558102 12531119189044 8668436978558102 8668436978558102) (L 63069 42015758 63069 63069) (lf 202021))) (N (N (L 43855495 209257 43855495 43855495) (L 84517 20417901592 84517 84517) (L 14114132549 27412971596 14114132549 14114132549) (L 27577927 31186829416 27577927 27577927)) (N (L 4830534739116168196 16795164 4830534739116168196 4830534739116168196) (L 23130358922 32538652 23130358922 23130358922) (L 31864494733 62498414 31864494733 31864494733) (L 62773969 31718955046 62773969 62773969)) (N (L 14315164081292 27431573562 14315164081292 14315164081292) (L 5516420955041973266 12529508576296 5516420955041973266 5516420955041973266) (L 29718055573 8386955540200456 29718055573 29718055573) (L 128703 14320006111300 128703 128703)) (N (L 24870465161 11564224630800 24870465161 24870465161) (L 11056284949046298 13768079740980 11056284949046298 11056284949046298) (L 128715 8174200843947022 128715 128715) (lf 213303)))) (N (N (N (L 83589 209221 83589 83589) (L 8140307 13763241607184 8140307 8140307) (L 42966744112 24460165174 42966744112 42966744112) (L 12391577405141072 32786409486 12391577405141072 12391577405141072)) (N (L 27015844487 199555 27015844487 27015844487) (L 14438951 14039999593500 14438951 14438951) (L 31329723081 15971275821070 31329723081 31329723081) (L 61198025 11429457447972 61198025 61198025)) (N (L 20718095 21918957598 20718095 20718095) (L 23264315532 6415396690745374 23264315532 23264315532) (L 32132931271 14315161690120 32132931271 32132931271) (L 32828005 31720003626 32828005 32828005)) (N (L 4973805503337735172 28496930880 4973805503337735172 4973805503337735172) (L 24877819541 22581133352 24877819541 24877819541) (L 111315 22048425996 111315 111315) (L 203021 31736256616 203021 203021))) (N (N (L 5511685 218453 5511685 5511685) (L 10069198377856014 14588952197144 10069198377856014 10069198377856014) (L 27567426181 32538682 27567426181 27567426181) (L 120515 22053675044 120515 120515)) (N (L 7048439726935172 26210238480 7048439726935172 7048439726935172) (L 6587436553 12392604915740 6587436553 6587436553) (L 54368971 108192 54368971 54368971) (L 62772939 16379974573092 62772939 62772939)) (N (L 74257 23128211500 74257 74257) (L 11292175 12528176360478 11292175 11292175) (L 13040393745 11700577260552 13040393745 13040393745) (L 61031 54566960 61031 61031)) (N (L 77335 28505325652 77335 77335) (L 10915272581735462 23117984812 10915272581735462 10915272581735462) (L 25473609 25538100236 25473609 25473609) (lf 215325))) (N (N (L 6907426824589445 218465 6907426824589445 6907426824589445) (L 21650813585 11840166320152 21650813585 21650813585) (L 54366919 14595931543616 54366919 54366919) (L 62247653 81968 62247653 62247653)) (N (L 7118946179815563 26212352024 7118946179815563 7118946179815563) (L 31317117577 16806940 31317117577 31317117577) (L 5984586550283113484 28374507568 5984586550283113484 5984586550283113484) (L 16317982808236 15965226033190 16317982808236 16317982808236)) (N (L 21647138445 26220196918 21647138445 21647138445) (L 12866065 14589760677918 12866065 12866065) (L 43603 14318382915592 43603 43603) (L 32831083 31185227826 32831083 32831083)) (N (L 48053911 14038120544272 48053911 48053911) (L 24878344873 14042952397876 24878344873 24878344873) (L 42523 16376747580430 42523 42523) (lf 216361))) (N (N (L 5509485063 207213 5509485063 5509485063) (L 5263725831013024772 20426290200 5263725831013024772 5263725831013024772) (L 5912387943877872708 14519709476872 5912387943877872708 5912387943877872708) (L 64869095 49889342 64869095 64869095)) (N (L 23257750155 26894700572 23257750155 23257750155) (L 31451858058 26876088348 31451858058 31451858058) (L 31867640461 5005819820644360 31867640461 31867640461) (L 121577 8390120662685734 121577 121577)) (N (L 13380115 28476212794 13380115 13380115) (L 32662972051 22565385256 32662972051 32662972051) (L 7755433910044820 9776968768524 7755433910044820 7755433910044820) (L 65920703 16386422266984 65920703 65920703)) (N (L 24870464137 11839102539792 24870464137 24870464137) (L 8740697655 14180396604468 8740697655 8740697655) (L 113245 24733310990 113245 113245) (lf 212283)))) (N (N (N (L 83591 214345 83591 83591) (L 41760395 19352551440 41760395 41760395) (L 36419 14043226085430 36419 36419) (L 24202299617360 8319473818849294 24202299617360 24202299617360)) (N (L 20573393541 213919 20573393541 20573393541) (L 24606232199 21238922268 24606232199 24606232199) (L 8177645701663940 28368250900 8177645701663940 8177645701663940) (L 61196969 8385310030842916 61196969 61196969)) (N (L 21378702987 26213939230 21378702987 21378702987) (L 31720818828 11840981587998 31720818828 31720818828) (L 32132402831 16789062871048 32132402831 32132402831) (L 30714421 8176266186360874 30714421 30714421)) (N (L 28628560531 51167296 28628560531 28628560531) (L 24877812373 7190004517333036 24877812373 24877812373) (L 108231 11701114131468 108231 108231) (L 216337 32811051116 216337 216337))) (N (N (L 18098693 214359 18098693 18098693) (L 25677872795 6344065068055576 25677872795 25677872795) (L 30791801541 14596199980090 30791801541 30791801541) (L 8530729332999330 22322110502 8530729332999330 8530729332999330)) (N (L 3938827 26212317208 3938827 3938827) (L 14105727525 23117977628 14105727525 14105727525) (L 54367883 55396388 54367883 54367883) (L 8812479994762410 31181557796 8812479994762410 8812479994762410)) (N (L 6581132809 23110649388 6581132809 6581132809) (L 29120015 21231596574 29120015 29120015) (L 13040390673 7330049980126216 13040390673 13040390673) (L 126695 64022576 126695 126695)) (N (L 14430743 10464695169040 14430743 14430743) (L 25684176563 14591636570156 25684176563 25684176563) (L 23368217 31712139276 23368217 23368217) (lf 210207))) (N (N (L 18619911 202083 18619911 18619911) (L 42283152 12389922138136 42283152 42283152) (L 54365831 27674057792 54365831 54365831) (L 64346853 31717382192 64346853 64346853)) (N (L 10342373899 26216517660 10342373899 10342373899) (L 15965644998792 28476208156 15965644998792 15965644998792) (L 31863445189 31999225966 31863445189 31863445189) (L 25166254492750 13081440189478 25166254492750 25166254492750)) (N (L 28093784719 14594749278262 28093784719 28093784719) (L 8737020433 11842315376680 8737020433 8737020433) (L 124627 27952979976 124627 124627) (L 128747 54620240 128747 128747)) (N (L 19244814706696 19359873040 19244814706696 19244814706696) (L 12737578094744 24191726644 12737578094744 12737578094744) (L 6237280849675981850 6696319766251534 6237280849675981850 6237280849675981850) (lf 207153))) (N (N (L 5509489161 218023 5509489161 5509489161) (L 30781297317 14176633782296 30781297317 30781297317) (L 5912387943877871624 14525346642952 5912387943877871624 5912387943877871624) (L 62770887 61948012 62770887 62770887)) (N (L 27552717445 27700010012 27552717445 27552717445) (L 14642600491 27412961308 14642600491 14642600491) (L 8318658068976780 18826139656 8318658068976780 8318658068976780) (L 32005804240 13491852304426 32005804240 32005804240)) (N (L 7400970914441363 25200186 7400970914441363 7400970914441363) (L 16654319568018 14591099696168 16654319568018 16654319568018) (L 45639 8172551308057612 45639 45639) (L 201987 31725246526 201987 201987)) (N (L 29173826201 12388858357776 29173826201 29173826201) (L 8740695583 24191746100 8740695583 8740695583) (L 25475613 16236883763214 25475613 25475613) (lf 209815)))) (N (N (N (L 99979 210255 99979 99979) (L 19528687039508 19359907856 19528687039508 19528687039508) (L 104131 14592981903414 104131 104131) (L 124645 22050523156 124645 124645)) (N (L 27017941637 211867 27017941637 27017941637) (L 15829951401634 22563803164 15829951401634 15829951401634) (L 8177645701663880 16246155302932 8177645701663880 8177645701663880) (L 29153899 24739078180 29153899 29153899)) (N (L 27824823947 26216529960 27824823947 27824823947) (L 29123115 7190002638284830 29123115 29123115) (L 16383207115918 22047377416 16383207115918 16383207115918) (L 32943483573 94256 32943483573 32943483573)) (N (L 28635902613 51181632 28635902613 28635902613) (L 12668723873940 12530045447212 12668723873940 12668723873940) (L 102039 24732786700 102039 102039) (L 206101 8177093504442430 206101 206101))) (N (N (L 43324037 215387 43324037 43324037) (L 25677346455 7469964983286808 25677346455 25677346455) (L 8036082504795268 28486707258 8036082504795268 8036082504795268) (L 27576901 16377557605414 27576901 27576901)) (N (L 40704651 26212332568 40704651 40704651) (L 24874667685 24191723548 24874667685 24874667685) (L 14649955909 16383598451748 14649955909 14649955909) (L 12815647313020972 8386959298296868 12815647313020972 12815647313020972)) (N (L 10876099081 12531146714164 10876099081 10876099081) (L 29130255 14177439088670 29130255 29130255) (L 54894281 35676168 54894281 54894281) (L 25854391406680 16381571008560 25854391406680 25854391406680)) (N (L 14429703 10464712994832 14429703 14429703) (L 33200369319 14041891248172 33200369319 33200369319) (L 56988313 8389842295115788 56988313 56988313) (lf 218399))) (N (N (L 52236935 201065 52236935 52236935) (L 84643 12527362665496 84643 84643) (L 10890808901 32555072 10890808901 10890808901) (L 64342693 94368 64342693 64342693)) (N (L 10346570253 24470383644 10346570253 10346570253) (L 15489579 27400372252 15489579 15489579) (L 31864494789 54568528 31864494789 31864494789) (L 62770895 25544916006 62770895 62770895)) (N (L 28093784713 26220230710 28093784713 28093784713) (L 7933291059 7049266491058216 7933291059 7933291059) (L 6128983214411523140 32784836616 6128983214411523140 6128983214411523140) (L 26130210412636 64057460 26130210412636 26130210412636)) (N (L 19253271209992 10877029858320 19253271209992 19253271209992) (L 24877551768 14592710311988 24877551768 24877551768) (L 113307 8385169639098382 113307 113307) (lf 212277))) (N (N (L 4757210232804084740 203659 4757210232804084740 4757210232804084740) (L 30783396517 14588955371544 30783396517 30783396517) (L 31327621831 55384076 31327621831 31327621831) (L 8671741968485542 16793095694398 8671741968485542 8671741968485542)) (N (L 14038137640068 42778652 14038137640068 14038137640068) (L 6588484109 28486707228 6588484109 6588484109) (L 14919441935 19094576136 14919441935 14919441935) (L 64349875 14318391828522 64349875 64349875)) (N (L 11416119827 26894700608 11416119827 11416119827) (L 15717393957 14041341788200 15717393957 15717393957) (L 61011 21511561228 61011 61011) (L 207763 31189946436 207763 207763)) (N (L 7612490269928596 7471613176998928 7612490269928596 7612490269928596) (L 16545311 14592978744374 16545311 16545311) (L 32815693 15967651942414 32815693 32815693) (lf 217409))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (packedGroup 6 0x3898eb989be1da39f626b0e3a2672de83fd898ca9e897ce222b1614b3018b72388a149896cf7e11562571a88821894cc1288fa1ed893c2f210f624b2dea195891c7e2205624306e844185dc21285d61332efa13188fd09e428900288ec7f220562370519fc188cdfba441622f04b811601260eb3048b622faa0e988ac7621f38fce3f7d12e3f74fcb44f8fc9889d1063a1506744f90662c662233998e6e31b618b1fba0ca862621f848881d401d00a401504743b9045886c30a388a0f1885cba61106213304a1ee883d09e4289002882c7ea20562070c283b5880c41287fcc1a2d88bee309908e44f8f6e7d7c8027d761fb3898e8587dcdc2227a1f32578a317ddce627dd61ef2d88bee30961eb1f78815879c6be1024ae30cf8ae1878c18601261df2a18a3d876cb0e23a61d70c1843d874c42a01261cf2d78a6e30861cb2fba119853cff2400913e4288f6e427a14e11561c7846836642984563e0d00a3e061c34438fd186fcbee2d9a11a86ec3b686dd09686cd10e3d361af832845586acff2400913e4288f6e42784562e48c25869cdc228c61373048426308908e44f83661ffa13584ee13a3db61a33ab8eaa31b611f2ab8eaa3834f7f3dfa11e206619f19b9e69866c23a28d61972a98c0a2b861932a98ae12b6c8562b6618f72c9c821989c6d862c37a8416187400a0e21166183068844185fc21285ec44285dc1a20b061732a98ad985bd0a2427616b0b986e1859c41a10f616310f8f4b8358f4982fc4120d9a0be115615f7e083b5856c39a059c8a62d14163058801205961571a8880d854cc1a085845d853caf6309614b0c28f5f2a78f5d851cea23ae61431af9e9584fcdb236e8c6d84ed13e42361373db845584cc39e123612f10b822e12260f32d68a9e83c612b7d8a127205a123427a11f4289001846cb6630961173a88c1a0de86be1fe87ce3f7912e3dc8455844c89e24f610f7eb8eb9842d12e44a610730687e61098455840d1324168ac583fd0927d8502b415912e40a60fb3ae9fae7d8505b443905983dca9e2d38ac67ef9f6183ccac60eda0ef415912e3d24f5f2b1905a4438f5e10f60eb3ae8c267ebdfae44a60e70e383fd838d0a23df60df1f68455836dfb210f60d744b8f59834d09e4289115833c7ee7dea0cb205a0c73db913e3fc60c30e38e721e360bf10f8f6e44f8f55137c07213760bb30288562b760b72dc83b93e6c1826994f070418f9a4478f0533dccfa33d8b45817c4c233ea05d824c4c21ec877e2d18cfa8244c633188c4a02e854182cd1163d4d0a23d460af06081f982accba2b58e51829cca67f78d353e9cfa63e2605b339a059083c1962f64207081801608360a335585d1827ccba391609b0308b45825c48220260930348541823c18e175608b20a899221460872f6818626c8209820c4ca1c88dfe1ba501b422901980ee03a3e1607f228893d81ec9d62f66077229804981cc82a2ae884d81bc4ca3128c5a152802a1bc606b132802600d854a31386f1819cb762d160633628c6d817c0d21515fcf0259fcd430d0fe430605b03185493c6d1223c64eeb3ba800d815cd662f6605343f90d9221c8362768885813c9d226b8bd93ecd11e3ec604b2f389ed43ece360c98efe43e50d334f8cca35f8c32434911e42a604720d8885810c0d22d150f743a90f580fc0c61504fa74488fa5438c53a14f802631285dd3c0cf02438603b4478f9980dc4be0268cc214450b730c8f0242d4a2f20e80ca28b8cee22d60333538d522f6602f0e8879580acdfe391602700480161508c4a175602335585d5807c8360268cc221f601b20d809a33088813cfc3223bfcefe3cf49f730289e127ac9f62ed89e9805c96627b601300a88a60d4a00f2df893d802c47a12860074378f234228f21800cf1e7ffd0fe4055ffb4348d816b3cdfe1bb5a8312f809a330850d69dd0da3e3d0fe3e350af323806a13845db35a819a1764ef33bc90ae30c5a6735885d5697cf2a095d13e3db425309480260955a576959a5e6a0866a6a45a5f18f86366b35a576979a761949a65691da566919a5e1909a65695dffa69586366925ffb19686326a05ff70668bd97fccdfe7fbcca23905feb0638d561775fe72079fe3442910e3fe503343b9031690c5621549a417f7c91223d8b457f6cd661755fd77df849a7f4c42e012494322888a615249372508b2224d5fcf20d8ad632e88857f2cd5e3568bd97f1cb7e1005fc32df84057efd0927eed12e415419f10b819d7edcbee10e8c227eccf5a7ebd12e4245fab25289997e9c96e2905fa32d18ec62f65f9f34c893d7e6c7aa0cf84017e5c89e2578a7628d5f932278a3d7e3ce0a1bb5f8b35885dd7e1c3ba7e0cf6e44f8f45102c41a1f343f71028b2a0fd5f7f0e4842a1265f7b30684127da5f771af87617dcc14e24e5f6f2dc8e857dac7ee7d75f670fe83fe05087b17d8cc122d38be23095f5f0de84557d6cbe629a89997d5cbe63048a6a7d4cb66307418705f81862f65f4f12c84dd) (packedGroup 6 0x30c4eeb4478ee941fd11e4394c9b42e8c9930cd0aa30c507b42c8c312ebd0862eb507741f8bad41cd0822eb506f41d8bad41ad07a2eb4b1b41c8b19408d06e2c64ef741a8b19226d022226400f3bd800d3bbceee003452b12d8529909cca239164230de84573068455907cb66308cc123084adb2dd8c0a2b6641b0e1848d905ce627db5f6b3069f698e2cb7e8e2616b132a169816c4c2816608f131a08d80fc4c280f4f9b1318f997fac4c67fa5acf1329acd250c4c22505fdb1319fd97e3c4ca7e35f8b1319f89145c4be145451312f851121dc83621d488320d8881383caae38342ef2ac82ed142c4be142450f12f850d141c4be14145471308545152c4c215245cf13185cd150c4c2150453f130853d14ec4c214e4aeb2a98ae92b7caa62b74ae72a98ae525dc83e25d487b20d887921fc83621f48b720e88b5177c4c617745d313185d1175c4c617546ef13286ed1bcc4ca1bc46eb13286e91b8c4ca1b846e713286e5847ce6684745db13185d9904c3820fe6373299a371903c8a22d1640b1148ba628364072278a8224f5f532d98c120eea1b67d4640325789ed8ffc07605463df2918a8a29fa3de5d96133201a1318feca8e24c63f70db87698fcc51e76c63ef3378d358f5c89e2d1628b1c19d55872cfde3dc611b0ff84060cba22d814cd7227a4f5b38c8f59405cd828149015840cc06859509f38ca3d53d6ca9e3018f59415d05e44d4f5b3ae831a8404b4b5dd8c0654c8b4a5288f5a415976e2dd97725d88f4f304a11a4279096428910e4458f4e3075057897905644b90925dca0bb304a1c944acb72388a25e3a2e2323a24f5b5dd8b4a5289772304a1ca424912e415a25e5db8aa654c909e4289116425910e3d38c1e5d8912a3d6908e44f9076301a28a12b8a965d3841a3a8843e1108ebe0bca0ba5d9898226399be2eb638f08b8236012628b5dd8b4a5288c12872909244b9056897976e2a9953242790a244590964438f4e307976244a8f5a423913e41d8c065d3841a3a8843e110995a3af8bae0bc898282e9765897cb72301a25d307cb7203e8d168e34b4b8a28b222d28b7a2df97725db97625dd8e222a7974e3048c061068ea23ae912a449912e44f909241d8c1e2eb8a46295894686997693dbd13e3db9f5d8facbae409913e41d63d7301a3498a2e28a5dc4c273048c258a2d5325dda3d65db8b623048c06309908e424909e44f912e4288f6e3d6912a445974e106a3ca89d843e1108e125c982f28a2a1965d097668de81ba3408d164f697628f6849e8f9d6268f8c4127d763df7ea97698f6ca9605183fa2cf893d8f0cb628f063d7388a3ca5d363d35d0a3cf3988e858f2cea283a63c72dc80fa34583ba82c8e8d8f0ce86441a3bf44b912a3ae63bb4418e7d8edc7a20cfa2698eccc1a0d984558ebcbfa0c2a1658eaca568d463a71f888198e8c2f2864639f2bda35d40bd10e40b639b86d83ad8e5cf4e4438ffa2056393429a1663dad00a3da638f8d683b98e2c38612781460fe63878348e8d8cae32a4f663832ac8b458dfc42a7f4619b2278a82866637b3988e8d8ddc51e71b637334580f621188ed8dbc1a2267636b07b80492b0ca9e2b0636706e97658d8cbfa0c2a0f1896cc1a896635f306881e3fc8ffa44f910e3db910a115a35b2c58e8d8d5e0d63fd4fd33dd910e3f4a2d58d4c88e23a634f40f8f295accc025ac4f5f2fe8f5d8d2c31a3d763471c0843d3bec00e4228ef98d0cbee104a1c7306a1c5699c4c6699633f3278c6d8cec3660ed60df3068e562c5a0de1e3633706882c98ccc0ee0ee632f2a782f22b1632b5d9820606e8a6a6c261f72918a5e29a976a87d97658c9d09244b8f5a110632389383f98c7c1a210e5f5f3069f5d8c6c89e86963172df81460b582d205e820a02380868c4c932808cb3e0fe505f428905d3ccd00a3cc503f44f903d0efc4c680843af0ef8af60eb630f147a2e21daa30b3f28ff18c1cbaa2e3843d8c0e1b23fe62ff2bd8af21da62fb2a78b560c68e2e2fe8ac52b6caa62b662f706e8a520a362f32a9a0b98bbcd162da80f62238a5a23a62eb429a2e740188218b8c69a8b7c7ea2035da7304a12687b5bc37609bc219b9da5887cc1288762072d6a2058b6cc1287b909e42890021a688218b5c51e1da62d329f9f91887e21e87b62cf1a6881d8b2c36e1d985660ee62c70c2843d8b0c3668afc7f286bcc1a86b62bb1e8a0c12b8caa62b862b73a1878b1e29129831c7e60d98816831a105861cc1a1a8821686188198acc81689da2af8428ff58aacc060c1a1d63d283b58a0cb728a062a72dc8c062a7830a3888ac68a8e2323a1628b0cfa289897ca9e0c2a25d8a7ce3a38f8c6d8a6c3420cc80498a5ce2683a6293106a1d55acc1ba10e56af2578bd95aacbd227c55335aa96b25ab8c1254ca1ee8a3d09e4289002891628b2a987a22de87526a08ae58a1c6426f262830eda0b23a1627f0c68bfa38b8f5d1e2d12e44147871e18b421e2627b3d990a244d62773a8a273)) (q (packedGroup 6 0x25b82ca02382090ecd77201a8a465288fa65d88a565daa1d2559a31a0368bee2578b6649792660ec8c260bc830a0c1908e5db9726095962628d8a3a2c888aa36da29e8655627084823a589a4470d98412114631b2fb8b660b4821208e96260d9a319874c06a5dc8fa65d88a565da895e29184a608ea1d13e9cb4a5dc806a29194a20528d3224d8842215976e2f88b667d890927ee8fa62b064432f88e227d8a3db7ef8abd8cdcbee8c6cc26104908e09584510eccb66874821208e96260d984120ec9f8211461d33708a3985ddfba4248c25742cbd63b95a173f29f75256cac27ee83ab4248c2101ac95a52897728c6908e40f806a0d78b120db83665d096262018e72125848e084823a2f5976a7428ee501ac06a52897720eaa319498e17611443ab2d9a1b901ac06a2568b4a528925e49983aa036811a04c82aa87497722d9a3710eac95a2d294a255983065c9a3360ea836e4989a158cdd4a255983065c982f60c0895a8f69a16528806a55983020bd83065c9a3da2a4a3358f6d7722fb94a201aa31a425a1b2420909240d908e2d98c122d2879e0ee974291097758f0c392012633701a895a2d28a9637a976273385b6235a01e73161d30d78366589a12e8748489889e3063ae5d0b3688a1573ec6d20bb5c6732e887d394e2322af4e4b3948c3e39259eb2d68e222fd8ac683c9fba2c5a2253e9c30a559406b5dc806a67a94a28f083ad01ad9ea2568b4a097854e7329a1e16885960529d0a7199ca65d88d0e01a9f4e3e986b567ec94a28359eb256977267a99fa58980da5288b66559a1ce423909640fa1b20ed82d60b48b12068821208e910e5da9c7b2e98a0d67ed4a22d983668f683b567ad9ea5db80da52897722d9895a2d282f20ea9cca67e9626659977230497762fa8c22423903e8cd9ca60b49762084823a5da888e4198a163988652192974273e877671e59fb25694a20ea80da5dc9566873841242382560b4821211459eb5dc895a52895660c28be25288b662d29cca30890924259fba86c8ac60ed8e2e0db9726498c79e5d0525b2f88e223089fbe2b14dab0e482ed256cdaa25682ba0af82ae559825e2d2854e528926249697722fba1ce7d490960db83620daa1b25d083ae0c183025c9879e69e99ea67e816e3be8fae1ad4dab52895665dca1ce424a0d65dd8daa52895665dd9772873909686c9082424a10a40da0d64238bee304895a2dc8b4a0ed83060c082f65c9a4425d0879e5d3841a3a899a61108ebe41b8a922609765910d03e2dc92624968e629058e8e3878e162a5976203888ca2358d064198a862a48b965da9766266899628281ae34fa43f3be907990ec8ca4196437329887d90ce1b24208b728d6a20580bcc068515a9f0a981327f5495b25695665dd8c065288b722d2925e4999772129a1ce7d490960d78b160db90823a1974238997261e79a9e0a9811a04c88067f550e714ba02d256d77655994a25dca1ce424a0d625697268a58baa439495b52895665dca1ce424a0d65dd895a36ac3aa326e1025d3495b2d295665dd8c0603694a290c976e5dca1ce42390961bda1b285b8c121298b7215383b60bc83020bda3365d880e22568c9a5d0879e7ab4c9b068a1ce4259082424a0d64238c123018b723988e8e23290662e78441256d03e498925a0b2821208e976a2238a163698daa28389462e5894a25690665d98efa3968c0a27989ee3e4907a2108d721358e1e3438c998cdd09240d908e40f8b7634ca4068bc893e24d976a5d9888a210894a283899a084a33590ce25e7ee9092873977190bceea3cd642b388a4158dce3720ee640b0268cc214563db528a3c32dca37386c909630b634b4238c2d8c6cb7230b61ef2528a09873cbee907614f85381d186fc95e28d61ab13d84f2811614f3bb8f1d2d2cb4a5596137227892d846c07a0208add83ec0be2d160f738482f22b960bf35c8eb1828c396012608b305a409809cb7a84660132faa3c17edcbfa8d25f9b2faa0f9690cc1286f513f304a1a944bcc1a82f5123304a14d447c012804510f3049fb5442cb7e8f650ff2d4a37143bcb6684d50eb2f8a0f5439cc0687550e329fa319435cc1287344df32584dd433cc1287b50bb13190e142cc4c682850af322a08942ac55e69050a3131a025422c4b242b500b2de9f99116cc1a1164c2f3048c2d1b2c4ba1b246cf12e86cd212c82a212484f20a884d214c82a21444db12c84d9138c4b21384a0f3058a0d2b1ca9e2b14abf2a78abd30acc1230a44633068461114cc1a114445f306845d286cc162864a173058a15282cc162824a133058a11135c4b21354feb4028fe93f1d00a3f1507342890713d9d0a23d94eef43f8eed3c3d0fe3c3501344890113e2d1223e2508744890d540ed0ee40e4f2f43b8f2d3e7d0ee3e750234439021420d10e442506b44b906940dd12e40d4fbf44b8fbd41bd13e41b4fdb44f8fd93e8d13e3e84fef3fb90cd407cfee407489b42288993c4d08a3c44f3b43a8f3930cd11e) (packedGroup 6 0x980c42a0e4848d43ace3243a61772f8a17597fe3e621265fb146876997dca960b54dab10a8da9845c42684565f30d9a5411c4e2fa0c686be1c465ef346810697acf1243265e72a59265978d09282e65df10a8bd9690c36e69065db01d81fd975ca4e972c94a284646b2d5a4697dddf76972974d8f0c39a8f062a3388a2a144ace6244a65d3104a3b1973cea23af62a38a88abd7ddc37a7dd65cb8388fd5971ce268f25f771fe9f75970cbea8ad5ba309b9ba13f0ceae3b947133f087113c7cf8e3c765bf35e8ebd96ec61e7fa862d96dcd322a589358adce268ad65b33898e225f965a7969a5b696c9de996dc5e617f9b3596cc5f26d065a7750a5a674d65af179860278765ab17d9e65969c5ea6c7491f2d8891d857c366857a3b1968c0968114ce303c9f51247cb562dc94fd23fc91e23f8b45337cce23378b45962e58a73d61bb32d861a1455f5786e9f55967c36e0ed659b2118ac1965ce2e4fc65933a1a0d2308658f2dc908286c8e8e2c583b5962dcba1bf9c61185c6160ef65872d58e222fda49d8a0c36e8a04fc34178fc18ade2b689d65830c981ae3be657f1068c06110657b6b499f209e9b8595dc89e29f893d443cb6244365731fb837a44fd13e205656f2fb90ce7eca4e995acfba3c08d81854cdc287c60ff0dea1517efdfbe8be435b835a0fd0d3c35a006834d959ca6a06e910d958c30a690655f8f78a15956ce223a165573398549954ce223ae654f2a482c9952e02e8428f71951c01605565430c19a4194fc08a07e653b063804967ac30a67a4f6f3db908d94ddfb282e6533384a52f420a41594aca7a28e63ff02ea3fd949e42a8349f61948cbe2308644f388a44d947c2160a4651b2d08499854c8028546517109a5131ff8459943ccb6942c08a145650732ba5033528c6d800e0022124c9b0868c9a28464ff086845192bc4261ffa3b18f9d01e3e563d332c887d8cac412115621722d8b453a2ce8a2af57773a8906d5dcc7aa101576f3d5825640f976b8ca84515d9c21611657273138e454f6c7ce3facfea44e4b4b93a9fb2309406b2d297764f6977272f8bea01a87aa5c98b62389a3d2445976385b8c255d0cdfa391556705e81f94f6d76e5dc806a5dd8bea8f997622d78c264239092095a0d655997424f682f20cf97268c1a2955d0d76a01a53db5dd8b4a8f997625dc8b5e2fa8c2642590825d09566424a10a40da0d601a976e2de840205093da29ba4ae01a8b7a384a1962b9976621081ba88589995d0c06a1ea974238997258f9cb4a5dc8bea01a976e2de8d320538b623099092425a0d642095668f9900a5c98e268a5a3d28c182f210064fb2ce893d8f4c06a1e9a3d193dc38e10164f32278a3193bc1220e283f9889e0d6842a22593ac41210f64e7252906d938cb262d083f9937c08e21e64db2d083fd935cbd227b64d3223a1ed256cbe22d38a62211895985de1762b164cf2208cb227b64cb345a379931c21e283576f5dc976e7d890928429776388a4ae5595ffb30c9ff9350cd4241b626f03d8d1689b574301a8e923a18d1639895321e9974186fc21286f64c384e8c2192fc1420fd64bb2ce8b2e92dcee611b8bd992ccb222cf8401928c35e114644b34c8a9624d85b6025a423330a0458f9cb7e2cf838624f8a9612a5ff31cf9ff21d463df41190998d9c386101632b2c48a0d87dca4e87b5b1321089395dac38e0e1a3e65d0574f1fe842690854a33408e7d326cba6114428b2108e1285c40e7835843901ad4a25dc95665dda1f687390928358c9a52897765dc956601a93da87da1ce425a1b2039976203c902e424a0d6928976e2fb82f25d3a3ca106a3a21108c0a8d940e75dc9776528956601a93da87da1ce4298f3242490369288bee9128b4a15388ba34ca4b25d9a32a08181ba29fa3de6c3976a31f8dda6c48cca34690be404884e08780e60a264b352895665dca1ce424a10a928976e2b68e1292be02e5d364ab0dba205929c80612364a355994a20c297722d9977687d9259927e2a22b1649b023887d87dc06a4f68a6e87d9761925d02e23864930e78e72201878d8e8cb6e3848aea210a3a2238648f2f389f1922c53239d8cfd921c082055648339c88063b9647f00a834591ed0463de4167030816591dc9ce080632f384a32d91cc3b691bcb163a160ef83b83ad91ae2fa38ba2a1919ce6a1b58e0d918cc6e917c96a36d8a31421cd8242190bd230c8c239f4ef72a7893e24d888a2108ef67ee8abd82ce0a282ca379916c0360d164573138e4140ad02a2af5cfb0e59cf9914c18e699608b3dd9042822644f828a0b2905644b01a84ad8e8cb120ee631b384a3a128adfca28a89758a7c84691061d325989e5828c36e0ee56272238a0d499c14a34c82d60b48936023925f05e82093e9c3a282843b335c8ded01ac06a2918b4a5dc83b25d98a6229397625da814a34ca40624d8b763e982d6023a04632c8dc237b4fa701a97720ec976629897622918b4a0528d3224d8a4e5da84a6866823a))) (q (q (packedGroup 6 0x2928a6257c4e532d58e5178ccdea3799e8577bddee18185ea78c5def79e85fa77b685f30e8c4a34d42ef0e082ed936cb26936685b377a1ba16d681f13284c21e460232c8a021751c146751a81da15c93e24c8ca6811685302c8076056684f2a78bf241a51c347c91f6012502b47091be012411340a88dd043c33ea114003043800204467630e3a7613a0ce822bc8e91394ce523a457771099775a12c38e05087a610168471eaa4bda10cbfe211a2a1a0fca96988659b2fca599987c56e987673b182a739890cc0289063332dca3318a7cb5e8a760b32dca0b17e6ce327e661871fca18596ac5e696a64432d3a441a0ecb728de60a32dca0a193acbee93a47cb32e87c9692c182692683706385cd929c39e92944df12c84dd42bc06642b68331ae87d616e8629886cc068864f5b2d58f59a0bcf7e116664728f8a3a22ba645819caa6819682b295888e2824a2b2f6819228a68272cf8b2a34c8dda24f68230e3814e402680b02f88fa22d5d9fa028751268ca6a2689d9e9484f5b4278baa3d6672f252a72d751cc523109a5a34d5d2b20d8c663108b7a2b7a1720cf8e456d5c21203682c1696ca966d550ab68c9d4642a9d2a15a9a59a07c83620e8b7e24e681b9bc86217dccb7e20d883a34c9f71a05ce72a055d9f40e90996d5c83620e81462df89316cfca867675b336cf9b5617b9b31767c83e20ea1a5751da326a39d461559d9da05c38e2d161370e787953b0c23225b8a352b5ca7e84d47cb2b588811f1c7ca2ea87c53adceb62e38ec1496cb62496681330aa13a116680f2dc8e620dba37a4408fca1d9680b1cf8dfe39048870238cb22214a6750b98a22999891a01c9be80768035b48d16602461706086159ffcd6e31b67fb0ad8ded9fdc0ba05467f31a495319fbc01e08266df022a6dd9facc3a14367e706085cd9f8ccaa9f7c08a14367db0ac84a99f5c9e208267d3339853d1b3cdf21b367ab018a7a99f3cce61dd853d9f2cca234d67c7109a3b19f0ccaa167a7bf01f850d9e8c5929e867bb05084a59edcf923c480fd9ecc1069ebcf123e467ab07284e19e9c7821dd87499e8cce602e85459e7ccf214f679b03185399e5c0ba150679302e85399e3c0ba9e2cce61504f1f2d7988d072cf1e072678730e85dd9e0c0ba9dfccf2150677b02a85299ddc8da346677309782519dbc0b2096661f3208cca98784d99daccca346676709781fd9d8c7a2101675f22e897a2a6675b0639f899d5c4122fb84399d4cb6230b65232d3a5219d3c72a1e3674b33ca03d1d7c0c6096475b1d78b161d6674715b857269e67430159f4d9cecc8e9cea73f69d8d819cec0627d36737243a01d9ccd01e3c5672f2238a56283672b37f86e99a3c0760a6a68d9c9cdbe22a8a319c8c91a3298082220671f2d78a5630842e30b8818a0125d9b195867a766671b2d7a6699c5cb5e30b50d331d90d19c4ca8637b670f5398ada53a670b0318e6d9c1caee2c48c2284e84559c0cb7a04b833a0fe66ff2fba6fb8498c259bddb42750860a79966f317485de060862d747c082329891a21f5a4b183808a0825a370ac82be2795a3368d856e158857668c5a3768d85721569a4968ddd1e68d66ef75b9b6a17f9e619bac07a05766e71d482e61bc66cf17ea6cd9b8c55a1589d419adccb69ad850d9b7ccb614366db7ba87c278666d73cc90a51c5ce2e1c566d375a9b6617f9e5d9b3c60a74d4fc702285050eae0d60ea47178be831a4188fc61c566cb35885d19b1c1220125d1f1599d1d9b0e5368a45c731479c719afc18698a81f989fcb5689f66bb0108046888450b32d85099adc01e008a221112d75a06d941510dc4362e484499acc09601266af2d88c259aaca129a9cb8a30866a30bca63d9a7cd3295d669b2f98c219a5c24208f80499a4c08e9a3c17a07f668b06081fd333cb6629b80f230b889b86da0a120bc82e333889a4328d199a1c4c212f85ad9a0c0920268add99fe3863084e6f1528e6e33c8ee599ec85696d4327014a3b21178b9e104842210780a6408832620ba42d8bccbea2f997d98a0cb762b6a2f238482f28a0667712d84ba1d9667334188c999bcb7695d666b2fa8c212e5cf7a4118f76306821a22390222e58a0d999cb720ed6283398a281997e172997a191998c26e283665f02583457e7ca967e7665b2a5a01d995c01207f665333d8549993df7e992849a7f58bd222b8a35992cb3e0e68a36991c96e012664328f8a3a2cf8bd2126663f2dda2f1354cd5225d663b2dd893d98dcd023a3663368488d6728662f1919c7d98ac0860238add8e3e6028e3662732785ad8e3e38e7f4e60212584920e69fd1960c132046804986ec08a86e5f5316f9e253bfc17a0934ce329b8ce12a8cb6630948cb2988bea2d98c127d483b601488ca03888d64198b962a8899a2658d7641e8efe960662305282d1987cd1a3fb8f95986c4123db9f61985ca8e24d6613905a0d282e660f0d9a561982c67a1da65b7052a5b5981dcba70e86fa71861cb87287cd) (packedGroup 6 0xaa6cba22e2a271aa5cbea3096a772faa5932d8a591a97d0823a06a4b38b8e81a90c7f2a2562e78b99119a25ce262058ffa420a46ea258b9286b646f2bda46d905ea7686b57e7905aa425eb84265f9a1864fc6a439058bfea92957a2d88c2642390a60958fda401aa66a906a4b2ff97e69058c1a104aa426568ea2a92a89a4fb57e790597e65eb97ee1f98b62a9757e79058bfe5f9957a2d88c2642390a60958fda401aa6690595725f9cbfe3068412656aa423a897e6a92cb62309908e424a0d6842aa8e11057e790597e6a62aa4a2dea84a5b1aa931a69c9da90cbfe905aa425ea6a8f2ffaa5741b89823af6417a95a4165808b622f98c264299006a8e95b5a95cc02905a252a95609f2b7a09e8646a5772fa0ce104988261187e6a7e8816a959cddaa2c7f211649972ff8ebe2e88995aa1e27a1106a8397d81669046a7f21980495dbc21a252976e1105b132229b11905c7f2389a416a9d8815a9ec4120d98b728aa6a773fea9e72bda9e5a9cca2e2d16a6f1fca155a9ac4128616a3f40187f220757e7a8f8bfea9097e5a99c426a98c7e63a8aa5b116881aa7dc63a1f457e7a8fa9f639297e63899cf5a8fe9f661f97ea1f9842657f8c02833aa3ea7e9cde72f9842a95cff61dba0d68d19cb9a7dce4aa968b56a95a9f65eb87e6a97e6fe55f6a57392aa56a96ce2273d6a575fba9f72d58e2ea7daa4656d6a5310487f21156a472d58e2ea916a4f104a2c1858e1629996a4b5e5a0ce55e6a471049fb5a90cb6288f8c2588ed00688e6a3f61faa3b1f98815a8dc6b220769bf39887ee0dea9bd67eca4e67e65732d8a571a8cc7e61fb978da8ac846a8a69db252a9d9a55c7aaa55635f345a35da8bc4e618b6a2b2d58bf22af6a2713985b5a7ce9f22bda87da7cc7e6a7c6a23053a69da7ce87e2c5a9f1a7fe9fe96c97ed903ce7690342031838201a87c38e39c87a281988fa7f16a1b32c8875a85c38e1e98401a84c6a62046a0f08a8a0da82c89e2a0a855a81c38e05387a67f16a031e9a4bd96fcbfe96f69ff1bda5b238b98d9a7ec4261f9a9f62bda1ada7dc7e6109881686ba9e63fe4e8b2d58e898dbc6221878d728db69f37f98e858abc7e6851a2ae205497735a8975a7bca527ea69eb2c09069a79d08291b69e316e87d1a77e01e18b69db2948a0da75c3663df69d313987b981dc83a81d69cf1a4881da72c79e43969c7095a4ad697cf1a3c2428b420902e3a4828a2374423697828d107cd3237b431f0c39c5102bc0ae10784220038f3a0c7693f1e784e6a4f68c72ffa8c5a70c3662dc8c1a205a1ae3fc8ff63fe8baa095a10a95483253facea22ff8fe93d1c7ee3d1a1b20958fca3fea9bf117876a191881da28c656a284f7f1a88f7d905cbfea2543b73988b723fc8ffa3f2908286c876290587020ed5f932a09f91a6ec67a76469b722b80d5a6cc5ba18769af052893da6ac94a40f906e2bea1eda69cdc2a3869a33118c6b31a8e45a67d4f61f994dda66c7f21ff9859a65cc3a36485de18943a300a852e0e89ace1e6699303e83b95c9cc365c9698f3459ccda62d7c252da0c65ea69877559e921be9c454f6d3da8516983541988283198bda5fc54a22a8cf2290697b33c85b1a5dccf6151605b169a05a16d649f2d5a49da5cca423768a35a5bc17aa59696b0e3879525fcc1a1098ea225f696702c824597dc14697d6423026a421a58c72ea57c092144695b3f28769a55c4e61d466e79b98741a54c17a091694f0b986eda52c53a14f80ce33d694706685dda50c8a6819693f046852e169693b12f84c618769371ae87d590dc90a90d69332d5a261a4bccb6144692b35585dda35cb2a2c98792a07a8d5a49cc3a3168e45a48c21a283691f02c8151a46cc3a3168e41a45c7861e583961bb68bb16aa8ba16d691337f8eb1a43ccae32c8ae9a42cb263b957773069775630cb562da98c1a41e81e88b6903229893da3fce26a3068fb293a699a3ddfba898644b052a449a3cccb61454203060820182fce9682f68ef35c862995dc24602ca575a3ac4d21a39d41a39ccbe144652f94b9131a38ca8628e68df32b8e41a36c89e81968d714b8049a34cb622f98e2e8f668cf7eba145a32cafa2834feba3185be3fa68c73a8a5bd3facfea1f441bf35e81be2675f570db9f55a30cb623099096420a1b291c68bf2278ec1a13c0ba056497f8429fba2ff8b563888abe25fa84d8f6ca62211a3da3084eb332f8e4525fc97e3ac68bb02e8549a2dcd1623b68b329aa699a2bc4be1cf68ab38b8ac5a29c5be1f468a32ea8459a27c78a3a0689b109a185a25c81686b8ff62eaa10a89c68938ab8819a23c01200582453dfc2161fc8f7e117639f10987e68e7a87da22e47a28368878ab8821a20c6ae208687f10987e6896687b1bb8799a1dc7e60d9a7c67e0a0b5a1ccb723a3686f3488d2e868686ba1a8e2638897bda1ad7c638b98b9a19c79e13985a5a18c83a2aa8b45575de7a29395d5904c1de07a804986acb7a0cba4117a1e1aa16d5e7b)) (q (packedGroup 6 0xa1f8f760958df2420a1c24238e8e1da9f6230b8c2631e85623348e362e190f640890c62318d1944fc0ae5664f4744f90ce423825610487f211682127de8f4602ba21e1a6822a08596da60e94062a181420b454cb0228182183a7ea1754f4702b958e433908e0959f7a3d194c9563c7f28328b6202b958e02b908e4298fca401a9be56657d71a69559563cc262e4a3b27da94c93dfcf7e56390ce4299006423825610493f21e887f2116881e7308eda1959cd5563d3f21e8a3b602b95b610987e67308eda73595fe2f89f62448908e20782565f54f7f3df8b6202b8f4653891fb1f9a6fd44fc0ae56d442310884593dfcb6202b8f7e02ba0c65194f7f53883661fc913d3d7cbf60b6ce2285140af56391fa0b693f202b84128338f7e0bc833e60f8b563888f5d3dfd1fa56380ae83384123df983e2d58e2286b8e8688e911986bcb168af61872a489e93dfd3f20b691fa56380ae83384128618f7e5b5810ea9a9401861ce121fca4162054f7f0b68b7a47e958e02ba0ce104a1922ed87f2a9a869aa0b9402084822aa69983502bd58e47e82da0e993f21bd959602b95fa4fc82da47e958e5658e620dea1860438f7e4ea618756595560de87ee8c3558f0b693f21e89cbd3cfc2de3cf538f341a43d0c9c6a20a442db0b68326104a0ce47ea2c253151fb2d8a1c93d1c7f28d043270b693f20c994621bd83662dc959647e8e621fb8f468cea0b60d9a1ae2e4a9c10c9c3262d8aa9642990064238fca09582daa6f94490c9c2da4fc86f62d8aa96425908e0958fca0c9836686c83ba03687f24e3845e084822a0b48a8656343272d8836686c83ba8ce8c1a39887ee94983250b6c2da861a23e2dc8366aa5909686c83ba036908e095a0c61fc8f7e1179392084822a0b48a8656a623f83195b1872e23eaa56187a9382d9659cc06835a10a1108ebe260898e659906921bce3e21b8ae9462ce3a38342db0b6aa593eccb62aa590a6401908e3f68256a9942db1048c060b68b56388918aaa5a4428f290922108fb2835a10a1108eb60688d72a9a89ea2a49375462ce2210494dea67a5b10b6c4124fc82da2d8aa9642390a60958fda401918aa988c061048b62aa590928358442068908e09587f2a9a845a4dd8212534ca920b3518b2d8aa96423825642486f63ec87e63a891893eccc061048b62aa590928358442068908e09594d206e93761fc845a084822a0b38a8653542db30184121d593f21bd94dea678ea2a608442861805e0b683223cd8fb287262af41c8fe5872c4123a8a98286182da301aa3a8ab8ff23858fda1b287cd0b6c2da0b7a1c90c9e6760c96a5b5188b62aa5908e42982563f69006a99944da8ccc8213869f30bca58da62d08e424a10aaa369838358ff63d58fda0958412a9840af3888bf62d58a9e3068e621fb837a8f3a2a2961910220a806e0958fca4199f6a117a67602b4e532108e51839c7a28394f3f3cf8fb5462e10a8358c1a1048c06110a186115845a3af816e0178b020dc837641a832220c89823cd918a3ba693341482568376053835a10a1108eb6068a051a28c1b6110662b05282d5985c0c6091538f3df938d027c866846a62a9a0809d96ccea280b912644e82563f69006a9664d3292a4d1872e1ca841618b2d8aa95861c412aa757eb2fda9315f9e03627a57e33458e815f6c856051a6155f3cb2e2f6573b2a48c0a36581f227b82ce0b58966257a76d5b2cbf685153f35f9a9825f397da5fb97ae10987e65b297ea7d8908e095845a084821608a973a4fc56cb5f3a9825f997da5eb87e6109844e302a1864fc96caa0b821208a973b5f8895ea6956cb2a4869a1a496caab0973973fc1f20b557cfa6097cea8c9cfe109a18a5e58bea448aa3973fd78e83395715f3d7ce73f84261f98ea2746a98a96c5d1b3929cf573fd7ce392a9825ea97a638887f273f8eda7468b62aa590a6401908e095a0eaa2888195f5c65611657cf5f9a9825f5aac610987e63a8a89aa7c8e122b697cea62cb628e7cbeaaafaa955f3e98a4fb97ce2dea84a5b1869a345a39da7ce89a3a8a0eaa6293ee2dea84a5b1869aa7c6ac75f9a9825f58c0a11397aa2d8aa9642990061fc881a1a886921a693e65c896b62a4aac336581f227b82d60b38966257a2f304682595f5d7d65e78b628bcaa9610987e63a8aabf42391220958fdaa966abb3a8a8923ae6ab32d8aaa9947c6a29476aab205a122aa56983a90aabe1fca9822d89da6aaaaaba56d8426a8ea0c686b9cbe3fe94662c587a64208e8e3459559aaaea42aaf87f2a6097e67698e2e38495ee57f8ada57769835f99882a60aab2aaa8426a8e8b6a86b8ffa2c5908272f8e8e1e98d165c76abfa90a9fa62087f276995b5925e49642560e3398837a8386abb95c9599aaad8468339601838c7623f5a16e838aaa9aadc17a0b56ab338498ce6318adaa7f6aaf8f39102445825685baaab7da8b923096aa33928bce2ee974221baaa1aa9cbce2ee8ada2159742aa8ccae2786a9f301843d) (packedGroup 6 0x2b99526278e228f2984d654c38e2fa8b6202b9952392a86aaa5996a8f290927ee8e7285e8a960518b7e74383fa8f58a4e0bca26262a617f0bcaa01654c0ae0e387a288da7ea654a3ca85ed8568a79849654cb62aa587a202b8e22654a17a6155c732eb87fa02b94f2388a6716d5e1aa0125967398a385652c37a200a2d5442d4068de98923409109499ccb232ba171498c4121fe80ae2d8aa964239092425825683590828f199662de814292f84060bc835e498a755473c2f293a4baf6529b563018aa61fe80ae473a4a253d932e4ca981a5f08b7a0de8e262eb814286aa17e8f38b6a6248a96a0f926671caa8185fc4124409106095a0d685f84512ebc7b22eb9709928c7fa02b8b62aa5908e4249096095a0d6420a3c665981429288c061048e26110a46e49864a31049f5e5e4596730184121eca4a2051a23665991d5928e3ea389a3ce5b497e260263eb5ec96ba50197918f1d4be52ca0cb389a3cd473d94a6d587fa02b91ce53d8b7a0e3a84a9c0970a5f08e26301985a73da276a39913271890823a0856e72751cf6529b564738e932dea84a0e38aa602b8e722d1888a2de8b62aa5909640b9082424a10a8358c0693a82f27da83fa83280da3a48d165aea2765b74e933a4a5b223960cb612a2765ec4fd30de88023f49f5d7dad092835908e0958c06104814647583fa659c212928594b6d5841202b8c1a473810e8ed994a628985a5c2981a3a8974e3dc8f7665990822a59406624594b1048b62aa5908e0959f5e2d8aa96425902e4209092842a0d642382563018412306980e5b497f23a8a17a95f99663af8afa2bf994a2918a962648e8e15d88e283251cf1fe80ae53a94f65338b62473aa96654a1796d5c7fa02ba98a5148b62aa59092425a10a4208bea2d89cce6d59575733c10e8ed833e55095868de9406340910a56e47fb02b87fa7da98bd41dc0860d247fb1fe8a92a70841241d9f6a2dc836602b981a7d78c063dc8f76835a1b28609cce0ee47fba7090767da80ae62887fa6064d7b3018d7971ccb3a2c98d32a6b4baf153981aa529c711fecc061048c1a6168ea2a71974e1fe8a962a18f723de8f8262498ae3f79046252a4d21f48bae18f994944be63e1cd8ad941dd0767da80aea70841285298b6301aa7a5f0912e5c2879e72f512f616a99a44ba7c60bc8f7698f908286c8c1e6245ccf03682d541ddf6a02b98a202b9f6a41da9c135ecd7a071a27a3af50776168ea230184122dc8366306aa7a5f0a9c62918a962a1989262b894a223a3c65c2879e6548dea5dd907673391264088e7a80b63c72dca3c634580fa2bfa3ea8d469c73a8841230699663dca99a9f169c37daa98b02b95c97dac0ae7daa98a8d0a9bf1ff985da67df5e6075f6b7daa98b02b95ce2dcaa96423825602ba4ae567698337aaa25a41ca9624f660f293822a97251d72a5a1820b151cf2d891d6aa5909210491ce02b8c1a98394ea5338ea22a59965983d1d67dacb62aa5909686c9092835908e0958bea7da65b3210a5633848ae585ed09283584123068ea2a62a57d7dac412860a5b1475c0ae5678bea02b94522a8a9c642351cf2fa8b6202ba17a47591cea41aa9642390924259036420a1b2983a9820d98f4e9589706627931a4c8879e6058e627daa611a60d4ea8a794f1983d4e6983988da41d5be9fad5c68a795b985ec0ae389a17aa9ea6738f294cd961c45208482cd85ecbea02b94522a890928429b5789d959d473d1ce475c0ae55d94b25eda0ba424a0d655d8412306979a3a8a57e656a989473cab62d880ae85e9b5647391d6aa5909686c908e095841296ca55b7d794bd475cb62aa5909283584122faa181473cbea56f91d647394525618a620d98aa2398908e42490969649036420a1b27da5b572fa8b621e7a55a2988c2242390924258256835908240ba1b29618412860841296c948e3458e8e2c58b0e1149b5623a65b310483660ee9b5611465875508f4e514617b2fa8b6256e94e6104836682e908e4249096095a0d686c84520ee8212036a179956d4ea3d396fd94de53695f63138b091158a8cb7e2fa8b62961a2a296482f22108a468c464cb2a78e262fa8b62306a4c9933c1420b564cb398837a8f3a5928a8910222f9065905c7a20e383f6936a9058c3ca6262362c385ba1898afcd726cc85fa1819de57e1c3667e1845188fce228f2623b2a388562795e870528d327a1a5b5826c0ca82661cb38ea465871cbea87161af2298259838ca4e61460cb602974e6125f6ba0e8e16387a67160ec0b201256db2df8a8e24f558f2d5a559501cb6a93253f32a482d547ecb56388a3cd44fc81a8d5844143dc26611050f393389e5431c1421018f7f16d85a60e2a5553d1c13a0cd83f52e1cd023a048c730c90f1071cc02071844102bc8c62e180ae611a0ce02b96012e1c0ae23198821f984264fca0c620595063fc87a20959cc21168eda735865672648c73df8b623d191fa1f98b6202b93f21bd8c1a44f8e620de974e838aaae)))) (q (q (q (packedGroup 6 0x3bde24e8644e9313284c21e64e530b082d60848a462834c6b3fda0d68c148ef4488815230ca8e73f47fb0d9aa510b1c0ae0b198be02b82c61fe981e23098ba98695cd1fec0ae0b187fa53e88c262e98be5739f62425902e4249fba8be97c61e8838e88d989631a98a6420a0d642382561048be22d5933e2a488ee2b182f2a11a0e60fd970e2c880da3458e7e2c3a0de23a86d2295a4163b098b123bca920e3a2fa5f187a288d98961048b5693a82f223ba846345970d23bc7a20bc8aba83983f62c880da23b88e62958b1262ca1be1144c6b2d5895a29888460bca8460fd970e036a8b5230c0ae0b198be5738bee2d88c264238256104a99e0b180ae1fe94fa5738bee2d88c264259082424a0d642382561048b7a0e3a84a5c388c26258d163a38b16a6f8455230cbee10481468c848bf068a5f50b1c8be23082c62d58e222a780ae2a48e523db8c6a3a4981a3988ef6440a3cd3bdc37a30697393a4c0ae23082c622f8c6a3948f6e2a484123a48e222fd8ef65f0831a8be90627ee8f6a44184465f881a293397093bdce921e888c202b82c622f8c6a4cb8a922d58e222fd8ab62a7985a80b912644d977641789468988abe0bc8842a8083f604b8ef627a8d96363850e7674ef71e883f604baa0207c81e29059cfa1b48bbe1d1873e2788cae1434c6b2a484123888bf631a9f61394c8c22a488be3a482c62d58e222fd80ae30681462df9262475981a0de8e623bd8d0239f8e5244182f2a3d51d72ad91d67d852633a48b7e05188be0b18b563888bf602b838e0fe82f28989fba416909244ca02e7d898593dbc2c638880ae624a3ca61248bf2308e92a6282c63888ab602b8f6e56e88be392957693295864988d165508142a8082f249688da6af48bf2a491da4748e222fd8c1a52395860de8e6222f8d02345954205087aaa1182d60b485b23d1832a07880c601248bf2d58a9e39f8e8a4409116419a16e22f8c21523d48e498d59e2d58e222fd910a3dc91064248e7e9c795c22579261523c7a22a491da3408d1655081423d1a846a1282d616d832a0788726a3552632c5a9a610982121ff8461442cea22fda3bd3dbce92a6280ae0b18b563888bf60518b7e3db95860e383fa0bca262416913253b4f6f38899693a4c2c623087fa02b94521048a922d58e222fd94f6aa58c6b9109092210a0510b1c0ae230948e31a95c610498b62fa8b62aa59092835a182425908242382562a48e926238f6e605837a50184525c1821205082c53dbd48e31a80ae62d95c62d8aa96424a0d63a4988e42590823dba86a5f8a4ea85f97053dbd48e31a80ae23098b65718b62aa584123a487a262398b62d8aa96424a10a83595c6615a1020bcaa025c18d162a495c662d8bea86098563a8a1023af82f235c83f627aa72273a4e93424a0d62df91ce7da4c6b23080ae3068a923a48c6a5398c063db8b6a44292625f0981a389837a398a3ce44091068428eba2e6973b419888a223a15262b526344280ae2308e922a48c6a5398f6e2da8c06104aa9649890921eca0d6050a1820b5510b02b88c23a48a9231a94e63db8b6a3028b7a043833e864973a5c2981a4428baf3988bad5cece122da841202baa964239096095aa5e3459f5e5b44f6f104980a6248b623dbaa95539ce9202ba98a56194e655da11656754e75618e622d8810e7338bae5504c6b98f833a0cf8c693a4c8c22de80ae113a3b60e3a84a9c08e925f0970a5ce806a141a8e93a4e3b63a49951328cd9618b4c6b2b697da5398ca231a59530e3a7022dea84a8ed88c22a480aea6291d255d95422fa8e2653995ba5f8910684294ef851959d539cb7a3028aa698f8856051aaa60cb893281d8186259a239523c7fa02b94f202b87fa514841253d99525398b6aaa5908e095a55a23080ae1fe945253d99525398b6aaa59092835948e99c94f638491ce865548f02b87fa53da6722c888c22a480ae1fe945210494f62fa99525398b6aaa59092835a182425902e420908e0958e1238994b27439c72345948e1e79cca295a15253b5c732a487fa02b94e62da9c722108a9253980da2398b129615d0f30291ce2ba5c730b182128d68451654c8c21fe80ae98f82f253d94522d8aa96424a0d693a4e538088e5224c4baf4408fca65248c32eb80ae23098b62d58e222a7a98a30198a21fe94f63069952606837a3989c722a581462df8ef63408e7e3a291022109066222893171cce6262d8b56628a84262459532d5a98a301841202b87fa53d838e65498920518b7e0fe82f2898906297d8f6a8c759532d58e22a628c0602b88462af905a44ca02e61648c32d88bae02b8c1a71c995274395be603989e0de8e622a78e22910aa964239096475906642088c26215d0f2d89d0eaa5a17a475d0927eea0d642382561048bea2d881462df91d67da82120bc8452898837a605617b2d8aa9642590822faa17a388a3da8f3980985ecb62aa5908e09584127d79815743d5c69fa9586388814665ace628a8595371c8bae) (packedGroup 6 0x591eb5e59169e70e18489685cea238986be398a9e62e4a2728ad91262bd9a15a79ce621f3a22aa798fe1591d6465936b63064824dad7ce2638b96a1ad6dafe0989a11ad5cbfe06f501f1fc87ea1f89651040d01e3c58101591ce225915d3317e9d31965e5964e96b5324080be22d65afa1a87f21f89672388966996ac38e0e188097efc3827ef6597388a59574ddd3696ba5aa77a5d377509d7217b9d35415ce2280b90565fa628b10b8489711dc468a29ebd9dedd561bf9e9136dcdb693c60930e384021e58116051a21580ec0569dea03a7d3542b824a9494e9d3a650a6b4f0bca0d9a6cc41a95f87d2068a9b17ebcb5e298a8c67eba699ad2c3561006b473458a5699f6b43106a8a5acfcea2a296b3b3a884093dbcf6e206543b1f9a125504e28e43353a750e93a6433a28e5046b3712a80adacce02e0bc86ba3848749acbc0de90f6b2b0348541ac7eb1e87a6b2716e8625ac8cbea2d98f6e87a63b3398a3b1ac7e2c240053db3a893d9ac6c38a0499fc1946e51a3b96b1785b90cdac4cd8e31b60532d7888e8146b0f84691d5ac2c1e607d8049ac1ca4e9a6a34e4236b03339a03d9ffcaaa2ab8bc22f1a7fdabfcca62206afb26188d22124a7327f8a71151cb2a1de85451f0dcde1f09c89824c77a8246af736589e9151e05e15180ce2d1662fabd9cb298b9b9dabdeaf6195867a71b6af76e19b831929b817a8d89229698ad754c6129f05c437189c9e1549c7570fdc4270f9d7a1c09d51710dea271086fe7145ea31c186fa7a86af309a9afdabbc2de0c86aeb37c86c9ab9e6929a38931ab8c39ea628bd61266adf08aaadb0de845dab5cca634d6ad32dfa076012812624c6acf084a9a5a22c0b23bf659b10a848983be0ee966670708a87f2116a706a2261d30e2849e08d8489027c1462df8c0a215a63e2a3809e24c832e81d81e28746acb1db86e1ab1c96a2906ac300a80360936abf187a92a18b6aaf2f88be62fb95e5aa9ce327ed6a9f3008c066336a8f340a67f2d8a67da9dce26a9d6a832d8a335a04c412a0466d79b5828da9fc69a9fc6a7b31f88d6000a7322126a67a4b862a1416a637eca101a97c07ea96ccaa1446a532ac8aa60d543ab2ff81ba0eaa57da57c73aa576a3b029804e09881059ddcc76334a775a33c18e1775b5b297a8cd6c7db5a6c7670b73eaa7e2b94e6f39ba70a0e684992b8cb7a2b86a271af9e991a2c51e1a269c728c8a3a22b8245699da660098541a70c732a3969bf02e858205766f774f9d5a1589d216d6db5a9bd85fe6db5b5b18286026d05b1f75c9b1e9bd5ae36b886566d669af74586566e6621733da215a66cd6617464e72f98a6a30a634f3058be6939624f8d3a2f541aca6e8934afb1f8a6fd280cafa2809069a62ce723b969472cf8489a48cc9e34d68f7184a8f1a1dc0c20328b460f887b57edc41a7ed65c31fb837a896c4128966523355a08d0edc36e0ed88158eccb62970634b1f984262d8a8768eca52209582868d2574f5d3a13a86268eb10987e611661e3117845a2bda1e1326d03e0958c9986fcf7a86f90462bb8a15a33cbea30a5c7b2978b8b71e908e2e263732d3a371630cb62630659b2d4a599a14c29aa14606f35aa94581ac78281aa06e17766bf2a9a6bd89bcb6a89b64732dca4712e5ca5a2e5664b0e4a649913cb5691368c32fa90d5a2bc96235b647b2faa8ceaa54b8b0868a5ea2b8c2e2e48b8a2bb845a91ea921a2fc18e98568b729ba715a2bca5e30a9c7a42368ab37a8dde27a687f3659be72a289ed6c7c6066c75aeb6ba827a6f968432ac8aae1ba67eb8f78a0d71ed03e095821a117845a2c49c799f1cb66aa557cf2578a7a5f3a1f1905cb6290567578488c2d9a9c25685e66732cf87958b5c7aa8b5661b2a0a8bd956cd2a9564203022820197dc7f28b365b31a78291961cbea89d655b3478c6d94acd9627b8962a518629948c366a1f6513370a26193bc3d216c64eb2979889932d70e34580f68bb88ea62c888a85f64bf132a8ad928c1267f164972578a39905cbe2a2a63c73a8a3bf2faaa968e1dfae3af63732f88abd8d6c95e29e89ed8c8c6ae1ac95318b5c14e7f162a32a28ded898c95e94a576b40f82562ea8ba25da487321c8add42fca6e03ca371404cd1a212901242f4c9b0868c9a2c48a1585ec42685e4a772578a7693c624f03c829188ecf7a0959046423a6a628361e32e48c2186fcf7a0959046423a6a985fc95e29ea1a585ec216944615325790e1845ca8686960df22aa1dd2d2cbee2d26053295a4969c7602338ba52283497e13d1c7aa3d15fbf2cd838a8785f6b22a8b45743dfbe7d85cff3458e8d733e11e84f594b398994971cc3820ca83f9719c7fe5fc4e530688e5165ac7fe8d041870618209654c14a23057db8648aea2dda01d0c3cbe20c38e2ea30576330f86ed5cecb7a93b8ade21c804953bc0920d544db32384d91f2c0961f254e7400a16e9c5548f4488819498c2f285951d72b79c668644f6f5d89001027cb7e0ce809d)) (q (packedGroup 6 0x760628f20da5b64bf8a562d8a28eb048c218a3c83696d92fe295a28e48583860509092842933e2fa91da89da02e4a48e2240293258a3cb6230b908e095a0db08aa515451d0ee457918e8a391464cb534f0c29055451c83696d92fe295934e4c3883696d92fe295a0da20da5b64bf8ab645188264cf91da873cbe6295a71a424a10a89d909686c90364238ea23438d062dc841a8f2ab0639e8e162c088c94d3c83620f8a92476933e873934e4248c0a83589e6068a57d8a3d0ee457918e20da5b64bf932e2dca28e295888e20da7164249096835a10a40b88de476933e2fba02e3a8a10295f8ebe38482f22648aea302930d8a3d2fe8a3932d90ac806ab863bb3aea10a8ee50ef4cb918e297ac1243b9f724bf933e9c69092842a2764a491da20da02e88fa41f384abde4c950ef097ac124638a5e20d883a461a41eb03909603680f242092fe34c893a2dd93264cfa42a43b6c132fb91d9b03d1864638a5e097a41e425a1b282890ef4a9918600f803209390ee485880696cc39e12b849503bc0ee087a5b18c9c1b68c9677b2d3a3d988ec88e295a2398c0cae64c9628f295a0db4d391d94d4d08ea3e534f4c98be2106830a836a1cd4c5e77a7af52d3109841a4694f6785b8f668eb9f6248051ef2dca1ea8c0a59d463d2d247b918e4d38b664c593524d2e28eaa552ab12980ad47bd1ee4d3510b5638e22442910547bd31647b8aaa20e90ce42990064b4a1ea4aaa8162de934a88f9351b02cb7a2b76b932d882f2ae46bf72d8ab91af7cb7ab026a5f167aa5da59c39ea1866af2f18b45995cbb233763ab2d7a3a9955c1ee93fc1360b55a7734f8c8e35f9a769d06063364a06190eccae31b406f31e88d601b63a711ea9658e4c33e98f626709999e1885c17a9958efd86dc36e999a1b69ab619b0cfa2655e2da3e1579d255e1c5a695585b55d7e71e223a55d55bc48a2f4a19952ac93e24d885e81d52775e292765d753e3005851549dd56e49d94aa2d98afa01a527b0db8e62a0ea43a8284e3790885ad231c8c638d527749d978a93f93e201a9f62429900649e577f1a8a3a55dec89ea0552775e2a4fe4f8978655b975e10692765df974bafda4e549dd78a2fb92765dea63e0bca392433978958cc1ba9399fb210d527793f93e25e2a8b65e2a4fe4f8956e49d974a887806949ec6a28e9975d49dec0e54ca21658c978a93f93e24298f32424a0d629bac12036813a048806a58c838693f93e249e9276af79fd60848325b04c7a60e1978a55b8bee2de84020bca1665d76c0f5e2a4fe4f8909640b908229b8b5e03da321b02c33e2b9621793f956e11384aa8856323345a1da73f62174238256b02a2168c8974a7de80698c8e4fe4f8978a1e9806a8c8a6d5885e4fe4f88b7a88583fdb02d78a424a0d64736c070bc8b4993fc06a93f956daffc2168cd64ff5e290ce42990062fb975e8b6953293fa1ea5d264ffaff97862dea4fea128f56835849e095909258cac033098af68416bff8a39f6193fc142a8582f2859956d885c38e0e1974a83f96312e7ce122b84b972e590222e7a4fd2d4e04288541132d48846292888e0446bfb2aca5ddafddfb28906b1b2ee8d6d1c4ce2e1c466b3051a236ac683f60e0a6b1afcc36e881e3ae3d2a205afbce661b9442306e8421afacdb235b6be705084a9af8ddb615b9d8dab7c802ab76acf251aacd114c4524238af630866ab7649be21979de9715c56a71564f329fa4f1426cc4e34d42932d980ee1a78a5e08782923ca8f2e40f909a9aa576f300976d850c7de85062ab10483668aa6bdf2019631af6e1b696769c7a718251821c08e8216bd7329a499af4cb461dfa975040c0a60168c8a234aafa09c8101af3cb7a85c607372285ee727406f01ba07114ac0aa334856614a415302d83ce05446cf0b786cd744c7560e987b9020c0828f45d0774488d67416bcb17a9c89af1c5e232d8d9daf0c5e20815caf22e815543ec2de37c870243e5c93724860617e9c81724dc9217a9cadaefd0ce42990068956bbb1049765aedcf220746bb36a08ae5aebe3a291b63e7401a24589ee27a840484f325884e8f984ddaeae4a62f5a481ae9e3c22d14e53223894a3949fa9ae8c88e2968a1506fc94a06f54e7539881dadec696ade621f1fa86a28874ac30c28ac1ae7cb722be6b9b12982c5ae5c6922086b93388a175ae3c1c62eaa5bda3fcc060c1a8fdae2c02607f69ef30081baa7b6b8708783258e8e3a20bc83ad8cac2568ca6b8304e84019b5e2ea43356cb9b58c2941ccea22a78e2241c91365b2576f10481ba294976dadfce128f2614f1a4a14dadec1b60a5695f05084015d9c7f25d966932bdaa95871c426871624f2f48bbe2a3885e07b89e578ac9c29a45c3332fa95d1e1c4ca130878570ac94a8938a0d681dc3270a88d66815a0368088d67085a6f78a88d669b6b7730288562785fc31ea814e7f0468b1a78689adce5a6187806983bc30a03ea0edadbc7e2a73639b8e68c25adae12682e6b6705f81fd) (packedGroup 6 0x425a1b24208c1e48c8b6220d84ae0eb80da23580467dba46e8f38e56950929e4a0839e1e7880616da74e7b540474728bee295917e9c590927ee8b620eb88d62b092e2425a1b24208c1e48c80da34088360088c5e011803e38480e22ba82f20d1a59e4a7879e16d9ece1398de60ae85de4959dee6cc40e339e8bee295a7164249fba2d888d62b092e203880ea3438d06425a1b2420a10a40d908e40f91422098c0a4bd92ce87e8e16265894a9cb899a2328d7605b836290f4a134728a569c59096420883690c8e8296392e238482f22848ae90ebca569c5909686c908240ba0b60eba46e0c292e28e88a1330292ce2528a11114d19e03b92c647290ce4299006310925611492ca20886ae6969155114c0ee47292c63109256317803e17590ce4299006424a10a423903e03ba20a4a7923e11492e2127a07246992f5114c0ee463803e00c9156093821e114a429310c0ee47290ce42590824249fba2fb83862d888363178c6600f8c4200c91ae3a1a3ce395929ea18923e2df92e24b2a2fa8f692824b387a24108e42177824e7009e0a18e9e5146bc0ee47290ce42590820e18b6246b8e8e395a8622de92e2470ce224bd51af3848e7a46b928238992f546bd0ce425908220dabde4b8958e4bd4a134299006423903eada8822194864e28451a73888eb5467c0ee483517b10484592bcca4e2f98af22c38c228f7a1ed45cc1467f1516b0368d028d4514b2d7a4d240f93512e2c7f22e24c9b1faab69114cda2ae8421b2fb8412297821a86f8c9a114502b2fba2c53d9c2f238492d12f8ca5693048e3166a96103bc8e203b918e2f8917a45a902a10690ce2fb9092429a0d6401843e87a82f245c8f664ab9a5a452517320d8ae6384a3ca4af502b2d88022011803e00c902a1f7919e45c916d467df7269691ae4538a5e9d5aa3545ad16a48051932fd91c145acbe220d841a46491a62fe92ba46787de7dc9a5a492916a1ac880e3fda0d689084424d181a206d8a8a27a8d9649c51c32d58ea2388a3b9469c41a4ae919e4d787de7dc9a5a492916a1ac880e3fda0d689088ea4d1519345e8836464935e68092b9464c41a881a14a0db92bd45ecb7e2dd8f6648092ba467abf24d74f67008804600f80323d9916e40a9173ac892093d9d0ce42490a6835900687a917a8eb92ad2f8c8366f092264698b762f88f66464914a96da2da45c4f67ae78be3008804600f803245b91c22f88f6644d82da48251a7504916e39ca96612991a68d282c645352274808e72106919e4898b764d7a14a4da5227a59a0c64895bc32aa883a46c5a0347ba1ea0bc8ffa94c8ae5539c49e0e1a2354d0c7de44f52d389ea02d454d2164e9514b2aa883a4339092429a0d6401a3ae87a921645291b2454521743391e742990065df51b32dfa815283d0367ea48e303b88e247794124d048e303b88e246c88e2283918e03b8be62528a5647992d29c191a5479cb5ea3e908e40fa4d2368a72e0848c5e00f8c5200ca42a1779215283c0ee2388a0e46ccb5e2be4a0f46380ee2388a0e295914e1f886a25394a0f2958c5e00f85de2d788362be91e62a4904246c89f716f9e15238c0ee20d88e24d18a0e2a4936a4808ea2106904249c89f644996b33f6904b1f8a8a527dcc063a8883620fa02e3af8e2235c89f64d750432a481f2abd4a0f46380ee45a821e2838ff240faba2368916a317803e3148032177824e1a8a89a489a42a1529bd61989bc1283d77e45a48eb3029d29238d18e03b897a2928a0e45a8a9a23a88e2235821e20d803e00c824e70848e3463897a2a68a4a23a916a20d802200f80322388156093821e68048e3292888e4098b6a410904a40b900623888464d7923e87a92b9409ca4a252888e93148eb45a8a4a2528b6a22396b223a902640fa4c55acca4a223916a252897a008803e48081fe10681ba8908f5640fa6626d152ff106a24148fcaaa20e8b7aa054a0f292894a2238a0e489aa0e4128f8208aa8e9283d2fe127919e48f8a4a252888e9348a0e36882125aca42a4ae56b339887de87a836e3fc8fca98252ff48f8a4a252888e9348a0e317803e17792a719b8656720523f8f99049485c54a451ca4a252888e9349d8228350ef2a28d96add40ef4cb8b6246391464578a5e43b923eb048c224298f3248580ee4615217451915e43b923e463932e2d88a5eb048c22425902e8bb92fe420909220d8aaa20e8b7ea0592a68dea3ce340892e2a2930e4768e1240da0d620d841a5aca9ee0bc8aba8c0478b388958e1e2a02d451d32e43b918e20d8c52310914648592fe34d8a56751933e2faa71a424a10a89da3ca88fa41e4a45d4748f92fe345802200c918605784a603e9a21485d1464859d46ae6514745192fe7518a9646192fe2d8883620e933e2faa23e4c98b7624c80da8f2a0f68e6514748f8a56345933e2faa71a4249096842908240ba276501a3aa4a492a603e9186476849e8eda02e388932543bd18e43b915e45191868a3932d760c67a195866e))) (q (packedGroup 3 0xeb445303b92c6011918e45592f22978b890ebd2ca2958bee08a87f2a04404703b80464bc40eb398836e41940e30c2a175011d19e2d880ee463883620e845245f804603880da03a8c2642583ae38488264b88b7624e8ae6340a9f1209c0ee45f918e01191c20ebcb6203b80ea3099096420883a8f39f6e91b929e395839e81992e28d891c903acbee47240e34728b6220d8bee433a39a42582f20c2908286c92e282d8b76958a46d011d2c645f92ca295a716423909240f90364728bee28480460eb883603680f223591567408a9239492cd011d2c645f8a1234091ca295a716) (packedGroup 1 0xef08aaa81011c04603b918e11482c64b1844e4bc84a647290ce42382567de929e2aa883aa058b7e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(3,7172055114212445188),(17,105667),(26,45121580),(27,11407790846519817),(32,16313948932745),(39,7508385767961233),(43,41976351),(56,4088064785005081),(57,14678209252042764),(58,7443259973730594329),(59,6676400585238),(64,3840672102620681),(67,7506732205027985),(68,2093335735418264137),(84,6520674013221508),(88,13766483845257),(89,8670227179314823),(97,4511354647745731204),(103,7118946850904203),(111,3064414558519884536337),(113,19526677969434),(114,5279768801946375172),(128,14041767813261),(129,27425579149),(131,8811239545853579),(134,3876957330356753),(148,27690344591),(149,211743),(162,1990149329747736646423110),(164,3876957332976145),(177,42017311),(182,26130202536507),(184,3500503850672786564),(187,12252776573075),(195,13041429017),(199,8595172863797785),(201,9575655494917128),(211,28501422229),(214,74760789),(232,4440175285804028551),(234,1154672002994918930961),(236,32004743277),(237,4475101932057),(239,31854777994),(253,12665898739848),(258,11056284949046301),(263,16386965476009),(264,378500636860101085897230),(269,38125447180),(274,6061620504050189),(277,19662099985430),(278,19662099985422),(279,19662099983374),(280,10066995192540174),(309,10277415978813956),(310,10281334063779877),(311,20075359784997),(312,10280715588487684),(321,12392635386500),(322,16310720352421),(323,15691170269828),(324,15692244011652),(325,15692245060228),(330,20217633197577),(334,24471752326),(335,30917873831),(336,30914203270),(337,4439648894877519511),(338,30917873286),(371,45176458),(372,61429931),(373,31452124810),(374,53303467),(375,61429386),(389,62215821),(418,5444222898793619982),(434,10774259140945426),(435,10774465836246549),(440,24474904210),(441,32528492723),(442,16654588274322),(443,32527967890),(444,32528492178),(452,5849088813597),(453,11422418973),(470,21311373730854),(471,14178668060298),(481,25549696675),(482,8605794596381),(496,13079559566899),(497,21586252686378),(498,32935873173),(510,19662502640153),(523,1895035650505986054),(530,11406618723912196),(531,1515747497146862084),(532,11406619798702596),(539,8072368135432852),(540,7755433908709509),(541,15696548434117),(542,14595962014340),(543,15695473642116),(544,15696547383940),(545,31865277069),(550,24269800878600),(557,15833181032070),(559,13834129842701),(560,7226632154718856),(561,300367173520457916459018274),(568,16042288302741),(570,28642215577),(571,3419215024897562),(575,8671395412546198),(583,55652441),(589,15970888681608),(592,27030023335),(598,6677217972756),(605,14183645927050),(607,14680484524357151),(616,997874819449475834380),(634,16245767637132),(637,14316489176621),(640,3848347807923899764250),(642,11759150178276422),(643,7515246648867719180),(645,11759150178274318),(646,11759150042745870),(650,4512023838823888015),(651,32130567823),(665,7191375154029120),(668,6056748940984852495),(669,31998188233),(680,47270115353),(687,11970670340647492),(688,6128138514196347417),(689,11970670340647444),(693,15971963998916),(694,32805067465),(695,15147331848340),(696,16797136153241),(697,16796599290004),(698,16797136160916),(700,8192407150157),(702,6677617473053),(710,7786378383466204182),(722,6677608544788),(724,4439156316495236758),(737,98685556),(741,1018473647945519507741355025),(743,15146920784501),(747,50614522399),(760,10104592949878345),(775,25876123374105),(776,24202299093072),(777,47270115416),(778,47270115408),(779,47270113360),(780,7011619336587609122),(792,31585291913),(794,43116149268),(806,6674527828505),(808,27560069260),(819,6675601568273),(823,16042699105430),(824,3419216088935441),(829,15903245291158),(848,3811454250301361529882),(852,16314218419850),(862,4406440633842202),(874,23932512403),(877,16177048687817),(899,17212950832818),(909,4186813586341186696),(914,64334004),(916,414275456784020530743192359492),(923,8809174194273946),(928,98625640),(930,4159741348588100),(932,16930540701334),(940,32946874533),(941,51035564140),(944,14321486209675),(954,7009925527627107332),(955,7154040715702963204),(956,7155734524663464994),(957,2623840927136948959770),(958,7298155903778819076),(959,14175577119366),(960,208749),(961,5316783586016496644),(963,203529),(964,207625),(966,201485),(967,7472843820673088),(968,207629),(971,217873),(972,221969),(974,204565),(975,5533379409930627588),(977,12460950106757),(978,146201),(979,6678156431897),(980,219929),(982,16799525405),(983,51035548219),(985,16856303040029),(986,221981),(987,3419218112707632),(991,3321064517108313736),(992,221983),(994,201509),(995,203557),(998,32123213453),(999,217897),(1000,211759),(1001,6838365632402564),(1004,8602970781215),(1007,213813),(1008,33080071870),(1009,12392635386509),(1010,211767),(1012,8116290993690),(1014,211771),(1015,213819),(1018,4403346247801370),(1019,208745),(1025,222017),(1026,7506732203191432),(1028,970295056187289522180),(1029,11442425605167148),(1030,207685),(1031,24469078591),(1032,7588219999861902358),(1033,22962928652817),(1034,9999038878594073),(1035,215881),(1036,217929),(1037,213837),(1038,217933),(1039,211791),(1040,27566103185),(1041,217935),(1042,11056285351696922),(1045,8601358580244),(1046,215893),(1047,219989),(1049,7444104811786046486),(1050,4903334301642531342),(1051,7444245549811274778),(1052,2255113478281393690),(1053,14588969297037),(1054,7281835314229838882),(1055,199535),(1056,215929),(1057,12709063000365100),(1058,10281334063778325),(1062,16730165448872),(1063,4404105247472154),(1064,11842745355909),(1066,15965241806889),(1067,22279762250253),(1068,62216363),(1069,7335878509758284834),(1070,24472539303),(1071,3418941211028497),(1072,203625),(1073,1995569424477741724305),(1075,92324381),(1076,1145755686969908156450),(1077,24202299085329),(1080,54367433),(1081,8668436978553479),(1082,8602976021012),(1083,14664816235181),(1084,2032968233056112547972),(1085,5119329510078554639),(1086,1145809341412098976260),(1087,11546325554582033),(1090,16808192571),(1091,3418385549895692),(1095,2143648697220525789319),(1096,11300861594058266),(1098,4405204759624217),(1099,14664815964853),(1103,1659615914115740684),(1105,11763284889606729),(1106,7572182309449),(1108,3824125710671574557),(1114,5916930096207273545),(1116,7084723748284561),(1118,19662099986958),(1122,8813030684322482),(1124,8605799590459),(1129,51035560021),(1132,14458119876249),(1139,19536355278365),(1141,3970782161138690180),(1145,47395927569),(1147,4474699264532),(1150,50498677303),(1157,6674528877073),(1167,28639587993),(1174,8602976034836),(1175,14041896262276),(1176,19536353981981),(1177,16317309628629),(1181,45152300),(1182,1953810392655992839237145),(1193,22859013647),(1194,21246280223),(1204,8605519329812),(1215,19526681639441),(1221,16792295131189),(1232,849723242957730231308),(1234,8602976813627),(1235,8601358580249),(1251,141381953524426933320393690116),(1257,28491950096),(1270,2255887531376403482),(1272,15692245060235),(1276,14109005650056),(1281,50485030441),(1284,13036189213),(1290,7614280338854055),(1294,47395927583),(1315,1750638092752010778),(1320,25869826975832),(1322,1097585026607238968054920),(1330,22995356301),(1332,14109005651084),(1337,13837352645265),(1339,14592731589266),(1356,23129511976),(1369,11839114910340),(1371,3736063566748918414),(1379,50498694229),(1397,7261737586039324),(1417,11757088458445326),(1420,6676131620881),(1425,14592729737758),(1450,8318657663940236),(1451,8811239547181722),(1452,14539538188491290),(1458,1750639121656978444),(1462,4186567089708147336),(1481,64343732),(1486,272862780919452800165398783114),(1488,33752991924),(1490,6676131623953),(1491,8602969206303),(1495,1985003053085659662),(1496,30783137426),(1497,19662502638609),(1498,14539608926469646),(1499,5439181568529),(1500,3897490084502776968),(1501,7444350964144305695),(1502,7614283297156761),(1503,42966742545),(1505,6486454134968454),(1506,5851894027407908),(1523,8812477839940250),(1525,11561532154396),(1526,8600133716494996),(1528,50496311849),(1529,4258730509328272012),(1530,45666839060),(1550,3500503231390880388),(1584,55677017),(1618,41621934623),(1620,7226632157085841),(1625,47406166071),(1626,6673716230681),(1658,16799513113),(1662,11758256690334734),(1665,2199348791139014054414),(1669,8598271585845),(1676,11429480550953),(1677,3970394376047501961),(1680,6673178833428),(1681,13079561179144),(1682,27425327757),(1685,16380781465608),(1686,27028959889),(1687,137993),(1689,8424893539242151),(1691,1921998196476869644842),(1693,2237698376816675337),(1696,26486067365),(1703,469962029316103769843634822),(1715,32930621074),(1720,8386544036504076),(1722,3752000702277491721),(1732,8177644745035333),(1735,31718447149),(1740,8316179050420748),(1743,54363793),(1749,1007656318998974965025924),(1750,24206058495505),(1760,5851619971064334),(1768,4401152509595623945),(1785,8318657665536652),(1802,739295614444095414798),(1804,32927468181),(1807,16791486146613),(1808,22323216425),(1809,16792291452981),(1813,2996171391300291593),(1817,12515551243295),(1820,7612284111496840),(1822,6676408712721),(1828,16240655489549),(1835,5357938585176137),(1843,8601441397204130),(1854,12599998097555),(1855,25854384050729),(1857,4259574313082982921),(1858,33080048795),(1859,13041429021),(1860,24874348057),(1862,28501426292),(1863,31326309001),(1868,3068225480511735821),(1869,31720032301),(1876,16317833628297),(1894,14315960442895),(1895,8036630108915860),(1897,13036190749),(1930,14388849352333),(1932,28079870000),(1950,14167104066076),(1953,3826243933274722961),(1960,7261737451814929),(2003,10280714513697284),(2004,16790399776301),(2005,1750498178951817233),(2006,5984198490590290444),(2007,38400704026),(2008,92324437),(2009,1995533324692024273041),(2010,8671258779164310),(2011,50496858137),(2013,7933291039),(2014,19662508932637),(2015,25543124622),(2016,147225),(2017,3098358543817736),(2018,62740106),(2019,33735927442),(2020,16383071298190),(2021,27836912270),(2022,8606334626357),(2023,7613663605498504),(2024,3970781954711303318),(2025,16383070510219),(2026,5984022775561750540),(2027,4404722654279213),(2028,181021),(2029,4087445900257821),(2030,213845),(2031,2309813013807095421572),(2032,7084519739962006),(2033,7084723748284552),(2034,16455553885338),(2035,32936921749),(2036,3501489495608204420),(2037,1792762621681473227908),(2038,33733826186),(2039,8671395410446998),(2040,193345),(2041,50617154608),(2042,62215823),(2043,32946901716),(2044,8212551969360020),(2045,8811239537718411),(2046,539357039721086848620578),(2047,203589),(2048,9471478259026436),(2049,187149),(2050,13147069030543),(2051,8177095005516424),(2052,8606340147297),(2053,8318658068945035),(2054,28506688165),(2055,27432946341),(2056,3418736004721193),(2057,1007656715386593971085962),(2058,32943204531),(2059,26130208814621),(2060,16318114931866),(2061,26488164517),(2062,942587290595264055817),(2063,30914203279),(2064,8670227170405511),(2065,15696548432516),(2066,8847524773337740),(2067,8812407777757850),(2068,3419216906848264),(2069,8283473964521114),(2070,6486454134972040),(2071,26757124263),(2072,8530935482505890),(2073,16933632445590),(2074,25682597543),(2075,104107),(2076,22859012653),(2077,7085755747341444),(2078,4511002460165584013),(2079,8178677569393288),(2080,16861149882002),(2081,4511354646806213773),(2082,7568867561991580686),(2083,31452124815),(2084,595813475036488929460430993),(2085,25683375759),(2086,16934037429895),(2087,8529765377337492),(2088,37595394568),(2089,4439755825746366614),(2090,32935078037),(2091,11842739051140),(2092,13973074440),(2093,37587528712),(2094,47270083097),(2095,13387341824845916),(2096,13081444705433),(2097,8739634713),(2098,25855323565621),(2099,8738586141),(2100,193377),(2101,213789),(2102,38407009823),(2103,16386294096526),(2104,7254657331396666),(2105,7612424370860692),(2106,16809257057),(2107,2995972835916313),(2108,4087720769235988),(2110,8670227165942407),(2111,38400704017),(2112,19533124090388),(2113,19662509981206),(2114,213885),(2115,24274784544860),(2116,8177645703238280),(2117,27836124305),(2118,15147331818117),(2119,64087730),(2120,181057),(2121,92570174),(2122,13041435198),(2123,11016496292491),(2124,29710172319),(2125,8668436978551967),(2126,181023),(2127,16662251275426),(2128,6697271503384117),(2129,26130208831547),(2130,8601350714393),(2131,94243328600257772245496630276),(2132,54368969),(2133,42966744081),(2134,8670227179323015),(2135,3100489518952980),(2136,3238958593223700),(2137,19528694905364),(2138,24474904213),(2139,220001),(2140,16797136956100),(2142,38401752593),(2143,54368966),(2144,19535280224794),(2145,16245362598540),(2146,92338785),(2147,16378096074800),(2148,16797136956052),(2149,16796599294612),(2150,7506939974070934),(2151,31956424207),(2152,17279518606498),(2153,27971654854),(2154,14658763564680),(2155,7261820015943306),(2156,215833),(2157,6678151705108),(2158,31856872077),(2160,215863),(2161,4404720637328921),(2162,17212540022453),(2163,79358381147407128394117782452761),(2164,10947106513543),(2165,9998690986243097),(2166,5912916810046411272),(2167,16383070511758),(2168,6351137682297994766),(2169,5660817893913029149),(2170,42966742583),(2171,11759150178277958),(2172,16383207119558),(2173,11759152459979334),(2174,25855331446837),(2175,6673179359770),(2176,13033553437),(2178,83919415),(2179,92570167),(2180,13036187165),(2181,14183630446221),(2182,8601350713878),(2183,6674527828497),(2184,17005177570466),(2185,14680488689023508),(2186,1127379273013315253270),(2187,3500503712831706249),(2188,193365),(2189,7084724688596113),(2190,10104592410645006),(2191,16802687547),(2192,19526673773585),(2193,83919419),(2194,16796194517652),(2195,14114511200901),(2196,13036174877),(2197,83919377),(2198,2291251243923990),(2199,23381421603353),(2200,31998188174),(2201,2887238926039522824),(2202,7506940242506388),(2203,6784962295826240017),(2204,26130210404405),(2205,26130202523189),(2207,11422415386),(2208,14664815898137),(2209,11426508595726),(2210,11016496290955),(2212,9998691797842457),(2213,16809247285),(2214,3843905110712587398),(2215,8602976033353),(2216,16386971769545),(2217,8605794581017),(2218,4404100946737689),(2219,5678834495882040346),(2220,4404377443399221),(2221,4406167780488757),(2222,13081309963417),(2223,12667237489197),(2224,112523873),(2226,1466518283259347250729497),(2227,42966744105),(2228,31998186126),(2229,7084519738125460),(2230,13036179997),(2231,42966740528),(2232,42966740521),(2233,98861616),(2234,92570160),(2235,22550610727441),(2236,3716923129012753545),(2237,4902701257823887886),(2238,45656336925),(2239,21314999447078),(2241,38150093332),(2242,164663),(2243,3826096035512752704),(2244,98892385),(2245,3754186337620669073),(2246,15147331807765),(2247,10002063475094548),(2248,6784960371680891400),(2249,12426411586630673),(2250,28389473532438),(2251,11979542804607061),(2252,19246962977809),(2253,3418935574932494),(2254,19253272785428),(2255,4367839247170372770),(2256,6674118883865),(2257,5120212077546060314),(2258,3417358785589777),(2259,7444245754626742810),(2261,164637),(2262,16247378778764),(2263,812974081585659002394),(2265,7612490271502984),(2266,1894291770786889143430),(2267,3065281999803544279626),(2268,23380216818244),(2269,11428922417193),(2270,50493173815),(2271,6836922121784452),(2272,16934034287763),(2273,24274784540764),(2274,13833995626641),(2275,3501489495608205956),(2276,14664815962777),(2277,73695806),(2278,3419218102200328),(2279,591422812244557200899610),(2281,6731298269631625),(2282,11547633910583816),(2283,19527755381273),(2284,8602969206325),(2285,14661857919129),(2286,2256100431574906968),(2287,8606337516120),(2288,6836922120737924),(2289,8604455579707),(2290,16807674427),(2291,50496319543),(2292,16313948932740),(2293,8670227180917398),(2295,181071),(2296,38400704029),(2298,6780463245131022388),(2299,17005043355816),(2300,7331016079339049),(2301,10915272581729305),(2302,3898336713567707784),(2303,5922471102454409),(2304,8318658069502604),(2305,8177645567419016),(2306,26488166565),(2307,8142461598002838),(2308,3500891359399975558),(2309,23377663519252),(2310,13078217176217),(2312,28507736741),(2313,32946901684),(2314,31991873166),(2315,4992312894565125124),(2317,16039743163012),(2318,4422058570851910818),(2319,276136600307031751799606276),(2320,16802687556),(2321,19657938711054),(2322,3826243933271566993),(2323,8601357529608),(2324,32123213455),(2325,32944015572),(2326,12389946037892),(2327,31595798214),(2328,2236207380934359090338),(2329,17212682104501),(2330,15860001309),(2331,98625559),(2332,25876134638100),(2333,4276777819628180612),(2334,8605529321531),(2335,12389946035844),(2336,33616916127),(2337,7050432593597062),(2338,8389854532038313),(2339,8847524772546700),(2340,24744125599),(2341,16383207119502),(2342,15695473642125),(2343,8124491672084),(2344,7084723748284551),(2345,24603868826),(2346,19252876425753),(2347,38401752601),(2348,13699912116360),(2349,2310282940274107302559),(2350,4511988653376750239),(2351,24743593620),(2353,11757088458443793),(2354,1550830028436668661661713),(2355,7329984501064332),(2356,22967089928777),(2357,8318658068952716),(2358,16998448837268),(2359,14595962014349),(2360,16995225774216),(2361,47270107665),(2362,3718009644050841617),(2363,4185826014578160277),(2364,31998186697),(2365,7612493358772872),(2366,8706511870202504),(2367,7332183522220165),(2368,4367909821669803170),(2369,4422058708693517474),(2370,15692245060237),(2371,16310720350861),(2372,54368910),(2373,38401752590),(2374,8812473800799374),(2375,9575655498588680),(2376,31854777999),(2377,8602976022041),(2378,15146255997580),(2379,51167391257),(2381,4404720226808332),(2382,3500820990655270020),(2383,11841933744778),(2384,6672910397974),(2385,7047339142091398),(2386,19739297478173),(2387,14106991597704),(2388,26130210404437),(2389,7332463906988677),(2390,8530729728574626),(2391,12427653247962126),(2392,14872046807157),(2393,1750498175462418449),(2394,10809106907568172),(2395,13027260948),(2396,13036187167),(2397,2143720719627237531274),(2398,5639276526051854),(2399,19533124090380),(2400,3500750621911618697),(2401,26130203833909),(2402,16791486152757),(2403,56532939284),(2404,8124492986448),(2405,14592726067728),(2406,11016496293518),(2407,19253279076884),(2408,15696548432533),(2409,22860077101),(2410,50147991),(2411,14592729737791),(2412,6697627741659278),(2413,27029230225),(2414,23262731916),(2415,26130210396717),(2416,4474160561693),(2417,16802674229),(2418,11759150178277902),(2419,26130206734395),(2420,19662099986969),(2421,11759152459979278),(2422,14038137640073),(2423,8811239545847443),(2424,55860017689),(2425,7191447650779281),(2426,185097),(2427,496791068624948602080260),(2428,6672910924313),(2429,42966733343),(2430,10918647354125846),(2431,10315903189158404),(2432,25543392915),(2433,12254120585269),(2435,11759152459979295),(2436,7984492853785),(2437,11497396838026),(2438,27835835019),(2439,2003297548416342053),(2440,7332184734114446),(2441,8354455671621768),(2442,7332184734114444),(2443,31987417230),(2444,6907150326862384),(2445,50527005784),(2446,8177439543233672),(2447,28642218644),(2448,8388202041261710),(2449,2198916836179791387780),(2450,1922197201079376878724),(2451,1922197203003926977668),(2452,7614279932783750),(2453,16042700419222),(2454,14389802781329),(2455,4403268670215762066),(2457,37587528724),(2458,24206058500176),(2459,15971561345672),(2460,8669056259419814),(2461,21318889915926),(2462,14664815956625),(2463,8122882373712),(2464,15147331832453),(2465,31182898824),(2466,14041762306692),(2467,27417975433),(2468,47277457943),(2469,3735817413582200452),(2470,24202298040397),(2471,14871242822280),(2472,28642218517),(2473,55447404049),(2474,22860602416),(2475,17281662946454),(2476,951016168626448452887178),(2477,8706857874051237),(2478,33213237395),(2479,4511355061270552717),(2480,3419214217230873),(2481,1792384318899919327876),(2482,62740651),(2483,11704351349261),(2484,14315699609645),(2485,13036183581),(2486,8175853869495859),(2487,16309645560461),(2488,22039253543),(2489,8601641646910116),(2490,7048439730082438),(2491,15964967063597),(2492,31736813220),(2493,8175441031483940),(2494,6678160376382),(2495,6677617474589),(2496,7505286945907333),(2498,154921284229717085200404788089990),(2499,4403017963148443672),(2500,16386971770513),(2501,47270109257),(2503,24202299088457),(2504,31328406153),(2505,31058927306),(2506,16860746704530),(2508,166665),(2509,14389802781321),(2510,3842391033268749),(2511,10316525698324524),(2512,10280714513697289),(2513,12662664876581),(2514,32122162831),(2516,92324432),(2518,62740111),(2519,14390057278025),(2520,7612424370860680),(2521,14037734197265),(2522,12674015933009960),(2523,14177456166025),(2524,27690343953),(2525,6489025786398395913),(2526,4088065321900617),(2527,32122162822),(2528,32122162825),(2529,60118666),(2530,31316856454),(2531,31316856457),(2532,24471752329),(2533,30914203273),(2534,24471752335),(2535,32125833383),(2536,31320526473),(2537,4402246051384084628),(2538,923275503066725489162),(2539,150281),(2540,5280754788997532676),(2541,5279627789579062276),(2542,11635242115721),(2543,15691170269833),(2544,31317904009),(2545,47277457945),(2546,16867604926632),(2547,16037322248359),(2548,31320527015),(2549,1116511385920969595229316),(2550,21650545289),(2551,15691170269837),(2552,16034767653517),(2553,45176461),(2554,12425591528131598),(2555,14041901505162),(2556,11842315641384),(2557,5922471102452356),(2558,8390129530247817),(2559,4295746193206367394),(2560,7049403938668598),(2561,16314620021413),(2562,15833180768905),(2563,7154220682265),(2564,1750639123539704334),(2565,14871644696217),(2566,31736814244),(2567,16929735394966),(2568,7508108479124121),(2569,16450977083016),(2570,11759152459977801),(2571,2291251243922446),(2572,2900396527530533221914),(2573,45176463),(2574,50493156889),(2575,13835339637390),(2576,28367743155),(2577,6380006454667409),(2578,7612422760247953),(2579,7048441742037636),(2580,13766481484425),(2581,1996074744839839223940),(2582,8351364772338312),(2583,31602348200),(2585,6451201581599880),(2586,28501404224),(2587,17279912333986),(2588,50496851993),(2589,2272739066393245589127),(2590,2273315703136133393554),(2591,7754676517034636),(2592,42966735377),(2593,99910192),(2594,14175577119369),(2595,21244223109),(2596,51154025520),(2597,8598675024415),(2599,99936360),(2600,9998689912501265),(2601,11056284949043738),(2602,31326570636),(2603,8812479994763946),(2604,24202298038801),(2605,47270105617),(2606,8178604548117156),(2607,11773486375055),(2608,24206058492433),(2609,26130198591021),(2610,11757294752404494),(2611,61429391),(2612,6677217972789),(2613,1026546182058183462818948),(2614,16933634019990),(2615,32946903764),(2616,16383071560334),(2617,16860475116164),(2618,19662509981198),(2619,23264303213),(2620,16310720350852),(2621,16310720088708),(2622,24202298039885),(2623,8602967620121),(2624,8177645701632135),(2625,8177644761326216),(2626,33616933566),(2627,16317309627028),(2628,32930621093),(2629,4440069732822771878),(2630,64345812),(2631,5921439236297348),(2632,16317849112744),(2633,64345780),(2634,62215818),(2635,16310719302276),(2636,3148490964885546221082),(2637,11060210012279834),(2638,45434508),(2639,6451201581589127),(2640,16933632420999),(2641,13696692466830),(2642,14871640494247),(2643,32527967893),(2644,10877042236038),(2645,8597448279011988),(2646,14539262906878998),(2647,3897595636678731921),(2648,15692915100309),(2649,16934033518239),(2650,8668436978551961),(2651,10877042236041),(2652,27836124302),(2653,3898511325723962502),(2654,8425038900449928),(2655,7297070828166278),(2656,7366202489131656),(2657,12668317542453),(2658,33616919735),(2659,15967656645161),(2660,9857681307480598),(2661,15760022902922),(2662,65886379),(2663,10075254021963290),(2664,64317603),(2665,27836097166),(2666,1951464593711159725300250),(2667,8389844987858993),(2668,1485445635549320841819677),(2669,7294592625479815),(2670,22309265423),(2671,7048372756222596),(2672,16861146204804),(2673,4294759097229713034),(2674,8668436843811463),(2675,42966744109),(2676,6521640120044184),(2677,8732291601),(2678,11757019469455886),(2679,8317557481495180),(2680,11059660257261082),(2681,11016497345166),(2682,7516303143847080983),(2683,11686650724760081),(2685,5660817893911442447),(2686,15586326047),(2687,28501404256),(2688,6450375198845073),(2689,13837221048980),(2690,1996074709655453241476),(2692,21998972983849),(2693,7612422758410376),(2694,16315023724741),(2695,3844152503655805588),(2696,14871242822297),(2697,7330592214249013),(2698,23380213668425),(2699,16242135356044),(2700,10281059185871364),(2701,21998972981777),(2702,9293627406424585),(2703,58133340191),(2704,16794282527),(2705,11422416413),(2706,50493172277),(2707,8732293657),(2708,28367202948),(2709,1000368381387749052686545933),(2710,16035841395332),(2711,31320001161),(2712,24274767985172),(2713,6344891878938756),(2714,8732293649),(2715,42966728209),(2716,4439965969907002511),(2717,8605797752885),(2718,969825588630150713860),(2719,23129522737),(2720,6669957606414),(2721,26194476282892),(2722,19662502638606),(2723,16027501246544),(2724,41976361),(2725,47277458008),(2726,51035543093),(2727,27405629981),(2728,17281526635188),(2729,4404105249057309),(2730,8602976813630),(2731,28507685469),(2732,16802677310),(2733,7329364009883272),(2734,2255887531779847728),(2735,23262730378),(2736,27687461007),(2737,16386830994574),(2738,13150297613970),(2739,27821118991),(2740,984109663875323186975876),(2741,16042560686760),(2742,19662106279438),(2743,38407007775),(2745,1996002546301737705101),(2746,10774465299375634),(2747,4974933056136686084),(2748,5639131145183759),(2750,5840507096467247620),(2751,16040144767620),(2752,31316856463),(2753,2201175560589974042),(2754,3699789372880132742),(2755,3970782161138690185),(2756,4367839246761165986),(2757,112509469),(2758,8390129952855210),(2759,8602970781239),(2761,16241059239979),(2762,30922330279),(2763,72387552950886658208527911752196),(2764,1796199630330211565582869),(2765,21244183071),(2766,11056491107476509),(2767,11056491107473946),(2768,11056284949043741),(2769,4158434064503337),(2770,1021989836164703550247044),(2771,24277997861402),(2772,15833585258121),(2773,5985183859571448337),(2774,5639138527158799),(2775,14589766167070),(2776,14183496228486),(2777,14039614823044),(2778,6674529663513),(2779,42966742573),(2780,22860077120),(2781,8318177032639689),(2782,9575652813709832),(2783,32916161083),(2784,3897595636678731909),(2785,9575657386549768),(2786,14038137638532),(2787,13389594522573341),(2788,20031259221),(2789,83919405),(2790,21246321183),(2791,6674528877081),(2793,1163698193149439382459524),(2794,31991873695),(2795,910663739071420153049918984),(2796,4403127721062910612),(2797,7298508434426827780),(2798,19662502640145),(2799,13036173841),(2800,27418237485),(2801,16317976496685),(2802,11703798749709),(2803,16797136160921),(2804,1996038362888992009350),(2805,16039071025805),(2806,24269800878612),(2807,16796192172697),(2808,8175440999238693),(2809,11635242119817),(2810,17211606275242),(2811,33199581363),(2813,16802687508),(2814,17209450118803),(2815,3418935574932497),(2816,6351137683909408287),(2817,10252244237853),(2818,15146924716692)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36258,get4 s36258 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36258 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (packedGroup 6 0x3c9998a2cb8b326409d4633f44e332d990214390a233f41d30688bb21388bc224289f212d806e2a981d2167a7c217899ca64c99ce66e8c8a63b805e26490da5c49ffe2ae884a67488ba9f28ce61929981074c1a2138890a12d806e00240ff37a99d5002d9ca63a993267399ba181827a0138c8a26498ee43690de7ff8f0e3c890ae07481da002830a03f44e332a8f2666281a22f08bb235599021848d223789a822798d9d12dc06e3c9998a2cb8b3213884b664984b663c8dde65d44b763c855265b98f215884b601b81a264c99aa67299ce671871a1cc8d3e335890a66899d266e8df23218aba20a907a40690ad649d9023778cfd63cc4e266058ef34f899236058df1959909138c4e26378ce665b856e67158df138854e01b8f26662a79614f98ee637877681a873d63bd8ee194997d63bc56a19498f1637d97215a98ed138d8de76d98ea6498f2666298de64084e2153857601781a267299d266a99c61c6ab0224299a264699ba12e82de05b80a620a8aba3ba900e42b59271cc99a9242cbc22a98bb2908a01a24289ed640c4c62ab8aaa3558cb631b58df33998de15d99c5637d8ea3c9998a01f8aaa2ac84c602e804a063991a01b8c9319599cd138c06e3c9998a13186f62aa8ab265084e26408ce664e8576637807e02e804a0638c91640c6f63c9998a138806e650854e76d98de15d993aac08c931959901138c54e1318aae2aa8aa677b992617f856e15a993a637ab02339a722640993605b826632584e23e48f22074993e355a33d01bcf26662806e64b99da6408646324992901bcf26662a75a01b59771549975676cf269d6998901bc06e191991901bdd2a6769dee3c9998a068806d324ccf27e2802671f854101bc5e235884c61bd8aae2aa99aa65b998218b8cf23278c6e77799c63248cb21d399d23e499ba1dc901a01b853e16298e974acf269b29989676cf26662a75a6768d621318aae2aa8cf231b84fe9b259db6468646660593f64f899264d4f2774a8dda3c94c93a8c84e232499d977bc06201799253c9d93274a85ea05c805e77b99c26728282351898e0748f263748f026718c763605def3729d29777caae2aaa50576dc5829e55da311e84a565dc56265d5d8318c9981751c57e66a5d3b2ab8aa67fb5d2b18f99cd6f9e4226f9a019748ca8a24f5d033748ce69ff5cff2a98ab22cd8b1ead25c83166aa5953bcaa62cb8b1e24e893e270a421336caa62ac94ed156cc821569c81327ccda3275c971dda791720ccd23465c7f1e78549327caae2aa8c9e9405c6b029826e0415b3b818862560ec0762aa8ab205e983941dcaa62ac907529cc27229c5b3330289ed29cc98629c45fb7999b4217e9de96c8e2be6cc85ea7815b176c585fe18185ea74e5b176c59b221799b396c5c5ee1809b1565ec5fe181997970dc17a9855c2384ea179700c412a0b5bef2cb8a262f65bd7625884662e5bd397198a5042c056135a7ae042504f335a03929cdaf22349ffe4138a7141ace22a8a4b070849069151cb421514a032c18a01489c05aa9e43ab29a83a942fcb6e42f407301c9225038cb4e0385bc32dca59d06fcbfe06f5b3f063a3a56cac44e1294bf32a3a555044cbf20444b5b3ababe9213c0722134ac32d68ac16bccc8aabe5adb2f9a779214cc9621446cf1c086cd69ec2a278a5a4f0a6a96d36dc96a36d5a0301fa9bd60cc58e9f3582b37da425608cbeeaa74977186a6dd066c19a25d573b6cf8045596c6a21a58069530e03e312a08d0a2cb6a0a2548f3029739431e84a43153ff2dca15d4d7cc16a6a53532d99f55268cbe626853472da9cfd4b3c33ea874ca307c8ca14b2c14a7e7485301c88514afc5aa0f985ad4aec54a033a0414abcc4a1525283104a8a149cc4262fa948d495c3869c0a38d492c076559523301d81820ad81f9489cc9697f84dd483d42a0fb87bd47dc08e22189da98ea3d121ccc0a21c51c34709a4e763857676d51c3470855e1589aa1470da7a1599e4946ed1c246ea6f5470ebe274851bb154855a792403f131801600f818e7f44493a0d849146bcc8e9d041bf29481bd124c49210b85cd467d19e77786566f4519f192864670d518f181918e19286466bc518f6ca86566b651577689e8e19e9bed450d14271f863e71a5143192863272550f722e88b539edc76727864a73c4d0f5a78e225a94d075a28e225a04c672fba81123bcbee106ab9e23b93fe319965a1f99122433881a4239092095a0d643da8e9319eb9e23b93fe530841a2fb87e25df86a2400913e85b81ba4358c6660a9822854983123bd4c21068bee341965a1f988ed341c7e22fb88169bf8ff62d7a0d6608a1660bca389319cbee1f8a6fe2058b5e3fd9002608a0d685ba16630a82f2297a38a4ff4c43293894aa32ab052e2c1f23658a924108dee9c882c910ecbfa06c831610e4a1313987aa169499b08aaa89265c7aaa5748cb3848e22af793a503bc37a03b48271399ff1114c8363848e2638891baaf791f50ebcd023888e81) (packedGroup 6 0x43e8e9643792af389a27244d91323d4908291c50df51c8e264b450d32f58aaa213a4a643e9c3a43483061fc92ad434cbd62aa884e92980ae1f89511213c7da2aa8e72437839e3a48bd612690d215390fa0f88eaa558a94e0d3879a1e38ab61628532163857e3b28eaea3384ae0ab829e5ce8dee969a1a232b8cb23899d7a7c99f1a6af9f0a236884d558c7da2aa8e72437839e3a48bd612690d243e8eaa2ee95628278b2212b82ae5cea86e3b2a48a37ba90e86855632aa90de0f88e4a3b2839e1f68bd61268eaea338e267cc9e2618f9e6d33bccee22d542b1f895614ffd5ae1f99525434d0d2437d0fa12950d343e8aaa1f68bd60e7849a3aa8bc6437a94e43450df39c90dd434ce723aa87bea45878e80f90d27e352af1f8947143ecaaa39c87da0f88eaa3a58bba43e92ae1fc8e264938e4a7149ebe1e9942a5c493fe1f896694ffcc0612793a68a5987a4ff97155c4e0ea57e542b3a58bf67e6831a555952a12795b24ea93ff89d86b2a2152af0e3a94e0f5878d43ec7f22aa90fa2f5a4a60f895123018bd69298e9689c913685b90ce59b50fb2f58aaa9298eaa2ee87e643ea94e4938e4aad79cf5493cb7a82750fb1f98bd62aaa4a60e38e721f68bc62ee878e43e8799483e6da7a750fb1e990fa73d8e4a2de942943ece12ad7a58a2dea03685c4aab1f88aa93b7c0c69944aab1fa83e23a5a29660047173018e962eea0d6842843e8c68eb9102cece73743e33b3840a2ee8eaa2aa8ede43e83e259c8412a91920e737987e1c594e10f8c40a2ee8eaa2aa8ede43e83e21b9a1421ed9662a919cde1c598410f8c40a3b783e21e990fa1299cdd483c3064ff50fb1fc87e259c490b7bc863e19589093b7ceae78f920e3b29eb90f8c40a2aa83e23b7876e5854edf1048edd422cece7a94edf42287e63ab90fa7a98ede7ae920f18f865677da8ce6fc50fb42287e63a59ea6a0b880e3b78ff27ae8fda42bc66e1f4508b5bd876f1a69e3d1c5c3ee0f5a09d0f8c40a2aa8bc61c583e21ef83ee0f5908a42b96161f88ece1db50af422841a3aa8bba1f990aea91a09e5c650af1db8ede1a6a82e390ce42764508b5bd96721fc869a104876ea0b9d923b78e4319e9e690f8cbc62aa840a1c587be0f88eaa2ee9c9e71d8e420f79a1a15796f658587e639e8ede7374e4370e831a827869a5c643e30fc8b7a0f89c9e6869c3a71d831a15797191c5d42a48387be2de83e21ec8e4a1dc9cba70e870273d440b2aa8eaa3ab8bd62f18e424228e720e78806126840aa3390ae12b823a0ab829e0a9804643e8716a99801a1bb90df1e3920e1e6471743e8e723a48eaa3ab90de1c5857e1e650fb187a5a649d47172fb8eaa2ee9f8ea53877200690fa4908e4649384ce14590ce1c5a52a42497da83595028a4987d493e86e16b524332da62543ec62a49d869217e50df3a487961e38532a538c6e428862a49d9b2217e50af1028e422aa849e42b50d330d801a144972671150af43390a6401882220587e21a89419428ccb632b9c45102c40a1f89881102d08a2018e422aa8eaa10290a2a539c4a0c19505428caaa390908a1028eae2018bd60e7849aa338e721e3879a783950662084ae0c185be0a79c4a49d861e15f8092a99440b201839e39c8bc6127943e1a8840a1e3879a0fb87a650a440b6208e961ae840a3f78ff6206508b3b38aaa4228eaa1b9a1425049845422ce422aa9806422849e620a21e506508b60187b61fa9ea5390cbd69298e4212383861ed9cbd390ceae3b79cf23908f276e38f231959c9d390e8ce722863e7274c933f68ff12aad5b61f88eae3b28ece7bc8aaaa339c061959e552aac7e2783863e795490b701a8ce78348771599e611dbddbe7958552158855e7589eea6a9807e720405301490f9138c6be7a444d7323a73e42244bb00992ad074cea2106a2ae1f440ff1e8840101bc47a0ab84a9002c00a01b8f2666284c62ab8aaa2cb8b3203f8d5607484d6138a06a12e8cfe90e8751138caae2a9a8de1d344d766c806e19499cd12ecaae2ac876e1bc44b72ab8aa639041d337780ff12d800a07484ba01b81a218b84d66728876138898e26480fd21dd5322a98ca6138897a34c8875138e73a34f99cd135d9ca12d81d200281a218b86f677b84ba1358f963c0806e3c9998a32486f63238aa667399c66468d3e63ba61e9ce99ba22e897a21d8c3a82344bb12e800a01b997e3c9998a068862e1959fea64244bb002806e3c9998a65f8656a0d9909074c5fe0028f26662997a178806e65fa522637400b074806e3c9998a2cb8b3200284ba17884e241e44bb00284b63c9998a54c861267284b600281d201b86f666a871a1cc993267499ce66899c637c82de12e8d3e321805e2a98cca2428e2249090b63d08fbaabb9d12aba490b49390d1002c90a13c84b601b8f2666284c62aa8ab23c8818e01280b20688bc22a98bb26f980093c8c06e3c8857e42899861919921428c64a195990d41ec6066724f2366b8656644490b074806e)) (q (packedGroup 6 0x960834e36f88aa45d8776372a64145dcdde16b4dbf12fa1ba96082c922ac7ae0d3823a67588aa0e78dbe16a85a6371a5828778b3aa074dbf08e87ae0d399d62a184c2960a85a0b248ab1eb823a36f834e74a99d622a84c296085b6371a1de22b854922ac5aa1698d02036a58249fa0b245d47af0d39d1274a94963708a8608e972a1eb99d6898a2d2877a05e5578dde22a972e5af9bfa76c867a7b6572f1eb9c469caa9855cac34601e80860b25497525834d557c4be557a92d36fcdbe837555f142807e5f4549708e8dca90a48ab46e91c201fa92d0d3dd1274a9d4675697ca08e99d62a182ca75e8dd28988a3a8b4a1de2ed8b2222b88aa9f287be997834e7119496131a412176549774d86225cc9532525955e5caa0ee5cb5d7b022aa595f2c2b201eaa5e6c7862e374823a75e806aa9799d62a1a2629908a3a8b4a1de99187da2ed8b2222aa7ca84687be71197ca5cd5d7b00b801e0578dd27e45d5b7519d1208e99d675e807a960aa5e16884caa619d5975edd2a75e84be71f5d7b08e8a860b29d4634b99d675e85865f4a50975edd2a71fc23a370a1de90a88ae71f5d5b0aca5826c7862e4945d4b13284be70f5d47370a71174cca629c55d2b1279d1337096c572ed9d696082d15f4c23a0b281ea904a64aa6d57cb205900285baaae84a8c2a5f28a625f45c7f1ed9785719cb668e656c708e8a8628ea1de2f4a9455b0ce6299f56bf5b196be29896c1426cc3e4265c5300480260824cd302a8cd297b5c4b2c88b2633f5be778886566f659d720f99d56d3c5ea7865b377189c8a1799c9d6ccc83a20f8a320115b2f166a7e16c8c18217556e35ba96f25b9914a5b859d720e99d60115b1b00ea7ed17ec5fa6c69b2217a9b6d6c8de1e6c6c60617b9b356c5c64676159db3138e76a1e59d72a18a35010c01e0108355673c02a004835566bc23aa3858eb6c598e9661c5cea0d998306584895d8e50a66097614f8c5d21738c3a4f858eb63a99861829d31661db1a17d9b2d660c03600681f901ec3d201e834565fc07e141597b0a1826e6ba597730da45521ac86a24d5973aeaa74a1255943368aba964fc33e0fd593b33da79564dc23e7e94093024a94e64bcc3e14453db10693d964ac38a9285927792856a75659233219ff9644c7de8798c922054f43334a43d3c0cd823c08f41643cb7e901590b365904207c8a92328862a806a06e6cc4d433a78d423af58f310083f60e184a963bcc0685858eb6c59d4a77c85f26d358df8b98e8d61fd01e61f87f6200966561fdc66595584328a84995c6c7de76957171eaab815c4cc06889484b322806621256bb063824d5abd6ae09d828667c56af68482726e155637299a1e09e9b0950ecc8215c9f4d4aec6da383529330296ad4a3cc0a900528738fa19144ec41a301aa8680b50fb711a94e4c550df1f09cb9435d5660048efd434c1a2ac94f3f004a47d338cd9607c89ed242e89e80b48df14c87951c5c01691642db3cf890a434841a0b688de33890de2de871642490d5437ce9643e4ce33aa841a3018e962ee90fa49382f233848df3cf890a434841a30182da3a588de44e8ce3437843d237c2da3cf890a434841a52ca14a5ef928a4a48eca3018bce3a58bba5f090d683a90924258e12835a10a1c5908240ba1b28408ebe2c88b760bc8d725ec8aea3d388425aea86e2378ce24fa48df2dc92864a3a1165ee8dee295888e2a488de87397b544ec3068a594f543ee86a43ea3ca5f050fb43e8b567ed50fb8a598b5406d01a4c550df3da913a89d50d786297c1434c90a0b68e965e6a29661650cb2d88e26422e3128f34baf2eba379406c3d670f4f3f3cf82da5724f3f24282da567a5c655d4ce333880f229babad391c21e57d490b24282da573490b3cf890a0b68eaa2ee98be2fb985e1068e46ad390cd3cfcf3e24282da62f8bee978a0d68a4985d3cfc2da53e4e4749398ba0c68e4aa1a9c51346cbee9b0490b0b697c5102dc220f8cbee43542db0f882da55f840a5fb485350e90cd20acb661f7a6fd102d4125eb42db0f882da20a8eca3ab8ece102482b1f887ea5e342db2f582da0e788061268eaea338eae3b2840a20a9dea213c66a79a482b18d865278842db0f8882a0b68816400a16e86295790b6c84e301882a1d583e23a588528358fde842ab3a0b68eba24283a6859a57e30cc2de0178f3eaba490b4aa946eada9649214c82a3fd8815213c3e23aa8e962ee884d20ac3e220a484f55c96365ea80ae95ba0ea12982f2388924e5e9482b1fc87e258d44b333d92b9102c90a79543e3102884e0f88eaa3a58bba38988163fda10a89c8bf6301908a12c83d60fba09e5c444b30f8884e4228e962058ff6842a2722ff8bf63898eb63fe90823b28eaa1ef854e3b38e263a08c767bd9ef23918eb234f8cca32e9d627b884b220a8852403901a30c90ca3968d1a2daa1f92aae22e0fe440b102884f0f88bd62aa884e92990d202b95129719529434c7f20f88c0643482f22f58aaa213a4a6) (packedGroup 6 0x321987a0d890ceada908e42987da40f9006208864e194a5d661b8e173708d772a1823a9904c872dc87e21068afa20598da3fc8ff63018ea25b18fda1f4978216e8c992bfcb8e62743bb3218ebd070d4f207098b612995e5070d8b60d894f2615841a2fb8c122dc93224c698ba5afa3ca8628ea235e8e16387908e424909601a8fca3f6a0d6842908286ca57e8408ebe068898207081ae0bd8d7235da83241b8b022bf9bee605839e2018e721e3879e3a383ba5c18d0aacb5bef1fd876a148852690f4c870bd8c854d6cd9637b52af30183064ab53574d5935a61e8f4263657a753f97a653641b306e81b23878fda835a10a8408f023af590f127a84a2c8aa021e981420e3a12e3d1832a8e3a8d601287825ffc2360355343106934147bc41a1104f43398836e301841a3a8a1ea1f791ee88a8ff23fd8ffa0c082f61b18fca3f6a0d6842908286c876a1f4a57e80b8ebea0ea0a202a81723878d463d048ef5ff88ee60f58cb15da379564ce6a1e3545f2df8146a8253ff9a286214c9c38a101527faad82d1431c4e64315217004ab8947ce10a835ab8d454c6d296041c710681c5124c49281c485316ea8ed0d8d27e0d8882a2144c93324a8a5434cd7243448c305188c1214d1f257188524548b62485880657f96ee4e991e7479aa95485cb6257195fe54984264ff8ea28e75153571945e2d9934a57f48535719592ac795fd20ad90e20a88520e1836249f92164c9880639c8e9245496ef5ce96ed4c9cbee4c7932601a98ba20196ee4e9a18a7ec989d485c362485927e20a885258a9151485d27e0d8882a6438d9662e92168629092835a57e0689d2958aca9207c849e58a82d60f798c9419ceda73c48932e68ea690f837e2249065643c36223b990e5c6841a23b98ba01a87f6acf9b13ac58fe5643c36223b971a0d8882a17888ee0e9841a2fb98ba3a8a3b2433a3ca42390923878fda835a10a84084423af805e1fd8f031f487ce3518f02abb58cb3658a92410849e8e298c958acd960e18a9241081f21279b11214d27e0d8882a6fb838e214990e1e89c2271f962a43390a6401ab6d71fc7560e99c7d751cbba2f389e571fc41a2fb87e64489c7e433908e4248fda8428c32adb9275708c41a2fb98ba01a8ea28f290ce3849092835a10a627844210f8ebe4e981a20bc8d7245c8752806a185643d412485d7be97198b9214dbee70888524e992166435c7f3d5a0d60959092b00590f6439681214cd961d583a610681f274a885271f96a16c4e236632db126325d2b1d583a610698ba71fcea2433908e4248fda835a10aa0c8c321f6a2b9708ce4a6fe84aa73da86a96b9da56fecd962a481f24b7990a18a8142107a75a0b25bef23b971a5a0974e62e5b130b582ce9c8a75a37b590f70890cd632e01a189589f106a8a1619c7fe216d08e4248fda835a10a30c482b20a836249f98662d98afa627a0ba423825692b909686c9082424a10a8358fda39c841a2fb96820e7880662e844210f8ea28f28ebe06882f23848d72216879e1e386ba1f585bea0c8069216d31e62e8ea24c99706307988e2a289ea21698ca01a9a8216fa9361d358cb201a8328479ccea628dee3aba559321cc863a8841aacfab3a1f4aaea171a569627cd1a2d98afa5ef58671d58bee53c87e22478c26540d08e4248fda835a10a30c95015f4c5c290f57cb90baaed20ac36223b97a620aa0ba424a10a4238fda3f2836e1068bee4c693221fda612398876a1d885261b198ba3a8ab3e3af87d217199215e9d71a53c56c7acf8c92adb52e308ea5114b6c7f6ad048ef23b98150d8d5ae0d8927e61596c659a92e24b690ce429900688497fe20196ee89593a55d9c5b65d5cd2ea1ba13ea6256ef1278a928e3812e07b82d55b1d8561fc84122fb90ce448908e424a2ce095a0d65b196ed5cccd86ac4572f208972b2c3864e28656c75d9917a4e982120508412860a54d4b7d04280d8ca14b5c1b65b24c9b835a10a1108ebe068a8ed107ca8a107436356b8c9a49f94da61590ce42990060d897a64b58822ada87da0e786a21a686924e996ee5d58a921398d9607c862681b89ee2ee8bbea62a75a12652d761596c6433436361590ce4299006424a0d653692de4b58b662fb83615b1d08e09587fa59a56bf62ea8fe5ef55e72d996820d9a3360b182164e94c9b53697fe56b8c9a615555f078a36910dc9c218b43630c1a542208a39a10d843e0d8836a013827a105a14d525c7e230c527f62798ca2d898662be95e5494cea2a6c524312796c545dc14664350a30b1a9d64e94c33106ab3a301a02e840a57e8d18c3136fe9da6c49fa922ae7e66c747af0328b2e2f69beead8434f2a1823a6759d2a744834e1eb972a36f88aa45da582372823a2a182ca675a2629908a3a991896a07a8d9e30f92424288cae1dd86ea70f5177a689d4922aca8608e99d60d387ae36f9d1274a88aa45d82b271f5177131a5a6187925122aca8608e99d60d387ae36f88aa74a87b61eb823a2a199d6))) (q (q (packedGroup 6 0x4f3417314886ae129884e0b181724dc9469213c52212986ae0b19481148cafe1a486ae05c8afe4dd85224dfa8362fb8b623db9c9e77a829e17e8dca213537f20190ce424a0d62fb839e90a849a9b2840e11081a237285f9148c80653786921f89e550dfc5220df53772bf937643390a6401a212adb94b94ddcafe537869210694c61f788123fc8fdaacf95054dcd0ce4299006ae54aff2bf875605c94a64339092842a0d64238fda49d94925274aff05c94a688494991abc6ae2bf90ce429900605c937e4ddab6e4dc537f4339092835908e0958bee4df989ea9a94714dfc172aee94692bfc6ae4aa94811abcafe12b81721ab8bee4339092835937e4dd9372aea91ee9b28dca724537f12babaa9298dda1039ce6110828272746af12b94a64df86ae7274aff83d8172529937e53187eaa738ff6537a0d62bf8c9105cc1724aac44e4aa517f37682c9434c1f24fc417305c875643494e2433908e4248fda835a10a45f9486524947145fcb622be880639c839e3a4917e535a2da7e79489535c4ae4ddabaa1a88dda3709ca629794d5538c75654194de52dd46e89154af1b59756454d0e60e7915216d9a9e84b546f3fc8ff63f6a0d6842919b3d79495434c7560b690d252b946e466a48151bd472971946d466cda2370919952bcb622be94e1466d0ce42990064259082424a10a835908e40f8fda2d8919a524e23e525519b52b94d687e8816aa6972d465c39eaeaa4a651f8dca103a18218a50d354194de52d8c061f8a2b105ce0f683c86f6466919654194de531841a3a8a1ea39887de3fc8ff64428fca3f6a0d684287d21f3a10295f90d205c86c201784e60c894923cd851e3ba837f0df87693c0e10295fa02e3af805e3878f0183ce0f283dd0ce429900620587e288294b983cd50653794c668594b521ac13621a60ef1a6a37582ccbfa82c5fe77f9a3cd837c96643c60b30c2a0b1827ce6282760b383c8b16927609f8b98e857fec99a08a9ffa3de609310fa3562055f6f2059fe27db5257127925549cc7e649c5b336cca6457edc1e27ed5e071279e0529cc05a29c45472cd854550ec5669dd40931c98091492c05650e484b264884932bc29a49244b732b84b5823c72aa445b3f0a99b3d2b0cbfa2b05af30169af121ccb7a21c4db729f8db5817cdba36c8dc20118c6d49ecb7249e4e532928e5120dc8369ac5c2b2949c2903acb7203a52833019281685c7de685563f95eab5a09ba26551ed63e4ab947980ee07624f524f37f924d7ffcb3a39aa4617fed04658940ff0e380fd1fec7fa59c58ef40788154abce264ab83062ea971263b910691b5ff34a18c6d7fbca8a7e9ab757edca928054aab127838684ba0262de833e2b88aaa1c88da97ecc7a282453232d793217dace767da4a232888b457e9c96698f88562a2832eab4562725296253dfc33e2de87aa3df57672d7aa952aac386127a12e2aa4c931068c92a73575739c839e2018e925d54ba71e784e6a4f878e6a786d65d94a1b2c4843e2e98a197e7c79e139a93e1e386d27e79a9e84ba5817e7c5b6374a86e92050d31068c063a8a57e1f490d23af5f670e1849e7d94f7f26584e60508f7d31ac30631a53db30193d97e3c1f20b25f7381682c97d5d3a65d28829338ca923385627292962521cc33a21c5913ab09f7d31ac7de6448c6a205563393996325d29f2642482f22ea8842842a5623ae5f2706ea4e65d290922e990367d65f0b1a89ed71f8aab97b3cb663db5e9f384a1957a3e1269395e532939e5297548672198ae53bdcbbe1038ef53b0c86624d434f3b0834d794e3de30a5e4b0cb82ed78ac8622b94f6798f8f662b65e0b20a98d9781c7aa050a36538dc1424b2a5b634c8e3577ce59a0d35def297a4c574add2a1d05ddf2dfaa21765ebe6a855d5b050aa15752dc7e1e550231068fdea788c993bccbca1264eef1479dad225ceee3bc837e22590211e4dc7e1e45d2b8cb873d71fcb4633dab2938cc31a38c5c231faa1556fbc4c212f85a538cce325c4590f0e387a239ca81e20194fe127849665c823a011990d660cdc28b457770959776ab3a8e9651c51ea529d95431c7aa43143638358fde0d859075af804961bd98672257a730d8d2ea2e57173a892d95afc3365c555e70e7880639c94fe1c78799540c7ea10851533a4879e1e3915216d54ff39c880684d54db6f8a19e77a4e433909be151fdf8a9d699814d5d94665386466414e372508e354c8c22a88e89994c6e10eaa548ff23f8b5143ac38643a87950d8e10a0d850eb43aa48290a8bc633da03d43ac8060e18cf29d2854212680d22f2a815428cbca1224c870c690e9108e39696743bb44982563f6a9f645e4363aceab3284041c30ee81c2321947e1fc841212994fe0b183624e982161a88a6a1084c870ee84a607090a25a78b722be96690eec1c20ee94da1f894fe5e9950243343bb0708c864e986a22088ff23fd90023f6a0d6842a16e433987a636935610687e2840a02e3018ea28aca2420ee4c87) (packedGroup 6 0x6088bb691ba31a8594da71d587f2a90881a51b97a90c4c1ae04093be5a982fa1a6961205c81025928e263d6969e2de9d5a0bc92d259b42fb04096a61d5882251b966d06bc1ae1fca0ce5e5a89661141af04081724869222487964a4ef96a65978c063d68e261fa8e62882969e3fc8ff63fe8fca835a10a5c490820dfa2723ad83120bea0ca3a08baa3a78e9a31d8b6a8bf84425a38526027a43e06b9695314ea6a314810259b825e12a8da604087e21a8817209784aa8ed969e2fe96a6343aab9369d66e1f8880a7374c53a9a8c52040966e5928102106a27e1d587e21a8880e3fc8ff63f6a0d684294965a94c53040825e12a8c5202b96a659b9a165924c5302b965d2bfda7e0989be104ecd968a8410304e937204045e710b8499112c51e5bc41879c09b55040c13a05c81020e1849e112818612785e2a9f9c9d112c5e2661a07261b9cee06ddc9e17885e617a9c629439b05040c13a040817206d87a236941b71a4817206d844a50f94025058c064d0444b17886926d0a7e677a85be2bf980106dc5e211281b6106943e31496c5369c69278f4c531fa9401040c13a05c81020b686921788c521e98806920a0c29b28dca17e976274d4c530b685e231481b66d09e3e72783ee0818e4aa7f9e6d081c206302a6bd314d3ee3ca9401040c13a05c85e2a9f82da31488069208dda374a6ca36e8dca3709d366448101314c7b278f47878e2832e81d4187a11832a7818b1e1ea81423d1838684b973a6fb804a87482362ef8bd60b082d22a4a98206141b38f4862d04ec1b205c9412aef8786314990e4f5a2da04e93c5314c806433909642082da920a2da3688dc231487a68309cbe127941a4f999123899ace7af4c532d895325bd96b64f192de5baa1fa2bc96e51e1ebbe43390a640190928358bee1e1884e12788ee1eaa8463d182f20ca81420e1849e84b973a6fb804a8748236103a31e0b048ef43390a6401a20a8b696cd213e20a4fd478743390a640190927eea20a4a7978e4fd929a769a2fa1f6925623b413b13988061e8838639c879614c90e68ae86d63a481391d2cdea16c452313992bd08fc3d693b41b306c874a05c990e1d5884e1e8880683086d61e194fe39c990e0e1852213990e614c813b08f8dd237085b6011813a7f5a75a314423f1e894fe14c880639c90e6139a0c21b586d21e1990e920abaa90a8bce3aba8ce314823e3698b220fa8a323a9cdea16d4da70e1a9666414d133ab8bba48f8b7a0cf9ff1314c0463bf9b39148c7a2201a0c21b586d21ae878653f8e72643838614890ea2c88b7a2df88223fda0d63148dba817a74a15084fe1268012009a99610381a2ad9844225e8bfa3019e09314cffe3cb8ff68358522920a42a2ee8e962f38eae084a8ce80f80c630d8c523698a463798d1285f9936608804a13e862606891ee0a39415344c2120938efe344801622089f1369c21228c824e3bf8d12005a0dd344cff23ff8fda3cb8d1210687e21f34d1350598728bd98691d2c17206c83860b6880639ca4823a48dc2011874a1279256a7f9d191d2c2da9208dca3768dc23748db236e875605c874a213d75a4f7927651b977d1d2c80664480460e18e723a4a81a04087a613a90e60129fd63bf818e18a41030e1a0361d2852272783ee0f9893679999967979e5a69fa8160408a2e6f8474b39c880653f878e15086ee004992d1b0dc866e2a75a73541b306c980252d984506cc17206c86c205c874a87a8ff6842a0d63fc87de1bd8e6205c849e2138fda1069276658995a3018ea295faa563c0484f87a8ffa4208e621278386213814204384e61ea9fc2630a63616d484f87a8ff61f7884e1a6971e3018ea2408484f1279c9d1d2ce6212798828828ffa420958e61e8aa60438b7a5bca94a83b46c31279c9e65783861faa20a7378ff23fe8eda3b58fca4209cf239e864a12ca2fe2dea9fe8f3468b3a985c61f441b33db81b21bd8e621a2975a4f787ea106a1ea3fc8ff63f6a0d6842a2423c092751a2ce6206c86f61faa20a3fc8ff63f28fda835a10a0df868a5059162459943e442ab3a840a57e3c086c201781ae5f2468b05c86a21a284e61ea87ea7909c9a11e9bde663a20a3fc8fca0e18eda3b59e4e19ea2fe1d69d8e82786ba12c8e120f687491a2c6a21fa8e628828ff23f2837e3fe90823fda10a8358fda3e886f605c884e106a2423c093624d9971e633851e501a2fe1d698c682798de1b086c68548e123428d126358ada0879e0a1a2868210e8da65f44f031068c063a8910a3c0484f1a8a20a3fe90823fc8fca1fa8e6262096f2563851e501987a8bf98622de833e827a63e384986a864884e2ed90e261c41b306c8f6f60094025df946e61141b339881723db97ee4fb97aa1faa20a3018ea244286a21068ff23fd934206caab93dbcf2a2bfc7ea1a89e563b68ed62bf4f2b5059a1650f4aff0e1999678f9c9e79a83ee11e84b2a6e9be1213c6a21fa8e62087a2f670a8f2a2c4a9591abe19680745231a8869a)) (q (packedGroup 6 0x5c84a602b966d05cc2fa1f68c062a980de39c817200383a6113839e4ba92f20b788223fd8ffa835a10a420a1b208983225bc8c1e6188b76a508ef671fa4a612695e612b822e9c243230e78e72139879e726878e52b84ad0bec00e2058ff2095a5d259b80de05c880679582df4bc92ea0e7880639c86a21a694167e796f1089ce1238f8e3a3ae8e9659ba4824baa05d074c00e0e981c2a7fa0b105cc00e62092ae5ea41032059f6e3fe8b1686ca665037c00e0408b722be8102106800e05c98464ac92b61f88c064ab8ea289197963fc8ff63fe8fda835a10a420a1b2ace87d210fa02e0b7aaea37c85c217183023878fb63ee8efa42d80a20da8cc6397a0b6152a87203680de34081765b541730038b723988c6a0dba1ea1f78ff23fe8fca420a1b21daa6768dea0a2146856634080da05c817600392463d0971d05dc4e616b417300397ee4a58f41044c4ee5e9410304090ce42990060038822ada8172044908e40f86a2194864e05d84e6407884e32897f697597fa370823a706417723b810105ce2120404113040800e884978e4ab9805040d802040800e04484e60db8e6288287ea3fc8ffa3f2908286c876aa1ca0a21468d0203685ad044c36e398a20a1fa8ff23f2844a1da410300381025e592ae61141030038b725ea8306540400f05c817600390ce42382560c887f245e821210490a6401a9ce2669f7a424a10a8358fda2fb8102074927602b811211084aa06881420b28a865d441d307482fa05c81761ea800e433908e09583221fc917a08484121158b164259082424a0d62d884e608981426759bee28485b63408e7e384836239ca86e91983ad0d8d1ce9e943230d887e200390ce42990060d8971a424a0d6842908e3f6811205c82fa0dc8bee85982f27ee81025dfab6e0c88222a8187a248b922a49d93c25a496a239c84e6050a86616da86e0dd8e12919a7a60eb43778dc9ada21090425a6437300383625c690ce4239092842a0d63f68102407811259843630d881020dc82fa05c800e43390a6401909642096720ddab9658843770e384e60dd43afa1b8d2e8178ee50ddc7aa20886a24ed814240285b60eb96690dcc10200390ce429900688296510d8c00e040a2da58243238b396150bec00e89482fa074875600390ce424a10a835908e3f6810258d919a59342fb0039da61fc817205d8226050800e76987da07487a643390923ef81020b6a98a8308dd21ae85b6133870a1c382f20889645089c1d205c81761e9810212a9cbd05dc176089869a0038b620408afa58242279b5800d088c7a62de9d9689a41d300390ce429900604098ed06bc7ea1a4961d05de252003405f1e9a44aa81400f06b8c52040817200387560e387a239ca81e0178176104ab36074936a1a4869a49d971e139a93e05085a616d900a14c8d02a1b8d2e34c98da63198c22fe8dd2377a98a1e082220898e129e9a4660cd832a31b804a25c85ca2d642272afa9323a24223210884641098cd074c1721e8838e088814240287f21a484120898ea207483ba3d741d31a48c061048c1a5e084e60d88f72115917a2668b02084863a07498d1089cc0661e975a2d58e2213985b63408d3261882262af8e8a4148b168ca422721088464109869088c7561a694b65bc41771bd810205c93be5a9966e30186921a6841a1f8962e58484e605085b64028d0234c969e34391925a38f5e41593da2c28e5a44d82fe0c586ca41c905e44e8fb605daa2aaed405f05c838e1e887561bd81020be8412acd87f201782225c7814240298da2fe81725c78142104a82e206821208a8ff6635a0d610f82f292c8dc28774223a0b880e084822a3fc98d60958dc21159f922bda35e631405f1fc841205c8c06896913ea0b881a0dc8376084816e3fc8ff63f6a0d67eea10a10f82f2017917204492e64bb98623ba822a3cd98720c8906a9449869044cf5e30c400f06b8c52040817200382221fcab3604498461a4869a398837a7de92765c78f7613987aa050a1c297e85a5044cc0683386921a697465b584e61ea81423df97a65e185b660f80123408d322a78e222209826410982e41a811241498365dd9801088c10205c93be5a9965e1a4869a398962e58484e61ea81423df85b65a78d02464966d003c1ae1bd8da630684121fca5c24ac92b66118c06700a25a44f881a08882262bd8b022c583723fc8ff63fea0d67eea10a420843e350805e0038eea3ce900e0c88e2295491a639f8abe3a68c764e38849369c1ae04096a605c81025978e621fa88123fe9082563969e2de8aa63fc8fda31493be202966e106ab3e58b8f7e651961106bcc5206b4313051a90506bc10206b8312acd8da610481723a797eea9187f21a4869a63692765c78b7a75682f26fe98228244e9f1048c1a30187f2a2597aa1a48ea25cd90223dc845645e899a2c0821218e97de074c1d2251a9a5369c41205c8da65fbaa461fca82e636880e084822a2de8ff23fd8ffa63582568359082944a9a61159882) (packedGroup 6 0x7c49d6a1829b6517dde1617d9d6938fc55669f4aff2bf9b41387c2726f84e030fa83c62d14df31c68e0d369c026005815d350e01e4a3a019326cd421a8869a4e14c533268c51350d5421a79395103c40e57345d317885d11bede9a75a86fa7134d0f8f08499331ccc66f686326f24cc718e9b15326c28609e9b652c2ce029ab48c72319aae09d99fd076cb0a6e341d701fa7f5001c1d600181d9324c04e0414c6b00298fd314d9ee0a09aad307cc1e67b826667f4c1f09b827a6b94ba71589a512c5c2867394abb67499ba2ae99312c2c26e6864afb7ac85766a64af76f9863e18e9c19054c0ba01d82b60544a1b2869a3e15d9d6d286c56e15a9ab1281d78a15a8552694499b6cf9ced25cccca3359dc9240c9fa36b48ef323a73e46b48df22e887d203c8d620348c70a1826e70348530ae9ced213c60e3e641cf0f7a6e905bc04e05baa3a69781cd212c3e612b482f03196b9203c05a31f9c6a97aa7691fec77e2d147d33e58fee9da4153054815a2408922af4407326180711c8c77ea52470f0198282262a002076470b32ca4991b3c54eac046cb606851e5c246c331fa769171c076a4745c308795c1149c52656787f656145271f887ea56044cf359a8cd112c44a085822a509444b4ee821e59f4417355a06e08385dd103ce2257143bb388a89d0ece06e81543af0b196890ddcbfa5fa90624168f6a44c84462eaa5510dcce2253c436b6158e22617436381c9ced0c8c5fe71843035ed88465ec42f721c9fed089cb7a08942df1969de9089d24e86441af07c94d106ae63e6124103345890903ac1a221440df29f9ffea36400f003aa4e037800e06a80ea0408b720c840df03780ea58b96a60b7966d06ac1aa43390a640180ea037800eada81ae20841ab03a80de0038b7258b921a488965e1a48e620db87ea88284228278ff23fd8fca835837e1d896a600383020bd8c063d086ce3ed8efa06a841611040eb04080ea43390a6401ab9608942fb49e88da66f4227037800e2dc8afa43390a6401a20a5cfab6a208a2da18d865254c879e77da6ca7ae417339d88dd03ac10205c80ea00386922088ffa86c90823fda10a04083a60be87e26208c0667a91f2070822661a9e3e2b6879e6188c1e5bc40eb05c86922088ff23f680ea600841a1f8ab3e61140eb00381721a488223fea1b24208ff23f28b72398836e1fa837e8f3a37a1da8c7a1479c9e7959992666847a3b680ea49e9be279a8a0620b417303786f6003975a49a926e10687e22058ff23fd8ffa3f28fda83590828eb868a05c974620182faa9f879e7a942fb2019e5505cc7e20038b72398836e3d0a3ce8de87621da8c7a37c852623141030be810243390a640180de05cab96586417300380de0be92ae43390a640188221a49275040c10243390a640188221a480de0038b722be9721040c2da43390a640190962fb80de00383a69509da64ab83063468102208835e1f69c66963840e0368d0215d848e12684ae08e8362a628da205c43631ed8e6e16ca7f10bec0de0bea0d63fd881620887e21a497590bec0de0be97ee5cd97aa0b7cea20b742fb037800e4ab830649d98828c182df1f88c91074cfa6a36410343390928358bee875800d037c2de04090ce42382560038b720378afa1fe800d037c0de003ab9e04040df04090ce42990060038822ada80de0e782fa0b792f68b686a218d86525bd941a1e781d2735947e72142fb0b78102433908e095800e50487fa04082de50482da037a4823688dc205cd0ce42990060038822ada9092835908e40f8bee5eb987619381710b7c10200380de2dc82de0be83232be800e0e984a602bab6a43390a640188228b686361938652582879e1b042fb0b7800e0e999ea0708102ada90ce429900620880de424a10a2fb8b720c88afa0be432303790ce424a0d62fb91950bec3a60e78aa61f68e7212b973a07482fa71f8b761a686520d8a42aac083210d8cdba3708dda9d2a7967e396e10c8e48290a8e960ab83b23af42fb12b973a0e78e7253f879a1c882f90b7c102003ab6a1f690ce429900620883a667a81c2a3f80de39c908e40f82da3b98da23708dda37282de12980ae590a2da1a8864e58193b2975947a30281f24349fb68bc82cd0b7c0de39c8102003ab6a1f682da3b98dc236c8da243383a6424a0d62fb839e46584ae0b7841a3a88c9a177a75a17942df00390ce429900620883a667a81c2adaa8fe423903e5e8a2da193a5d65ad979e99e990905ce5420c18a19040c1720b78172003a0c603781020e9936a5a987e220183225c7869a7954323201879e73081d212b42fb12b83220be8dca362a42aa33829e187432339c839e2018e922a984fe1c6872e1e69cce71fa4822dd8bba64297d90bec622a068d6636ca481074ce720e788063a48ba5040c00e05c841a03783a683181d20b797ee5a987e20c18806737810282484ae38498222b699090b7cc063a887e289190223fd417300383a605c81c267a988105cd88200383a6)))) (q (q (q (packedGroup 6 0x1248b4ea6685da4184b9b2ea8ea25059219071e0d60039136071800e47c971661342fb003806a4baa0ba425a1b2420908e3048c0a2a4878e0be85da9f990b227b478f3f6800e617981e4b6a2822e6927a62542fb2a4800e01a92ea82e909686c9082424a0d64238c124ef97f2a0ea0a28a082fa61241ab003806a35e90e606a84ae4e441ab439800e01aa0ba424a0d606a878e071c1c6617478f835800e01a91f24ef984d06ad73a439880639c839e003806a4baa0ba424a0d62fb81aa1e3985e5c3841a3d3843e9a898954e4ebaa3728361439e99a9b2a48106ad73a003806a4ba880639c839e82e90928358bee4ef878e4e496de5798f4e06a478f3a4879e05c878e52490e65cc86d255785f94efe57e3a881a24af8d7217e52eb82e9092835800e4ef836a4f04d7b003806a53394fa35e94be3a89b124b64d7b00394fa003806a533841a4ba937a16fa23e53c880639c839e3a88b622fb8c264f7a3ca35e92be42390920bc8e1253a8d723f6a0d63029fb61f584422ba85ce1aea6ce924879a15f9a8144dc00e44d981d071c1c662954931b59591522cfca464548730e84fe42ecd92a064f5f42e8f5d520cb622fba3ca4f780ea51ece120bc86ba1d140eb106a57e3a88ebe03a87d551cc4ce18a546f31b943f868a98a3588d4a188541b38482f21d4529730192954afcbea4af526f2de926d05bc26205b415316281513d1c83e50f4f430a88f4538dc2b23d0480f15d880d0c4cb7e0c44dbf2019419075c58207545c70a685c51c2c9da1c248933058891294ca5236f405f0178e3551ac11a6a7543f21c9fa5334c566334543b2f99e51506c39e65c504f155904d505cc06a28529b2df92994efc1c64ef4053999a0a27d880514cbcd9607c8a923a75203480800e4cb5413606800e56553e707a93e5500c4fa07a8625179e83617985cd124c5e212453e72a5a4fd2d3c5e24f9430b2d383094fdc33e08853f35a1800e54a53ef2ef96a94f9d98681c430b0c293dfa98aa954e3cb624c68e124e383694dccb623a8931a88f8e124dc53d70e1a199412cb922e390493c7cb4e3c753c7131a53a7f5531b2fa93191b1e30e20a468b1fd841a3a8908e4248fda842ab3a1a2a1463af86c664853c382e80e242498ba47c88294efc82a40ac41a40a4f9f2dd93bd15ed40634580f64448f9e15e53bf05292ca34c894205d53b73b68ded33cce720e18b7ea81992a71f85422f18cf292053b339887f6828836ea0e80da1da8d02146856605d970d287c532201a2ba1b58e720e18aa62de8d12a058b525afa48228b8a1e99353932a98bea5b79c7e3d38b76612538f0cf8b7aaf7a1962109f2661353839e28ded3bdcbd610b8ef67e2a9094dfc33e2deabde8658842a7b984d3d2cf4a840537794ba02d4dcd5864fe98160ea833e2dea196603536b2e48b8e5ac53670eb94314d8ca6e29a98854d0d5ca02b95294bdcbea81c92bd4bce152612486f0cf886d4bbc44eae652eb301a32686243430d088672dd88654b9e18a88f98654afe38686252b72dd9e2921bcc0a21b52b3398a4693d2cf4a6f04b9708a8b954a7c69a54f529b1e8838e0cd813e10052973a8841a41b526f0f4ab0d49ac4265674b972238b6a306837a3988b96822524f57d800e62c52475a2800e54b522f07095fd48ae80a38051e34c1800e47852235a0800e549521f0039511486d40a003939147fd3ba003938147bd6760039519473d41e0039399469d55e27a519b10496650eec3ba2fd519766798e209f98f9074e61a0745193398a3f51fbc7eea2540df21880dd45ce5be1a4a891459da1272888d672a516309d8282677513f09f9add44dd1f2603513307095c52fdcbf695447d332087d249250eb236a7b24924d3722e8d3542dc3662d9a335421dee67c5866a785505b197905941cc61294847fb1de87f938fce3e2988a4e622501f40791fd418c47e2f6505f0a6a889416df0e6ab88d67be4fbf18c86427834fbb3ee8f7f3df8fbd414c07e144502317a9b65407c00e4ca500f0e4a5993eecfba6b94fbf6f8826a7974fbb6d082766d94fb7009a5453dfc2820999c0d3dbd96e66585fe63f4f47186817a91d4c6b31a9995314cc5269f9b4209f9e5d38fd89229298ad17cdd6278385f26d74a0738f8a067644eb30a78f4537dcdf63ac4f6b183a7e53d7e79a9e78f5b2bd94d93d1c0c611ea9512becafa78f4f430f9a3fd286ca1a7509a7e15c9e61387c47aa2f48c72318e1e69f4f3b33c9a65307c4a673b45d717885d52bfcc1e2bf4d4731d943a35190853cdc182183a53d03cc0f2686407379688d201c4e1f3879e5d076c1da7274f2b015a7b646b4f0302da0f9331ccc69aa4efb0ac9ced07ec5e207e4e3f2818e3e7504c9302a8c913bacbba8124eb72eea48d3a7cbbe9354e9b0e184993a2c9b281e4e5f7719e161989f15396ddaa6a68556755465f3969efe2369aa9196c65a1974e5b23388d26ac465b3969bca1969bd9396c6721999d85197dc0676f865e783460b) (packedGroup 6 0x12781020a480460108b7a2d8838684b841a2fba02649588061ec9f6605082f20cb818608d9cba0b08a460688c22039909100bc0ea12781020a480422de8aa60e18bee0038a92043802e1328c564a292fa4c488b69c78a562d1909639590824d1923aa12aa264a8410f2a480ea12781020a48046010838684ba02649588061ec814206182360b4410303a838612780429c08b7a2a98b6284b8bee003810e8ed833e4f583fa045a97604091d62efa41a122973a74487da0a6902a38f8c224238fda0c08daa88b84be131ab710c0c00e1ae871aace9c425c34103127833e0438b7a0038c0a23aa1962aa8e124be923a0409335010c0ea12783026968a962dfa38a539875a01089f601787b2201a38e4f9a31527dc0ea1d6849e290475b03a83020e1849e26081468e28b7e2a5a12e2fb800e9d89c720cd875aa15a07631193124a893068118e62293aa8e24d475b03a83028e282f2003897a20a90564cd86c769689550c0cb4e03a849e27d82922d883862fb800e346830260586c6623882a62a97be1af8c221fd908e3f28fda40f875a1f18662934430303a849e0a48b622fb800e3a49062a3e908e4248d7a40f90367ee81428be97b20c08e51418c00e60392b25ed4d1b0038806aeaa86a3929ef651f9e6e18d9e252d3c0ea12789f6290c386003962a01a9986a1a8e4a7d449f70038b4e27d92a2398800e4c7878a4cd49f72d880ea0e1849e84b841a2fb800e27d973a7448d1a0bc83360caa38e01287da08d8a421b1882a62a98ba3088ea2423ab064d78fda42b9915290c00e4158a41346c0ea1279d1227d8b4e2d88bee003a84640a8e3e9a690964208d1a605988e5019705346c0ea127a8467448b4e346502b621980e5bf8ee262649f72d380ea1278386003897a2a4962a20a806a6619d1240a82f2415989662c8a5627d502b03a849ea118d1b2fb800e346981e625970e62c8ee3398ab45346c00e3a8878a0ee8e62a004b4f64380e9290d8a625698951e1d2561e18b4e4b28776124495705194e68e28b7e0e1849e84b9fc20cd832a1e88d19224c8ae2d18ee2290437f3f2889241b89561fd837e90f4ef700393ea4ac93f93a4c00e5ee92b26044d7b00390924259fba420a2fa8fa4d1b1248b4d310d3fe18b435b2fb843e0d69f552d3c04a81d97fd260c23a55b47c31fd8eed1a2cd0a1a2478f450a18d124e79a428a9490d3cc4e65da6e506ae06e2f640eb03a800e124800e0d394cd03ac1aa00382fa4fa94b282e909686c80ea5e484ae5e687b68289c9a09ea5365f140eb06a82da00394b282e9092842a0d64238fda0be93ea12b8bee0e7880692084969d6979a627806a5f187c203a43732a992910bec2fa0038372124cd1aa3f985d0dcc00e533800e0be834f97194f90bec00e06a94b282e908e30482fa1ed97920d397ba37099ae25183710d3c00e82e908e304834e5ed894a0dcc00e5e697c666992950d3c00e82e909686ca4aa5ef8a928a097b22959ead0bec00e06a82da92082fa37097b90bec1aa0b6a482368800e5e6841a52ca0ba4249fba835908e2fb97c68978ea25ef82fa5ed8a4e4d742fb003898201a90e64ef42932a182922cf83920d3429308ea12e77c41ab06a800e0a482fa53397f22d9a0ba0db8e62984908e4259a423848fca420a1b20bca83a8288d02036830a1ae87668b2851a05d96dd0c2c74ea7487450bec2920bea0ba425a1b2420908e3f281aa003830a4ec981d0c2e0ba424a10a4238fda2d9841a2fb8ea294d93de80b81a23af82f23848d72a8b87baa0c87450bec00e53e8ea20a481aa86292be423909235c8fda835a10a95f9482068aa2e1ee42930bea0ba4249fba003830a617a25e07092c24b1a10a06a8bee0dc84ae502abaa3688db23708dca614a81a0a484e65b74373124878e5218e1238ea05e920a0be2d3430b10682fa82e908e40f90922d9839e06a800e2018e723a4830a0dc8c4212babaa51f948643786d68174c434cf8e720e788063a4948626098a61e38e3a817a48290a8e96084823a31098b11e3c49239c839e2018e92521878e2d38eca919a05d2d3e48290a829e51c478f260849239c839e2018e92372a42a08b82360a7a29a1e349834108856642478f3628dca920a42a2eea8ce5f6861d124ce720e788063a4abaa372878d0dce0d640a81c10c2c80682e9092842a0d64238fda2d981aa2fb8ea294d830a4f7a02e0688ebe07082f23848d720dc84ae9298ef618a437339c8806106839e5ce862e18aa83213e8ef636a879a12680c64f142fb00394fa53383720beab7e12442fb00394ce53a90ce06a8ea22fb8c124239092835a10a3afa57e26489820be99b64a5478f201839e84babaa8e39f8a500449306a800e25e8ada9c3990a12b937aaea8a6e3769ce50dcc00e0dca3c906ce01e06c42fb35c81a2304898e260929665699be12b8a96a7741c7260929506ac00e01a8d7a4ba8aa682e909686c9082424a0d64238fda30481aa0718c0a1e382fa12b8b9a4af92f6)) (q (packedGroup 6 0x4c5434f1d4834e1d1435b1c986ae2b9434f1c9abb10c6cc3a312943d0bfcb660d9abfd081c60679741039ab8ee503adf96517402f081802e003979a0b680ea6148dc292097f2432985d03ac20600b800e5e692c203a81022de8bee0bf825e0c6984a069984e043985d0c6c02e0038bee03a8102081979a0bf90ce423903e223985e00b800e5e6a2962e89ded0bfcb624b192c20bf940a61292569c7880642597f2420a0ca61742932de900a5afa6c5081c02e003810203a92c20cf8b7a2a983862fb985e2d88206862909642990823cc831a614834e0a497f2398835a5b787aa402a19a0368122adea65201aa95638494a2148435b4b194068f3984a384889e8198db64ada2210a4cb7a2a9977a0a4431b00b800e04080ea6178bee081a18a425908242490362d8937e38483764b0833e0a487a21d642074b08b7a0bf940a61282921279d1278197f26148ee25b7410300b80ea00398566178b620c6940a8628c86afd9092425979a0bca0d6420902e081834e040806a2e6938d040c36a0dd92c64b083861e894fe0408cf20d6434f29a8a6e4bc984d081c02e003985200b800e0c6940a297985e862909640b9082615abf60bc8c865e68b620da80ea08782060d383778f397f10d6d84a89b96dd0d3d2c64b083861e894fe0408cf25b7a2ee612431b00b800e0da985e61580ea2fb849e74498520d3979a0c692b249697f20dd8a46293abaa92981a26138dca3a7434f4b192c2255990e61297f22958e6296443030dc88ae8df42ff4b080e650242072fb800e01a965a4b541a78e48205043cbee58c402f1068bee003802e04381a60bf915a433974a4249306835926298f42ff0bf81a6043802e03a82060c0841a003974a6f484390c0c02e0039432003802e0bfa5c64fa42072df8a8a30288562b68f46279aaa243b82050bfc1a604380ea0cfa63e0e1a2d61068bee0c090ce424a0d662782fe5d290ce42590822d88bee00398a64c0930a60396fe1a2a3790c5ce7271f94fd0c0c1a604380ea0cfa63e0e1a2d62d8802e106800e50c94224f28ea20bf83024fe8e122328ae22ed90e2509ab06293a8fa66f9096243908266498ca63942ff06980ea0e1810e0cfa2d62a98b7e1e8a40e64a854253f41a700b81a60c582fe0d6841a5d2834d0d6cef64e942ff06982fd0c5c1a6043802e03a82fe2df8386003a86a3928c0e0b68e7220199d2920a15a8f5984279b842e7e2824e789863a70742ff043802e25e882a2a28b62003a86a392a1527c682fe29783e25ee42ff0039432aa993e9069c7861118bee43390928359096420908e2d8810e00b841a03a8386304800e5d2835a7d584420d382f20bf83162a7a23e069a2d660793324ce970e8548e628f3a37a62c8e1a38a8d0a0df478703a87a2043802e106835a0bc875b33c94fd111c02e00393a688f943110ec00e5f18f665ed410f04380ea1e1844610e8b7a433909642090928358b621068bee003974a10f82f21d6a5c660798a67a7a3cd1e1c10e10680ea2fb843a2a98b7a11190ce424a0d60b6a8169208dda28b8f7e110475b106800e5f1974a8f29e9e5ed4447043802e00393ea971943110ec10e00b800e0f897be88f97c50f8d0ce4249fba106a2fa7d5410f00b80ea2fb800e04384ca12f915a4be8b5e0f890924259fba420843a92f9d2a0cf931d10ec7a21ea92a25019239043c41a003843a111810e5d298a5043c00e1118bee00b810e03a833e4339092835989e01a9096420843a0a48b620eaa3ca4dc98863849406a5596fd111c43a03a810e0a4802e0cf8b622fb800e47393fa50894320c08a627eb8e12308806a425a95642094064f2443b03a810e0a4802e2de833e2d88bee003886e302a1962b78e1238ea05e0c090ce8f290924259896607a0d64208e626278e7e501806a340970e36584e610d8ded0c0c00e8f294310a4cb7a2a983861e88e7248f94fe2879c7d043c02e0038f1e043843a0c0834e0ea98ba0ea8bee3099092835989e106a5662fb8c26424a0d600398966078e620a4443b043800e3c7802e03a83862fb87a20c08c264249096835902e627806a0d383aa62e98964cf90fe040970d0d3c00e20aa23e629430300391ce4e994228a794310a4c1ba0bc800e01a8bee309909640b909240d80ea3048a9e10e88466b690fe0bf9f5a2688e123868e2a20c894e2548d7ea5590da5b49236225410f0038f1e00b841a03a8bee25e882a3099092425a0d6420810e88f989650c981e29b989e501806a5c38d961ea84e60d3862e068910e0bc8826a2e410f2fb8c26425902e424a0d600b80ea0e1800e1e8a23e4cf989650c8a6e627806a932810320194921398172521946d010e01a1f2874100bc41a03a83862fb800e1278b62010802e8e289820bc80e64c481024c1a8fa424a0d622f8445040e38a0cf80e6a688ad9039e38a0cb81465399a5a0e1849e9c08b7a84b878500bc0ea2d8849e00381020a4802e03984c213192fa4c19312a3e908e40f9145039c0ea) (packedGroup 6 0x1284f24d78cf616c99da1ed535f41888b63998b454d1cd9632d84be00685164cb85b233d854a52490614ceebfa4ccc4be012908a4ce4b0b2a4a5b634c92ca52a89d226b8b2e977419f32d84be06792ca2288d19067ca924cf8bce36584be0678dc64778d2266b8b0a3e981e208b82c9067ca924cf8bce12f93323e981e208b9346067535b3728cfd4d1cd9636185d14cccd9632d8bce12f93322c28dca66b53332a4933e2f58bc633d933208b8ece126533f2f38bba022933b02689e54cccbd62f38bba12f8516012932e16c933280690f268d8cae122533312f8d7e0d68da94cbc72e1c68da92c2d06222d8b09404cc7e2338cca404532731f88d633452674998d9d3f1c2ce9ee82c903cc7f208580f285545e31789b21014c5e201449a31788fc5230c5e226845e717885e50d3c5e20d348ab17888a901ac8c201a49572558069254c95201a498317889814c7e87e01a468b1a28069044c11201a4447111806914ec53a01a531396e80690c6c31a01a50ef43b8069338cce201a4c4331080690f8c3e201a430b0c2806906cc1b201a530f4f980694c2d48601a53074cb80693e7cf9e01a4f3b1788f394c0c5e29ef52fb178a7dd06bc1ae01a4523148806905dc17601a50d3434806904ec13a01a52f7a5580690efc5e20ef50c74318069497c5e249752f3178997d4bac5e26c652df4b780694b6dbfa01a52d71789c514b1c5e26cb52bf178a53d4a5c5e26614caf1788cad4a4d90a01a528b178a7e5435c5e2435527b17894c148cc5e248c4a1328480692e2cb8a01a4fd33f4806949dc5e294850434108069498c5e2821525b178a409495e36e01a5253178a50948fd25201a523b178a999328cca201a523794a8069482d95201a5203178a8f142cc5e242c4ee33b8806947ce83201a51df178a7c1476c5e29f851d7178a6c9472c5e291451b7178a6b546ac5e2559450b1788509469c5e2a0d51a3178a5e53e6c5e23e651871789a81176c5e217651831789fd9186c61a01a44eb13a806913ec4fa01a45171788515183c60e01a41f707d8069184c61201a45cb1728069079c1e601a44e71398069143c5e214345071788505173c5e21734d8b3628069365cd9601a4d9f1788d9d082c5e2082462f18b8069189c62601a4d9b366806913bc4ee01a4d933648069140c50201a44ff13f8069187c61e01a41df077806907ac1ea01a41f307c806945bceda701515f1789dea9f990b24f89b1d456e28a01251531cb87322b9514f56c86be56551432c88b3e2ce879144dc1ee394510f4f3802e4e150ff7c49d6a1809e5d0c0dcee71886027274023008830143bc022ac250e7008a6950a4c0220a450db00893c5074c02207440df00880dd42ec022ae94d0f0088d0d42bc022454418700881850bdc0220bd50a30089755422c022557506f0089ccd418c0225cc502b00894693f4c0228184fa7008a3c13dfc0227ef4f47008a5593c7c0225234ef7008a86d3b8c0229044e930088fa50b8c0220b84e53008a38d38ac0227f44e1b008a22d35fc0228a64d7b008a221346c0228684d0b0089fd531bc02231b404b008804933cc0224694c879df8ded317cb3e2caa3f92e6d67a003951d28bcad2303483b20e901e4a28a2e46091d200ba5f24844a2f20e933620e928a40790ca2e692a120fcb669be483b003920628b800e40791c63ec91a200384d268591bd188c00e47144d339c84c213288060e78799114c4d21a99d3d0eac4c612fa93a9698069055c62274d806903ccff2400825685ba692117405386e8bd22efa40a9f5404700884c694e40330db8051008c022321933d008d73a011802220f803205592022d883aa00391ca91e84524388c5e12b80f10ead2022d8973a055883a4c391da0ea92c5321c00e482483b011883a85f4c5f461800e45b462b2339ac9055d14e003915d03cc15603c91dd17ec5fa18a8069315d856612884661341b781c9cee06d9c892e4cb621f3c7de87a86be3fc90023f6a16e1f38c252e3cb62422406b315806a50a956a01aaab249d47cf2e48b8e1f3434f1e8833e2deabde86587520d3a8228074c570038069311c5ee77d47af23e89162d142471eb818a03282452e6ce720e384ca12fa81e1e8a9a228b901a9624b6f628800e57a4b4f00395e12aad85a1ff9685290d32a00b91d128bd28a00391b5287d23a00391a927de08e2b949a306385da7f68bd9260db1e82b9d350d6c72a0d648ab22a9d35257cb6ea6449572a49359254c4e63288f9e7a1494f302abcd0e5cab20e586d21e448eb3aaa1c9232c216087952122fd39e00b9435225cb7a80da682a39abcd21be68e816431b317831910dea2a50689590c1c3062dc84350ecc3b217748334c5a16a711482704aa9011f2c1224c947871d482e61d046eb3988fd11abc95ea5c468b30e84ee42e457b1a7857914ec01613e81eaaaf44472f48bbe279861a278443b1cb97d910de33a7e0a4450f8c9be10d437f14f853a313802a1ba43778348e810dac6ea))) (q (q (packedGroup 5 0x96d8b8211c439308b82fa06789d22778d8632d8c0a08e82362a484be0e4a4ce96d82d601f85821ce48b733f8c6d1cecbb235e8b822c2439306782fa2778d9632d8a924c082d50bec19e3028a9212f82fa1ce839246189ea44d91da4ed43930678c0a0be82361ce83922ed8bb208e822e12f84f613c8fa6012932e26b91a617e8b5a32b89d69aea5b62e090ba2d488b699585b11cec29e86185fa461a01a472841d1b6c00e00b98bd0e4c2fa0678bbe2a4925a27a925232a839237b42fb0678c0a41081f280682fa107850f36c86d90bec22e08d84be410809a0128fa60678c0a80681f22f78bba2eca0364cb86c617ea8ce07c85fa24790422108a923588dee9208d027f78ed60cc91321439fba2af873a0be840d1ced5ca62f94f644a9411143d1064248c268de94110ccc00e1499ea5067c19e0cc801a123850e33881f225886dba3385f9143c19e0cc801a1238a9212f918614389ea32a829e37b8eda394448f32d850e36543332a4819e12f8236422822e012809a01f904227a8dca4cc89624cf82d611e91b63b9419f08b82362a484be0678332012809a33c43330678a920cc8dee32a86da006851612346db08d822e06784e613c84be012842a2ac88c213985fa0a783610ccc19e08b82362a484be0cc8aea13984f613c91ca01285fa4cb8cae33b8c6e35e8d1a1b6873a3834cef348a9792bac19e2ba8bd20e48a92123c1f248d439308d8a9212f925a27a8cf20a783923b6848d2baca92338925a278433308b82363578d5a4ce419f0678b263658a920cca1ba480807e4cf82d611e83bf3728ee50cccdde08b823612f84f2012873a06783be276829e96d89ae0cc8aea2e043330cc8b8126bc32aa1143bf2a483be127a4cd0efc22e08d84be13c804a36583be067932e10a8b1e32d8a9226b8b76052a5b60b585b2813847a34685324d1800e00b81c262f99ea53d49af06784be08b823613c804a1ce842a36583be32d8a9226b851a16082d611e8b8235f8daa73e8dca1ae8cee4d1c52643cde566d785ea7834cef003802e60694f66249a5642188daa03473b1cea08e36a49af08b82360128b262c88d8626b8d7e36a86da31b8dba33f49af2c98b222a490f22f38dca33f92ba418419f08b8d8632d823a08d8a9212f819e4ce8bc226ba5b611c807e16082a635e8b0b42e8cee39e447308d8dde12f819e08b8b0a08e8a924d1933a2f089b611c534712f819e08b8b0a08e8a922ec89de11cc2d6127847211e9346) (packedGroup 3 0xe483be2a484be06781ee0788fa636c85d63b68ed23438d0a2ef8bd201489e24618536a72852645b9e0e18e9e5514dc00e00b985a19685be15f9df50efc1ee07889de26d8dca12f8cb63618d7a1238fa606783be14d8ece0678a9212f933a00a811a035a4ba72e45370678a9212f85820b4846e3b3933a2f685362ab90610efdd0a34343930678a920b283920ef90b2861918611cc14a80643bf1768c0a42c89ed0e4ca9206782ca01f85fa123858233142fb003802e07086da53da44e504419f0678bba0be8d96361839211e847246d83bd11cc2fa06783920a9849e2748c0a)) (q (packedGroup 2 0x7c904280d819e2a482ca03681ae1278cc20ef88560478b8a9df8332a708eda53f82fa1499dae6fd8646790433312fa05e41b8eda1b5871a0be833256195421f0959d11cca9212f802600d81e27ed8cf20b28c0a11c43bf022807e0b2439332a8ded014c19e0e481e201485ce3d64053) (packedGroup 1 0x78385ee79542fb1fa87f6616419f6f89e561999de9014c4be2a4819e0148d964c181f20ef82ca0be84721678d0e3b689550bec0524a48052))))) (packedGroup 0 0xefd85a00395b10ccdeee))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(1,9434640312967181),(2,14524141822477),(3,33309),(8,2309687373375480610436),(11,41730589),(12,852407185433244745648060441),(15,13079693835915),(16,3826102920908465301),(17,11770663865476),(18,11152187264132),(20,27557969553),(23,3898583210726339217),(26,7226630408053292),(27,28101657231),(28,1809747341899659758089),(30,12391154001033),(36,24069098133),(55,2125219932363244258454),(56,7984500718105),(57,7508105654776465),(58,3826349482220788868),(59,6676406877725),(60,8602970766865),(63,7612424369023112),(64,8671739812347030),(66,665021086242160251398),(67,3898612952276941329),(68,15761504031276),(78,16386427818540),(84,7403105383422601),(85,61953188),(91,1371630314052131337),(92,8140671397221014),(93,8175235276279852),(97,1007361134818502770233478),(102,27702433451),(103,25546005552),(105,7508385767961232),(106,17209452222106),(107,14109005650988),(108,7191382279129132),(109,24203837485),(111,11689812091492881),(112,28494047261),(113,1951492245812184177457677),(115,7049610108670598),(116,2272793884951036109444),(117,11498338459785),(118,21512130577),(119,19498604076),(121,27551667756),(122,19498601004),(124,27552717356),(125,27551664684),(126,9914565593133),(129,14308301888013),(130,14037734197293),(136,7506869643457172),(137,7755223314281108),(143,8174410238603925),(145,8811238057910415),(162,3887010409663546036806),(164,1967844807292296438922),(182,128692),(183,22833553447),(184,5710539833281668),(189,8318176628917401),(190,25198135),(191,6669957607953),(192,31718457389),(193,3646300631566),(194,4401929254189738028),(196,15969948349073),(197,3898511465176448662),(198,8281408746374188),(200,11291481889293),(204,16243342474285),(208,16796193483397),(211,8599648647590445),(214,7614488510817957),(216,31720030253),(218,2254868747887471305781),(220,17208511928986),(221,92596328),(223,12531150966951),(228,16386970984613),(229,4439154526696853651),(234,83596),(235,11016360753216),(236,15146515510410),(238,16809250901),(239,49210),(248,14389936998444),(258,3417908541405713),(259,28484861980),(261,17211736564907),(263,16386964689577),(264,3100699845734932),(269,3139267521510752164425),(270,4403268462850697893),(273,7332463237215788),(274,14177456390159),(276,6485203196598825),(291,16314074745476),(292,3897525201096752790),(300,8670227174346390),(301,64346835),(302,31588961931),(307,65885839),(308,48055967),(309,1967304210646059541),(312,12668289969717),(313,24337795628),(314,22726117932),(315,30780246572),(318,24336730668),(319,30783392300),(320,30779181612),(321,12392097712173),(322,16310719302189),(323,32139976332),(325,15692243208237),(328,4185720461461893676),(329,47742492),(334,24331487788),(337,15830354054807),(342,24753123380773),(350,5023914544145),(368,14164809490959),(369,11565310745225),(370,31586063916),(371,44897325),(372,61429293),(373,31451845677),(374,53302829),(376,31451847213),(377,13079693569069),(380,6696735056362541),(381,7330053745844269),(382,61953164),(386,8317827512573997),(387,22994557484),(388,31854512684),(390,31852927532),(391,22860077100),(392,42762810),(393,16240656586796),(394,2143249838917807275016),(395,31718447148),(406,25546017934),(407,15969260970569),(418,60117548),(427,27836910734),(432,12674015925668392),(433,7084518800175761),(434,12529518542887),(435,31316581929),(438,41744413),(442,7392738842),(446,7330603511881781),(450,31862131341),(451,923798907987768129549),(453,24199113355),(456,8705411547222183),(466,14387111087240),(470,7084727777178260),(475,48267817),(481,16792295917715),(483,31988468896),(484,2272848032531453923478),(491,8669813653449865),(496,6697697376235049),(498,7612491479724679),(499,3418940146216501),(500,2003297547340237321),(507,8598673189407),(510,7614282085002919),(515,3912690120793609),(521,8177645701649031),(522,14581570246685),(523,14179207291023),(524,8597655648290869),(525,1857453100992712483466),(526,92323),(527,6678154345497),(530,24872558729),(531,32122948237),(532,16245886098028),(534,3258105088579217144344),(537,16796193466501),(538,8178539054834309),(539,3681423750069296781),(540,28642194053),(541,15949371821577),(548,1996038680719654460551),(549,7755223311403673),(554,61949997),(557,1163938506494813476048034),(559,14040151660560),(560,7755015941332525),(561,27954581521),(562,14177425957391),(567,15695472822345),(570,32670838453),(571,1967304209571269129),(575,2273154490202551045782),(576,25179140707430),(578,8605531141661),(595,16796194539673),(596,3627380556152775212),(597,16386427789868),(599,19251262140950),(604,31182085735),(605,31853726349),(608,16239846033453),(613,3897490083562465425),(614,8316660221809260),(616,12392097716781),(637,7614487973415572),(640,7516304312079519258),(641,22323204137),(644,6380007259967532),(646,31181574185),(647,44123688),(648,4439156316899716239),(651,32941381781),(656,42810944),(660,212109208294624868769002883914764),(668,3912966614556169),(682,21231599679),(686,16795923720277),(688,23376048437785),(701,31988456497),(702,31186817065),(703,19095687185),(705,4904954435387535889),(709,14315138851337),(723,14183613110337),(726,31737091242),(731,53526604),(739,16807674423),(740,6674528890421),(741,2820188418096657),(742,27421874206),(745,5849965721309704),(747,7158651179551),(764,14114512511621),(765,51035567189),(775,31716880492),(780,920269067675157277611407896),(784,8317552635742252),(785,12667229332013),(788,27954057233),(789,7473132517752890),(791,7226635239367304),(793,3418389980396046),(794,28367464588),(795,16661580728482),(801,8319482692980358),(804,4758337235311401481),(806,22586352156),(807,16455825729186),(808,27557700140),(811,19230167597),(817,44649614),(820,1895035233745506820),(822,28367211157),(833,14589766172702),(834,3428446531646721156),(836,2319433972757281719449),(838,33749059746),(845,16042568011849),(848,4258730649459182220),(849,1007241919023402470921),(861,16383068421777),(862,33213237410),(863,7506731262612614),(866,62248492),(868,62245420),(869,62233132),(870,31869737516),(871,16317982808109),(873,13766483842697),(877,61710025),(879,12598256681119),(892,4512271783120169637),(893,33216096421),(896,8669813241361033),(901,27832958609),(902,5710401992201353),(903,6731988556128399),(906,6696184768699524),(908,28672821324317),(909,6520676165163657),(911,14183077026368),(912,31987407920),(913,14172862554639),(916,6696184768701060),(918,12666706923561),(919,16383197400144),(926,62475424),(930,8810551678678157),(932,12597447169156),(934,13078081647246),(935,16245767616140),(937,14387111086216),(940,13147876695693),(941,17280317884556),(944,8177439543201925),(951,7614279932783759),(952,5709920820595756),(954,17280318675596),(955,6697697377021481),(956,14525352717454),(957,33749815970),(958,16237295112812),(960,16934037426823),(967,1007757902263021730866314),(968,41999887),(969,42015855),(970,1006141595472317387270),(973,22994559117),(974,16446950297133),(975,24199113351),(976,8353080739175044),(977,16661581501090),(978,4402108349821460),(982,62477454),(983,47796391),(985,7508385758213661),(986,44911245),(987,28363003949),(991,4511351342360238724),(998,32122935853),(999,3844151472592069164),(1001,11153935504516),(1005,13764334261897),(1006,27954583569),(1007,25545957927),(1009,7329984230530188),(1012,16661983347756),(1027,21516592782),(1028,2003298170118098948),(1030,8597240910524981),(1031,83552),(1032,7327980871506475),(1034,1755490831304004018825),(1040,27566088748),(1042,21590415013421),(1043,2003120388528949769),(1044,15692244011657),(1046,15970887340105),(1047,27686410889),(1048,16661983369890),(1049,50151534),(1050,23381421627977),(1051,16799690220706),(1052,31854512783),(1053,28359862925),(1054,16246129318413),(1057,16383202645072),(1058,7223948467313286),(1062,32676090024),(1064,16661434159775),(1067,305095090194539950510346682001),(1068,62215725),(1069,6669957607950),(1070,2272848033490703029380),(1071,6675593702417),(1073,3897490084502774316),(1074,16802672181),(1076,14109005647916),(1077,14175577119277),(1078,3428763190996569220),(1079,13080635981883),(1081,7294318956584580),(1082,496596367879752055524356),(1083,7223948466261036),(1084,13079554325549),(1085,15833180736585),(1086,8601641646377013),(1087,16245756829741),(1091,11566250479632),(1100,28494047296),(1102,8605519329804),(1103,2562975973163408393),(1104,7402418058650792),(1107,12519843587612),(1108,7614487974996645),(1109,8390120671074352),(1110,1497074178374707514500),(1111,24171797034),(1112,2562979757172204040),(1113,8176264852574768),(1115,32115293198),(1116,4406440639101997),(1117,15970754441873),(1119,16443453806728),(1120,33733547053),(1121,26485017133),(1123,4293277228008235565),(1124,21311373724697),(1125,7438214988062737),(1126,10866282478107),(1127,8390120671074353),(1128,7191447245759021),(1129,44899885),(1130,9914834815021),(1131,10281332988987913),(1134,15967658264617),(1136,15967658250281),(1138,32122936877),(1139,26881331216),(1141,62740013),(1142,16034229983789),(1143,31316054573),(1144,53560908),(1145,4404724128577041),(1147,26885001246),(1148,2900396525260358047770),(1149,4277589541349825160),(1151,21244165136),(1154,7226631617847852),(1155,8175854960562235),(1157,27418237575),(1158,37778448),(1159,21223470110),(1160,28495620126),(1161,1894190602793263113),(1162,2273100235624289743497),(1163,28494067796),(1164,14385358901805),(1166,65885741),(1167,2901260687584386635805),(1168,16383060292241),(1169,41482270),(1170,20080191621641),(1171,54065230),(1173,3065227740552369574956),(1174,26488162861),(1175,14038003419181),(1176,4511354646801488429),(1177,4277660737147869229),(1178,8598075419),(1179,3970675989000041097),(1180,4404721039990815),(1181,31854501421),(1182,11773622951469),(1183,14315164079752),(1184,10000957655759377),(1185,8072368540183188),(1186,44898861),(1187,8318177033165452),(1188,27567137324),(1189,11772547116077),(1190,13837224194693),(1191,11553611473436),(1194,39879199),(1195,16791124505),(1196,11422951965),(1197,16798344123028),(1198,8813030826404499),(1199,11358078047277),(1201,16036511685165),(1202,14870436729489),(1203,7508110358702745),(1205,27417447981),(1206,14111692104236),(1207,14111696036396),(1208,27836890769),(1209,2255216759482890776),(1210,27423218221),(1211,39920159),(1212,12392097714733),(1213,8597447737944108),(1214,15690632600109),(1216,15690632598061),(1217,27555340844),(1218,60123692),(1219,13834127739436),(1220,22049265708),(1222,8606339613272),(1223,7754676517017644),(1224,3418322746228250),(1225,3699105951912452),(1227,12737439940243),(1232,21516304412),(1236,3418182880864273),(1237,28363538574),(1238,8671673249008806),(1240,7191368841854993),(1241,11016355217424),(1242,28393643210285),(1245,4406025903684121),(1248,8390126315064966),(1269,7506939974074009),(1270,4406026307396637),(1271,4404724126988820),(1275,16245362603660),(1276,41467934),(1277,7506871256956057),(1284,47759414),(1294,7572182309390),(1310,12668707825173),(1311,16446948195990),(1314,28389479828505),(1316,8562883862293142),(1339,8177301155289736),(1343,24744119455),(1368,7329363336929297),(1417,22962928652814),(1423,11014211964945),(1451,11014210888209),(1454,14179201261190),(1456,7159868858423),(1467,7225874763821713),(1482,6021003612210626097),(1497,47277457993),(1544,53525021),(1546,33216123572),(1548,31322895015),(1550,14521590422153),(1567,47791167),(1594,16240656586797),(1596,7612489329090696),(1600,16317441463973),(1609,8175440747319817),(1614,7614278053735561),(1615,7506939974070920),(1616,24603868783),(1629,64343764),(1630,7328126363509257),(1632,54366862),(1643,16383071567505),(1651,28501420679),(1664,13766353039497),(1669,8598674239029),(1683,21243959945),(1694,28103220877),(1718,7984500742729),(1724,22279761463817),(1738,42283039),(1740,4294759441364491396),(1741,22860087341),(1747,8174470607165965),(1781,7472847441398336),(1800,42966740497),(1805,11497396838029),(1810,16386434642598),(1817,6678143838216),(1818,4758337853920645636),(1823,8670227170676374),(1824,16036515629700),(1829,13150294462089),(1855,7436571093831812),(1856,4259611703339732642),(1860,27825094289),(1864,8177645299010696),(1868,47270107721),(1870,64344787),(1873,17276559788172),(1874,2272848032943906312342),(1886,16035841395341),(1888,28363481643),(1896,25677869199),(1901,30913940105),(1911,27835847321),(1915,11758256689548305),(1938,14661179749011),(1955,6676141079569),(1971,3419215024906265),(1973,4406030335505968),(1986,4406030335505937),(2005,7468995528636954),(2010,8142461599575702),(2011,8124484582425),(2012,1921782448182899579016),(2028,595813475036488860472518801),(2029,16247378223755),(2041,4087443216690736),(2046,2784866609675802),(2062,1097585026463819270525060),(2071,32543459490),(2083,64317093)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (q (packedGroup 6 0x466d26a106919949ad26a545473b0ce8739360cc8a2648d8280180054fac08a32a851533bccee18f86327784aeb2018ae94e5cd7a3b9537b3b9a98aafb536fa92a2329054aeb0e78ae94d8c51e5614b8307a8b814d6cd0659e96765a09ada5a14e6fa628e6d4d5c6567054627063817a18941970659ff54cddce273c9a1a73a9c9e2039b8d4c7d70a0039555480c7daa62987d042c8d604246ff68f9a961bf9abd41ec4be13181553d0cf424fe50234e5940a50b89e6343996a4ee4f7b3d093fa50294323a89396106942e34384aa8a5a23e7d5a3b64fa4f43502943250b8d0e5d393b91cfe9861cf8535393c6f21d3436b505836a14d483314da9261ec8831375cb262ce89328fb4c9f3278d0d358cbb6ac647431d08535349c4aa32fcf7a5c24a674d88a65327dea229ba4e931ac1820824b1f4d18d6235281552b5d2060039335279d37a003936d24ec0b201240332d887ea00c4703515800e53a412b1c0812a24e89e62b59186165859a53b8c692b5c7020268aa69088bc22ac8bb24c79996183998a18e991a3839d81279c702026812a2a9a4222f08bb2496a0367208596327493b1c0809a04a8aa62ac872e0d5412b1c0809a2a9a42204a848e1c089e604a918624e860e66284be33099967409d81279c70204a918624e8aa690884be2ac90ee07c94ee60e80ba04984ae4d5493b1c0812a461893904acb1e1c0809a2a9a42212f8bc22ac8bb22b58cbe2798d3216c890e04a89ee336c1820124cbf2b58b1e1c08aa690884be32f8d3216c4cbf2f08ab22ec890e04a90ee27b4ad72c787022a9a4222f08bb2221931e1c08b2e2cc89e62b5935a6404b1f2a987029088b2e2c785861609d2124ecaa624e4c9f53b931d2b5c70246189e63499901279caa6662920222189e524ee4222f08bb24c747031c0893a1cb99a92aed8fe41e9995278c586476493b665893a278998a33684be60e9021278c9e21c0493b1c0893a278c9e231a493b1c08aba2c78b2e24c893a00284be63f8ad64808c9e3d08f592b5c00a63f8cbe12f861a2b54abb6658cda2ae8e4e37582ba6574dd712f8ab22cb8b1e24c892e4778dd5393c4be2a98b2e2c793a63938932670983a09d9919393caa64e989e21a5998a1c084be2cb8b1e18684fe18e8ad6646983a24e49e32789a49375c11e3b84cdb31a87032ab8aa61c08cbe39347033368aa6674a86a2ac8aae1bb87012b5cdd6347a7fd1c0c7022b5502318e9919404d98a279d8fe17a99951c0d932674870266849e32a28bc22cb8bb22c789e2279893224b91de18640670198de63778dca50690227869012788541b01985ea4089e6a4049e61505d3c61e182e64c58535404c98a40450237859022797539f4e695d229b939d4e6ca6a2989399500cc022ff96014ffc8da334474f1d39c3e14d4e7739da67233f53e719e91914f8c33eb0253c71d49c4614d4247302a496091a1f148ed23a3b9424700882454f0c726a5353bf4608bd94edcd56af1420f176923a08385cd4eccad655d41fb09781f90b7c2de7955393273abc14e3cde218b4ffb210a441216cad655d802e5f0481f3a4a38201245372b597c22b5979a14d963a10987fe55da342433908e0959f5e5f1876388f885914dcad614d40330db800e2079fe63fc8ffa4008fca420a1b285b87623a3aa9631e80314dfcb66af6a7c5457c69216f915d4dcc25eaf0536b2528a4e1fc822a2bb845e8788b129fa535f1f7aaa939ae18a848a2dd2b5c00e55f957a2d8934a11c40df36d8aa62dda8da7da8e6a0378f462b5502b04c902a394513713091351b7c7861b748331bd88312e5ca5a2e543a3a7283a14d1e6f2055532701693254cfc1465b6495f0db895d383c4c23834f430228f4138dc58a38d462763a86254cee5a6187533392f883937fc4ca37f8c6d42bc08a18689da0824d131e790ad23ac8ea344405f2df805d494ea1a908a4de18bdb1e18b52370bc86ba1d35203662999617b99c946dd18612389e9458c5fa4af815544fd0428068ca1268c052328450b80d89a214289e944deac2383512b65b99ca1809995357c0b201149b726d8d5e6b482826e14d5f09daaf109ad6ae7299b9609b9a1d098c2626ab8d5e09a99f543ec00e5f54b8313a862d098c2622e046df43e88321b79315448dab669f860268f432372783226c150476839a121549a090e4ccb60e44f7b00b9541383c17a0318049357cd5e65e9aad357d97a4584d5b606802e5614d0f50b802e4e54cf347282cd2bbc2564238f7a411a8fa2bb99f933bdd8a1929e390dfc7820df415f22e815d338cd1a3b94c7f1ec87b60f785ad2e2c8ce31f870d09ccdca920426b09d826a679426309c82612e0daea0a1913d072c1ca7d34b531dc837d277cb7a392457364989de15c9d3d2c2c00e20a98b52bace721e649df15d992526ddca66c282666e549af10987e6adb8ff24da9121247c00e560473b0cb80491b5ca9698a453700b957506acece06a447355c800e5e6426365e9aea0989b45) (packedGroup 6 0x1834007001805a01580429e28c85001c0067c081066ad8dea7c78dda7999f2a2039c160ab9ced016c0067c081066ad80560319c160168dea7c78dda06c9e65016c10601580c60b29e667c49c1603480066ad80420788dd27caa1de27f83c201641e36ad9f027c488d27c7893615d85e1001c4de0158042001852a321400704184de79981e2015800609780a203180d20339c1607b9ab67c79e6615d9f121569d72055933243a455b807a422422a06514ac85207844df01580429e29e663749f2a01580c64d543c315a9eb675c92c6183866e78741e3041805601083c20789f1eac082c90f0c0062a5a01e18b41e3340805601081e2705a74a37b41e304182120b2410704182be73b4107041805602e80424e0410701580ba010a77d015ddce0159ab61379e65015c0561579e65015c006015810622e81e27c0a01e0f09f1e2369f12214862d0f0c006807abd618b41e309793262349f1e37a9f11015c0560139d726db9a4a7878632799410702a804209781063c58fee0789f1e4c9855a3349f0275c8c7a80d9f2e1cc9eb5078c50a799404379980427c79eb616386c1010c04218b8efa34081e2705804218b81560609e660019ab60f093323e68a967ca880e7c0a49a30e85d50f0c1e270580a60109d72799854e09790ea7c481ef1958dda7ca41e301081ee18b404320d9f1e14a9ab60f0804217e9e6600191a670582ca2a5a01e45581e114ac3c201085fa79985821679dce1919c1647282aa37b43c379983c26ad858277384df1919c160a99ced0f0c4ee2e080426db9e66153800609784de1ad8faa3c39eb6153859a15f9f1e77383c232444df0109b6e01384ee2e09e6615380060979eb6166857e7c79dce0f0852a1fa864a7bb8eda7ca404379980421839e1e7ad857e13740430108efa6ad404301088c27c0404321f8836001a01e2a58041230c8367c79e6623082a27058dda06c48c320d887e010de6637b8f9a787863a0109c1521fc69279948375029e651b0ddce142cdd21929f29137c63277343c322e88d621f9f01078df0206cc80e7ca4043799854e001825e01086b63ea8f8e06c9d7218b84de9a39f026ad924a7c78d32af541b30109e66097854e1ad8faa3c381e20019a4a6db81b20a982ae6ad9f125029f1e2368c92773857e7ad41b3799825e15386b63ea90c22e080061b581b27c083c237a8dda0aa9f1e7ca9ab623586c10f0db6e7c482d6262859e62188ce7c741e307b85f9010c00646985fa055808a49740072a48006328804279981564cc8dd207881ef0a79ced078d3567ca405b5c0800e553404318b800701480423509e660018c1d010c0522a49f120978f1a6ad804214291867c0a18601688d247692fa3079f1e30d8c723349dce7ad87a214f40433c69ab6014897a097854e79988c230783a600180427c092265029f1d010ca9212f81ee078872601083c280647271078d32a09a00e8b5832a81d43c30f09009010c7aa12fa84664f88361c98041230cf1a2a499ca17ea1863a79156953809a37b841eabf8c0a2304f1b0148f1a0508c1d3c6c07e2a48efa46d4d4301484be41093061398f1a3509f1e9c88c0a3079fb62b8a08e0cf82ee3864d430148f1a79981f217e90422a48d0237b8d4270586469e09dcd350c0b2063825a30791763504f1b79981f22a4a54e3c68dee9d29dce1908eda7bb4f1b374ab024fa41b71578576773ab027c740070e98a927c4897a09781b607c92de6db854e0509ab65029f1e23680023c28f123c68fae001800e1ad540b37485864fadf2a3c1c64a77341b70e98a9225e825e4968f061429f028619ab6153922606d4b331949eed22dc00e4ea93ae86290a6401a24648645e3551800e5be45171608b3222d4507616a0e261341b74fa925a7bfa1ba7c7808a141854e79885167c385e206d829e0ac9c124169ab20169af29cc9c69178e1ba4fa9f1e79885ee3cd9e19145d3ea86e9f1e79885ee7868f364fa82ba73a41b7022851630e85e206d53bf50387e2507531794692011d0d3161d053333e68ded15cc5725024af32938af2964494f8f79d310d5c346253835524ec07605e8939414c3e616587bd072c596414406301881c9467c4a601484ad43ac05643a45f342c85f1422cb2693e43c30e283c20f293320e0908a692838e127a5aa463d87e0cc517f38f800e5755157472917d18ac62a6b19f362359f3d18ac62a6b088da7ce462b2348629390c5964c045db17693bd173c5ce4638e41173d19e45544bb17384ba1744c4778f8c467ad54336da9b4e798542f6c1abca727542b73b9c9e1819b0533cccf237b54271ce8b7a1f24fc31779f8a3f048b72cb8aae22d50d33b4aa7106bc1ae4348c0a7eda76d3a1cb62862a0ea42390964298ba240f90824018e86208972a205542325b8049506c7e20ef540b6a8a74668e53fb20b85ad4bccb661f34f0705092f114ac0aa3c185291fbc00e1fb952e95c96011fbce261fb8b8e4fc5363514802e53d526b32f86ca00b9361)) (q (packedGroup 6 0x374887506dc0a63708dba0288dd23768eda06d9e6209d9d921599a7e78f884a727427736e8dc206d9e566f8a77e00986667e29de906dc1b615d856209d869a0d5837334384490d5dbca76d99fd09dc562231827676d9bc909dc56209d8fba2319ce67ab8e3677141b7704864e7ba40a73708dba0288dda3b680a69d2825206c81b65329a4644382de3ef83710b7c2de76441b706c8252314910d06cc0b241796ba17e40a706d8fba23194ca76d8cc5028cb1e01c80a213683560299be267f856a1359bca06c84de12a81d9137d3ca0038c9906ce42a3d740a701c80a213680060d5862e06c84de6ae9e6a029856a09b8f2a4f293ce4f4864e142e1269f144df001807202884da0d58c8e18b81b20558d3e1378dee286850a9d088ee3e1897a41f86561689e6222e8cca2408a99137c35637a88c6137850b1959a7d137cd3e06080a61379a7623b8f2a4f293ce2ff865619f9ecd137c56a2819e3e9f4983239c8fc10d5c35675044db13680a201c8b1e1379bca764865677484df3189345136c0a22c784d619e864679a44d7706864a6f843576ea865675d41ff9b89e621549d6d042c62e4178a05028c0a201c862e05586261718a06ac08a1902acbce92040a32c7862e0288252a5488ae85f9215028c156133a482001807218b81b2028862607f85de34e80aa37ba85e20c8db604240ab18981561778d3a133a482001807218b81b202885c607f83560e980aa20c810b1bd84d625ea21502acd3a30e862e00189fa36d8a7aa17a49a20c86f61368f8641f80aa3358dad02adaba7c89f0602a8109028c3560e9862618b81b20558072001850a17184de02845c7417a85236d85dd028c50a7748d3e7499d9269491ae23b8f863e4907e3c485c63ca93ce00080a2298824e77189fa37a897236b45c71a88d2671d450b370a74a4178efe7649d2669480a23768f2a0dcc286771435705580720d58b1e0dc84df9e6a8be133a4810dcddd2764865276fa00a71d435718b807217181b200181fe3238b1e0d59e6a69f904e1d587ba78f435719283568029cf10d5c6427bc41ff750864a75d8eda1909d6107bcd2e3bd939501ccb1e18b81b2055818201c800607b84de37b850a0dca42a1778c4a3168d3aa2e85d607f801a0218e4d07fc54e07f897a0d5853613587aa12b9c610d5c6f61ed86e6406874e4038355175c3e20238c41168dd4279887d269f450b41793f9137cdea055862e06c907a06080720dc85de34e8c5a3bda48234c81ee1538006175897a13785361b9836a168858e1bf88ee1429d41137c37215380061bd84de1359d75175c372885a5da231852907bc62e06c907a01c81ee34c8ef605581820dc85de34ea482153800637a85d61bd84de7c59d76327800e135939a79e95d9175e92617744df0018d3e055818215386f613784d625ea21697688c622d8f41137dd4275a86563279baa417882e2849a3e12b8b1622d44d7323a73e13641ef01c862e06c8372055818200181ee37b437309484aa6e38f2273c41ef1778c4a34e8d66a49a4821bda8ba1ea873612b9cf27279c6270e9cea135a75e98741b34a2815501cc07218b815606081b237085de81baac628e8b3a22b8fc237a85ae16d8776a5f41b30558182944a5d901cc15618b817a370a06e01c9a4e70da9c637a85ad01cc1b2055a8ce31284ce370862e090a4821528372023807616b84de370854e00181ee01c828614ac8b6343437334e8dc241e862e15380064398c4210a897a5f389d629e837237ba91a50585a20f081ee01c88ee142dd261929d75137cdea0f0df16771864a797407301c9d4107bdaba69481d71929a7d06cd1a605540070019ced015cdc2094400706c9e6601581d600181ee1a48d0d07bc6924ee41b300181ed015c3c20159f2a0018dd279981b27c743c300184aa0f081d600184de22f8d0e443800e4ea850a4e78a4e2df814e9a793a1142c0567ca8dda7c444df00184ad0f0c4de0f081d600184ae12a8d0e003850a799800606cc57606c9ab5142c1d600193aa0e988ba25e910e0539ab648980027c08f0a2158f8a4e9924a7d89d7242484e67ee938a38ba371137c0561379f290f0c0567ca83c2137cdd27c743c307580567ca800647384ae3769f127ad88da0f99ab507bc44e12a41d70159f2a37681d5078c08a07d91ca05541d77999f120a19ab673b800606cc84a7ad405b00395d9015de663c181b26ad9e66015826e7059cee001805a2cc40570159eb5016ceb238785f9015de66016805615f8f05015c05600181b74f2800e4e141b379981b218f9e1d06cc1b606c9dcd06dc05a01f9e6600199ca16080ba075a84e2df865670580460e0993906cde66190867a7bb899a7054057015854e06c9ab606d9e6506cc05a06c8da2001817a15380b201f815a4178a7697641b30168006153807ea4780b20568b7e6729e6617e80460e0993a77385621429f1d016c05a799410702391a9016c62e0158f061949eee3ac9ced015dc161959e65010d1da) (packedGroup 6 0x738d8a365868a0168b6a1f68dde16b835681b85de7fa8fb684ba9a60f482be36e84ca134800e2059e7a4008b6e8b095ed134ce3e19044cb7c59d9a70343d316e8d9635c8fd23468aae39984162f78c0e46286ba1f18fe63f78fda85b8ff64498c26205a5ce62f4357331a68e4ce41cf42c8dde331933a32b85ad020c08203e80ca66c9e560f49ef20738ee62c986561929c063b79dbd073cbd63ab849aa33863e783408307380fa00c8b3e2d0839a03287aa0f48ee60d58eae13284be131907a7a58082377a6d90f4c05a36c8dda3728dd20139ee64d19eea01488ce8079ee10d5c7aa3b98eae3bd9eea02084f615f8cfe346408301693463799ee623388da7b89aa61c2808292185f24a441cf03e80ca7a9417316d83d24f141631f79ea503ec39e201865e03e81721e7887d03ec0a61978e72201839e03e81ce53f8a061e881623698fc24ce829a0ac8495073c0fa073a85e339a9224d141cf03e80a617d803239c88060e78a1a02e9eb2073877236a835648340fb19785f600c84d239c88061b48dbe03e88b3a17909a3398caa31b40fb7ba99c6029839e0169c7e22c9ab22be80fa1e887e24d848b30fa9a011b4d4fe1c68ae9197c5f6016803213488060e7885a0b6a4820b782723768dd20018b1e7989f0e014a01e7bf865e261902a1908b6e97190f917dc05a13488060e78d0234580a605c82da92082de09c8dda40a85f62c74173134839e201879e524817239ca9ca92486d20d588b222f84f63118d1a09c48bf134839e201879e524817239ca9ca92486d20d588b296988aa3449062af048b31398fd205548af201839e1e784e616d887f52490a121dc7e28b380a61a2879e05c8d1919fe37a7f8a1e900cc67e003803256d467f00c86d9199c352570457b029926a15e460b13e862d17dc052807905900cc3be2fa802e0168032567921aa2d866642490a61a888060b7a10a3cc88762ee8e960b68eba2fd8e122b895ad013cdca013403300b959e182880617d9582398867e56a924266b823a513a06e2bd803119fd59e2fa805a883a71d182c00e17d805a35d95aa295805a2daa66a4299006423903e00385f621f867e56992922a4805242c928a182467f223962687b865619f881121fc88e4218a92569962687b867e19b9e0d17dcbea0168da237095aa295888e9c7908e424903e842a1eea0a95a62e892922a480523af91d617d46670039582199921921de5b22c1944d0d5d0da0058fc1016c35600395de0168b624d295a1214e2ea9f1484b1ac80a520de54a85e435701695ba0d591ee20d980a8f88256423a18a625483701695ba0d591ee1d5984a1ff98961d8835647b95ba016996a61246671a88e69016c05a62442df920827201340a720d800e4c780a6511955a9f190a6401a24654f40a74c788360038b6255680a619987a20b7a47a3848e225548b7a0cfabde1d193c64b38359199c836003955a199931e2d8935e0b740a720d800e556931e54d8e260298b8e19940a720d800e2879536212950a5568e260b6931e2fa880692082723688dc2029954e5bb8af2552484b20d800ea90955920dc8364c7954232f960e21282de1ff970e1d8c762433484f51eab39212d54232f960e104a1fe4c7483732f960e550931e0e992ee42d82164f248337979a7e2349e59203c8d66da47eb3d682a217e47d369f8ba66ac478301d807e18b46db1b695cd1cdc1fe764856e74946ff3828dfa1d3436b9b983691b0e06e17e467359780ae606466754e800e5b4463718b863617e44df1818dea798862e2a5a01e79684de19c800e19995d119cc4de1818dea798862e2a5a01e7969886199c8d669f82be50a44df18b897a26384de9968205190d5be00b8b6d18dc2d64778cf1189c38a81045e35068aa9175c3820ca8401171c46e8d941771468175168c4aa50b4527129942d137c9921819e59136c9760d842070819f11135c60600142070819b650e8db6a1819e610dcce6200c4357624802e56e4353003802e62b431f4ce89ce05542fb98084c23838e290b7d6de003953d09dc7761e0873d06cc8b22d180ce33f419f13380c6a2fa48205bc54a312a8cd032c526003802e0be8d59013cdb2032a8ce0288dba37080a61538dd23768eda032884e013816e067a28645b419f191864e76f416f028857e6fc864e7a9404f0019e627979e566d0898e0139be23ee86727649db669f88da05b800e0dc404f0018c766d09e5e20b81b27649a7e314804e4ff40cb3b68dc202885fa02280ca06791360b740cb0328eda09d863a18d916d09ddbda1939e0d032c0a217e808a370913606c80ca06dda5218c9a61032cdc217e8efe0328dd2028808a44d80a606c85b205eaac20948eda3b48dda458808a12f84ee139a05e14d8aae42e81b61e983a209d84ae2c5427709d8b763ef9dca7719dbe23693bd09dc9e64e9a5960d4831d06dc6e21ed89de41b40a737080a606da74a06c82760d585762e943570d5855e3749dc90d5cdd26ac42777649a7e))) (q (q (packedGroup 6 0x17930e56c84d205840a313894124078e6257286da30180a2394805e53d8b728a983be44c93768ad8e120d08535028c4e240785321b695ca504849e53d92ae14d80a234c8d1e02987ba14f94121f083bd028c49e1b68e628a991322a580a204d8ec1028c49e1b68e628a991328a08e162a585a205280a61eea79202887c214145a32dd8aa62a5908a24d893e81fa15a2cf8d1a3428ee608b846a28aa05e0128aca4ae453313895ca40794122a58d2a14c886a62d8e5212794f60dba21a1b645332dd886224d892e04781362cf8e520a98d09138ce162a5802e14c8666138849e573936200b9586032a52644ca28216895bd14cc532127802e2d88e162a580caaaa95f6566946616895ee8a0a12a48b45a32939ee514cc0ca73744e39808a42394805e00b9586398959e14c85361ed86e2138453356795ce3a8a012384834210344d31ee8bf2468405f539a41a39480e61b1a24e01787b111fcdee47285f9107cd16029435b16188b10bbc4c212f8355006e9620068512a70871a73e82ee0c2435742a85ae02943330cb8c0a1ce90ee80540d73e68155013c04e2f28bbe0cc80d6461835608381550d5c33203591862768d8617493390ccd07a27683a9035c04e2f58bd22f28bbe0358d8636c820e35b42930e28291035c0d63638cc21748155035c04e174835602389c2276817e055925a0358dd28178eda0cc835a03284d10d6c79e3a49491035c04e17483562768156496817e270808e35e8bd637b841e3b9859e1618d228068c6e38e918a87292ba0d6804a2c88b2a82580d50d5cd7a0138bd617e933a26f8dde372809a3b9853211f85b20d585a21498fc6031818a0b8875e92ca17d0d5c05200c842a10b848281da00e0d5447f2f2863600c847e1eb46371688142149453349689be0138bbe1cb8e4215f871a1cca11e4189c4a176a192806404f1f187ea0138cb23728dde0ea881649686363468ece42c90f214c879e21f453343c85321608e7621f453343c85b214c887f032987d21bda7e698863e6ae48171f1804e1c9d0b296946371c1a04d176dc4a81f404f1f188161c1804e26e89a62f68dda17e8ece3b19239013c816496870602684be1fa87c6013805218d85fa1298fc6050818e1c9a01a30285d9013c7c601384aa50a404f1fa804e1078031205c7c618b47eb1f191861fa89be18b47eb46187c61fa862e3dba04d1fad1861f1933a42c8ee91f1c9d627687521f19fb61fa9186205485b130a94a3a49c7d1fac9da27087ea3308ca64cc8155205d18205547eb276875227087ea41e88591f1c7c64618cc212f8752205885b3488d19205c75227689c21faceca37b47c7276808e26047532768e8a44a87072a9812a806465f73d9c621c19c3917dc14601645f3139879e1d445bb41684f324d8059134cdee3b6918d12ed5aa003985112dce720e7a3d5105c14e01643bb6608031069ca565d7410b02781a5028c146052a79202987ba8fc407346e80a500cc03201680fa01c80a60288b6a345810a0ecc67e504410b028800e0168b6a03e810a56680caaaa410b028800e01c80a60168d162da80321f7a37a445911a85b900674ca8b6a84810a57b89a24eb410b01680a22da935e00c40a301c80a603e805a1b68d5a0288bea34596c229b8a562988d0e19992e219040a303e8d5a01c80a60168b6a345a37a4458f52028895e4d840a300c86da5728c063a8805a2da80fa35680720298d168de91068428ebe35c83ba62d8e628ee8e120ec83862b88b7aaf78bbe302a01e028849e7448492042a9e50ecc0fa35686da01c80a600c805a2168d168ec8e2624295c901cc0fa00c805a01c885a2da83b21b68d5a398a3b28ad8c0657243b301c885a03e805a2da803200381ce97187ce56641cf00396026859411067e5c6003959a4bc946505bd9f26e488d66e6408321b931101cc1ce020816e01c9bf211e90667278eda18f8e7a0679c8905cdbf211e9cbd01cc16e02081ce13c80fa08483560848eda3b38f5a105807212e90b20ec80a101cc4e601c8dde16d8522a2e81720fa84b633d4417a7992962ef8bca139841601c435712b835505bc08207384d205b44f713985b505bc1ce02080fa6fc823678f8eda7ae863e1929df605b9da913cc4866fc84d33b69e3e1959eb9073c082073847612183573c99065073c0fa01681ce15f858a1638356132870a4ce84ba3558d9617780168f444cb37990590d5d3462c780a218b8dee30e82a20ae8a929269335073c05a2da803203e83d207383564d18b1e05580a218b811a35a823666b928a16b92923408dea13284d2003867e79e95890f4c4be13984f213d871a1cc859a16f906e0f490b277a9e221929d850f4cdee0ec8cc61fa91aa17e43b33da91a617343570168b6a02087da03e8032073907a2c78156028862e16e81824a292923b88ab210a83b23038d7e36a86ba1f18fe23f790823fd83563988e8e340a7fa16b43572058d59073c1ce36583d21318356377a6850f4c03202087aa) (packedGroup 6 0xe3840266a9c7e1e4809239647130b389b60df44db18b9fea4ce42c30b0963e0df435b1369b350a6c29a0a782b202987121df875e2be412b1c4829a0ac80a61df8afa010829e331877e1c4829a0ac80a62be91da07c804232a872e41e82ba339835a374873604a8b421c88dd51cdc29a0ac80a61df8afa1c4829e1cb8dd241e835a01091da00182ba2449a9a7ab87367ae412b47681de022812a216477f1c4808a029829a0ac872e41e82baa70877e16ea036330871a41b8ded1dfc7120a6829e1d7c0423748f591cdcd3e1cd875219b9c091d4cc8a26190166bc47377848a726f6472304a8caa908a0a6244a1923588d791c4c0a60a682b21c8829e1cb8a0628687123748ce6151983200182ba9f4877e1cd99fe1939aa51cdc56a75a9baa65b9d768298a7275947230a6829e02982b21cb8a0628687123748ce615180060ae99967979a7e6f89e6a29c9e5aab5a0a624487211cbc9763778a191c4da9a755856a78f429b0299c9e0a6897637786350a6dc9e029871268682b60a68dee73a85629e09c750a6c71268680a63749cf20a680429e39c410a6c29a4a99b8d1c4dc9e02980da15d855e73a9c763398dea80f82d11b5c38612146a731a81551a4deb278f856276a46872359e5907fc1fe1cd9dc91a0ca060294637718856e73a45d37399ce22339ce914cdeaa7ab88ce7ac452b7979e622339e59132cdde13245076ae9f062359f21138da5277088d677244d32a58059121d00e45644771ee84e61ed44438038059108c89e01643d34698fc2172a8cd0edc7ba72f43af0138d950dfc52a47f837e27983ae00393aa48687e687193ad0ebd0220dfc8b63de434f1479d910b8d67e003952104ec13a573924e62f86da3708a865a2834e0dc897a0168a620b8837e0b692023199f161959e5d0dfd68a0eb9b2a0df8b7a1e8833e80780fe4f18aca49b437f6ca8b7a0cf93e203f8bb60a9a9a50b8d8be0168a6225e9bd64949ef904ec6da573985e106968a0b898a662f8b622fb813a0618be201642e35a295ce30098be2d882e10d3d8a62a498be493985e04e8dc2898805a4a491a601385be01a4187836985d019c41211392ee86290928358bee061805a295834e2a492920139efa11081a2a2a89ea7c390b234580650d3e18a424a10a835908e3f683a61d58bee2d8984e110a1468f1a23e3a8a5c61d881a23848d7220a85361f6834e47ca2b9061c13a2df8146613818697185350dccdc293c889e2f091b24bb42e3a3e908e42481cf40f8a4e08aa60e67e976a28041c30cf80fd04eca9604e81c247495ce86292ee4249096051810a7ee908210395c68dc88422e18935070c13a4bb81c22b58b7e051810a62e8b627438536b0180fd070c97a4bb8b7e051818620e85360429d0e2c2418703f82f20cfabf62c2413b545968a86290927ee813a51da25e5a08f66599413b5a292120428d06028e3ca599406b7849e1623488ce6989e1a4778dde055405f00c806a017959e00b9859017c06a3568a4201780a2572813a0618536398871262d80e699e94f61b698222dca2b5061c14a34c95ca3568a421f686c605894f60618fce464851a0f485ad061ca421b1a5b6210841a3f79fba2b081c23e7ab3e1b6413b01a805e3568a4249a813a1b187ba3d79da904ec5361ec86be76a837e7a440a3017806a35687da04e81860288535061d26a3568a421b193624648fd685b802e86295cd04ee5b601a8a420178b6204e85361b1818614e930a1398f9e328a045061e5b6210814a00b8a960b8804e76895be66082ca2f98666068a8fa2938a0e424416396d814a34c8a9625485b216d82e2013894211d855904ecd5a028e3b21b6406b01787da003806a50491be56080a214d813a1ed87b212782e2058413b539819d028c00e46f94121b1944a2d9800eaaa959901ac05e028818604e800e1278386539a38a2df81461b1806a74490c60cf872e124901e47a91e2029aaae68c8a4e5b0413b4c2853a3b681ce34ca5b63e7813a81141cf02987ba1db41871f68a96061814a0b8849e76882ca4a281ce0d0c5be1a49de9073c00e56c944e1a48371061c00e02986a6061834247186c6073434306180a61a9800e2048ff24008fa23f6a16e2d885be147837241286821a18c2208489fe66091ea1b19459061c0a61a9800e40786c61478812518948a3fc40a301787da14d80a2061915e0ef41870b68b620ed87ce06142e3468804e96d418720e800e2a5944e0d0849e8e28146039a4ce4688d3296da83e025911e0b88751028c83a1f680a2061834296d868a108a38a03992da968442300383b6513434300380a61ec869a53981cf0dc944d061cb9202841634c38a961b5920a052a62296d868a0778236121a046061819d028c1ce0ef405f13880a2003901e017849e5188b725048e6256c83421f7816258084227db87b61ee910a0bc8e1234c814a57ea63e4ad85a10d0c00e2dc941239895b21f796021089f6e44282f2384886657e405f003901e5048e52)) (q (packedGroup 6 0x2acdc202a90e10bdc2f6573417f58080fa573830e1a8817d0c3c0fa5738ad60c3825e12a80328b7900285b9f6293995fe04295ed0c3d5ce03e817f0df849e95c924503ec0fa129805e12b40fb129839e12b960256d94665738ad603e88061f8817e0d083724ec830e20f9e5648b8be643ea67a57b434317983410dccdba201839e4c2a05e3468dca524a4661cc8b1d05fca961f88806a62a42a3aa8eae13382da0a782a63d1834211f861e05f895614e85a290842f700395b658085ea0dfa5724bb959a0dc924e26b822a00395b6481a8ea0958aee42395ee7d88d964a482f657f4373003960256d837217b805a084a8ea09589ae423929274c95ed17bcdc2a69896e25a85de3d645eb00396021f99c7a8d2924e519a6a63fc908ea8da8b60299dde01645db0d983a64bb90be0df457315c863e7b69ede2e29ed115cddfa77f8b8a780456768b9ba272d450f2df8059137c5961ee449b1629c9511fc4fe36481550e8dde66f7866e793429b16d857202941e3543800e59541b7035800e5104193920805d01cc5aa01c418b22e917e292816505fc62a13c417b0139d45058de8a2359e7d04ac63a18f9a05041de722359e8101adc9e686857673a4053014806a041808e276870a2218aa62ddabc24ba92d6082925e05f817a062927e2cf88a223d83a24988aca2b3812a1c8819286e857e26584a609c816234241934f1874e1dc8549062c05201a8106276abc21c288862dd92ca0a6417b3798069059d8ae00395f1041c10601a84ca0168a96059410701a8106059cdde16e410701a9392014406b062806a01488aa05e89e20d18166016406b041806a01489c2af0418b01a86960df417b01488aa022806a3cd91aa3314167014810601a8a8aaf0410701a837e01488c6041abc246a81e229d90d5041c05201a837e231817a01681064af90fd041c06a041837e01488c605e82864af9121041c37e23180520418831035d36251d40c30019e5e43f85ee6929e1501ac0c201380520a6a5b601a40c3059805203080d637b8d320a640d701480d60308166014808a062a422461925a2dd8d324b28dee2cf900a2dd92ca2cf91a2497820a129817e3b68499062c5ba96d91d9059ca922a580c3014806a023a01e1a9406b01680520a6800601a8a9216e883237486020598006180805a06d88d27c590fe161864a771406b01680520a680060308dea374883218085ee01a818a06481b77c19d66161864a770419301488d269290fd062c602059da3e161867a0a79a19030c05216e82a20ae8dda4cd405301480c20018192059818a01681b686184de37a880e6d841b7062805a05980c20018192081883223486066d8418b030856601482ca46985f9059c0520598a9605980c218b918601482ca34c847d059c0c218b804e80740c3030933a05985daa0185da01680c214394320d1818a23581b5176c166159ca96014450f3788165138cd1e01641b767b85ea698418b6d885ea784416737780c24ce8cb606d85ba908a01e2dd83a2461925a24f8b3e402901201482ca4228166844854e0b58d9e35281d606284a67688e6d062c18a11a82590e8cbba353926506dc04e16e40c306d805237980c106dc05249d8de20b240530df850e17e81b60df8afe3148a7a20b805106dc5da18b85fa001837e1388afe3148dea01483a220b8a7e18c405301480061388c5237a81b615983a118cc05a8078346235827a6d845db0df850f3798c51138cc520648de600143ef2a28059075c00206d81d62a58a920a685ae80782ba0fb41d707583550fbc05a080da1a73a88d673841d706d800207589c22a2805a080834769f8686798420307581b600089c22a2805a1388dda1928505075c1b60008dda08081d67649dd218f9d85075c3ee18c864a78841b70008de6376862e06d837e2bf8052075834679a9c9e19d806e795434709e864a6dc41d769f864a6ae41b70978a922a5a01e01684e214181d61929e624c99e59064da7e18199ed014da52764827a6c9400316e81b61c883aa0b582ca014800211f8dca32c80c24cea01e461925a42285da16c87aa7688ce1030c2ca49d847d000c1b61c882ca000850e37b400316e81b61c8805202985ae807a4222dd882681fa66e22e84e614d809a330870616c82ca0b583aa0978dcaa3d8fd221b80c20d1818a064822e12983a61e980023468f122f68fae2b286621ad8cee00387ee3899599198dd920fbddea1989e690d1e03a096847a36a8e0a4de40c30f59fce0d182e68474053029804e2558d9617e82ca0638ca201482d616c80c244f84a64cf917686b40c30138ca20148706365a67a4a3825a03084a60fb90d11c8c5ba1c8804e07c47230a685ae6928cc60a685ae0a79a4a7279c7618c9c8906dc5ba0df88c6314808e05e835612f81b6807a42299b8b76ab0a03906dc5ba31488c605e90ae001897a013860e06d87227989d927978d4677a47230a19dc618c9e1506dc1b669f443b1cc843919eda526ae867a67f4093) (packedGroup 6 0x28809e4fc805e0df821e03280322df841a003810a1908c0206e80ee0538d3207392fe0ef41cf3d58f6240f903a29440ef02793f2017837e00386ca032841a042864206e80a227e821e00c8b7e00080ee62d8aa6a529bca8859b2503bce6203b410b003932a3988032042800262d80ef1e283bd027c0a230580ca003841208a821a0df809e0de88021188f763e0908203b8e621ba80a605081ce016888e2da8b1a0ed8a9e14d98b640287aa0e2978601484e5073c0a60508b7e34c92ca25081d503bc0ee028409f086837e10480a2032800e4a894122fb90ce4239092073980e00080ea051809e01498163fe9041086c0a208a844e27e825e12a82520bd94120869c7a1949b850bdc0a210480ca003880283f9c7a3dc9fba1ba8b965db80a601682f662840a303280a20168b7e003835229f889e85499824389dde2ed8bc2029a94a0d7841a147845601786420dfaae606e9b25115c41a00396862d890ce0439096000853642091fa8f38b9e488441b0038d5a078435f0329dde02990e225b8bc2660821236d8b7e003844e10486ea4a89412aa0835e8f58e663d1917695d435300381660d4981288082e1028cb6a22e8032032800e0289686504841220086ea8f880a63dc8f768358fde42083b614d80021069282014843f050837d106c002139923e0ef43b78328001028c8ba00c800e02881e20d0837e10297f10d0c00e03a40a32fb88ba00c80ca309908e42590a609590823cca3e250180a60438536028805203681420df8a6eade40a300087aa00384e604483260cf92f638480a10c9c002488ab92767410f4328001032c10e00b800e4d8803201780020c999ea0ef80ca62d841a3fa8f66190432700b800e4d88d5a0db800212b8e624ab83be032853610693763a8a22a3d283b61398e1248d410f0c984a20df800e04382160d094be42d86710d0c3260df810e0858412000800e398837a200a3e21baaa823dc8f7602994f683590828708b728aa9f864a0a83a1da853603684e6340851a0d5410f0df800200381e24fc94769848cce3848d060168ada2dd810e2e643270008c0600392ee03592ae07893f22d9836e86d8536398a0ba98482f242390963848fca420a1b2a0ea0a234080da014830a1ae81778b2876605d80a50c3c0a6a528eed0bdc97a003814e2df82f62c28bfa2d592b25f087aa0c38ac62af82f22109fc631798f10c3ce2200042f7003a63e0cf97c27dd83bd037c53620e844e0008bea862a5c64328e2642490968359082466959e5fc843e38c838e0bc985608880a65f8a46e016aa82037822a12e426309882cb0b2837d09fda12558827e6bf42c769b88ce2369a6908cde3678b88d269c410724d805a08c82c60419a890b1c8ce2369a8508cc93608c80590a3db6275985fe79641630589a91074c46607442337a09a8e2349e75074c46a11b8d09061cb363bc417f2d3989903ed5be29a95c903ac05a0009766423825640f80ea00092ee05f83a6570a3e203e417f08a9626ab7a5165fc806656740fb4b984b903ac2c603a8a86000805a5d9908e0958dc203ea9a69c9a11608482320a78b3a45e83aa1f68ee63f08d1a0e4933903ecdc203a8002016976642382561138bce03e8212480917903ecdc281b8f5903aca86000805a5d99096420908e0958dc20b192ee03a95be8a795c62a98b7a03e8bb605f9586a05a06e2898f5905fd2ee2de844e01690ca0de880250193b211780a64f8833e4a182129268fc503ee9a6084a51656740eb94492920a98051000c00200398be1b68bee491841205f80fa1f6800200380ea5f186da491841262f90ce743908e62e82567d78456116981e0d7822a39ca8da49340fb000800e03a82da5f186da491841262f8ad697c90ce74394fa42398ba095903e2a99f5e6078e72a62838e46c8da2a36888a493a1f604298a503ac00200386da49198be03a84a653e90b6085936503ac00200382f66078e720a386da49198be2b5929a61790ce423825603e8186945837e493821207480e90bdc00200386da491841287f98bd0a3c00200386da491841262f8bee05fc05a2d78c264238256a67800200398be2fb805a2d78c2642382561b6924604e837e03ec00e85e985d000d5ce000959a0bd9246017837e58080fa57b95b61f79e8d03ec2f6491803258080fa5198b66000959a573805e0dfa1524938a5e30b90a64019c2103ec0fa0bd924600c9602000805e0df959a573838656d8b621f787ce4ec9fc2029aa361ac90027f9a16e3849f62a2c95fe2b695ed000c0020bd924502ac0aa00c400303e8ad605f854e0e78032aeaa4a62018d323728dda51f842a1259cbe17e8b1e24e857e000417f03e95ce43e9c9d03ec0fa57382f649180322df9602127837e05f959a02a924e297a75242390a640f8f320c38da239186a20c9a5d6285828e03695ee22281a22a29196a05430f03e82f64919602127837e05f959a57380322b580aa4938a5e9d490a640188060e3a48256d82daadb8875)))) (q (q (q (packedGroup 6 0x3848fca420a1b20c2a37a1ae8d0205d44d70efa57204244d300395ae134a12a0ef44d31d5887d133d06673744b7053836512bc05203680e112ac42228d44a312780ad097c25e72b415b0978159092c25e092424f097824d127c25e12a437f09784ad0b5c2d60df42cf0b3837d0b4c2d20df43130c4837d0c1c3060df413704d837d11fc4d20df414b052837d047c11e0df446717d837d07cc1f20df44632a4837d115ca860df42a30a8837d0abc2ae0df42bb0ae837d0a7c29e0df42ab0aa837d0afc2be0df42b70ad837d04cc1320df411b046837d08dc2360df423b08e837d08bc22e0df41df077837d07ac1ea0df42b30ac837d045c1160df444b127837d04bc12e0df42a70a9837d107c7da4c542071609939030c0c2081435b0d6942d106d3b618444132f99401102ccaa238415b22e81590edc8ba220437b22e8879016c93e016436724b80590d7c932016435329f80590d0c90e016432721580590c6c85e01643132a380590c1ca82016413704d80590bfc8fa01642f723d80590b7c8f2016429334c8059052c14a016425334a8059091c906016421b24a8059085c91a01641cf2498059071c92201641bb2458059047c11e0164127049805904fc13e01641af2dd8059064c8a6016414f2288059051c83a31b414352f800e512413b613800e5694113533800e513410f24797f1042d21e59940eb18892c1039c54ea5240e39f18b66226409f1539cbe165806715f805f16681d5015c00e015810a59980020038056042805e58ea5c65a1405f003810a015968603981b62fb805e00080e248880661e780a63d3805a44b809e599800e04280565a181b682e9092835908e2d984a63048ea203aa57d019c002003810a015968603981b682e9092835908e3f684a601982e2599919a8f2a1023a88e120bc874637086ba73cab3a19a87d503ae3be65681c5038c00e04280565a180e606d8ab634180e1039c10a00380565999686039922288f8001039c05e0e387a2000810a4fd8b7a2a983a6015800e5a1875639c9d4a59987da1d84057042805e003810e044838e03a932a39c80e62de805604e87a2866833e4fd83961008e1a0a9896ea69413b00380ea5f0810e01781120e380ea39c80e6a36805a000810a38983be4b482f2088841e242405700380ea01781120398002043838e39ca8da2de8aa64ca810a0df84aa04e82160b69b8e015a88e28882462999ce5039c00e03a841262d80e689f97c1039c0e6000813b0df80ea044805e0efa17a3dc8fde835810a17887a220d884e84040e700380ea62d8142017841203997c24278139039c10e0398b2e2f0a115039c0ea042800e044805e17883be1e898b60438dc22a1813a38880e644e93da08481a21ae8a3e3f19141050c05e00380ea39c81120e3810e2da8b56016a8da62d40eb0038002050805a2d780ea05182f24f7abf6615414703a8112017838e05181420168002043810a00383420df84aa10283fe6158b22910a17e31540eb050805a2d78b4a0bc81460178112042800e89a80ea12a41472fb81420168b5e30990964208002044805e1e887a60298d163a08e2614d4143043805e044838e2df8e728f58bc2438411300392ee0df811243382fe423825685e94cd044d2ee0df8216042800e53d83660c1a4465f08f723dda0d63f7a1b28cc80a600092820ef85e2139923d043c06604387fe12e410f0198166000805e1d5a3421d884b900cc4b600c410b00b805e01980aa05940cb1e5879a1e886ed019c0660df821e27e8146019805e03282da0b740cb017800e290800200c802e0e780660ef82de2f18bd692984ae2df87a2903875a23a82f241598b5019c00e0008066032968608a83be17880e73a8805e1d592ee94583a63dca0d63f7a10a2fd8c31032c3be003932a00c800203298b62d5934eaa994f61b18535032c05e000880600c839e39c800e2a980e62dda0664d8a40e032805217985be052a7962419e1a7619dea15880a5032c05e4ab85364c283723468191028c31a4d14067017800227e800e00b80662d890ce42390928359fba02884a6035a25e488919a5998ea295fa3c6727995a35c84d68d381ae02740a3003800200b8e7259983a643390928428b6200b875688f93de961876248882f214d87da2a98b7a7ec406708a8412017800e0008066aa090ce2938b02423976a8d3409f00386422e6405f028805e00b809e032810a029814e05080520039212106810e14d87aa13981127dc97860c981de06e40a3017802e02780ca04280a60538142014800e4848bee10680a22918a962a48c2a2e69092252903604385361ea84e616d92565e1935a4e3818206ec02a0a4414f003805e00b80a227e844a051c4aa0949b8d042c05e00b80a227e800e042837e11284aa094869e6e1410b027841a003805e00b92122fb80ca2d8810e30985364259082501a3ce8de805a3848d022df81462a58312422a07e014894242a91c234184fe1c68d1a462906e03bcfd237b405f) (packedGroup 6 0x3cc4220d4a1a503aceea05e8d95032c42285f4093113842209c8a320848bce480845d00bce72207400f00b836e003847205d810e0ef83a6000850a4aa8852389810a1948e8602a84b9003c36e05d810e003879e00b83be2d980022faaa9642590a6420a1b2401809238480ca0369c660bcab9617c40cb00b836e0e992aa042800e05d810e01488ad024e46e3a0a0b634080da01484f5003c0a600b800e0ef8f4e0ef8bea000400f0db817604383be00b83a600383ee11f835204e837e12e821e4da943a6508109003c00200b83be2d9aa96429900603284ba02482120db817604380ea0e992aaae5810a03c8da250e813a365800e27a905e37484f1003c3be2108326910800d03cce7220183d20e7abaa920837e0b682a60a7930a4c485fa3468d96377814e15684ad032c36e05d810e00b83a602a92aa042409302484ba1088dc228f40930db8176043802e0ef8b660e980ca03c84a602480520b281f2068813a2f9a8fa293909240da42a7ea8dd221084ad024c36e05d810e0e780ea201809103cc02e0e983be032836e0b4814aaa480a5032c37e0878a5e6e5409304d811e342403302e815900bc3be0448056567809200b84a2042402f0248056567800203c800e7d8909640b90822fa8176043802e01480321438a6e388a26e02980aa12e821e0698da292088ae0b6403300080f200380565678176043802e032888a2cb80fe00c84b9032c8060008e720e3a6ae2d1a4822ac8aae06180ca9d2ab92a8540ff0248a5e015959e1a88bea08796ca0688176043880603c800e7d8908e40f8e7200b805277b8a162e88da27e6a42a92084720f48eaa03fa2ba4f0861d03cc0565678176043802e0248aa62de81c2a0582da22280f2042803292084ba3688a5e6d6821e957402f02480da04b822200b959e0c1800e2a98b7a00c800212ea18a29790a63ccab850c1df624298f32024822200b959e036830612e8a5eae1430708880aa04b42230368092042822204ea4e629a90a63cc8335088c10a024849e2d882220bc80ae2d2959d088c12e39c810a024849e03682220039f624298f320c1a0e61438a6e0cdc056947959d0c1df62429900611c9d0ea9b959d088c38e2a98b7a0888c0a21c82fe2b7412f04b810d0bfcf022d1815a0bf428b2018372a624273108830628f400f56b800e615412f05d836d024c056567817604380921e8812e014827213d8272015812e5678176043809207095ae1e8838e029869a1248406a63850d09cc2720bc805604b959e05d810e02481c256b87a20e380520ef828a029869a1248406143895a04e81f211882d50a2c09209c83360ca80565678176043812e01480ea28484e614b84521214273015812e5678176043809207095ae1e880520ef80fe0fd850e1129f6204290924299fba401a5f602984e60a6848610d81f204e4093015959e05d810e11c80921e980a61a6827256b8e2e3929e6d09cc056567817604380921e9812e01480ea0a280ae04282da84c880609c8896028428b0158376567409311c80565678176043812e0a280a613495ae2de8e7202444d3015959e1a68176043838e0ef812e12483f610182f21438d164db4493015959e0ef844a7d8810aa8f90a50a2c472015959e05d810e04b83be0a2849256b84d604e84fe112810a1fc936a12e84567d882ca423821213444ff0e38406a34850d135c462015959e0ef812e0b282d6084844a7d8810a42387f2134c2561168baa7e68001124c12e015959e05d810e2dea4f60ddc44a04284721fca896000428b04b80520dd84ea11c9cfe04b805207c813a07784ee13a8056567817604380ea0a285b214b849256ba04612b88467aa44af11f84f1124cb7a1ceaa150a2c3be04b805207c813a2f98f6a07780565678176043838e03a8d0216182922989d32a34908e42595ae99f903e2de8e562c39146a85a4f6a5a828a12e873a0a78bb6224437704b805211c8056567817604383be03a85a60a6852e340848607c81ea077813a01286de38482920dd9d31121c12e014931218b8de20b241c32de81c1114c1de012433b07c82d504bc33a04e812e291843e029846603683be2d79d32425908240ba3210cec46204bc36e00384920ce847210f80a6119811604b80da0ef8176043838e1149cbe0f78d1612184ba295a3aa808903256b91128928e125f8448703a848602b8109121c23a121445304b843e0ac83e6114a92e5f944531148d9618b44930ef813a1198a6212483e67ab449304e8a62739433b0ce836f015959d0cec43e0ce817604387a278f433b003929d0c2c23a0ee423714384660fe417700083be08d8b621348176aa590ca2e390a611c8e12401833ea2088224bd884908dce6213584d205d80ea2de83860ef844a000830a10f83fa5dca1aa0ce8472a9d8a460b4822e08d80490d3d06e7bd9e6e7cc8ed619284b2775430b1d580a6124869a0d3417704487560ef836e2d98002398a7c64df80e212b90ca2e3908e42582f20368472)) (q (packedGroup 6 0x3b584b903bc15211280429088ae22ee83860cf8cc202688de06b84e61c180ee0c38b3a381805a0f987450c3c09a1c182f60bf840103bc4be0c38b46053a05e03b430f12f8d7a3b48d8a37b415313980a612181510a2dfca33a8c6d054c0429088cc202688de06b84e61c180a6054800e11f82660a2876e04c836e06180a609987f60c3851ea528eda76c9dba7638a4e195866608e9bc50a2c39e0c542671298009054c4e6029800a010a42210e8bba13987ba12f828a1294043010919e139808902fdc321ca8da9010c4be01080be04982161198342139815218690ee330809a0b987060e082fe3b48ded054c04202f84660d08266330809a0b984e61c184be12389ee258896600e838235e82fd02fc266330809a0ed8ae238484e60b984760cf8042036800e1c18842029800234580be07c84061178152259848e11889ed117cd162da80da380888a23990324448e81101cb6a395a4da39f844a4409112445825640ca16e239a18a2c4818684193f102fc0a6330809a3458b6a0b987060568f0202c80be3958e7e444911640ca16e8bba8b61ab8165010c266330809a0b984e61c184be123845e01083b611d847217590ee012819617e404311784e6026848e33082e61c184be0fb8042374845201685fa2cf819207c8e8a10181d212740430fb845e139809a1238266330870612f80fe13884d63a7860e3df804282944d71c18e8a1b08bd9117c09a33082e612f845e13583b63b280fe1388d19135c4e60cf84760fd84020e1849d134de4a0124453183a75a09842f7a708df1099c4e626e89d62748c0a09985fa314a72237ba75a3ee4267330809a0ed80a60b9870611985fa09982629d6845211280fe0bda81620284bb21f84a376f9e561579aa50e2c5fa0638261054ccc202682e60548cc202682e612f804a0e2840600e83b611da199101c3faa588405124c0a6121c37e0024477a70a96286544730268cc20b9838a2b8833e1cc8401117c1f211880e90b1e91a177423313c82c608c44539d29072ac08ded10ddaa62359ee1103c0066b99c0a102cd3e04e405701585710fcc0569ea40fb01580f9018c05601843d301585c10f3c0562e243c7015914d0efc05610343af01588c90e9c0564d0438f01591d10ddc056570437301595f90dbc056561436701595c50d6c056514433b0159515066c19a35485f9071e06e071433713b862d0c9cc4e30d883a0c9a05e37b43273128d220c99d7a4d143270c989e90cac49e739424b2968249075c54e075432780d862d0c4c37e739430786a8f1d0c0c37e98142e71438b7a0ed42c318987490a1c57e075427f0df9cbd04fc7aa09f403b04f80390a0cb3e0f1805909fc41613d427b07a860900ec126012401f00e801e9d983a9099c4660994273127846509accb64c042670c48339092ca6e05941cf053805905ec00a05e81ce37a81d5073c17a37981cd088c9be23741cf0b080c600280a60888586686817a17e942a06384ee13a824e29e835223781ce4594247379862d088c62e3798179073c27a6c1417b73981ce05e82860b5421f2ca8b3e0d9421b19782e6962420b05282d5061c056572411323781ea044417708e82d104cc05656f41130b5814a04c88dd022c00a029404341e8d1aa2b8d79002c112002808a374878d002c112022854e0028176010818637a81cf6789a120b582826874187002854e022811205d80420619c6e6bd827a37a82d5061c55e002854e022811205d804237a817b09f82d505dd04605d85561579c5d05dc1127159c6d02dc1829d9400b0028112710400b002817665580b505dc54e022804232a821a34d8c4a37aa8ce1c440b7153808a010807ea97800a32a817a02d81523578dea1c440b7022854e05780b605d417b002808a15380424779d5208581ce7269cd27319b027328c8a015870d054c32a0e083fd002c08aa9791de01f854e0108caa1028152002818605e8246073871202c8d5e063932e11d801a1198bd209281c79d68a3105ec07e05e83ce02d815d061d1de0fc847505eccaa05dccde34d400b653800a63d41530228dea022aa5e1e8807e1538042131871202c818e057821a091802d044c08a044817637a815105dc6ce022415309a82d104bcdde0c04113153a78e022dc9e18d806b72f854e05d815201a897632d808a0d6927a39082c1022c54e184812e1dd811101ac08a054817672f806a05e860e126812d05ec06a72f8152727854e17ea7921de817a00d8c62177417b6c1995e02e807e3579b8e09982060b383f205781c5022c152727854e1aa835a3ce942a0608dee022846208241530549c9d05ddcbe1c69c9e1538b52054dc761589ce904ec05636041139e69b8e9e79c9e0549a1a09b857615a813a7239c5a0449c85054e7a273a856e72fa7a29e78176054866e73c4153716998a25d815237b417717e813a6be826637982cd04ec63e73c412f437800d044cce632aa96215187ba34d8235043c47e042d3120b240ff0fb8dee0eb84f1) (packedGroup 6 0x298caa01a406f29e815a01b813603aa7720eb8d96376862e002817a6e19b9e02985826e0415b29e806e04d808e03a83ee36593ee18b85fa05e809a01fa9e6122839a097412f1a480a501bc0ea127837e04d808e01b8a7a04b83ee3658dea37693ee17e8e9a107a06e3b589f22ec8c0a0568e022bf415b127a42a17e83aa0df83862c884b2056ab522bf415b000837e12783863128c4e06c9976177801600d86f2056852214d8e260d3415b029815a03d87d104bcbd63b38e9901bc06e04d808e0fb8d9637a8dda3ad85faa6281ce21f812d04dc052060807e12f80ea1a580da2918136127837e0e181ee08181a207e8cae0098d0a1f68a7a6f882960f48f2e3ff8819081cde617e41ef06091de07b89c609a8d5632d8dce145820d07bc0ea060837e48c8a7a026849e0e183ea2ae820637685cd073c0ea29e8099060c31e48c824504dc136379942904dc0ea07e8182273836104bc4367ba40eb118812e0ea80ea051804e27a8d8e3618136372939504dc12e051804e27a8d8e073813607b90b2377933a390853107cc0b20a9822e9808049073c13604b814601389eaa2a81ce014826a10f84a614992760b3413704b8136051cd9605141ef0b2847a0b541d309984a608280a504dc12e01389ea1c9812e013a8aa04d84ae05291b504bc1f204b82b2014412f07481f207b82d2477812d07bc1f232b8051074c1f201380520ac81ee02981d21a3810507bc5d205241d714384660d7414705189e9074c2b202241cf9b4828e233a6ed04dc1360c684f1067cd7a338418f32c8ca637b408f0238de606741436e79a2a09b9cb1023c47e006809602380ff0ae8245023c01a02381cd025c01a0f8801a025808f0238245025c1d2063809600680fe06788de32e874e4f1837a2a9a43603f84c62918842115862e0689a7a0ad83561dca06a38a81422dea4e286a862601241430e981d69d4909240d81ee95c85da05041ef2e682e22f99fa9075c1860ce85da0d641d300681d20239339074c0fe055418f00581d1025c18e02581d303f801a07381de18b41cf03f819f00683e202d418f02580fe006818e27088de9e18155063c09603f8147006862d03fccb208840b718b815602380b5026c18e008c0b2093401b026801a14d802280d8cc2051a02a0759e9203fa49200383c61af819e0db41cb0738185051c54e019800214d8e267af40ef000853637682da920800e129a5c60e9409b006802233081ca02680ee9cd40ff1299cbd03bc27e118409b330801a072802209f8cc200681ca80d8582167809a12f814a04688de0ed8c0a07c8d968d68dee27b89660129daa78f86466fc82a60968eda980404712781d22f6402300680ee00889a626e89c226f8cc2026a0361c184be11883ee17e83b62da800214d8e260b68bda06580461ce804a003822636a8ea2127931a0e94047048817a127846a2bf402303b801a0008536330809a0b9a0361c184be008804638980fe0ed8c0a892833204881ee37b8ed2051a09a18981f208f856507bc01a80d80ee330809a03f83b612f8046008a24a0cc812230283260b9870672087ca3468dd2051860e07c89b23a28b5a12785c607b41470518262399a09903fc01a80d8292006a03610580ee01183260088cc202682e61c184be016819203f8d1a817a11e0858e8a11485f9011cd9603b402303b8d960068cc282a8e4a5d08df6823801a03b83260088cc202682e680d8706011a09a09888c607c404712f804607c81e643b830636a849d011c4be3a7838a134402303b801a80d809a1c184be10f8046380922a008849d051c32605189ed085ce9e0ba90ed051c96205141d7166857e07540ef03b801a80d8cc202688de105800214d82e61538e260a482160a19ebe7f38401085c3860a0849e11f40ef006a036330809a23784160008536153806603b41cf432836d03bce260fd9fce73640470068cc2026a03621080da10f8416237800201180ee0738bea814815229e8375073c186054c6a272740ef10f84160e98a6e7394047330809a006a03610588de0ed812207282e612f83861b583fe0cb90ee0118d9617e40bf1ac9e3d010c1860db8b62659a189006c152010a422330809a23784e602f801a340821607080a600080ee061836e0ce8b622eb40ef03b93f2504994a8c2a2e103bcb6286290964299082401a37a97d81e1006c4e602280be05480429088cc202688de06b84e61c184be09c81c2a5280a612791c210e83ca2ee8bbe11f801a15681ce2ce81920bd804a3f481de0e240bf010a422054833e330809a23781ae139870612f838603b873238e8aca02f83fe100803a1129d1e9cd82fe10b828a37ba03235e40ef010a42205484e60298386330809a23781ae1c18ae22ef823603b8216995a0a6070830d08dc1520e18042908833e330809a23781ae139870612f83fa0ffa9e608d82fe049932e24e804617e8d8a35e40ef1c184e6010a422330809a23781ae054838602980ee9cd82de0708b460c3e94a))) (q (q (packedGroup 6 0x6b403701c862e4cea92a00d83aaab2819d019cc4e0ac862e4cea92a00d82be37f806a01e806501ac02237e8aae38e8c0e0654067008800214d87be97186fa052818a2db403b01580460ac862e4cea92a00d83aa00e8fd21bb853601e972670f402718b933aa4a80263648d8a0ea8c4e2ab854a9e5843e162819e00d80163b3a06a09d81961d08ad20d2404701980560118c5a3138c3e4d1810a0a781ea37280224d186160d5829a0bb806a47d88de064854a1dd819d01ac4ae041812a08c406703f8057019801a16e801a12f82be0ac82a601f806a119811e052821e02f806e37b83923628612a4b8fd23aa8d7a0bd83a20159ae102fc06a052807e12f8c36313803a144406f3b68d0a074406b0af806a006905214c406b01f82a612f803a1398c4e31680a676d86920f9815e00985de331406700682be11f82ba0ab8de6376850610386560d14047011808e0ae847e132862d011c2ee16e801a0198d8a3f48046a3386160b240672c78ded011c5ba00683564ce8cfa47d403b00e82b20a985fa3f48dba3d6403b4c2a05e008803a0a982b20af930a37b8fd2a4a841a005816a01180631bd80620198c820fc9b421959ae5019dd42008865619286526ed9bae6b59ba6126a06a0f3873e1d09fce6ec40634c286f6018806a7539bbe191864e019406b15b8c820fc9b51018c022029814a2379d7632080626dd88ce6de406715b9d5e74b849a75f40471bd804e052814e02980460199e8a191864e7769f421269edd011c6f66ee991e6fa804615481ba6f39bfe1fe80e5019c656798404f00888de0119e621959f21011dbba7099aee32583f100ec03a019802201380464c2827a37b88de0ae82ae18b84e6029802237b806e0589f467d29b7e1a6806901bc06e78c9b4a1029e7501bc022195869a7099aee70b806b2648131013c04e02984e60198dee0ae862d019dfea1858de60b2404f345804711f84ae37b801a185810d00edf8a9d681de37682c900ce5c63898186a7e93f1008c02201380320514023011806a0138d9641e806607981f603a80be008824a3b680c6105803a0299f7e01b40c70df8e2a0eb9b8d02fcdc2019404701380460068d962c78065011c06a011803203a810613c8a6e1a8818501ac0663b6803203a832a0c4806636c8dc20138d9601180324d1801a11185ba4178e99019c0320118dee0138d95017c0720f98355013c04600c804e01784f20198416143812602984b601a83e6150869101ac05e00c804e01184f20198416022406701980ea0df9c9d019c69603a405f03a869600c804e14a80470118066017404701a80460f98066022404701a8dd201180be1e888060b6a98902fc0669f48046029803203a887e231808a11e84a1026c35a02b81b5019c0ea026837e0a48046019800d026c06a0008d0203a87aa1e985363898e82445911a85b90060a4a8c20619c22504406b03a806a029869e03a806a02980be0268032791409b06180ea2978a6e032837501ac0460038d0203a82922da806a29b824a061867e02a941101ac0327ab40672da8d0200c80ea7398dd229babaa0ec8185011c03203a832a127800a029829229b83a500cc0ea01180a60fb80f61a78dea00c8d166a3403303a806a04d81f601180a60fb8dea01980320568089019c046017c49203a404701a813627381e603a8a7a41e814205b8122011817a07680660c18e4a09385361e9854e00a80c61b8805e70f406701a813607d89ce41e81e603a8142011816e29e812205e87a6272809a019a1aaaf3873aa9481da383a87660a8df631f406703a806a04d81e629e8142048804614d8066000417b14d80020fd9426019d9ce3928e260938565011c12205b814201a89ce04d907a29e89aa27281f6079809a03a849e3e980660c7818216d85a673f817a0f6804623f982aaf3418314d87a60f5ac0a3929c3ea1086e2376842a1b982da39981aa3b94067048854e019813601a81f6273907a07980ea048816e05089aa272809a73f849e3e9817a0f68046af3873a37d82c1011d9ce011417b1008b2637682da92d412305b806a04d8142273907a26a89ca07d81e603a81220128ab205e80470b6804505ec16e01a813607989ce07d8142272809a41e8122012853605e859672f417b0869cbe0f7ac0a392416f01a813605085360fb81f603a837e05b825e02e802a3cf817a060830219780ee820417b165827d05bcdea03a837e0fb809a080414301a89ce04d907a0fb8a7a07d81e602680ea139817a06c8dea3768142012824e0df900e0eb816d050c5ae0df9166031816e195814106cc06a04d80ea05e837e07d83ee09780ba02c8dda98b418337a85a905ec7aa04d84e63a9813601a81e607d89ce41e84e60c787aa272809a4f8812201282c61e1409b04d808d01be7da002406b03a83ee04d806e366833602980f629e806a1a785fa0269a7d01ac13601b8d9a18b806a04d806e13b80a61408caa03a83ee0df8afe00c815b0f9869101ac06e04d84ee) (packedGroup 6 0x40f8fca0f4837667e81be2c4801649a887e1da40170a4813d004c02204c800603e800a0618b629a6908e40f88060e78e7202a83d20dda5ca58999fa368888aaea8102143837d002c00e001849e002880a21f9cdd002c022001801e127800a029801200080320e985362d884e61e780260288022001849e00280a60048016009934605585ca9d980760218276169402735ca3c5005d31218b8de61c44013008937200d400700880120018026036802a00083a602b8bea2e6802e099809a00580a60388de60ad81e218b942a13980ed00bcb62036846610f9d3229880a64258d1640ba1da99f402b008830a009800600a8ece3b6802e0ea803a13682aa02c822e120807e0e4819a0128ab22f68c0e00f8466792873a2de88de27d403f009803a001802a2018eda00b84da08484de05c403b001802600a88063b6802e0ea82ce11f8dea379878218b803a1b5809e057403b045811a02e84de04b402f008a68e01d808a403811a3d684c6336402b0088026001802a9a3807638a82fa131865900ac02600183aa00a807e07c8e2900ac00618b933a355803e1774027001802600a8292022402b014802600184ae00680120029a1a73a9c62320924a3e58fee9da84ce1f8800d009c052001800a029802600a800673840270088006025801a04480263648b1d00ac00600a9ce600b803a37a8dda745403b2358dda68a402f001802a7398842014802e235a6323799a2634f813a67882a219599f100bcda2001802a7398842014802e37a91663799d0634f813a6c382a2a6b402f37a9a2100ac0062349a19009c0220638111005c00a73980a62988149004c02204c80160dd81860048006739847e00e8f2245240170088456005818604c80060029ce60298a6210f82921088441005c02204c81862f9802e0db80060d680260ce8aa24239096095a1b282880da00a84560b48212005402b00981860d6833a0018012176847e739402700881860d68b6600b836e04c8026291845611fa69a0dd908e252803a2238fca40f8a0a21f93e5009c022061835a2d980260688132001802a010830a0dd404374c909640b909240d908e40f8a622f9894a00ea4d226782123688d720b4916a37b402b061800601080260e3800608e802a12a900e01d811e5084027009853600b81ca0004027001803600984e60298006002402700b800609182d60b3804608e818600984660744047001824606180430049ce500ec94e5894037008942a50b841a0c8402f008802e0e780060e38132aea880602a81863688dda3728dd251f841212580120dd80c202885fa084905e00681a612b402f0038022466833a04c81862f98b62309908e424825600d845600b403700881322f98c1a0019ce60048a620008dc203c8ea20248946a7a402b001845605d4027008821204c836e74c908e095903e589837608e833a005c802ab640130088025001c00e00180520ac80121c9862d004c00601482b20af82a6477801217e8dca3d6401342c91d637b40070058dea3748dde004800200d844a001862e01382b200a802200e81321c087e2142403b0f08a620a4868100ac0222db81660f08a062928045001c02237a8dd2377801a001803a2db83c2261802900ec03a0008b62971aaaa14d86d221f403b0618d02000a5c601086d214d403700880020058dde41e8dea374801234084a600d804e006803a04c81860cea18a037908e42484e613e825625fa5160d980420848b7a4548e720e59b3100ec01a0008dde37a8dd2001803a0088dde0018dea37483c200a89863ec8b6d013d34618b896a0a78a3900ec0224fc8b9a0f08986298802a1198292006868100dc02200b80364fc8b9a0b88a4e0f04037008842600e8b6e05f92724c88035011c292029403b10987e600e816649c869a029829229883c100ec22a7fea82e00dc2921a680a500bc02204c81860ce919a0dd87fe08a8aee116402b7c19dc21929e59004c022005802a37a8dd23778ce615080d2004853e9e5802e20184a6000803214d930a070a04634d81d500bcce6130a98a0288caa346402b0058dde0088016161803a16385920a4868a00d862e055934607a81de3168d66237802e00a80d214b80ce1bc836a1cf8a2e4d18c5a1bc873e0da887e005862e0558d6634ea06e077804611283da10c9d3a81b9fa1011c2ba12990766a68bda11b9eca7b187527b0402f0a48ce643d854a16184c2428a98a00b84a60f6827500dc4c2005845600d829e07a8dde3748a3a6cc896a00a9346161a78900ecdc62c74037339803680fa7960b240371618592042401701580460ac862e3728015009c1322938375005c02201580460ac862e4cea92a0058d9200e8c4e00988de05280a69e581fd009c0460af803a01582b24cea06e0a98a3a18ba92a3648d8a0098072017806600d87161c7a11d00dc02201580460ac862e3628d920af933a81b82a628e803a009807201780662ab8c4ea4a816a00586fe1d380361bd81963038ae6018804e)) (q (packedGroup 3 0xa3183521088dc20ee80f200581c62f0a94a397402b0088026004836e00281862d8813200180fa9a69096420a0ca14d90927ee844e15e8cce41a80d60d987aa4f5402700880120db800a0618b6204c800603ea69a42590828328536424a10a423903e0df802615e90261ea83760ee800ea3184e60204027008800a001837e0e180120db838e0618b6204c80fa9a69096420a0ca14d909240d850e00783521088dc20ee80f2917847a0908bc22518bce4e5a652ad58252005805a49a83e676c401f00880120db800a0618b6204c800603ea69a42590828328536398909240d908e) (packedGroup 2 0x800a001a5c63898b6e1049f09004c0060df8152002c022004836e398813200180fa0618b629a6909240d8be6000802600a800a0d69ce696493520d48e120ef82f20dd81ae06f808e2b9400b008802a004836e00281862d8813200180fa9a69096420a0ca14d9092842800e143801e))))) (q (packedGroup 1 0x180122d891e5004c022005853600280023a880120018b6e10486a21f89ed620691723848e223fd8372842abde3af801a35c80b5005c022) (packedGroup 0 0xe000800a)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

set_option maxRecDepth 524288 in
private def s16470 : Store4 := (N (N (N (N (N (L 4650039322884967428 31186829416 4650039322884967428 4650039322884967428) (lf 64317093) (lf 61182633) (lf 28505319482)) (L 3896777221 20746823 122559 20433614872) (L 40185479 54894285 212301 11566093717534) (L 7392742919 6237280849675981850 13422886408216 26868748346)) (N (N (L 51726981 16792293009450 51726981 51726981) (lf 8668436978558102) (lf 122603) (lf 51167296)) (L 21378702987 5912387943877872648 220433 14588952212504) (L 7610840062175368 15725791765 218459 21231599646) (L 14105727525 32815693 42759196 28479367232)) (N (L 5509485063 8740697631 30722645 10464703033360) (L 11014615144584 105037 215327 21231582236) (L 19528687039500 60999 203117 14591099696168) (L 12867087 118467 26213905438 27959273040)) (N (L 27022140041 99907 50496858200 12526297312272) (L 9716662359303172 32132402831 212283 32535580) (L 42283152 25473561 213919 24460165174) (L 17064465 61197991 24470388790 24733310990))) (N (N (N (L 71303 12666706873380 71303 71303) (lf 125589) (lf 62772907) (lf 51167290)) (L 27552717451 60658375 203659 10878110940184) (L 41758343 54893257 221519 12528166399006) (L 24606232199 128723 20418691096 27674057786)) (N (N (L 10228231 31992110128 10228231 10228231) (lf 48590505) (lf 122577) (lf 51181632)) (L 27824823947 8177645701663940 208149 14039194304536) (L 7612490269927560 8600134121530564 213345 14040012199966) (L 15967659052196 49759 17596444 26876100680)) (N (L 9804456457 16545335 32946899156 14587878455312) (L 14315164081288 5984586550283113540 198949 22573764636) (L 10069198377858062 111303 205173 14591099699240) (L 16540175 28627557 21918957598 55406640)) (N (L 3938827 101059 128635 19352548368) (L 40184453 16383207115918 211265 28476211228) (L 26147 56994505 211867 14043226085430) (L 15450533427 60657319 24452820003 24738080788))) (N (N (N (L 6836920372497540 15967657709604 6836920372497540 6836920372497540) (lf 10915272581735462) (lf 121453) (lf 27700010048)) (L 73231 10890808901 208131 12527361092632) (L 19244814706696 43603 218453 12528183700510) (L 15828072088710 128667 14594741413912 14595394670656)) (N (N (L 43848327 16793907292228 43848327 43848327) (lf 24878076056) (lf 32005804240) (lf 27700019278)) (L 6581132813 8177645701663880 218393 20433633304) (L 15481371 8600133718083732 221537 12529508576296) (L 87595 12391577405141072 27700010012 27681407054)) (N (L 20573393543 50163359 60983 10877021469712) (L 7400970914441363 8318658068976780 197939 14180660309020) (L 11016497343630 126615 214393 24444433462) (L 16537103 61196997 26213939230 12666699533320)) (N (L 40704651 11428729413 32298555 19359891472) (L 8139287 13040393805 219457 26876088348) (L 91811 47691 26210220048 14592981903414) (L 48064147 27576905 16806947 24739659814))) (N (N (N (L 18094597 16377544466470 18094597 18094597) (lf 25684176551) (lf 121573) (lf 28505319488)) (L 20718095 14112033289 203021 12527378394136) (L 29167530645 108227 214359 21238936606) (L 14103629349 25475613 26213891100 27405621312)) (N (L 52252295 5660817893911712794 32828019 28505325652) (L 9575653213215752 54368971 218397 21221620764) (L 41760403 42567 207203 22565385256) (L 31451858058 6381115388755739682 42778652 41985584)) (N (L 22720877189 83919422 126647 11564224630800) (L 3898878469 6020121941324106766 213303 16806940) (L 13078081645710 45653 221561 13768341880886) (L 10629947431865358 29151847 22573778472 24738077710)) (N (L 7118946179815563 28641168005 26130210416732 20416313368) (L 8138247 13040393745 211273 27674057756) (L 84613 42523 19352536592 27669332026) (L 91813 61198025 26894700602 48316464)))) (N (N (N (N (L 69253 31992135790 69253 69253) (lf 94885) (lf 16042568028328) (lf 25195555)) (L 10342375949 19172871 33619041470 10878093638680) (L 48050839 54894281 210255 11566095290398) (L 14437895 113355 13424765463576 14595931543610)) (N (N (L 6907426824589445 13080607614000 6907426824589445 6907426824589445) (lf 8668024526163094) (lf 122599) (lf 32538659)) (L 27821153931 5912387943877871624 198933 20426290200) (L 7612490269928596 6128983214411523140 221531 21238939678) (L 14105727497 24418845 51147804 28486707264)) (N (L 9804452359 17071671 13097123365570644 12526286288912) (L 7329364009621640 14649955853 217375 21238922268) (L 81439 36375 209261 22573773864) (L 29123115 120515 21918941214 11429466623012)) (N (L 27022144137 35395 25854391406680 12526304652304) (L 9716662896174084 16383207118022 215355 26862452764) (L 18979 45641 215421 7472855227863094) (L 8737018385 62770887 26220199990 16379968805902))) (N (N (N (L 99975 24739078180 99975 99975) (lf 16792295131284) (lf 65918635) (lf 51181626)) (L 27552717445 52792967 204035 11565288411160) (L 48053911 54893201 211285 12528167971870) (L 31052354215 108187 26212335640 28479367226)) (N (N (L 18616839 32797419568 18616839 18616839) (lf 48590489) (lf 121577) (lf 26894712904)) (L 14175577117830 7614145052117128 211225 14176633782296) (L 79387 7755433910044820 215393 14589760677918) (L 15965644998792 48719 51150876 14595934693452)) (N (L 9808650761 8471211551 126583 19352533008) (L 14315164080264 5984022775292528652 204069 22581104668) (L 10069198377856014 126681 203659 22573776936) (L 29130289 30724709 21231601182 27965564496)) (N (L 11278859 102083 32831091 19359888400) (L 55915157 16383071587470 213313 25198620) (L 84643 56994457 51147811 7473267544726582) (L 10770410849977362 119401 24452826678 13076581081108))) (N (N (N (L 3412485 11704603792422 3412485 3412485) (lf 10915272581735446) (lf 16805844557) (lf 28476211235)) (L 4464135 14112034373 209815 12527362665496) (L 19253271211028 42563 221525 21223207966) (L 15829951136902 25475669 20426278424 26868748352)) (N (L 43851399 11056284949046298 30729779 27700033614) (L 6581132809 8177645701662856 211229 14588955371544) (L 8140307 45639 197987 12529510149160) (L 15488523 24202299619416 28496930844 28486713428)) (N (L 22720877191 50162846 126707 10877029858320) (L 76309 8318657665534092 207155 14592978742300) (L 13078217176214 16934037458070 215971 14592978744374) (L 29130283 62245573 26216526888 24731738120)) (N (L 44899979 5840188786643076100 128755 14587881629712) (L 6565383 10892384785 220481 14595931543580) (L 20071465632772 63069 13424763366416 24460181558) (L 63794867 27576873 42762298 13079022697510))) (N (N (N (L 9710085 13081440189478 9710085 9710085) (lf 25683650215) (lf 121549) (lf 25198627)) (L 8134155 5912387943877872708 206093 20417901592) (L 24870464137 124627 210267 13765120655390) (L 6587436553 24422989 26216517660 27412961344)) (N (L 6977933276680327 97855 30729813 32555043) (L 21647138445 53843595 220445 21223193628) (L 41760395 61011 209251 13766462829608) (L 31720032396 118501 51167260 48316499)) (N (L 22722974341 42966744112 31255145 12526287350800) (L 11416121877 6020685853485732878 214327 27669328924) (L 21650813585 23374361 199555 14043220836406) (L 10633247847369742 27577895 26216546344 11426504657934)) (N (L 72205 8036082504795268 26130210412636 20417886232) (L 14433815 13040392777 213321 28479367196) (L 117413 63051 19352552976 28476211258) (L 91797 61197993 27431573562 27959271472)))) (N (N (N (N (L 71301 32797442164 71301 71301) (lf 94869) (lf 28628555) (lf 42778682)) (L 10342373893 27037191 197891 10878095211544) (L 41758355 28105872017 215375 11566103679006) (L 27029031 128733 26212332568 27405621306)) (N (N (L 69127 25549634608 69127 69127) (lf 8668436978551958) (lf 122575) (lf 42793024)) (L 21378702983 27030030985 205077 20433630232) (L 7612489329617032 6128138514200037396 207763 13765126950942) (L 10421727417093128 32815645 16795164 32555072)) (N (L 9804452357 8740695583 64349909 19342571536) (L 14313150027912 14651005453 218399 22563803164) (L 10069194215795726 60951 205711 22581113896) (L 16540199 124611 26213908510 13079002512422)) (N (L 7047339141565572 36419 50496852056 19344159760) (L 9716662896962052 14321487285390 219451 27400372252) (L 20003 23368217 219517 13768348176438) (L 91699 62770855 14182432414774 16792285669390))) (N (N (N (L 99979 13078728564772 99979 99979) (lf 93751) (lf 61707947) (lf 26894700608)) (L 53813901 54365831 206083 11565289984024) (L 48049799 54891153 212309 7471615056047134) (L 12529537205382 128715 14039194289688 32555066)) (N (N (L 18619911 16793084132400 18619911 18619911) (lf 24878338713) (lf 121553) (lf 27431583820)) (L 74257 8177095005538440 213273 14588952215576) (L 8141339 8600134121530516 218465 14589768017950) (L 15967659052168 48671 26894700572 27412971596)) (N (L 9808654857 16545311 61043 19359873040) (L 6040083 7754883078391948 216361 24442858524) (L 5155429569463331854 111255 211321 22581116968) (L 29123087 30726757 26213924894 7328125834763272)) (N (L 19667467 104131 32831083 14587878473744) (L 77335 107089 215361 32538652) (L 85667 56988313 51150883 14180665039926) (L 10774259140674578 27577929 26220216374 13081435470868))) (N (N (N (L 5509637 24739602470 5509637 5509637) (lf 10915271640894486) (lf 25028547102796) (lf 28496930880)) (L 8135183 14114132551 218375 7471614250740760) (L 19253271211016 42515 210263 14589757518878) (L 86569 25475661 20426294808 26876088384)) (N (L 52240007 11056284949042202 8813030826419378 28479367203) (L 10884489737 104011 212253 14588962711576) (L 8140299 61017 202083 12529518537768) (L 28079659 24202299619408 28505319452 11426513832974)) (N (L 27017941639 42966744112 64874167 10877037198352) (L 3898878483 8318658068973708 208179 24452819996) (L 13078217176206 25473621 217465 24452822070) (L 29120015 60132005 22591340584 15967650369544)) (N (L 44906123 28642218693 128747 19359907856) (L 14430743 13040393801 222127 27405621276) (L 20079518696452 47643 26210235408 26862452794) (L 94899 27562537 17596474 22858981418))) (N (N (N (L 18098693 15967658233894 18098693 18098693) (lf 6697699689188502) (lf 122479) (lf 42778688)) (L 8134151 5911824443228325896 211217 14039194301464) (L 29167530633 108179 212315 14039999610910) (L 14105727527 32815701 24470383644 27674057792)) (N (L 70153 8740697655 32828005 32555075) (L 21647138441 54367883 210207 13765120637980) (L 9998687764228108 42519 204137 14041341785128) (L 12867111 120549 42792988 25543353918)) (N (L 22722978441 42966744112 25854391406680 12526288923664) (L 11416119813 6020685853485730830 219447 28476208156) (L 42286232 25473609 211325 14592978747446) (L 17064489 64869095 24470385718 12666701106190)) (N (L 3896777227 8036632260609156 26130208839772 14588952197144) (L 14429703 13040392721 214345 28486707228) (L 85543 38427 26210254864 25198650) (L 125619 61197001 27700010042 25549684798)))) (N (N (N (N (L 99973 16793095694398 99973 99973) (lf 125625) (lf 28628523) (lf 25200186)) (L 9434636550935556 54366919 201987 7469964983286808) (L 48049811 54894225 216399 11566111019038) (L 27020807 113307 20417889816 14596199980090)) (N (N (L 3936775 31186800688 3936775 3936775) (lf 8668436843023510) (lf 122601) (lf 32540224)) (L 27824824975 31325522569 206101 13764315349016) (L 7612490269928584 6128983214411523092 211297 13765134290974) (L 12667110115464 58043085 42762268 14595397822536)) (N (L 5509489161 17071647 64342741 19344144400) (L 14315164081292 14649952781 220447 22565376028) (L 10069198377858070 6165082517612825622 218023 14041341788200) (L 12865039 8530729332999330 21231584798 16377544484390)) (N (L 7048439726935172 38467 50496327768 14587878470672) (L 40184467 16383207117966 220475 27669331996) (L 22051 45593 221565 7473130105772086) (L 7933290003 64868007 14594749278262 7331837491841038))) (N (N (N (L 99987 13081439665188 99987 99987) (lf 10911423350197270) (lf 8812479994762410) (lf 27431573568)) (L 14038137640068 8106588688450694 207763 11565298372632) (L 78361 14390073069712 214357 12528176360478) (L 15829951401634 104091 14182424550424 14045636759616)) (N (N (L 4722237929827078151 16793101985854 4722237929827078151 4722237929827078151) (lf 48583321) (lf 119505) (lf 14596229081166)) (L 2285640201 8177644761352328 214297 20426293272) (L 7616011 8599858840176788 220075 21238956062) (L 15967659051144 12391577405141072 27431573532 14596203128910)) (N (L 4757210232804084740 16543263 61031 10877019896848) (L 13380115 8317833031813260 210223 24444431388) (L 25677872783 102039 213369 22581133352) (L 29120039 28625477 21918971934 15964429144072)) (N (L 37558923 100933 32831035 19352551440) (L 6565395 10892384841 217409 26868748316) (L 87715 47699 13420736819216 14180672379958) (L 10774259677545490 27577897 26220230710 22322110502))) (N (N (N (L 5511685 13078997000230 5511685 5511685) (lf 10915272581729302) (lf 121579) (lf 28476212800)) (L 10611335695 14112034313 198921 12527371054104) (L 19253271209992 109267 213335 21231596574) (L 6587436581 32817757 26212352024 14595931543616)) (N (L 43855495 11056284544029722 125557 28479367235) (L 9575653213215756 20748875 215325 20433649688) (L 15482395 45591 204131 12529525877800) (L 61691531 24202299617360 25183772 22322128422)) (N (L 20573393541 42966744112 126695 11564214669328) (L 11416119827 6020685853485732934 210231 24460160028) (L 13078217174158 23374409 219513 24460162102) (L 29117967 118375 26216529960 14312462639116)) (N (L 53302923 30789702341 26130210416748 12527360030744) (L 8138259 10892382737 198981 27412961308) (L 86693 42571 26210238480 27400372282) (L 48588437 12673603213496360 51150906 24740708394))) (N (N (N (L 51712645 16379975097382 51712645 51712645) (lf 8668436978558118) (lf 29152847) (lf 25200192)) (L 20725263 5912387942937561096 216337 14176633779224) (L 6484940155332744 109141 215387 14589757521950) (L 14103629321 24422941 26220194844 27681397824)) (N (L 9802355207 17071675 32827989 51181664) (L 28093784719 61707915 213279 14589757504540) (L 19528687039508 61023 199021 14178781262888) (L 16540203 117443 51181596 28369829950)) (N (L 27017945737 83919408 50496858216 7471613176998928) (L 9712814068605956 32132931271 210235 25195548) (L 42286224 49753 212349 24452825142) (L 12866065 61198023 26220196918 11701382566926)) (N (L 10342373899 101959 126655 20426274840) (L 41759383 13040390673 218441 32555036) (L 14438951 63003 26212317208 32538682) (L 47008405 61196969 28496930874 27965603920)))))
set_option maxRecDepth 524288 in
private def p16470 : Prog := (q (q (q (packedGroup 6 0x1c04a33290870128bca361c0492b28e87011a3ca321a3492328b868d017c92a01740032488001245c916000490f243800145bc1f60a3c75a0a351171b087631d4876113ac6d21d384e941cc1fe0a94a872289075249c75a41c486b1b69261204c2da2a1463b0b68925144c2da14442df0b7881113ec4d213e463718d8869068c63a06843270b683250c8c2da0c8431f0b6831d0c6c2da0c6466318b8661195c62e195465f18b865d13dc4d213d451f135851d0dcc2de0dc48a722991151d7c6c21d4822a45b875d4aac1ea10b52a7270897d4a8c4de46ac82216751131d29145296ca062b2495f1d491122968a562978aa62ab895e499517b1d49179231d1aa231529f050814a00852671b3809a1fa926525ecad225e90694a6c70227c8ad228d47671d487654a5c25a41a529318680be090869e158528f22888c14a2c8de43f49631b3809a1fa822a25888c92afcac22af88f14a1ca9e22e528311581d6477527f1d681e20a3527b1cf81b6451527717a924949cc47e12d526f069865127ecaa627e526b45b822125dc9ea25d52332289231499d25208a526307f82b602f8241497c8a22324fdf0bf8fdd192c622192525b1cf81b644151d31d691d1495c75a12e89d22768ad22a9897a2a8828e494c68a232524f43a89d5492c50215051eb08b8939440c74647a4a4b1cf9101246c0022928919491c73209691771d69175490c1e208950f31d688961a290f2110523f023822925aca522b0896a0a0523b471824148dc0f609e506b1d69069143c50e4574a23155869e0904a072978a21250c9ea250422f2b48a05088c22e19b822148cc1ea485c2fe485842e26b89d148bd16a276522b19b866a10b44eb18b84e9489c106179816d431c62e43152231fa86c6025850217b8541487ca62486c9e612f52170ee848612a50331d4911e4634fb74098fb60ea9031468c75246851971ad9195484c7524638a5a29789e2483c3ba12f520b0bf842d468d1a246352070ee84b9480c1b609f51ff07891fb12391671d6916547dc456435465b18b865910fc43e2af50db12081e212c90da28651571d683c204a915612d51f344389d547bd1aa23051eb0418279479ca5a29789e246f443f2b08a9d10ec43a1a8843d478c9722978ac9460d18222e51df08191db1b58245475c62221f864d44ec74a1b3887e44e51d3262828d473c3c212f51cb1d491b646351c7069827d470c6d645651bf11f84b146ec1060a051b72968a5e27891b312384b146bc0be42a51ab4288a9d028c0ae028802143fc7521af872e43f49b3109846626c89c32b089c126bcad226b51a72a788c128acad228a868d468d11a12e49e727a89e5283ca8e283519f1d4918e2968a5e278919b12184b1465c1b6089506b1279069464c572171518f1af87321d9518b11e84b1196c1d6196518718385d1460c682150517f1ae85fe1d8517b1cc911144fc9d22788ad2297897a296913e0a3517744481e2298828e263c9ea26349b72a989b545cc7321b09112089916f295916b2a9895d459d0de0a3516327489e22b48a5e25e8a5a0a386ea1d9515f21285c544ac75209b87622938ad2078849a44a512f44b8979239c8ea239878d445c6362398869262c98a44584b5456c62e1d38659194c62e19644eb13a8651455c9e243d8291454c0f60a0514f0a080f6060514b2978a59451c26209f495b43a8959450c25a07890d20a3513f19b876544ec1b6440c622440513723788f144cc842211878d44bcad2293512b25e828d449c27605082a1441c6b61889105448d06e447c4b2446ca5a445ca5e27851131b08765443cac22af4a1b1d6848209b828d27dca1a2b089f5287caa6287510b18886aa19390a641b510719382262868ac225651031938a1e2a9896e09f50ff23c8766426d09a2af50fb081824543dca5e26250f311d828d43bd09e09f50eb2b08969439ca5a2978aad438c48a41f90df12c90db25e8ad227450d708188b211050d309f90cf25e8ad225950cb09d82a5431c74e13a86551f4c6ce08a47cf1f487ce1a949632ab8a5e258499326889912a1c7c22a150c32528a8a2654a931b486a520bc82e1e34a870198325242c90a00049a32ad89a129fc0721a94a772a28a91249c0660c847c72498a85170c7722498a7501ac4d601a85c21f1851d086c21a11243d706783d5010c4d201087aa13d494f13480421ea84f9247c1c216ac91e253459f16a87061674937292893529aca7e20a49132448a6a1dc50bf24e90bb2b4897942dc4ba2a88aa627650b342082b2159c276008451314485160c9455b159869215650af1b6824942ac6da09350a729490a32b08a1903cc27603c509f25a909b2b08a51425c56e16545d715e85d5424c802158508f11781d6092508b14385d1204c8120dc508725e8ad22554253098846508fc2521a6823d420c20a09c82b141fc75a096907141ec0c615750771b388c141cc48a41a506f1d486aa1c9876541ac1f60a350671ca85fa165475f1b0875d) (q (packedGroup 6 0x26b842d0b3c2ce0b484710c6c31a0c7806e1f340ef03b8371145c5162a453d302983120d353cf1ac91d54efc69a1a584462da93bd0d4c12e16c40630d480620d753cb1a589054bcc75a4bc4f4f1ac86c63d353c72da80a14f0c5e222b45cf18385cd4efc31200850a717d84e24298761018c0620c953bb1fa854510fc43e19a53b709b91554ecd1f212d498b04a848e26282954ebc92216c53ab09b8482474508712081e24dc90861f448e71b388c91fdc7f61ff88e54e4c4520bb834d4e1c4d618c86a5091c6960914b6b0b882da1114b3f02f93924e14b3b2d98b6a00848cf2cf8b3a008420f083853522fc1d64e9466b22f866a23352f309b92f1093c20602e845a09353a711792c94e8c74213891ed46ec74646e539f1b3923d4abc6ba4ab51571239155469c6aa46952df1b3925d4a4c6ce4a4457b1cc92dd03cc57a03c52bf08592bd4e6c3ca11b83620fc83754e5c98a0a44a9318b8a914dac56e4da53931e0877e4df88054e3c4d21b581d6195538b048807a060537f186937d4e1c4d213586da15753831a2828d41ec6da13484d620090794dec8b24de537f13484d602f86da155496b18384da135915d108c72625a84214dec2061a948fb0858449051c14615e85c923bc8ee1b988f94ddc76a44b82910f7c8660f7537309b927d4dbc406110443310d8432105499326482c54c1c0660c6415f0188321027c7c20c8404f057804e02744f703982dd108c6aa4c144031008441107c7ca18e4043108868a107403f01084f600f835d4dac50217a85b103cc15203c454f15387a200f84f94cdc6ba17a87611c7c6ba1c752d71ae84e54a7c066132510719986861d8912e0a350c71cc911e1d9509300f87a215384f5420d0ea4414fe712482fe3f94a3b1f292d522bc72a1d844cb0c988ae1f28905071c02a49f82961bc825a09a8266013868e07184ca2b442cb0b282d210a475f1f682251c7c72e1d846ef1bb85b1059c16616c469f1869091146d0821a782b242c871e14685c91a7c69e08485ca15e8021174c5d2173869e1c782b118ac6d243145671f588c9082c20a4a7820a0ab82aa084856516ac0b20298021037c0de055452f1b08765089c5f61cb86c21d4875e089802a14b808614c8a2a1bb862a16585922098a3a16a93354d9c25a25e906d439ca8643991794d8c1e22a352a70eb842d156c0c215642734a98465082c27208282a54d7c2fa10b535b1868195458c272458535729491794d4c5e215b85b547bc87e47b534f096927d4d2c6ce024929147bd1ee19153472128155156c80218685591efc6be1ac86ce35947bb1ef87ba1a9534307a82254cfc8c243987614cec6ce290916a232868a08952bb1ac887e1ce92b94cdc1c603f89194ccc2621d282814cbc48a07d8a8b2a284b14cac9aa1f18829464c84a4644a8f06d8a8d4c9c87e23053231f083254c7c87e23c531b18581894c5d10a443897d1adc1b61ad497b25e8a4d4c4c86e2908a854c3c602173530b2b090e641b53071c987614c0c26e4bfc49a0a452fb09b849a49f52f7096828d147c51e1a948c723186454bcc8de28b52ef29088c94bac12a0a452e71908545273c4662738acd4b8d14a1d952df096827d4b6c56e28b42471a8824516bc50216b517f1c986aa17d84e245f47a713e87a616852d701983254b4c7ea49752cf04c85b129aca3e29a480b2028a2d460c0961fa91812a8c1222a852cb02e823d4b1c6921a782494b0c1da0a2516f125826e45b49f7078825a27d52bf12882a54aed1ee19352b308588b212884411b2c6ca21b866213792b214e52b722c84a224149f704a8289248ca0e26148ab1a288c118dc8aa0f98635149c52622e4563188856215684fe13789224288645083c9f619141a308381a14acc68608a526f21b926d4abc4e2469529307a8229498c82221851a71c9887e41b90a74298645463c7321d9825a29390ba0a2517f19290a2441ca521d841a30f881a11adc6b621f873a1939106428868a46951731be85b1458c20a06851432468a3944fc52e28a512b45a8a421b39252465510b1d29135423c17a02c90b1086c3120864ad324289452b0c87e2a14ab729384e516bc56e16b4aa71cc91152a8c5721724a9721b81a61974a8f1d491712a2c7524584a731d6914129bc75244f4a671b69291297c6c244a46071c99109143c6061434a471d4917d27ac75246343d70b483d51dbc6d642342931d68291139c7521db43db0b483d90f7c2d20f742eb13184e50b1c2c60ba45b31d585b1193c622193464718886451dac7521da429b1d682990a2c75a0a242971d6829516ec75616e45af1d585ad16dc75616d42e70b182e5273c9ea2734a332978a31017ca5e0174973297897127fca5e27f490f2a5890d24fca8e24f499b2a389991a3caa61a34a432a98aa124acac224a4a032b08a0128bcad228b49bf2b489bd267cad2267494b2a2894928fcab628f490b2ad89091dcca6e1dc4a3f299877128eca721dc4703291870128dca3e) (packedGroup 6 0x8f82464f14a774529439292c87e4a24a1b1cb917526ec56a168498b3ac916e3ba475f4b7887221e875d249c6b24c948871b192d11fbc4b64938281058c1620a047a71e9859914ac35e0d382024c8438f02d81d208f41c71f5866900ec1c60e3803a3b990e200e8dfd0e3c03a0718f1a120826e43684b235b89d211590ba3fe829224090060e68ff1071c1c61af838e29284821af803a1d6892622881f645b89ba50b93aa26090ba2198a4226d8a4e232842e41b84e61d987960ce87b622186de29d868e29e852a1fb492700e8dad0e3c98a27a8a4e42e825a1238292048907e0e3803a46883ba04f812a39b8ede331860e02e81910e3c03a0e389ea29390ba41f8a1a34c438f12390de1af803a249803a2938a6226b89e60e38dad249c7661ba927e2498d31071c1c62a289ea29889e629390ba0968456123829212e8ffa240839a4014a8b115928200e8dc209b84823fe89024018dfa1c9906e29b8a4e12e90ba50a41c707186be00e8a1a3528a4b12090c5262c03a37041bf06f8291071c6be00e81c600e90da34041c735281e21238a89066c73a016c87e44d403b0168ace066803a09690e207181a60758ee21ac887e29241c72b3805a00e90e209681c63b886b221f898a23091b22ac498b1a291f9071c19a2b3805a00e90e2096898a0718e6a22f9156330498b21b848e4f884b1071c19a1b58ace016803a438825a194870612391560ee9396330812204f85ce3b6403b0168ace066821e36a803a37d819a2b3805a36a88a207d81c622f898a32541c736a8d9207d848a485405b06692822b38b6e1d281c6069942625b805a28793ce3c541c71d2825a11592820878fd2071847645984b207b81f227489d627690ba43a8a420a4828222a80d200b887e0708c6e31a8ad1071c4564a091f63fe83fa07193d52dbc19a4a08ace37d873a21f91f236f491f067891d2c6c7da45041c721f9009066c19a071825a4388ace47f8d2d2b3c6be2b34a1b1239245071c19a0718cfe07886ce36a8b6e228848a42292421f481e245986ea4f641c707186be5088a622798a4e26b90ba066838e33b41c706686be5088a5629390ba26b81c6078916a08a807a1238c860a5812204f81921838da1071c6be078916a08a92421d688a2122930a071419b0668a1a2c686ce0789422295916a08a807a29390ba436848e2628296322812204f81921838db52c6d0da36f4acf46d9421286d3fe06649a31d290ea443828223d85861628f8224a419b33c825a1d2819a1ac887e2869422469928a29484de26890ea443828223b80f6208915616786163204a1b21f825a351935a2b3419b096819a1af94222938a6242e89be2798a1a503874a09686be5088a5243a828203d8a4e42e848e45582923208122185818d286c6be5088a4e42e8a5226884822378b19268c74a09686be5088a5243a828203d8a4e42e8d3a0418c821238292048813e063860e34f419b1d2825a1068d464d688de0168282509802e06681c225189a228649cb28c89c9286c25a237805a509819a1d293fa47c89d221c89be0f68465066c19a0678a194a8d2a223b41c70b281c533cccfe1af94222938a6242e89be279941233c541b0699339131ca4e294910e506405b43a89d625989be42e825a503403b21f873a1ac86221d688a212281f64a391ee4ae8a9a131803a42e89ae28a89260a582ca01650fb11590f9247c91e2694b1b44390ea1d6825a1d28282509828e0a488f6034802e19e81ee07c892a07084ce16189462c68909502ca1642e90f146ad0ea443828223b80f646a4c872628c852b3c8de4428aba2b390ba26f89e6502543f23488f516bc5de16b4a1b09c8a1950ec6be5085427096942550dc73a4f354331ce913550ac39a0a453b31cb94222938a6e42e89be50250f723793b223c49bb22881f610989ba45290f650a542f4a38a9a2ab90ba452942b24986ea1d954271d2827d508c72e1d9533f1af933d507ca4219a521b4868ab122ac66e22a53e34f89165506c74228b858623d52ef1a292ed1bdc48e0a445931d088f61bd8591505d1e20a044f313c80214f8c9da19b93e1455c25a455541309b940f12088de502c29212d94070e08469500c25a123828d4ffc25a47f51b327991b14fec48212c53f70f184b90e3c8a212281f60e3532f1af932d4fcc4e24fc50bf15b90bd495c7ea49553f31ac8736191454b08188b21158a9215290ad4fbc20611682494fac13e16c53e708180c611690ad4b2c45a4b248c71ac88c547cc48244d91f212c509717990954f8ca4222a53df1a28a1942fc5e616c426b0788989099d0ba4be41bf42f816d016c05a099826a245894a06f53d311482ee4f453db07886ce1d684b245989d227589da1bf90ba443931e071508b122895645a90ba26b89da0e3c29610b838e12e498b0f08989182c60a42245cf21285cd4f5cf421208f154d6cd5e1208d45273c48e1268ef91dec77a20c83720dd4813273913511cc34e204835d0c7c0be4d642d3))) (q (packedGroup 6 0xff8db21ac887e1ce856225f8a9e29488ba4cd8dce15c82990ffc4561858b561f587ea36380ba0e393a609381960d781ce04483fe4ef429b1a285ce09b81221268299158c8de1ce8abd14bc5262a3803a06186b221f873a02f86da14b8d9e081824206991d62878ac6158452f21f89a1149c186099849600e8cf609686161ac887e1ce8d5e50884c74698a5213791a9061c03a09985261318dd20968f421cb86be5088a5243a91522958a4229390ba185852e3c8875e3ae81f6221828a3a4812202e81851d7c526131803a0998f4237486be508825a14b84563d086be5088a5244390ea29389be3bd928a21b86163748f421cb91523bd88de44488f6069882208f859e02b84fa1ea86734e6841514bca5243a86da1c08671131c03a09992821d7852e25d86c61d386d622f81d6194897a3a58ebe24a88a2131497b21b86c6096803a5088a4e29590ba50787ea41a8e6525dc25a3ac8f261af897a508452f4a0803a2a38d9e22886be22f852e1318d8d1d7c1d618a456344d8db1149c49600e8d5a00e849633d825a357852635386c65088a4e42e8b52099803a1258cf6357852635386c65088a5243a85622ac8d5e21b8702456456300e84963578ab21a48266185803a1258cf60968d5e1cb852635386c65088a5243a915229589fa2908a4e42e886e1d785621fa8d1a1148ffe17a91923554563185849600e8d4e1b185621378616353807a14f86862a2475f1d38702198456306181224948289149c266125803a18a81a63578cf61af942229490ea15e44c72a689ae261431f2ea8021099c26600e84c63d086b221f86222a3874a3cc8496357875a0c78ebe07d88a2149861a02f86da15887d622e88c62a684de28a84fe15545272288f421ac8f324e88f250c7c6b22a3874a096803a1258d5e08185263c980be1b6824206991d6289831e25d9235149c6b221f8a8e1d2803a13886462878ac64428ef9131c6be099803a1d6898a13189ba3728eb63cb81f6228862221f91a65088a4e295875e28a8a421498f1d26ec6be26e9422273875f29490a243a8a4e42e825a1cb86be02f86da1d7867204881a60a291d607d8eb9273c6be5088a56290872e273887e429928e3ac49cf1af942229390ba096906a3ae49bb3748b4a367887e02f89a32288a21131c98a099803a1318f2e21f928a3bb44c700e820611591ae2d284c64a28ef64ab8ee9131c6be508845600e887e3dd84c63bd498b099849600e8d5a21f8ab1261c1f6127920924ac8864978f261f58a651c0c1a615e467329490ea29390ba1d2825a02f875e09081224b042671c0825a00e875a09988be4a086723cc8efa3a58ebe237916e25f89822688a4218688863c9467309686be5088a4e42e906a1af942229589fa2908a5244390ea29390ba1d2825a1d68eb63998ea223784c64cc89a223d867219d8f72176861a16388ca0d1853a2624267125803a3548d5e34d86be09994223dd84c51c0c49600e8a8e33d86be5088a5629086be14bc8be4a081d63638d9e49788861f58a66371449700e849614b8f49125c4961858c86096892a14b86ce078803a3af906a1d2897e26090ea45a915233c8229125cc8624a852e00e8f323af874a096875a3be88de33b916e125861a183897e261898e3c98f3a2708a0e15b85ae11a87020e18f7124aca3614b803a321825a3be913a3d0874e23786161d2875a2738e961148f76331897e046883626e8929273cefa2738a724dc81a6260862a290916a4998f2533cc07a0654a3714b803a3cc803a14b8c863be88de1d2825a1b381e21d68cee176861a1838f263ce856e1408cf23a584523dd885e4bc8a364008aba1a388b64424cf31b389621fa809a19d929a4924cef237825a1d689a225f8cc72739371321c52e2a3c03a375452f00e852e2a392462dbc49a3bf4acf41a8ec114bc52e2a3c03a37686ce5088a4e42e803a4be8db11d7c61a4548185099c6be0999422294825a1d7803a1d68a8e3548d36237861a2684a8f099852f1af9422295916a29490ea29390ba1cb852d29ec86e19744c729490ea096875a23784c64cc452f09691522b3426700e8db21cb803a33d852e0998a4d1d7c72e1af803a29e8b6e5088a4e2948a562808a4245a8c8633181e22578a8e3a48f2e3098c2e1148eba228875e4394cc735492ae3564c8735393623c84b6f3728b4b37492ae3714ab34a28d352a2c28a048818d29ec63e1af803a2a28a7a2ac8b4a5088a5645a8a4e42e825a2b38b5341a8d252d2c6be5088a5243a825a1cb91512acc72e3728b522d28cf636785f6078852e2288a4e2948a564cf8a02290916a1d74a7b1cb86be1148a7a17d87622938a5229590ba43a8a4227e916a2ac825a454825a2b38d1a1fa88ca1a286820a2938a1504acf09681e208a938a0a24ab3363895e33d4a8b1cb86be3718d4e09681e245e8a4e2948a5642e90ea45a828a08a812201e914d29ecd522578e8d288c6da1cb86be4ae91ee4cf81a613785da28842471158206) (q (packedGroup 6 0x2e281fe02e8a524438c522d5910a21f876e30c44e71af84e629390ba04f93010e1c1722bb8b1e4058c42134855a30685ea1668c1e134855a30685ea31984d21568c1a18f8ada1308c522d585ea1c78a52295916a2808a4e23787e21f686ce098928a0e188b621c867a089459b13484da1858b563148aa63088a521d390ea16680f64cc501705c8aee2c784d21568c1a31086ce40585ea14084d24b58a5229590ea44389fa14d8b56314873244288de444933223d886e069858e198874e307501730690163104abf1288abd2b0c8f2443928505ccc422c785f205c907a3068c521c78a524438b56134910a297ca4a21b86ae30c4173056906a2c785f213484d62c591162978a5601e80922908c1a200855e1b48c323148ac205c506b1cc8b55297cb162c785f20569116295916a4a481732f18b1600680160558a5e2e284a208582c20ab408f023813205c46ab1aa90a5408c65e30c501717a8c673088b55318ca4e4f04c2330c872609881b643b8aa52fec26e0988b3125cd14a25c927a41b8b752d8c6ce462922e4d04b1f2fe8b622c78c621b08c223198c5f47994212f2c2ba00e4b632d88c61158c92621f85622a74b633088b6218c84d627a8a622798bfa4628bca4de86d63178a4a31946af1b586ad402c2164e150031ae927520bc83220b4fff07591d93f4c34e4c8835d3e6c1ea22892de44f92913ddc3c249c4f4f3d38a391abc1d6197451f29f851d083c6ae13885de140820d3dcc25a15e90ce0a34f4f42791b93c7c1ea256d27a256919506fc10606f481f210881d3bcc0ba0af434340e834240a4ab715a8ab53b7c06a0ac4e8f1b081ea48f43df06783dd24dc9ea29889e6473410f24d810d39bc9e646f4db7478911116ed2be1c892b5148c50217b85b912ec52212e464b06d8649368c6ce2874d570ae81111d1c74604190951b2c6ca0698221354d0ba4bd4d4f02d8249352d21e27a4a33237862221f8a322b2943134ec682433933134cc0ba092443b12392e90b8c2e20b68439289c56e28985b133ccf9a14c8fcd031c45e03190a90edc3be0ed4cef49a8765339d11e45e40e3038811d336c48e121847e3844ccf08181fe1294a5b21f910a2969435321cc8633642532378251131c4c612d4cc7120911d324d1e627a4c873398c9227a91e63334bab0af80392dbd10a06983ca21b84152d4c0824504a7701c8321204c8124624a370d8837522bc72e1b084c6462481329d89e1178c8de204438717888ae28d8a4d0dec37a0e183823f890061078fb11f0c7c218e4b4b06781c12b3c8660f64abf085898a1c882b11e8c7a22014ab704885cd2acc13e123829244193ad2abc2020ad814a0a84aa31d1874a3d64a9b1af918d1d0c25a4dd44f31d081064209331039c0e60dc41a306884f21974a8f132929e08482b1196c6d619643b70bf83b52a2c0d20434a6740590220ce9011147c7ce1474a3b1ca85fa1da4a371d5872a4b64a2747a9225287c47e431498b22c8905122c48a07d892309691d105ac48209b86be421927e26290ba05a8ab5206d16e44b94391b8c7321d9429709b84820a4412f0a58a4e04b46031aa8601199c6be3d340ef20680ed0d4c6c6460412f04b85f228784e61ba86e219982922488351288c5fe4b54a1f17c876a0a58a4d283c6fe4e0429708b90ba04b82960a4868645c497744684e51fec45e25d47f31fe87f1273c4520d749bb123920505cc3be05c47f31fc878d268c50e3bc498b07893a91eac84a1ea4987208943d02ac0aa42b497b42688f5180c726191457315c8602168497703190ad24ac53a01e82491eac5724c3468309b86811d7c572180915d1a0c12a4bf464f15c850d0e3c45e0e34547229913114bc8a226145271268ea1148c9e245292d5125c49612c44c74b889e1125d1664bb89d90ffc896241428b4718651099c2e20b6844d091d12e27a423f29b84b1064c45228e418711483ba3a141470789401044c03a0448f4a00e81120518ec20618f464d98dd9051c03a044849635881863d18f4a376906e29589fa29490a2115820646b8f2a0648f3629090ea29390ba09687261ac8c52185826619381a64e990fa08f8e9a1a4807a1fa88ba1a090f215083e217a82460518f3d099c616081845646b8f2a09686b215e81a609993a61fa8e99099c456069864243e823e1a4807a151853e17a86863cf8aa20a241931ac917e17d84e206993a608f8e9a01e93b9061c03a0448f4a37687321af876629390ba0968ace044803a1258d6237687321af87662958a4229490ea29390ba09686d6081824e3a681863ca87ea232868a2db828d061c73209680be48e4113099803a061811206486161ac887e1ce8efa4428aca2818646137835b046829b20d859d064c616096887e1ce84c641b411309985262a3818600e852e37186162d58b4e21f873a1d6829a36781f622883fe1f587ea36380ba11793a606581920d6838e073811201980210ffc6b218888ba2318a9a2ab8a2a45285221d8429b) (packedGroup 6 0x3b19146069886904bc73211f90c612c86ba27589e23b190ea45291461da81a617c886a32f41031cf810206e8279026c2ee117834d022c13e1bd40871178d31005c7d621f8669003c0160038b1e02281122fb828630482ba2d189ea29390ba41f8bbe18c84d64de86da021408b0038bee0058b1e2ba8c1217c8099021cbf217a873204f848e1d040170038016304401b22881ea28a401704b86be0038b1e13484d60058b0a006808601e808a1d98a5606d886e0778c021b4855e19787d650641df0038b0a2c7801a12e81b71af800e02287662958a42135928e41d88aa2ef88960858a92300925a2d1408b1cc8b45021cb461af84d21cc89ea33b8a5606981b6290916a30087d21b48a7a22a401b2fc8bee2c2801a1f58b4617a92d6295916a29092662e986be134822201e853202190764a388962ef821611484a20d7840241840872d1873217a8b0a4b58a5242886be08885321928c02295916a29092662e9807a1f584d221b808619881a64d08bbe11482ee0d7408722d873217a92d629490a21af85321928c02021808a1f887da295916a4438a02293822e2b584c21d38c162fd8872164856e4da8596089882603481de450401b2d185ea4b58a5629084d244a866a4ce8c0221b81a60068661088c5ea4b58a5645a8a4227e87d208888aa06d8c021b2801b1d38bf615b8385005c12e0038b4627a8a56290873207f86be13487861e2801a1df80160ea88c24a388962ef938605c86da3008bf24298bf6115816622483720558fca410838241543ab0038b4627a8a5629081fe1af83aa23288964e186d630084bb21f8c150eac86e22d89ea2958a4213486ae3008926305438729889e6293822e33984be0e5839216d42932a18a964d0416b21f88ed04bc00e2e040cf096829102fc0be42b40cb1ae85ae08b8c61026c48e04b408f1218ce5016c732480401f069886e0ea400f026808e2c7805a13980ce003826227a87322948a6243a89e609f918a069801e0328bce4df8385007c4d2197886e4a28bdd003c6be003801e0068016233847a12e816a2bf44bb41e937e2cd8ae217c89764fd40cf0338b750f1c73a15040cf01684d209884ba033873e2f68b2e11e907a4df8bb62be83c612a89d643a91ba0a08c5a03d86120a645431ac88de21f8ac1033c2622f68b2e31c847a41e937e2ed8afa0f184aa27590ea46e80ce31644bb13984d21508c7212e8bd9150c262256913a07a8bdd139c6da1b480ca2dd8bda2cb8f1e31c40cb003801e00680160328afe233816b22b8b7d032c9ea2948a6243a89e64628b0649e8bcd016c4d203284e605a86d201685422c8838615692122c04543368805b003801e00680162bf8b3a1c989722b2805a2df416b3248afe22c900a0ae8b3205a81122b844e72dd88b20988b2e13986d231c913a31f44e740290da2e640cb18c84d603244bb2d8918a06989da4c4865d0eacdb6442439f0d68c850e1c63213589ea2948a6243a89e649e918a0d68ade0328ae50d6c9ea047ca622798f75032c6da4de409b023809a2d68c92315409b02380ca0d680ca0478b1e023872a15b85ea0268bfa2ac8b31026c6ba4f08a4e08b85ae20e936a048878600687820058abe0dc8099047c08e032811e0d6c6ba287411f2c7808e032811e17a8ae211f83c212e411f1ae84d228781662d740cb13480ca316811e059c6160d6411f2c7808e2be813204789d208b852220e8afa1e1801a1e080160dc81560f093b62e68abe0c98fbe0e78fb5047cf762be40cf1d3938d032cb1e023858217780ce2be861e04780ca14c8132134801a00581563f340cb2c7858218785de0478afa134800e006801605980ca055813233c4167177850205986c62828a1227e89e614e84e231c81724628bd9059c5de15b85024b3411f2be85de15b86c6140811e15089f208b92cd047c5de1408afa15b8582003801a2dd811e098810646e896608b81663eb417318c84d61b59379033c5de15b85020338b9a4fa8a12263813e0a540cf05c82b62cb80ce177856e14085ae16c883a04883862af8bd90e1c8a211e918a07a89d226b92a505cc0ce177856e14085ae16c878600683720ea839a3fa40cf39b8a11026c326177856e14085ae16685b1023cc421af8b1e0268aee17c81722eb906a1d88a6225080ce0238b15033c09a2bb81722eb8b1e31086be17c906a1d88a5627e92223068a4229484d218c84d61b6937a2f1925e4a387d615486123078b5621b8a0243a84d209891021d181a61909021026cc4205c8b1e13487821df838613988060268c522979289026cbae30687ea00380162c580ce0ae809a3e744e70e18b8a2cf8d550e1c3863068b3e1868b1630686be13484d6314872e2928c321b4855601e928a2a58ced0e1cbae17a87ea314871e2948a564438a4227e88864008bc60268b162d582b64a0910a21f8c3105ccb1e05c8aee0e18b161398c41166c3ae0e683aa40944e7134855a30685ea1af84e641a8761139c4d21568c1a17a84e6)))) (q (q (packedGroup 6 0x1cc0724ad8abe1c487ce18e407312881fe1f2841e0c882b201c87164de405f07e8306049807e141805d042caba42e89be50180cd03bc2522db9111023c0ee042812e343848e09682ba35981120238c8604a83c217e81bd04bc0ee0ae810a09a8e561b38a1e38a40ef04280ee350847e359812e16c89e903bc10a03b8c860f084be27489d627889be43a910e45289ea3c58f66093826211f9112442874a23791ba0d140ef03b8f1602389ea3398a4e298847608b89e612f83920e593523c3884a183814e17440ef1b3839e03b821612888b211f826228784b23d989d2275874a23789be43a910e08d846a11988f603d83620f2882211084060dd439f156824d0d1c34623d410b356810a3d082ba178410b3d0808e3568ef609887321d486ce30b8c263d1928a50e88de21c887a2938a5229589ae26f90ea4438a4245a933244488f603d858604280fe06a8822209939a28b867a19d839e3ae821612888b21108452232822a3a487de2d4439f124842e0c1830a450435b04c87561b3934a17b8502255822e1bb80190d1c1aa187424f31a8c6e3c580523d9412f359812e35040770ad824e1a492ca11680ba08191260e381ce08293be0088436052807508dc2620a0405322881ea1d28262237918a11e8b6226c89d227589da06c81aa0f489ae26f90ea4438a4245a842e11a933244288f64b7929201480d621e880e16540ef3a980ee3b841970d1925d02bc3e216a408f135808e06380ad047c82215240af2d98dd206582361af835a1288dfa02b8c8604794210d6c6be3748dfa35f826e12088de4ec42373748cfa1b08c5e37e41973748da62048df902bc27a02b418f023819613584260d6818e0e74197135808e109854e20d8f4650e8a5243a933203d8611063c61604682b60ea819608d818d153c08e03b855a023842603b821e09887323d188de27a928a2938a5221e89be43a910e444828223d802e12484f311a846620385922d2418f20d861605982b621a818d0eac83607f8616059811a0ad859d0d6c4d6023842615384f2321835a0ea8e3d13cc836106821e098811a18484f217a8e59167d1ae063c18e1674613106821e0988f4617ac8de27a8a4e29489be43a910e4e6824211d91f5153c0ee1568e3e2068f45063c196063854e13d88610eac3aa27a4247091916d167c94e0dd454712684ef2938a5226f90ea4438241109c42602384d617a86c2287917a29390ba4be8a5645a8a42294910e43a89be22c82621cc8e3e08584a23d18282237928a23d80f621b882213b84524e6844113bcc2a3d188de30c8e924998f22184859e13b84a24e688a6151898a21888ea1fc461f1e688de098825211a8ace0da932917ac41a1cc8d5a11f87be1d985b32938a5226f90ea443824235a45a30d99141139cad22d2442702380ee04b84e645e8a524438a4e26f89ae07a82621cc8c2630b849243988a210b84260c283d23d188de23d846a0da85b104bc55a35640ef04b8eb9023cdba02384d63bd80ee38a8c022ff89ea29889e64678ea612880ae4738c8510ec35e045c7fe1fd913226240af0ad861608280ae045819503bcef6123825a1cc89ea29b8a4e294920642e90ea3a0843a0338c8604880ba09691524c6408f36e808e1358d423bd89ea29889e617a84be339847608583c20ee8c863a086160bb8836046837603b85a21c2870e26284f60ac45eb3bd89ea29390ba0518e29178c6c238f81e2463811204a8c85172ca521b8408f3508ea636e808e3bd427309b849a09c92f9136c47e09044d73cb8f561af8f062878de509ac11209a8c85090c252442911209093310a8c4da0a840cb39f8e8639e80ca39d42a3135800e18385c903ac0ea0a845df1f387ba06d45d716e841e0ab45b705485d5080c26217840ab08080a916cc79a29a45af2a08829166c052165c7b6450459320a87c6254456f1fa92e60d4455f236880a23d452748688c9127ccda14984921278e25149c526385455b11e90310bac45e35340331e780320ba45572238651154c2621d29416442454b03d8a35150c262434868110fc43e4424533134935513cccc627a44e71b0847a4314243067802e2478acd01bc7ce01b40a30288241120cdba1208d7d134c74a234870a43a910e09f926e23c44c32378262272846912ec45609241931f2819218e440320b83750ead12e1a0438709693950dcca4245a92650d0c87e4fc404f17e84f1009c026013433b1b39341083c736083433723a881d0ccc72a1aa432f1cc8aa109ec96a003423f0758549089c0c21a742234c5916d01bc32601b8a7d077c1de3e8902a0d19039077c1de0cd833a3ea41df3e9833e41341b707781b629941df0d0901106dc32e0cc904d058ce5621f8e5d04bc7320988da206d8cbe04b8e1a1208a6e27a84b62938a5242e90ea058829504bcda206d8cbe34a82621cc847e3dd83c227887ee4528106291812e3b38ec61938ed506dcd2a098873206d8e1a120823d06dc47e1cc84b243189d61ae90ea) (q (packedGroup 6 0x15280623f4835e3b880061f58802188887e13e8eca0598ed20d0820e2858eda0a58ea905ac00a17c8ca63978e1e0ee88a238282ee11780ba152835e39587d60f18e2d00cc1821d6825a123848a2f48bd63b9874a0e189221fb84b604d813a19b867a1a281ee27489d627690ea428910e290827e157802e245890a25289ee070887e4c7816a22e864623587922c68031060c00a39785f20028e1e228848612b89da290892639586d618b815232984a615282ea3824173130856a173416f0028e5e10684be1368e2d054d1560028e2e05682be17c8152002847e0f085f205682be4a08e561cf8e5e05890f5054ce2e11f8e1e1298f7e3fe845e1038e0a4038fe605886d60c6410307383e245840ff0bf8e85004c3ea458400b00285f2324893603f8076484801232b40ff24d89ea29889e629490ea1cc80de0ad80e211793a60e381a607380ba07f82b6449827a0b580222ab814a095923606040e327a8a62279919a4848e61037d19a32d40130bb84a211581fe22c844a0c5821a47d83e60998011010c86e470400b01085f211584a243583e60b880ee22c807607f800a0bb821a0c58013037884e212835e00380b642c84f600440df11580ee0c584a222c821a0bb90d60f983e20b880764ad85ba2af871a23a80e60048152037869208e85c6217835d037c1fe402824d01cc8ea1c281721b581d6155401300380de100400b11584a243583e60f883ca0b880ee22c807607f861201c86921b586da12f89d643a800a21185ca10783220bd82b200180121de825603d80e20a085821cf874a111400b277893e27590ea18492b62af870a234871a23a8122039863a01987761e08102176885a002875e16d832e00882f20dd80f608d816e334400b048815603780fe00284fa169410304885c605580de03f800a15d40ff27489de26f893e03f826211f846503fccd23c492263c240c73fb8fb213d9005010c0423aa861e3b9404301085f203f85f246289da29088a20ad81fe04080ba22f82ee11780c619985660d7410346289d644390ea27489be11e82620ad81020ee8e9e237854e11a84060de410346289da29089d644390ea27489be11e82b63fc840a101886a1538f522218e9d03fc8a20ad8f1a46689da29089263c5862e22f86d63a1831a17a406f238836a11a404316a88a2121919a27489d626b89be43a910e18380423348af22bd8cea1588252444933213c83ce00b80fe139404317c83c204082ee11784864128ff20a78fc23e4919a27489ae07f890223f90520eb922a010902a16383ca01b886e08c8415040c3c212188a246689d226b860e2768a42275910e43a89be26785f20b4826246e84f231d8c7a3a78f5a0bf888648a80423d4858e14983ce0f4864e21b87de1f98f6213a813211183b60ec810220f85a113cc2621d288de15884f10b4c3c246689da29089d226b84862288f1a3a189260bf88863c5922a3c086d6075858e18a886e3c286520b487061438f1116aceaa3308f761368ee50b4c3c212188a204c922616a893a1a182d1184c3c20ee8cb1183c30618345f317c85fb0a18bc9062c85206245f317e841a18c89ea2938a5226f90ea44385f2344861234145f31af8a1e12888b208582662c285f2484859234545f30b08c8216e83c2214884a3fd85f234f46331068d6e351861f13691bd185c3e604580af086821602b835e4239125136c9d227589be43a910e06684d9184ca4a13645fb17e8b2a2c98d6e3518d2e09888de46288a211e89d2275856226b89be43a910e11a8466444933215380d60f3802e0bb81c234789460bf890a183c1fa10b44f3444933244288f600b887a13c45fb27a8a6227984b211f919a34845eb0ee8fdd179c19a1f58aba0f190ba4f745e34438199174d0b64a3457715d87a5049c12603b458f228921a23040331638031172c846210884a003878d16cc6ce3e642931b3829116ac5e6289401b1b38019104c62a10484e912ec20612e41470518e31167ccda12c459703d8571155c5561e3454b07586d6117854914ac52a02140a307f82b644980a1045c8b208584a2099811510ec4520bb93d2110908e0f98439164c4520bb93d211083e2164908e44985a9164c35e21387f64ad44d720c84d5153c2621d288de047d33211a811e23d454b02182ee02e8529080c74a080411b046818914fcc863d3818d141c57a3dc90ea19b85c9135c2f60dd44830418a3a3d38a521be8a02419428b1c382560a2444f137853d007c62a00784e9111c18e3d944271d592d9108cef24fb43ef0a78fe10eac90e24481fa142868d0e7c31a40a434711182db1a987ce29d42d70b682d60d34077081845622c8b6a12880ee0ad82ae175814e00380750a5d0ba4bc8ab60a542eb0bf831a40b407f43a89c201f426b17e8106108424f06f8021018c7761ff806106fc1d20ba412f08584a222c80ee0fb844d02bc266114844202b835d049c3ea11340ef22c84a223e40eb0b784f603a407307f8072112407f44380ed) (packedGroup 6 0x1401700580063688051005c05227a8a62279800612f8ce600582160208c1648483c20df83963a28cd6114809a40180ea3fb4083014800600586ce0208a1e02c40c70bb845210540b3001821e0ae803a33989ea29889e612f92120df83920e58e0211480c5020c00608786b6023805233989ea29889e612f8016294910e1cc86ce02c8a1e02040b300588b20018ce611d821609982ae43285ba212884e022800e175831202c4083087821618b88b20b0827a026808a0b686d20ee83960328abe1f08081032c8462128852107815e04680c9020d2b62af88d205f926223d405301480820148006436801622c821e31f8e5e11f821612c89d627690ea290916a49e808e03480de02240d312884520348ff9037c62e3a782da49986d23d4408300190da0988016106821e1d288de02082ba2e48b8e2e5847e46f89d227589da26f90ea4438a42094846a444823644283ca0d8836a06a80f621b887a21c88a60f689aa170889e15384d6239840617287b2401408300588b2128821602040d302682c102cc1920bb80ae055409b22c8216128826610e408b08584a222c8125020c01611f91be27489d626f90ea443825215383ca4db4053001821e014808e1ad8f19014cf1a001821e01482ba00e8e2d014c08211d874a18b801622c800608782860858c0a304809a12f89d627690ea4438a4245a80520228e864998f021b485160a282da4af82b204b82c205081a1022c21622c82ee1148ff211086160b040831d2801600184b227489d642e910e4d3805238b80161068006128808221e809a412840a3f581b2022409b3048c0a08584a222c83c20ee8cd21648e85022d04a0fa8406411901a26483d5020d05e0619059014c86e223888a23c88d238b92b630285c9005c00600586ce287801609880060148ee62f48bd611f874a23791be27489d627689be43a910e290916a094846a09f910a0678ace21983660da81b221e89a626a891a170804a07987ae22787d20c988e601e80821f5803239a405300186ce22881ea462847a27489da26b8a4245a842e0b2925e4a482fa0cf87d601e80320018bb20148e9d00cc2ee0d5401700589ea29889e600184be339847600c8a5645a8a42294910e43a87321b383c20e583920e2808a0bb8cda3ab8bbe2ee80de02980b2001821e1ad808e0bb809a102840e034870a234872223a865223d869a20882b2039837605d82a5034d29e2a382560a282821a580f6033c18a24140b311c835e2138fc5026c09a0d583ea10388a603340a701e80b2029822a08281da42340cf1f5816e22588e5026c34e3f8817a3ee408b038801500cd19e005ceaa00180160bb81ea228919a12189d227689ae290916a10b88e64a482fa1f5807a0d5401707a88a2466848627489ae03f842d002c3fe232400703485f2022845e00189ea29390ba002848e0338122096828e1a28a562908a5243a86be0bb801602e82a20b5809a0d787d622e886e00c88b21fd863605b40331c08431005c10e002c01611f800627a8a6227980161568a5243a910e29389be00c85f2058873245181a6428800a3dd815204293e61158ba22e78caa3938e5a22c82ee02e93920d787f6059886e18d843205b4167180833213781663944163001801615689ea2938a5244390ea26f800a33680323884017058800a05a85f200189ea29889e62958a4238c82060bb801505bc7f61ff85ca241401711784be0f08c9e02e876e0d7801638a416b002800627a8a62279919a3844163001800a4848e01054d206383408b02281520ee80061af800a2878e01054cd4a001410f0028ba9042c45a1b5842247740d300189ea29889e6002859d022d1ca001c15200285f2001841a081845622c8b6a034810e0968baa0228c7e0ee8e9e0bb93d202e834e0d7876e0c587d61fd87fe2008f663d486661cf884e215898a10d810a058886e10c863607481ce1e3802215f836e0cd4163191940a231410b13784e20598f59022c5f2115820605880ba1db848e096816a237808a0428199022c74a096875a0bb807e25f828e033808a19e81220e081723d7416b1d28f161ac887e0bb835e1f588023c0816a19188c6285868a354416b13784e20598f09058c41a0ee861e3a1413f11386ad043c00a17c8ca63978e2e1d283ba098847e38282ee02e835e1db87d62008e5605883c6392819a296820219f889a2b281ae06e83da28c8a0615489a603693f204340d317c8206115841a002816e0968baa12380d205a8e9e02e876e3d9873e17c8e9e02e825a4e584b6048813e2758f6243a827e06992c6212918505ad39612a812204f89d23d890ba212828e182866e4958f51034c48e09685f21d289221fb939612d81ee07c812203489d227589be43a90a2443827e069802e02f80323018c0e3c0890a04f89463c481c20d087aa3c240330668241001c15200285f200c816a1238baa0018ee60ee88a207d907e3a789820bb845e02e89b64d7834d001c74a43883ba39a82ee11780ba))) (q (q (packedGroup 6 0x68c8e36c8cf60b080a23678067128821602285ba01982ad028d43a295916a2908a4e26b84924b792923a3812e1f5807a363804b0be8031006c00a36c88de43f80d218b943a295916a2908a4e26b8b562d3872e0048cf60068d9e085808a22c805636382da25786d2371401b12492de4a4812e1f5807a0be833e00c8d8d002c72e0028be62fb804a34d86b645e8ef629490ea0068ea2128821602288b2028845201592b20fe80a5028c62e1cb8e720b6895e1b48ee9015c8b212882ee114802b02b92b20f9816d006c04a34d917a295916a2908a4e26b86b63bd8be22fa875210688a243992de4a481ea0ce886e1f5807a00a81aa0288cca03582ee0d582fa04b842a11d83de26980ce1bc825e006805624640cf0bb835645e8a5244390ea1cb80ce06789864a740d734d841a18b872e1af8e72118895e0bf81963ba86d20e740a345e8a5645a833a0698a424d28eea1b4862a0358291012c72e50e8a5243a90a2443804a3a884a201d91f633283fa03780b23bd90fe1bf88d20a091ba26280f605a8eed012d43a2958a4207f8bee2f986be0128cca00480b24a340130ad81fe1b581d63ff8012028404b228943a2958a42294910e43a8be22fa872e1af875201280b23bd90fe18188ee22e86221bf88d623681ba06b87920a091ba03e83aa16b404b228943a2958a42294910e43a8be22fa86be075804a39c87fa3ba80de21b90fe23b88ba1bf88d623687921f691ba29a40df07586d61ab915a035c4de1208eed012d43a2958a422948a021af928e221886e3ba865a0618706268400f3ee890240f839a40a400b09886be50e928a2928a4e294886e26f90ea443800a087800e09084760128eba01d853d012c1fe43a82621cb862e1b586ae134828a41c82b20ad81764de823e01a8989003c21e1d4872e50e8a4e0508a5243a9112098828200b89be26b928a21e887221b88de0588a4a1af88a200384760b3825211a83ce2d280d6251860e242400f1cb826243a82821d4800e063853e16182b61248f7a055400f106821e1d4872e05090ea44482620a0802e26f88de1b584d20a28a8e124806e0b3825211a83ce2d280d625289161dc830607e850a3e28a29002c7521cb943a293814229490ea44482620a0802e44389be4a2887a21c88de0588a4a1af800e002847612882ce090825211a81aa2b3836220380d626989aa24685c201281e61eb889e0c3850a0c98a2a3db829e2408f6a3e3839a3ed400b0038a4a046872e098943a29490ea0a080f644481a629389be2378162208928a21b800a085808a0298092175809f0278abe0ac87ca05781a1029c2160b0818216e806743280664d1409f052817e107809e21840930bb804f1148671002d43a29490ea44481a6295916a27e928a1af8d260028cba0138eb61d3862a0248eb1002cbc23498bc650e8a5243a9112069872e098828229388de05887520028e66118895e3ac862a3ad858a16181561868f95002c72e098943a29490ea0a080f6295916a29088de05888224a2886e1af82ee0dd80a606780ce1f580de13d8009003c7521cb943a293814229490ea44482620a0802e295916a29089be26b928a21e8872237816229286be10688a200384760b3825211a83ce20380d60538b4a251894a28f890a26587ae0c2850a01281fa05c82c60c98a2a34682ee3e1414f4b79292166812d050c4ce1898155003c8a2292811a50e8a5243a91121cb82620a0802e295916a290928a21e887221b8a4e1af875205092de4a4800e1f5807a0b0814e11881c9053d43a29490ea1cb814e0a9869a08485321328031053c1821c8929e00c414326f82622378b122c3849201b825211a83ce2d283662518a3e24287ae0c2850a01281fa28a83263e2400f1cb826250e8a5243a828203d91120698a5645a8a4229389be2378162208928a21b92de4a487d601e819e11880ce0539306050814a003939a077916210582f20c741cb1248ff9033c72e0a080f606882b21a686a214c80cd068c7220a28696033419f43a828203d82ee0d583760678a8e134869a03782b1067c72209d828a0b793c900dc21e0ca82ee117901e3f6803607290c20b9419307586d61d3862a45686563c9886e10384de1b185ee14088f20928aca01e89fe14e418b1b5874e18a915a1958f2a10384de1408929061c1d61b586ae45684de1d18eed060c2aa0ab869a0a2417b1fa849505dcd9e32e8eba01381d61b5915a3ad4173228830210b416b21486b221f92a219141670a18d55024c09217f86c9058c97a50e4157237826228b41533918006361408f0238df9051ccca0018c8904cce360018d79044c112342412f22892a9049c5e2275412310283f6110411b0238dd1043c73a4c740ff33880963ca40e73af82fe3a540e30388db21248d9d038c47e1218d99037c81603940d321f8dd1032c11238940b33bd887e3bf409b0018ca20418e39020c86e154405304c90bd005c7ea2b04007020805227a8a4e42e80061b380162878146) (packedGroup 6 0x3d2800a0b08066006ccde3758efa0988d5e44e8f423af8492006933246e80f63cc801e1d388363c985720d68f39006cebe07a88a2259896e26b800e039842d002c0023758efa0988f4a357913a3d0862e237874a3108c3a00284a2085808a22c80563a585d60b686d23c987ea10f886e0dc896e2b1933223d80f6208809d002c0023578efa3758f4a3af88a212481ea0028f262588e960bb800e09888de1d289c625b8ac6047400f07a88a2290916a26d92de4a4842e1f5807a012400b0008f4a3be8dd63578ebe124826244e8f4218b86d200280e6118831a40d83ee003400b0308226200851200c4003000800a0018dc211f86be006802e326802a054826e4cb8dae1158026378817a36582ee02e835e1f58495009c0064cb8dae081845602f81d6009402f11f80063dd83c227884c645287261ca8a2237e8dee1048de100ac01a000800a0018dc211f8b7e2de8012009d12237e401b000800a0018dc211f86be1d48d0243684b24488d8627489da278808e26f8a4245a914a1d986ea1b986de1ca846637b83ca1048de216c926636b8d9611492b1000c00a3768efe006815200a805a3b08456081821e12682621cc8c4631386be1d985062938a5229581a642e89be43a89fa1a093020a3806e0a08ce204d813a1a181ee00b80be243890a0008f2a24c892e2518a8a070833213885f621d888214e853617087de009405b0918efd00ac00a3bf801a054849a3769246358401b0028dda006802a3b08076338845602281fe22c84a2048803a3ca85fe3bf826231491f60fe80623d1826a3cd83f21cc8c4a1af87662938a5229589be43a8a4227e827e0a080f620d805a3a680fe15b405b11584a222c821a47d83e607f816e27383764e680b623490b213d92b500ec8b207f86da4f980aa0b683221c487ca4ad402b002802a3388efe12488a200681fe37682621cc8c4631386be1d98f4e2938a522958f3626b89be43a8a4227e806e09f8282069802e03d80fa00e8f4606b805a3a6928e497860e21d88821f79141016c1a612489be01b8a4226b8c4631386be1fe8f2a228860e23288c200087961f68876170403b1af874e1048f2a17f818a3cf883615c402b006800a3768efe09882b61cc86be1d98a5229590ea290827e069886a4e98f2a2218e99006c00a3588dda3bf82621cc86be1d98a5229590ea45a827e0a0805a06980f6023801a33882c246e8f3618a8f2a257934a3a68ec20bb821616e883603a8375006c62e1af8766295916a2908a4e26b8efe3128c520068ec2085808a22c80563a682da25786d23ca401b22884924a481ea4b7807a10b87d60be833e00c8e99002c01a002872e1af943a2938a522958a6242e910e29089e601a802a00e407307586d60bb80ba042852900ed19a0018d7236689ba00e848e0818d8a0af82ee02e89ce1db87d636e887e4c78a0e22e406b50e8a62279800617e91be35c406312884560b888b207f862e1b586ae0b6823e013c31612891f60f988b207f862e1b580724de851e06f92b601a85be146401b50e8a62279800a006802b4799439006d19a0018b462d08d9a48384a222c84be36283c20bb845200a8145002c00a0068db235d88de09b849a43f943a28680d22938cf618b86d607590ba26f916e0a3846636781da0f2845622c810a0d1401b002872e50e8a4e29489be43a804e087801a01888de0988a4a4cc84ee05880f611d849e208939a47d4063002804e006943a2958a423898ea2115820601882be3328ffe04a80b222a8a99018d43a29490ea0028e2615e872e096828200b81a6013801a3a882061158be22fa8a5627e8a4244390a21af815a02f8eea0188e721fa809202c8ef643f88ee180833222e88d6236879e1a2889e2a6891224c8a89024c20622c845618b86d64de84ba0d184fe01e83fa04f40633a8943a2958a4202e82ee04289ce02c81c5006c21e50e8a5243a8a4e26f90ba1cb8752106801a12788de098881a4a28a4a05091124cc82520b3846a0588e3e2e18b8a21b887221e80f600b83ca2d28362203882219688a6251870628f833613587ae1e3404f50e8a5243a8a4e26f90ba1cb82ba01880a2237928a29291124cc816204681a603d882202480a601392fa1cb809a381862a2578131029c546342404f0bb81a621b8262013849e4918e15024c72e2378162208943a29490ea4cc80f644481a6292811a4a2886e09882ba29389be1d481660448e160248e062578e3613a8e3a16285861868f8205540a338980ca34d89f6332406350e8a5645a8a42294910e43a8a4e26f89ae42e872e1d4841a12784a63de801a2378262206928a05091124cc81560b3855e342887221e81aa06c80da053401b4a58e25002c00a36c88de50e90fe2938a5621b80d226b822e290862e0068c8e02881fe19686ae1b587061c2870e1d3806236784a208f937a3b78989018cdca10688a2124803e36382fe221842e37186861438052373403f07582ee117876e1fe8062424803d028c00a)) (q (packedGroup 5 0x4820611588b2005800a001800237f8d9236f83ba11f84ae275910e0668df618b86d64a0802a0b680ee0af40130058002002800e0018dfe2dc8b7636a8d9236f80e222882fe481856227489da37d89ae08b8a421b581d614b922a10b928e2218d821a1886e3778012196915a325870637a850e0148df1005c002002800e005845e22c82062da800637f8b7636f847e0068c964ed83c236084a2022812200e804e12d812637d401b0018dbe0bb845e01d80ba360807227385e637d40170018dfe36a8dbe03888a21588df61b581d600d8cce02187fa3258dde0f086c6174886e1ab915a00f400f000800a001800e00588b237f8cfe3648dbe0ee847e43684ae36089d62768216022910e290916a0668df6499862e37786d20b640170018cfe36a8d920389231003c00a001800e11488b200082ee2dc8b7633f8dbe11f90da36084a24ac83e604580ae41283c2325400f00280020018cfe36a8dbe03891be00389d9002c0023d2800a0058cde3be88de375874a0068e421a08d3a150897e04181a64438f324c7910a0108f41006cdd63be8262237874a3108c3a07f801a1288456022810222c91f604883ca0fe83f200e80623c986663d0887e04385520808aba2b28ac603d810626f822e27f8a062908f3211b86460d883a20e984de1488f3a03c801e3a583521768299007c21a00880b6011401b3be8dd63af88a2124801a0398e960ef85623d080260078f25009c8861fa80962aa899a0d2401f09888de1d284123cc91ba041896615489ae21b842e196867a1c184261438f39006cefa3af84922288dd609888de30d8c3e0bb845e01f8a9e0068f4221f86b2296810e154820222e81a606e81ae2ae8aca03e83d21fe89be3c9806e1f887da0179141006c1d61b58efa2378dd61d2801a1d38836456819221b8f3a1658551006cf3200f810602086ad005c00a0008f4a3758efa09888de1d2801a390849a0078ebe11588b208180263a5802a3d0887e1ac8a5a04382020698aba0f280be42e90f20058f2500ac206115862e1b581d60b6834602f83fa0fc86ae17787a206d40273be801e3af8456390849a3758262237874a0bb80ba01c807e2738f4225f87d621f86b20a3868a2b0401f3908dd645b8222260887e26d8f4214b8e961178071006cc4230e80760048ebe3d088a2158400b0008f4a0028e423be8d5e4be898245a897e44388de09c83ca375849a1d28a7206981e2059910a337801a21b939e0318e95002c002) (packedGroup 0 0xe)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16470 : (runProg 6 (evenMask 217) (s16470,get4 s16470 0) p16470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 2000000000 in
set_option maxRecDepth 524288 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  intro h16 h23 h28 h30 h60 h64 h78 h87 h88 h93 h120 h124 h127 h128
  have zu := m.upC
  have zl := m.lowC
  have zp := m.poolC
  have zb := m.bitC
  have zi := m.pinC
  have zs := m.sepC
  have zc := m.conC
  have Xaa:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Xad:=zc 2 (by decide)
  have Xaf:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Xaj:=zl 1 1 [3,5,9,17,33] (by decide)
  have Xao:=zs 2 (by decide)
  have Xap:=zc 4 (by decide)
  have Xaz:=zc 5 (by decide)
  have XaA:=zs 21 (by decide)
  have XaB:=zs 25 (by decide)
  have XaC:=zu 25 1 [24,17,57] (by decide)
  have XaD:=zu 51 1 [55,35,19] (by decide)
  have XaE:=zu 5 0 [7,1,13] (by decide)
  have XaG:=zu 62 1 [63,54,30] (by decide)
  have XaI:=zu 39 1 [38,37,55] (by decide)
  have XaJ:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have XaK:=zl 26 1 [27,24,30,10,58] (by decide)
  have XaL:=zu 54 1 [55,52,62] (by decide)
  have XaM:=zu 6 1 [7,4,14] (by decide)
  have XaN:=zl 35 0 [34,39,43,51,3] (by decide)
  have XaO:=zb 7 5 (by decide)
  have XaP:=zl 11 1 [10,9,15,3,43] (by decide)
  have XaQ:=zu 41 0 [33,57,9] (by decide)
  have XaR:=zu 19 0 [17,23,51] (by decide)
  have XaT:=zu 3 0 [2,11,19] (by decide)
  have XaU:=zu 30 0 [31,28,14] (by decide)
  have XaV:=zu 57 0 [59,49,41] (by decide)
  have XaW:=zl 7 1 [6,5,3,15,23] (by decide)
  have XaX:=zs 37 (by decide)
  have XaY:=zl 13 0 [12,15,5,29,45] (by decide)
  have Xba:=zu 22 0 [23,20,6] (by decide)
  have Xbc:=zu 3 1 [7,19,35] (by decide)
  have Xbd:=zs 32 (by decide)
  have Xbe:=zl 59 0 [58,57,63,43,27] (by decide)
  have Xbf:=zl 9 0 [8,11,1,25,41] (by decide)
  have Xbg:=zu 38 1 [34,54,6] (by decide)
  have Xbh:=zl 15 1 [13,11,7,31,47] (by decide)
  have Xbj:=zu 23 0 [22,31,7] (by decide)
  have Xbm:=zu 5 1 [4,7,37] (by decide)
  have Xbp:=zu 39 1 [37,35,55] (by decide)
  have Xbq:=zu 18 1 [19,26,2] (by decide)
  have Xbs:=zu 27 1 [26,25,19] (by decide)
  have Xbt:=zu 55 1 [54,63,39] (by decide)
  have Xbu:=zu 6 1 [4,14,38] (by decide)
  have Xbv:=zl 35 1 [34,33,39,43,51] (by decide)
  have Xbw:=zb 9 5 (by decide)
  have Xbx:=zl 11 1 [9,15,3,27,43] (by decide)
  have Xby:=zl 41 1 [40,43,45,33,57] (by decide)
  have Xbz:=zl 19 1 [18,17,23,27,51] (by decide)
  have XbB:=zu 3 0 [7,11,35] (by decide)
  have XbC:=zu 30 0 [28,26,22] (by decide)
  have XbD:=zl 57 1 [56,59,61,49,41] (by decide)
  have XbE:=zl 7 1 [6,3,15,23,39] (by decide)
  have XbF:=zl 37 0 [36,39,33,45,53] (by decide)
  have XbG:=zl 14 0 [15,12,6,30,46] (by decide)
  have XbI:=zu 22 0 [23,30,6] (by decide)
  have XbM:=zs 60 (by decide)
  have XbN:=zu 9 1 [11,1,25] (by decide)
  have XbO:=zl 38 1 [39,34,46,54,6] (by decide)
  have XbR:=zu 24 0 [26,28,56] (by decide)
  have XbT:=zl 26 0 [27,24,30,18,58] (by decide)
  have XbU:=zs 53 (by decide)
  have XbV:=zs 6 (by decide)
  have XbW:=zu 35 0 [34,33,39] (by decide)
  have XbX:=zl 11 0 [10,9,15,3,27] (by decide)
  have XbZ:=zl 18 1 [19,16,22,2,50] (by decide)
  have Xcb:=zl 27 1 [26,31,19,11,59] (by decide)
  have Xcc:=zl 55 1 [54,53,51,39,23] (by decide)
  have Xcd:=zu 7 0 [6,5,23] (by decide)
  have Xce:=zl 35 1 [34,39,43,51,3] (by decide)
  have Xcg:=zl 41 1 [40,45,33,57,9] (by decide)
  have Xch:=zs 20 (by decide)
  have Xci:=zl 47 0 [46,45,43,39,15] (by decide)
  have Xcj:=zu 3 1 [2,7,11] (by decide)
  have Xck:=zu 30 1 [26,14,62] (by decide)
  have Xcm:=zl 8 1 [9,10,12,24,40] (by decide)
  have Xcn:=zl 37 1 [36,39,45,53,5] (by decide)
  have Xco:=zl 14 1 [15,12,10,6,46] (by decide)
  have Xcq:=zu 22 0 [20,30,6] (by decide)
  have Xct:=zu 33 0 [35,37,41] (by decide)
  have Xcw:=zu 39 0 [38,37,47] (by decide)
  have Xcz:=zu 24 1 [25,26,8] (by decide)
  have XcA:=zu 51 0 [49,59,35] (by decide)
  have XcB:=zu 26 1 [27,30,18] (by decide)
  have XcC:=zu 53 1 [55,49,21] (by decide)
  have XcD:=zu 6 0 [7,22,38] (by decide)
  have XcE:=zu 35 0 [33,51,3] (by decide)
  have XcF:=zb 5 2 (by decide)
  have XcG:=zu 11 1 [9,15,43] (by decide)
  have XcI:=zu 19 0 [18,17,51] (by decide)
  have XcL:=zu 57 0 [56,59,61] (by decide)
  have XcM:=zl 7 0 [6,3,15,23,39] (by decide)
  have XcQ:=zl 20 1 [22,16,28,4,52] (by decide)
  have XcR:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have XcS:=zu 3 1 [1,7,19] (by decide)
  have XcT:=zl 31 0 [30,29,27,15,63] (by decide)
  have XcV:=zu 9 0 [11,13,1] (by decide)
  have XcW:=zl 38 0 [39,36,34,46,6] (by decide)
  have XcX:=zl 14 1 [12,10,6,30,46] (by decide)
  have XcZ:=zl 22 0 [23,20,18,30,6] (by decide)
  have Xdb:=zl 4 1 [5,6,12,20,36] (by decide)
  have Xdc:=zu 33 1 [35,41,1] (by decide)
  have Xdd:=zl 61 0 [60,63,57,45,29] (by decide)
  have Xdf:=zu 39 0 [38,47,7] (by decide)
  have Xdg:=zu 17 1 [21,25,1] (by decide)
  have Xdi:=zu 51 1 [50,55,35] (by decide)
  have Xdj:=zl 51 1 [50,49,59,35,19] (by decide)
  have Xdk:=zu 5 0 [7,13,37] (by decide)
  have Xdl:=zl 62 1 [60,58,54,46,30] (by decide)
  have Xdn:=zu 39 1 [38,35,55] (by decide)
  have Xdo:=zu 18 0 [22,26,2] (by decide)
  have Xdq:=zl 26 1 [27,24,18,10,58] (by decide)
  have Xdr:=zu 54 1 [55,50,62] (by decide)
  have Xds:=zu 6 1 [7,4,38] (by decide)
  have Xdt:=zl 35 0 [33,39,43,51,3] (by decide)
  have Xdu:=zb 9 0 (by decide)
  have Xdv:=zl 11 1 [10,9,15,27,43] (by decide)
  have Xdw:=zl 41 0 [40,43,45,33,57] (by decide)
  have Xdx:=zu 19 0 [23,3,51] (by decide)
  have Xdz:=zu 3 0 [2,11,35] (by decide)
  have XdA:=zu 30 0 [31,26,22] (by decide)
  have XdB:=zl 57 0 [56,61,49,41,25] (by decide)
  have XdC:=zl 7 1 [6,5,3,15,39] (by decide)
  have XdD:=zu 37 0 [36,53,5] (by decide)
  have XdE:=zs 14 (by decide)
  have XdG:=zu 22 0 [23,20,54] (by decide)
  have XdI:=zu 3 1 [11,19,35] (by decide)
  have XdK:=zl 59 0 [58,57,51,43,27] (by decide)
  have XdL:=zl 9 0 [8,13,1,25,41] (by decide)
  have XdM:=zl 38 1 [39,36,34,46,54] (by decide)
  have XdP:=zu 23 0 [19,31,7] (by decide)
  have XdR:=zl 25 1 [24,27,17,9,57] (by decide)
  have XdT:=zu 5 1 [7,1,37] (by decide)
  have XdV:=zb 0 3 (by decide)
  have XdX:=zu 39 1 [37,55,7] (by decide)
  have XdY:=zu 18 1 [19,26,50] (by decide)
  have Xea:=zu 27 1 [26,25,11] (by decide)
  have Xeb:=zu 55 1 [53,51,63] (by decide)
  have Xec:=zl 6 1 [7,4,2,22,38] (by decide)
  have Xed:=zl 35 1 [34,33,39,43,3] (by decide)
  have Xee:=zb 11 0 (by decide)
  have Xef:=zs 12 (by decide)
  have Xeg:=zl 41 1 [40,43,45,33,9] (by decide)
  have Xeh:=zl 19 1 [18,17,23,3,51] (by decide)
  have Xej:=zu 3 0 [7,19,35] (by decide)
  have Xek:=zu 30 0 [28,26,14] (by decide)
  have Xel:=zs 58 (by decide)
  have Xem:=zl 7 1 [5,3,15,23,39] (by decide)
  have Xen:=zl 37 0 [36,39,33,45,5] (by decide)
  have Xeo:=zl 14 0 [15,10,6,30,46] (by decide)
  have Xeq:=zu 22 0 [23,30,54] (by decide)
  have Xev:=zu 9 1 [11,25,41] (by decide)
  have Xew:=zl 38 1 [36,34,46,54,6] (by decide)
  have Xez:=zs 51 (by decide)
  have XeA:=zl 26 0 [27,24,30,10,58] (by decide)
  have XeB:=zu 53 0 [52,61,37] (by decide)
  have XeC:=zu 35 0 [34,33,51] (by decide)
  have XeD:=zl 11 0 [10,9,15,27,43] (by decide)
  have XeE:=zl 18 1 [16,22,26,2,50] (by decide)
  have XeH:=zl 28 0 [29,30,24,12,60] (by decide)
  have XeJ:=zu 7 0 [6,3,23] (by decide)
  have XeK:=zl 35 1 [33,39,43,51,3] (by decide)
  have XeN:=zu 20 0 [22,28,4] (by decide)
  have XeO:=zl 47 0 [46,45,43,63,15] (by decide)
  have XeP:=zu 3 1 [2,7,19] (by decide)
  have XeQ:=zl 30 1 [31,28,26,22,14] (by decide)
  have XeS:=zs 9 (by decide)
  have XeT:=zl 37 1 [36,33,45,53,5] (by decide)
  have XeU:=zl 14 1 [15,12,10,30,46] (by decide)
  have XeV:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have XeW:=zu 22 0 [20,30,54] (by decide)
  have XeZ:=zl 33 0 [32,35,37,49,1] (by decide)
  have Xfc:=zu 39 0 [38,37,7] (by decide)
  have Xfd:=zl 17 0 [16,19,21,25,1] (by decide)
  have Xff:=zu 24 1 [25,26,56] (by decide)
  have Xfg:=zu 51 0 [49,59,19] (by decide)
  have Xfh:=zu 26 1 [24,30,18] (by decide)
  have Xfi:=zu 53 1 [55,37,21] (by decide)
  have Xfj:=zu 6 0 [4,14,22] (by decide)
  have Xfk:=zl 35 0 [34,33,39,43,51] (by decide)
  have Xfl:=zb 5 4 (by decide)
  have Xfm:=zu 11 1 [9,3,27] (by decide)
  have Xfo:=zu 19 0 [18,23,3] (by decide)
  have Xfq:=zl 2 1 [3,6,10,18,34] (by decide)
  have Xfr:=zs 30 (by decide)
  have Xfs:=zu 57 0 [56,59,41] (by decide)
  have Xft:=zu 7 1 [6,5,15] (by decide)
  have Xfx:=zl 21 1 [20,23,17,5,53] (by decide)
  have Xfz:=zu 3 1 [1,11,19] (by decide)
  have XfA:=zl 31 0 [30,29,23,15,63] (by decide)
  have XfB:=zu 59 0 [58,57,51] (by decide)
  have XfC:=zu 9 0 [11,13,41] (by decide)
  have XfD:=zl 38 0 [39,36,46,54,6] (by decide)
  have XfE:=zu 15 1 [14,11,7] (by decide)
  have XfG:=zl 22 0 [23,18,30,6,54] (by decide)
  have XfI:=zs 5 (by decide)
  have XfJ:=zl 33 1 [32,35,37,49,1] (by decide)
  have XfK:=zl 61 0 [60,63,53,45,29] (by decide)
  have XfM:=zu 39 0 [37,35,47] (by decide)
  have XfN:=zu 17 1 [21,25,49] (by decide)
  have XfP:=zu 51 1 [50,55,19] (by decide)
  have XfR:=zu 5 0 [1,13,37] (by decide)
  have XfT:=zb 0 0 (by decide)
  have XfV:=zu 39 1 [38,35,7] (by decide)
  have XfW:=zu 18 0 [22,26,50] (by decide)
  have XfY:=zl 26 1 [27,30,18,10,58] (by decide)
  have XfZ:=zu 54 1 [55,62,38] (by decide)
  have Xga:=zu 6 1 [7,2,14] (by decide)
  have Xgb:=zu 35 1 [34,33,3] (by decide)
  have Xgc:=zb 9 3 (by decide)
  have Xgd:=zl 11 1 [10,9,3,27,43] (by decide)
  have Xge:=zl 41 0 [40,43,45,33,9] (by decide)
  have Xgf:=zl 19 0 [18,23,27,3,51] (by decide)
  have Xgh:=zu 3 0 [1,11,35] (by decide)
  have Xgi:=zu 30 0 [31,26,14] (by decide)
  have Xgj:=zu 57 1 [56,41,25] (by decide)
  have Xgk:=zl 7 1 [6,5,3,23,39] (by decide)
  have Xgl:=zu 37 0 [39,53,5] (by decide)
  have Xgm:=zl 14 0 [15,12,10,6,46] (by decide)
  have Xgo:=zu 22 0 [23,18,30] (by decide)
  have Xgq:=zl 3 1 [2,1,7,11,35] (by decide)
  have Xgs:=zl 59 0 [58,63,51,43,27] (by decide)
  have Xgt:=zl 38 1 [39,36,34,46,6] (by decide)
  have Xgw:=zs 24 (by decide)
  have Xgy:=zs 26 (by decide)
  have XgA:=zu 5 1 [7,21,37] (by decide)
  have XgC:=zb 0 4 (by decide)
  have XgE:=zu 39 1 [35,55,7] (by decide)
  have XgF:=zl 18 1 [19,16,22,26,2] (by decide)
  have XgH:=zu 27 1 [26,19,11] (by decide)
  have XgI:=zu 55 1 [53,63,39] (by decide)
  have XgJ:=zs 7 (by decide)
  have XgK:=zl 35 1 [34,33,39,51,3] (by decide)
  have XgL:=zb 11 1 (by decide)
  have XgN:=zl 41 1 [40,43,45,57,9] (by decide)
  have XgO:=zl 19 1 [18,23,27,3,51] (by decide)
  have XgQ:=zu 3 0 [11,19,35] (by decide)
  have XgR:=zu 30 0 [28,22,14] (by decide)
  have XgU:=zl 37 1 [36,39,33,45,5] (by decide)
  have XgV:=zl 14 0 [12,10,6,30,46] (by decide)
  have XgX:=zu 22 0 [23,6,54] (by decide)
  have Xhc:=zs 10 (by decide)
  have Xhd:=zs 39 (by decide)
  have Xhg:=zl 24 0 [25,26,16,8,56] (by decide)
  have Xhh:=zu 51 0 [50,59,35] (by decide)
  have Xhi:=zl 26 0 [27,24,18,10,58] (by decide)
  have Xhj:=zl 53 0 [52,55,49,37,21] (by decide)
  have Xhk:=zu 6 0 [7,14,22] (by decide)
  have Xhl:=zu 35 0 [34,39,51] (by decide)
  have Xhm:=zl 11 0 [10,15,3,27,43] (by decide)
  have Xho:=zs 19 (by decide)
  have Xhr:=zl 28 0 [29,30,20,12,60] (by decide)
  have Xhs:=zl 56 1 [57,58,60,40,24] (by decide)
  have Xht:=zu 7 0 [3,23,39] (by decide)
  have Xhu:=zs 36 (by decide)
  have Xhx:=zu 20 0 [22,28,52] (by decide)
  have Xhy:=zl 47 0 [46,45,39,63,15] (by decide)
  have Xhz:=zu 3 1 [2,11,35] (by decide)
  have XhA:=zl 31 0 [30,29,27,23,15] (by decide)
  have XhC:=zu 9 0 [8,11,13] (by decide)
  have XhD:=zl 37 1 [39,33,45,53,5] (by decide)
  have XhE:=zl 14 1 [15,12,6,30,46] (by decide)
  have XhG:=zu 22 0 [20,6,54] (by decide)
  have XhJ:=zu 33 1 [35,37,41] (by decide)
  have XhM:=zu 39 0 [38,35,47] (by decide)
  have XhN:=zl 17 0 [16,21,25,1,49] (by decide)
  have XhP:=zu 51 0 [59,35,19] (by decide)
  have XhQ:=zl 26 1 [27,24,30,18,10] (by decide)
  have XhR:=zs 54 (by decide)
  have XhS:=zu 6 0 [2,14,22] (by decide)
  have XhT:=zl 35 0 [34,33,39,43,3] (by decide)
  have XhU:=zb 7 0 (by decide)
  have XhV:=zu 11 1 [15,3,43] (by decide)
  have XhX:=zu 19 0 [18,23,51] (by decide)
  have XhZ:=zs 3 (by decide)
  have Xia:=zu 30 0 [31,28,26] (by decide)
  have Xib:=zu 57 0 [59,61,49] (by decide)
  have Xic:=zu 7 1 [6,3,15] (by decide)
  have Xie:=zl 13 0 [12,15,9,5,45] (by decide)
  have Xig:=zu 22 0 [23,20,18] (by decide)
  have Xii:=zu 3 1 [7,11,19] (by decide)
  have Xij:=zl 31 0 [30,27,23,15,63] (by decide)
  have Xik:=zl 59 0 [58,57,63,51,43] (by decide)
  have Xil:=zu 9 0 [13,1,41] (by decide)
  have Xim:=zl 38 0 [39,34,46,54,6] (by decide)
  have Xin:=zl 15 1 [14,13,11,31,47] (by decide)
  have Xip:=zu 23 0 [22,19,31] (by decide)
  have Xir:=zu 5 0 [4,7,13] (by decide)
  have Xis:=zl 33 1 [32,35,41,49,1] (by decide)
  have Xit:=zl 61 0 [63,57,53,45,29] (by decide)
  have Xiv:=zu 39 0 [37,47,7] (by decide)
  have Xiw:=zs 18 (by decide)
  have Xiy:=zu 51 1 [49,55,35] (by decide)
  have XiA:=zl 5 0 [4,7,1,21,37] (by decide)
  have XiC:=zb 0 2 (by decide)
  have XiE:=zu 39 1 [38,55,7] (by decide)
  have XiG:=zl 26 1 [24,30,18,10,58] (by decide)
  have XiH:=zu 55 1 [54,51,63] (by decide)
  have XiI:=zu 6 1 [7,14,38] (by decide)
  have XiJ:=zu 35 1 [33,51,3] (by decide)
  have XiK:=zb 9 4 (by decide)
  have XiL:=zl 11 1 [10,15,3,27,43] (by decide)
  have XiM:=zl 41 0 [40,43,45,57,9] (by decide)
  have XiN:=zl 19 1 [18,17,23,27,3] (by decide)
  have XiP:=zu 3 0 [7,11,19] (by decide)
  have XiQ:=zu 30 0 [31,22,14] (by decide)
  have XiR:=zu 57 1 [49,41,25] (by decide)
  have XiS:=zl 7 1 [6,5,15,23,39] (by decide)
  have XiT:=zu 37 0 [33,53,5] (by decide)
  have XiU:=zl 14 0 [15,12,10,30,46] (by decide)
  have XiV:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have XiW:=zu 22 0 [23,18,6] (by decide)
  have XiX:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have XiY:=zl 3 1 [2,1,11,19,35] (by decide)
  have Xja:=zl 59 0 [57,63,51,43,27] (by decide)
  have Xjb:=zu 9 1 [8,11,25] (by decide)
  have Xjc:=zl 38 1 [39,36,46,54,6] (by decide)
  have Xje:=zu 24 0 [26,28,8] (by decide)
  have Xjg:=zl 26 0 [27,24,30,18,10] (by decide)
  have Xjh:=zl 52 1 [53,54,60,36,20] (by decide)
  have Xji:=zl 5 1 [4,7,1,13,37] (by decide)
  have Xjj:=zl 34 1 [35,32,38,50,2] (by decide)
  have Xjk:=zs 11 (by decide)
  have Xjl:=zl 39 1 [38,37,35,47,7] (by decide)
  have Xjm:=zl 18 1 [19,16,22,26,50] (by decide)
  have Xjo:=zu 27 1 [25,19,11] (by decide)
  have Xjp:=zu 55 1 [51,63,39] (by decide)
  have Xjq:=zu 7 0 [6,5,3] (by decide)
  have Xjr:=zl 35 1 [34,33,43,51,3] (by decide)
  have Xjt:=zl 41 1 [40,43,33,57,9] (by decide)
  have Xju:=zl 19 1 [17,23,27,3,51] (by decide)
  have Xjv:=zl 47 0 [46,45,43,39,63] (by decide)
  have Xjw:=zl 3 0 [2,1,7,11,19] (by decide)
  have Xjx:=zu 30 0 [26,22,14] (by decide)
  have XjA:=zl 37 1 [36,39,33,53,5] (by decide)
  have XjB:=zu 14 1 [15,6,30] (by decide)
  have XjD:=zu 22 0 [20,18,54] (by decide)
  have XjG:=zs 33 (by decide)
  have XjJ:=zu 39 0 [38,37,35] (by decide)
  have XjM:=zl 24 0 [25,28,16,8,56] (by decide)
  have XjN:=zu 51 0 [50,59,19] (by decide)
  have XjO:=zl 26 0 [27,30,18,10,58] (by decide)
  have XjP:=zu 53 1 [52,55,21] (by decide)
  have XjQ:=zu 6 0 [7,14,38] (by decide)
  have XjR:=zu 35 0 [34,51,3] (by decide)
  have XjS:=zb 3 0 (by decide)
  have XjT:=zl 11 0 [9,15,3,27,43] (by decide)
  have XjV:=zu 19 0 [18,17,23] (by decide)
  have XjY:=zl 28 0 [29,24,20,12,60] (by decide)
  have XjZ:=zs 57 (by decide)
  have Xka:=zl 7 0 [6,5,15,23,39] (by decide)
  have Xke:=zu 20 1 [21,4,52] (by decide)
  have Xkf:=zl 47 0 [46,43,39,63,15] (by decide)
  have Xkg:=zu 3 1 [1,7,11] (by decide)
  have Xkh:=zl 31 0 [30,29,27,23,63] (by decide)
  have Xkj:=zu 9 0 [8,13,41] (by decide)
  have Xkk:=zl 38 0 [39,36,34,46,54] (by decide)
  have Xkl:=zl 14 1 [15,10,6,30,46] (by decide)
  have Xkn:=zu 22 0 [18,6,54] (by decide)
  have Xko:=zs 50 (by decide)
  have Xkq:=zu 33 1 [35,37,49] (by decide)
  have Xkr:=zl 61 0 [60,63,57,53,29] (by decide)
  have Xkt:=zu 39 0 [38,35,7] (by decide)
  have Xku:=zu 17 1 [19,21,25] (by decide)
  have Xkw:=zu 25 1 [24,27,9] (by decide)
  have Xkx:=zl 51 0 [50,49,55,35,19] (by decide)
  have Xky:=zl 26 1 [27,24,30,18,58] (by decide)
  have Xkz:=zu 54 0 [52,38,22] (by decide)
  have XkA:=zu 6 0 [14,22,38] (by decide)
  have XkB:=zl 35 0 [34,33,43,51,3] (by decide)
  have XkC:=zb 7 3 (by decide)
  have XkD:=zl 11 1 [10,9,15,3,27] (by decide)
  have XkE:=zs 41 (by decide)
  have XkF:=zu 19 0 [18,3,51] (by decide)
  have XkH:=zu 30 0 [31,28,22] (by decide)
  have XkI:=zu 57 0 [59,61,41] (by decide)
  have XkJ:=zu 7 1 [6,15,39] (by decide)
  have XkL:=zl 13 0 [12,15,9,29,45] (by decide)
  have XkN:=zu 22 0 [23,20,30] (by decide)
  have XkP:=zu 3 1 [7,11,35] (by decide)
  have XkQ:=zl 31 0 [29,27,23,15,63] (by decide)
  have XkR:=zl 59 0 [58,57,63,51,27] (by decide)
  have XkS:=zl 9 0 [8,11,13,1,25] (by decide)
  have XkT:=zu 38 1 [39,34,54] (by decide)
  have XkU:=zl 15 1 [14,13,7,31,47] (by decide)
  have XkW:=zu 23 0 [22,19,7] (by decide)
  have XkY:=zu 5 0 [4,13,37] (by decide)
  have XkZ:=zs 34 (by decide)
  have Xla:=zu 62 1 [63,58,30] (by decide)
  have Xlc:=zu 39 0 [35,47,7] (by decide)
  have Xld:=zu 18 0 [19,22,26] (by decide)
  have Xlf:=zu 25 1 [24,17,9] (by decide)
  have Xlg:=zu 51 1 [49,55,19] (by decide)
  have Xli:=zl 2 0 [3,6,10,18,34] (by decide)
  have Xlk:=zl 3 0 [2,1,7,11,35] (by decide)
  have Xll:=zu 17 1 [21,1,49] (by decide)
  have Xlm:=zu 35 1 [34,39,3] (by decide)
  have Xln:=zl 5 1 [4,7,1,21,37] (by decide)
  have Xlo:=zu 21 0 [23,17,53] (by decide)
  have Xlp:=zu 38 0 [36,34,54] (by decide)
  have Xlr:=zu 25 0 [24,9,57] (by decide)
  have Xlt:=zu 6 1 [2,14,38] (by decide)
  have Xlu:=zu 9 1 [1,25,41] (by decide)
  have Xlv:=zl 25 1 [24,27,29,17,57] (by decide)
  have Xlw:=zu 14 1 [12,6,30] (by decide)
  have Xlz:=zu 19 1 [18,17,3] (by decide)
  have XlA:=zu 7 0 [5,23,39] (by decide)
  have XlC:=zl 43 1 [41,47,35,59,11] (by decide)
  have XlE:=zu 37 1 [39,33,5] (by decide)
  have XlF:=zu 11 1 [10,9,15] (by decide)
  have XlG:=zu 28 0 [30,24,20] (by decide)
  have XlI:=zl 3 0 [1,7,11,19,35] (by decide)
  have XlJ:=zl 17 1 [16,19,25,1,49] (by decide)
  have XlK:=zu 35 1 [33,43,51] (by decide)
  have XlL:=zu 21 1 [20,17,53] (by decide)
  have XlM:=zu 9 0 [13,1,25] (by decide)
  have XlN:=zl 25 0 [24,27,29,9,57] (by decide)
  have XlO:=zb 3 4 (by decide)
  have XlP:=zl 33 0 [32,37,41,49,1] (by decide)
  have XlQ:=zl 3 1 [2,1,7,11,19] (by decide)
  have XlT:=zl 6 1 [7,4,14,22,38] (by decide)
  have XlU:=zl 57 1 [59,61,49,41,25] (by decide)
  have XlV:=zl 9 1 [8,11,1,25,41] (by decide)
  have XlW:=zl 25 1 [27,29,17,9,57] (by decide)
  have Xmb:=zu 19 1 [18,3,51] (by decide)
  have Xmc:=zu 23 0 [22,21,31] (by decide)
  have Xmd:=zu 17 0 [19,21,25] (by decide)
  have Xme:=zu 35 0 [33,39,3] (by decide)
  have Xmf:=zl 20 1 [21,22,16,28,52] (by decide)
  have Xmg:=zu 37 1 [33,45,53] (by decide)
  have Xmh:=zu 41 1 [45,57,9] (by decide)
  have Xmi:=zu 62 1 [63,58,54] (by decide)
  have Xmj:=zu 11 1 [9,15,3] (by decide)
  have Xmk:=zu 3 1 [2,11,19] (by decide)
  have Xml:=zu 35 1 [39,43,3] (by decide)
  have Xmm:=zl 21 1 [20,23,17,29,53] (by decide)
  have Xmn:=zu 38 1 [39,34,6] (by decide)
  have Xmo:=zu 25 1 [24,27,57] (by decide)
  have Xmq:=zu 33 1 [35,41,49] (by decide)
  have Xms:=zl 3 1 [2,7,11,19,35] (by decide)
  have Xmu:=zl 15 1 [14,13,11,7,31] (by decide)
  have Xmw:=zu 19 1 [27,3,51] (by decide)
  have Xmx:=zl 37 0 [39,33,45,53,5] (by decide)
  have Xmy:=zu 7 1 [6,5,39] (by decide)
  have Xmz:=zl 37 1 [36,39,33,45,53] (by decide)
  have XmA:=zu 55 1 [53,51,39] (by decide)
  have XmC:=zl 24 1 [25,26,28,16,8] (by decide)
  have XmD:=zu 62 1 [58,54,30] (by decide)
  have XmE:=zu 11 1 [9,27,43] (by decide)
  have XmF:=zl 12 1 [13,14,8,4,28] (by decide)
  have XmG:=zu 57 0 [61,41,25] (by decide)
  have XmH:=zu 9 1 [8,25,41] (by decide)
  have XmI:=zu 25 1 [27,17,57] (by decide)
  have XmL:=zu 14 1 [15,10,6] (by decide)
  have XmM:=zu 33 1 [37,41,1] (by decide)
  have XmN:=zs 49 (by decide)
  have XmO:=zu 19 0 [17,3,51] (by decide)
  have XmP:=zu 7 0 [6,3,39] (by decide)
  have XmQ:=zu 22 0 [18,30,6] (by decide)
  have XmR:=zl 39 0 [38,37,35,55,7] (by decide)
  have XmS:=zu 26 1 [27,24,18] (by decide)
  have XmV:=zu 37 1 [36,33,5] (by decide)
  have XmW:=zu 7 1 [5,3,15] (by decide)
  have XmX:=zl 61 0 [60,63,57,53,45] (by decide)
  have XmY:=zl 11 0 [10,9,15,3,43] (by decide)
  have XmZ:=zl 27 1 [26,25,31,19,59] (by decide)
  have Xnb:=zu 17 1 [19,25,1] (by decide)
  have Xnc:=zu 35 1 [34,33,39] (by decide)
  have Xnd:=zu 21 0 [20,17,5] (by decide)
  have Xne:=zl 24 1 [26,28,16,8,56] (by decide)
  have Xnf:=zu 11 1 [3,27,43] (by decide)
  have Xnh:=zl 3 0 [2,1,7,19,35] (by decide)
  have Xni:=zl 17 1 [16,19,21,25,1] (by decide)
  have Xnj:=zu 35 1 [34,51,3] (by decide)
  have Xnk:=zl 5 1 [4,7,13,21,37] (by decide)
  have Xnl:=zu 21 0 [23,5,53] (by decide)
  have Xnm:=zu 38 0 [34,54,6] (by decide)
  have Xno:=zu 9 0 [11,13,25] (by decide)
  have Xnp:=zu 25 0 [17,9,57] (by decide)
  have Xnr:=zl 13 0 [12,9,5,29,45] (by decide)
  have Xnt:=zl 18 1 [19,16,26,2,50] (by decide)
  have Xnu:=zl 6 1 [7,4,2,14,22] (by decide)
  have Xnv:=zl 57 1 [56,59,61,49,25] (by decide)
  have Xnw:=zl 9 1 [8,11,13,1,25] (by decide)
  have Xnx:=zl 25 1 [24,27,29,9,57] (by decide)
  have Xnz:=zu 14 1 [10,6,30] (by decide)
  have XnA:=zl 33 1 [32,37,41,49,1] (by decide)
  have XnC:=zu 19 1 [18,17,51] (by decide)
  have XnD:=zu 37 0 [39,33,53] (by decide)
  have XnE:=zu 53 1 [52,55,37] (by decide)
  have XnF:=zl 22 0 [23,20,18,30,54] (by decide)
  have XnG:=zu 5 0 [13,21,37] (by decide)
  have XnH:=zu 37 1 [39,45,53] (by decide)
  have XnI:=zu 55 1 [54,53,51] (by decide)
  have XnJ:=zu 62 1 [63,60,58] (by decide)
  have XnK:=zu 11 1 [10,15,3] (by decide)
  have XnL:=zl 28 0 [29,30,24,20,12] (by decide)
  have XnM:=zl 17 1 [16,21,25,1,49] (by decide)
  have XnN:=zu 35 1 [33,43,3] (by decide)
  have XnO:=zu 21 1 [20,5,53] (by decide)
  have XnP:=zl 25 0 [27,29,17,9,57] (by decide)
  have XnQ:=zb 3 5 (by decide)
  have XnT:=zu 19 0 [18,17,3] (by decide)
  have XnW:=zl 6 1 [7,2,14,22,38] (by decide)
  have XnX:=zl 9 1 [8,13,1,25,41] (by decide)
  have Xoa:=zu 19 1 [17,27,3] (by decide)
  have Xob:=zl 7 0 [5,3,15,23,39] (by decide)
  have Xoc:=zu 23 0 [22,21,7] (by decide)
  have Xoe:=zl 5 0 [4,7,13,21,37] (by decide)
  have Xof:=zl 20 1 [21,22,16,4,52] (by decide)
  have Xog:=zu 37 1 [33,45,5] (by decide)
  have Xoh:=zu 55 1 [54,51,39] (by decide)
  have Xoi:=zu 41 1 [33,57,9] (by decide)
  have Xoj:=zu 11 1 [9,15,27] (by decide)
  have Xok:=zu 35 1 [39,51,3] (by decide)
  have Xol:=zu 51 1 [50,35,19] (by decide)
  have Xom:=zu 38 1 [36,34,6] (by decide)
  have Xon:=zu 57 0 [59,61,25] (by decide)
  have Xoo:=zb 5 5 (by decide)
  have Xop:=zu 14 1 [15,12,10] (by decide)
  have Xoq:=zl 3 1 [1,7,11,19,35] (by decide)
  have Xor:=zu 39 0 [37,35,7] (by decide)
  have Xos:=zu 37 1 [36,39,33] (by decide)
  have Xot:=zu 23 0 [21,19,31] (by decide)
  have Xou:=zu 3 0 [1,7,11] (by decide)
  have Xov:=zu 5 1 [4,21,37] (by decide)
  have Xow:=zu 21 0 [20,23,17] (by decide)
  have Xoy:=zl 24 1 [25,26,28,16,56] (by decide)
  have Xoz:=zu 11 1 [15,3,27] (by decide)
  have XoB:=zl 13 0 [12,15,9,5,29] (by decide)
  have XoC:=zu 3 1 [1,7,35] (by decide)
  have XoD:=zu 18 1 [19,2,50] (by decide)
  have XoE:=zu 25 1 [27,9,57] (by decide)
  have XoH:=zu 14 1 [15,10,30] (by decide)
  have XoI:=zl 33 1 [32,35,37,41,49] (by decide)
  have XoJ:=zl 36 1 [37,38,32,52,4] (by decide)
  have XoK:=zu 7 0 [6,23,39] (by decide)
  have XoL:=zu 22 0 [18,30,54] (by decide)
  have XoM:=zu 39 1 [38,37,35] (by decide)
  have XoQ:=zu 5 0 [7,13,21] (by decide)
  have XoR:=zu 37 1 [36,53,5] (by decide)
  have XoS:=zu 54 1 [55,52,38] (by decide)
  have XoT:=zu 7 1 [5,3,39] (by decide)
  have XoU:=zl 23 0 [21,19,31,7,55] (by decide)
  have XoV:=zl 27 1 [26,25,31,11,59] (by decide)
  have XoW:=zu 17 1 [19,25,49] (by decide)
  have XoX:=zu 35 1 [34,33,51] (by decide)
  have XoY:=zu 5 1 [1,21,37] (by decide)
  have XoZ:=zu 21 0 [20,17,53] (by decide)
  have Xpc:=zl 3 0 [2,1,11,19,35] (by decide)
  have Xpd:=zl 17 1 [16,19,21,25,49] (by decide)
  have Xpe:=zu 35 1 [33,39,51] (by decide)
  have Xpf:=zl 5 1 [4,1,13,21,37] (by decide)
  have Xpg:=zu 21 0 [17,5,53] (by decide)
  have Xpi:=zl 25 0 [24,27,29,17,9] (by decide)
  have Xpj:=zb 3 1 (by decide)
  have Xpk:=zl 13 0 [15,9,5,29,45] (by decide)
  have Xpn:=zl 6 1 [7,4,2,14,38] (by decide)
  have Xpo:=zu 22 0 [23,18,54] (by decide)
  have Xpp:=zl 57 1 [56,59,61,41,25] (by decide)
  have Xpq:=zl 9 1 [8,11,13,1,41] (by decide)
  have Xpr:=zs 43 (by decide)
  have Xpu:=zu 19 1 [18,27,3] (by decide)
  have Xpv:=zu 37 0 [39,33,5] (by decide)
  have Xpw:=zl 7 0 [6,5,3,15,39] (by decide)
  have Xpx:=zl 5 0 [4,7,1,13,21] (by decide)
  have Xpy:=zu 37 1 [39,45,5] (by decide)
  have Xpz:=zu 55 1 [54,53,63] (by decide)
  have XpA:=zu 41 1 [45,33,57] (by decide)
  have XpB:=zu 62 1 [63,60,54] (by decide)
  have XpC:=zu 11 1 [10,15,27] (by decide)
  have XpD:=zl 28 0 [29,30,24,20,60] (by decide)
  have XpF:=zu 21 1 [17,5,53] (by decide)
  have XpG:=zl 38 0 [36,34,46,54,6] (by decide)
  have XpH:=zu 9 0 [13,25,41] (by decide)
  have XpI:=zu 25 1 [24,27,17] (by decide)
  have XpJ:=zb 5 1 (by decide)
  have XpM:=zl 3 1 [2,1,7,19,35] (by decide)
  have XpP:=zl 6 1 [4,2,14,22,38] (by decide)
  have XpQ:=zu 22 0 [20,18,30] (by decide)
  have XpR:=zl 9 1 [11,13,1,25,41] (by decide)
  have XpS:=zl 34 0 [35,32,38,50,2] (by decide)
  have XpT:=zl 49 0 [51,53,57,33,17] (by decide)
  have XpU:=zu 19 1 [17,27,51] (by decide)
  have XpV:=zu 53 1 [49,37,21] (by decide)
  have XpW:=zu 7 1 [6,5,3] (by decide)
  have XpY:=zl 17 0 [16,19,21,25,49] (by decide)
  have XpZ:=zu 35 0 [39,51,3] (by decide)
  have Xqb:=zl 5 0 [7,1,13,21,37] (by decide)
  have Xqc:=zl 20 1 [21,16,28,4,52] (by decide)
  have Xqd:=zu 37 1 [33,53,5] (by decide)
  have Xqe:=zu 24 1 [25,8,56] (by decide)
  have Xqf:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Xqh:=zu 3 1 [2,19,35] (by decide)
  have Xqi:=zl 18 0 [19,16,26,2,50] (by decide)
  have Xqj:=zu 35 1 [43,51,3] (by decide)
  have Xqk:=zl 21 1 [20,23,29,5,53] (by decide)
  have Xql:=zu 38 1 [36,54,6] (by decide)
  have Xqm:=zu 14 1 [15,12,6] (by decide)
  have Xqn:=zu 33 1 [35,49,1] (by decide)
  have Xqp:=zs 4 (by decide)
  have Xqq:=zu 19 0 [17,23,3] (by decide)
  have Xqs:=zu 7 0 [6,5,39] (by decide)
  have Xqv:=zu 5 0 [4,13,21] (by decide)
  have Xqw:=zu 37 1 [36,39,5] (by decide)
  have Xqx:=zu 54 0 [50,38,22] (by decide)
  have Xqy:=zu 7 1 [6,3,39] (by decide)
  have Xqz:=zu 23 0 [21,19,7] (by decide)
  have XqA:=zu 11 0 [10,9,3] (by decide)
  have XqB:=zu 17 1 [19,21,1] (by decide)
  have XqD:=zu 5 1 [7,1,21] (by decide)
  have XqE:=zu 21 0 [20,23,5] (by decide)
  have XqG:=zl 24 1 [25,26,16,8,56] (by decide)
  have XqI:=zs 52 (by decide)
  have XqJ:=zu 9 1 [11,1,41] (by decide)
  have XqK:=zu 25 1 [17,9,57] (by decide)
  have XqN:=zl 33 1 [32,35,37,41,1] (by decide)
  have XqO:=zu 53 0 [61,37,21] (by decide)
  have XqP:=zu 7 0 [5,3,23] (by decide)
  have XqQ:=zu 26 1 [27,18,10] (by decide)
  have XqR:=zs 35 (by decide)
  have XqT:=zu 37 1 [39,33,45] (by decide)
  have XqU:=zu 7 1 [5,15,39] (by decide)
  have XqV:=zl 5 1 [4,7,1,13,21] (by decide)
  have XqW:=zu 21 0 [20,5,53] (by decide)
  have XqX:=zs 38 (by decide)
  have XqZ:=zu 9 0 [8,13,25] (by decide)
  have Xra:=zu 25 0 [24,17,9] (by decide)
  have Xrb:=zl 45 1 [47,41,37,61,13] (by decide)
  have Xrc:=zl 3 0 [2,7,11,19,35] (by decide)
  have Xrd:=zl 17 1 [16,19,21,1,49] (by decide)
  have Xre:=zu 35 1 [33,39,3] (by decide)
  have Xrf:=zl 5 1 [7,1,13,21,37] (by decide)
  have Xrg:=zu 21 1 [20,17,5] (by decide)
  have Xrh:=zu 9 0 [11,25,41] (by decide)
  have Xri:=zl 25 0 [24,27,29,17,57] (by decide)
  have Xrj:=zb 3 2 (by decide)
  have Xrk:=zl 33 0 [32,35,41,49,1] (by decide)
  have Xro:=zl 57 1 [56,59,49,41,25] (by decide)
  have Xrp:=zl 9 1 [8,11,13,25,41] (by decide)
  have Xrq:=zl 25 1 [24,29,17,9,57] (by decide)
  have Xrt:=zu 19 1 [18,27,51] (by decide)
  have Xru:=zu 53 1 [55,49,37] (by decide)
  have Xrv:=zu 23 0 [22,21,19] (by decide)
  have Xrw:=zu 39 1 [37,35,7] (by decide)
  have Xrx:=zs 17 (by decide)
  have Xry:=zu 35 0 [33,39,51] (by decide)
  have XrA:=zl 5 0 [4,7,1,13,37] (by decide)
  have XrB:=zl 20 1 [21,22,16,28,4] (by decide)
  have XrC:=zu 37 1 [39,53,5] (by decide)
  have XrD:=zu 55 1 [54,53,39] (by decide)
  have XrE:=zu 41 1 [45,33,9] (by decide)
  have XrF:=zu 62 1 [63,60,30] (by decide)
  have XrG:=zu 11 1 [10,3,27] (by decide)
  have XrI:=zu 3 1 [2,7,35] (by decide)
  have XrJ:=zu 35 1 [39,43,51] (by decide)
  have XrK:=zl 21 1 [20,23,17,29,5] (by decide)
  have XrM:=zu 33 1 [35,37,1] (by decide)
  have XrO:=zu 22 0 [20,18,6] (by decide)
  have XrQ:=zu 19 1 [17,3,51] (by decide)
  have XrR:=zl 37 0 [36,39,45,53,5] (by decide)
  have XrS:=zl 53 1 [52,49,61,37,21] (by decide)
  have XrT:=zl 17 0 [16,19,21,1,49] (by decide)
  have XrU:=zu 5 1 [4,7,21] (by decide)
  have XrV:=zu 37 1 [45,53,5] (by decide)
  have XrW:=zu 24 1 [26,8,56] (by decide)
  have XrX:=zu 62 1 [60,54,30] (by decide)
  have XrY:=zs 45 (by decide)
  have Xsa:=zl 21 1 [23,17,29,5,53] (by decide)
  have Xsb:=zu 57 0 [59,41,25] (by decide)
  have Xsc:=zu 9 1 [8,11,41] (by decide)
  have Xsd:=zu 25 1 [27,17,9] (by decide)
  have Xsf:=zu 14 1 [15,12,30] (by decide)
  have Xsg:=zu 33 1 [37,41,49] (by decide)
  have Xsh:=zu 26 1 [27,24,30] (by decide)
  have Xsj:=zu 37 1 [36,33,53] (by decide)
  have Xsk:=zl 54 0 [55,52,50,62,38] (by decide)
  have Xsl:=zu 23 0 [21,31,7] (by decide)
  have Xsm:=zl 27 1 [26,25,31,19,11] (by decide)
  have Xsn:=zu 17 1 [19,21,49] (by decide)
  have Xso:=zu 21 0 [20,23,53] (by decide)
  have Xsp:=zl 24 1 [25,28,16,8,56] (by decide)
  have Xsq:=zu 11 1 [15,27,43] (by decide)
  have Xss:=zu 3 1 [1,11,35] (by decide)
  have Xsu:=zl 25 1 [24,27,29,17,9] (by decide)
  have Xsw:=zu 14 1 [12,10,30] (by decide)
  have Xsy:=zu 19 1 [18,17,27] (by decide)
  have Xsz:=zu 37 0 [36,33,53] (by decide)
  have XsA:=zl 53 0 [52,55,49,61,21] (by decide)
  have XsB:=zu 7 0 [5,3,39] (by decide)
  have XsC:=zu 22 0 [30,6,54] (by decide)
  have XsD:=zu 26 1 [27,18,58] (by decide)
  have XsG:=zu 5 0 [7,21,37] (by decide)
  have XsH:=zu 20 0 [21,22,28] (by decide)
  have XsI:=zu 37 1 [39,33,53] (by decide)
  have XsJ:=zu 54 1 [55,50,38] (by decide)
  have XsK:=zu 7 1 [3,15,39] (by decide)
  have XsL:=zu 24 0 [25,26,28] (by decide)
  have XsM:=zl 27 1 [25,31,19,11,59] (by decide)
  have XsN:=zu 35 1 [34,39,51] (by decide)
  have XsO:=zl 50 1 [51,54,58,34,18] (by decide)
  have XsP:=zu 21 0 [23,17,5] (by decide)
  have XsQ:=zu 38 0 [39,54,6] (by decide)
  have XsS:=zu 25 0 [24,17,57] (by decide)
  have XsT:=zp false [15,27,51] [] 0 0 (by decide)
  have XsU:=zp true [28,41] [32] 0 1 (by decide)
  have XsV:=zp true [11,13,61] [] 0 0 (by decide)
  have XsW:=zb 37 1 (by decide)
  have XsX:=zp true [14,19,28] [] 0 0 (by decide)
  have XsY:=zp true [11,19] [32] 0 1 (by decide)
  have XsZ:=zp true [28,35,47] [] 0 0 (by decide)
  have Xta:=zp false [20,27,57] [] 0 0 (by decide)
  have Xtb:=zp true [31,47] [32] 0 1 (by decide)
  have Xtc:=zp true [11,28,41] [] 0 0 (by decide)
  have Xtd:=zb 44 4 (by decide)
  have Xte:=zp true [14,31,47] [] 0 0 (by decide)
  have Xtf:=zp true [13,28] [16] 1 0 (by decide)
  have Xtg:=zp true [31,41,47] [] 0 0 (by decide)
  have Xth:=zp true [7,11,28] [] 0 0 (by decide)
  have Xti:=zb 14 2 (by decide)
  have Xtj:=zp true [13,14,47] [] 0 0 (by decide)
  have Xtk:=zb 53 2 (by decide)
  have Xtl:=zp true [19,28,41] [] 0 0 (by decide)
  have Xtm:=zp true [14,28] [32] 0 1 (by decide)
  have Xtn:=zp false [15,39] [40] 0 0 (by decide)
  have Xto:=zp true [7,26,47] [] 0 0 (by decide)
  have Xtp:=zb 28 1 (by decide)
  have Xtq:=zp true [13,28,61] [] 0 0 (by decide)
  have Xtr:=zc 7 (by decide)
  have Xts:=zp true [26,31,61] [] 0 0 (by decide)
  have Xtt:=zp true [26,31] [16] 1 0 (by decide)
  have Xtu:=zp false [6,23,27] [] 0 0 (by decide)
  have Xtv:=zp false [17,18,27] [] 0 0 (by decide)
  have Xtw:=zp true [28,47] [32] 0 1 (by decide)
  have Xtx:=zp true [11,14,61] [] 0 0 (by decide)
  have Xty:=zb 38 5 (by decide)
  have Xtz:=zp true [14,26,28] [] 0 0 (by decide)
  have XtA:=zp true [28,38,47] [] 0 0 (by decide)
  have XtB:=zp false [23,27,54] [] 0 0 (by decide)
  have XtC:=zp true [31,61] [32] 0 1 (by decide)
  have XtD:=zp true [11,31,37] [] 0 0 (by decide)
  have XtE:=zb 47 1 (by decide)
  have XtF:=zp true [14,37,61] [] 0 0 (by decide)
  have XtG:=zp true [13,31] [32] 0 0 (by decide)
  have XtH:=zp true [35,47,61] [] 0 0 (by decide)
  have XtI:=zp true [7,13,41] [] 0 0 (by decide)
  have XtJ:=zb 17 0 (by decide)
  have XtK:=zp true [13,19,47] [] 0 0 (by decide)
  have XtL:=zb 57 3 (by decide)
  have XtM:=zp true [19,31,41] [] 0 0 (by decide)
  have XtN:=zp true [14,47] [16] 1 0 (by decide)
  have XtO:=zp false [23,27] [40] 1 0 (by decide)
  have XtP:=zp true [7,28,47] [] 0 0 (by decide)
  have XtQ:=zb 31 0 (by decide)
  have XtR:=zp true [13,31,41] [] 0 0 (by decide)
  have XtS:=zc 6 (by decide)
  have XtT:=zp true [26,37,47] [] 0 0 (by decide)
  have XtU:=zp true [26,47] [16] 0 0 (by decide)
  have XtV:=zp false [17,27,51] [] 0 0 (by decide)
  have XtW:=zp true [31,38] [32] 0 1 (by decide)
  have XtX:=zp true [11,26,28] [] 0 0 (by decide)
  have XtY:=zb 41 4 (by decide)
  have XtZ:=zp true [14,26,61] [] 0 0 (by decide)
  have Xua:=zp true [11,41] [32] 0 1 (by decide)
  have Xub:=zp true [31,35,41] [] 0 0 (by decide)
  have Xuc:=zp false [27,33,57] [] 0 0 (by decide)
  have Xud:=zp true [38,47] [32] 0 1 (by decide)
  have Xue:=zb 11 4 (by decide)
  have Xuf:=zp true [11,31,61] [] 0 0 (by decide)
  have Xug:=zb 47 5 (by decide)
  have Xuh:=zp true [19,26,28] [] 0 0 (by decide)
  have Xui:=zp true [13,38] [32] 0 1 (by decide)
  have Xuj:=zp true [38,47,61] [] 0 0 (by decide)
  have Xuk:=zp true [7,14,31] [] 0 0 (by decide)
  have Xul:=zb 24 0 (by decide)
  have Xum:=zp true [13,26,38] [] 0 0 (by decide)
  have Xun:=zb 59 2 (by decide)
  have Xuo:=zp true [26,28,31] [] 0 0 (by decide)
  have Xup:=zp true [14,61] [32] 0 1 (by decide)
  have Xuq:=zp false [3,18,27] [] 0 0 (by decide)
  have Xur:=zp true [7,31,61] [] 0 0 (by decide)
  have Xus:=zb 31 4 (by decide)
  have Xut:=zp true [13,35,61] [] 0 0 (by decide)
  have Xuu:=zp true [7,13] [32] 0 1 (by decide)
  have Xuv:=zp true [26,41,47] [] 0 0 (by decide)
  have Xuw:=zp false [15,18,27] [] 0 0 (by decide)
  have Xux:=zp false [18,23,54] [] 0 0 (by decide)
  have Xuy:=zp true [31,41] [32] 0 1 (by decide)
  have Xuz:=zp true [11,26,61] [] 0 0 (by decide)
  have XuA:=zb 42 2 (by decide)
  have XuB:=zp true [14,28,61] [] 0 0 (by decide)
  have XuC:=zp true [13,14] [32] 0 1 (by decide)
  have XuD:=zp true [31,37,47] [] 0 0 (by decide)
  have XuE:=zp true [41,47] [32] 0 1 (by decide)
  have XuF:=zb 13 4 (by decide)
  have XuG:=zp true [13,14,28] [] 0 0 (by decide)
  have XuH:=zb 48 4 (by decide)
  have XuI:=zp true [19,28,31] [] 0 0 (by decide)
  have XuJ:=zp true [13,47] [16] 1 0 (by decide)
  have XuK:=zp false [15,23] [40] 0 0 (by decide)
  have XuL:=zp true [7,19,47] [] 0 0 (by decide)
  have XuM:=zb 26 1 (by decide)
  have XuN:=zp true [13,28,31] [] 0 0 (by decide)
  have XuO:=zb 59 5 (by decide)
  have XuP:=zp true [26,31,35] [] 0 0 (by decide)
  have XuQ:=zp true [19,47] [32] 0 0 (by decide)
  have XuR:=zp false [6,15,27] [] 0 0 (by decide)
  have XuS:=zp true [11,13,28] [] 0 0 (by decide)
  have XuT:=zb 35 0 (by decide)
  have XuU:=zp true [13,38,47] [] 0 0 (by decide)
  have XuV:=zp true [7,47] [16] 0 0 (by decide)
  have XuW:=zp true [28,31,38] [] 0 0 (by decide)
  have XuX:=zp true [28,35] [32] 0 1 (by decide)
  have XuY:=zp false [15,23,27] [] 0 0 (by decide)
  have XuZ:=zp false [15,27,54] [] 0 0 (by decide)
  have Xva:=zp true [28,47] [16] 0 0 (by decide)
  have Xvb:=zp true [11,14,28] [] 0 0 (by decide)
  have Xvc:=zb 38 0 (by decide)
  have Xvd:=zp true [14,19,31] [] 0 0 (by decide)
  have Xve:=zp true [11,26] [32] 0 1 (by decide)
  have Xvf:=zp true [28,37,41] [] 0 0 (by decide)
  have Xvg:=zp true [31,61] [16] 0 0 (by decide)
  have Xvh:=zp true [11,28,47] [] 0 0 (by decide)
  have Xvi:=zb 44 5 (by decide)
  have Xvj:=zp true [14,31,61] [] 0 0 (by decide)
  have Xvk:=zp true [13,28] [32] 0 1 (by decide)
  have Xvl:=zp true [31,41,61] [] 0 0 (by decide)
  have Xvm:=zp true [7,13,26] [] 0 0 (by decide)
  have Xvn:=zb 14 3 (by decide)
  have Xvo:=zp true [13,14,61] [] 0 0 (by decide)
  have Xvp:=zb 53 5 (by decide)
  have Xvq:=zp true [19,28,47] [] 0 0 (by decide)
  have Xvr:=zp true [14,31] [16] 1 0 (by decide)
  have Xvs:=zp true [7,26,61] [] 0 0 (by decide)
  have Xvt:=zb 28 2 (by decide)
  have Xvu:=zp true [13,31,35] [] 0 0 (by decide)
  have Xvv:=zb 61 2 (by decide)
  have Xvw:=zp true [26,35,41] [] 0 0 (by decide)
  have Xvx:=zp true [26,31] [32] 0 1 (by decide)
  have Xvy:=zp false [17,23,27] [] 0 0 (by decide)
  have Xvz:=zp true [28,61] [32] 0 1 (by decide)
  have XvA:=zp true [11,19,28] [] 0 0 (by decide)
  have XvB:=zb 41 0 (by decide)
  have XvC:=zp true [14,26,31] [] 0 0 (by decide)
  have XvD:=zp true [11,31] [32] 0 1 (by decide)
  have XvE:=zp true [28,41,47] [] 0 0 (by decide)
  have XvF:=zp false [23,27,57] [] 0 0 (by decide)
  have XvG:=zp true [35,47] [32] 0 1 (by decide)
  have XvH:=zp true [11,31,38] [] 0 0 (by decide)
  have XvI:=zb 47 2 (by decide)
  have XvJ:=zp true [14,41,47] [] 0 0 (by decide)
  have XvK:=zp true [13,31] [32] 0 1 (by decide)
  have XvL:=zp true [37,41,47] [] 0 0 (by decide)
  have XvM:=zp true [7,13,47] [] 0 0 (by decide)
  have XvN:=zp true [13,19,61] [] 0 0 (by decide)
  have XvO:=zp true [19,31,47] [] 0 0 (by decide)
  have XvP:=zp true [14,47] [32] 0 0 (by decide)
  have XvQ:=zp true [7,28,61] [] 0 0 (by decide)
  have XvR:=zb 31 1 (by decide)
  have XvS:=zp true [13,31,47] [] 0 0 (by decide)
  have XvT:=zp true [28] [16,32] 0 1 (by decide)
  have XvU:=zp true [26,38,41] [] 0 0 (by decide)
  have XvV:=zp true [26,47] [32] 0 0 (by decide)
  have XvW:=zp false [18,20,23] [] 0 0 (by decide)
  have XvX:=zp true [31,41] [16] 0 0 (by decide)
  have XvY:=zp true [11,26,31] [] 0 0 (by decide)
  have XvZ:=zb 41 5 (by decide)
  have Xwa:=zp true [14,28,31] [] 0 0 (by decide)
  have Xwb:=zp true [11,47] [16] 0 0 (by decide)
  have Xwc:=zp true [31,35,47] [] 0 0 (by decide)
  have Xwd:=zp true [38,61] [32] 0 1 (by decide)
  have Xwe:=zb 13 0 (by decide)
  have Xwf:=zp true [11,41,47] [] 0 0 (by decide)
  have Xwg:=zb 48 0 (by decide)
  have Xwh:=zp true [19,26,31] [] 0 0 (by decide)
  have Xwi:=zp true [13,41] [16] 1 0 (by decide)
  have Xwj:=zp true [41,47,61] [] 0 0 (by decide)
  have Xwk:=zp true [7,14,47] [] 0 0 (by decide)
  have Xwl:=zb 24 4 (by decide)
  have Xwm:=zp true [13,26,41] [] 0 0 (by decide)
  have Xwn:=zc 8 (by decide)
  have Xwo:=zp true [26,28,41] [] 0 0 (by decide)
  have Xwp:=zp true [19,28] [32] 0 1 (by decide)
  have Xwq:=zp false [3,23,27] [] 0 0 (by decide)
  have Xwr:=zp true [7,41,47] [] 0 0 (by decide)
  have Xws:=zb 31 5 (by decide)
  have Xwt:=zp true [13,37,41] [] 0 0 (by decide)
  have Xwu:=zp true [7,26] [32] 0 1 (by decide)
  have Xwv:=zp true [26,47,61] [] 0 0 (by decide)
  have Xww:=zp true [28,31] [16] 1 0 (by decide)
  have Xwx:=zp false [18,27,30] [] 0 0 (by decide)
  have Xwy:=zp true [11,28,31] [] 0 0 (by decide)
  have Xwz:=zb 44 0 (by decide)
  have XwA:=zp true [14,31,35] [] 0 0 (by decide)
  have XwB:=zp true [13,19] [32] 0 1 (by decide)
  have XwC:=zp true [31,37,61] [] 0 0 (by decide)
  have XwD:=zp true [47,61] [16] 0 0 (by decide)
  have XwE:=zb 13 5 (by decide)
  have XwF:=zp true [13,14,31] [] 0 0 (by decide)
  have XwG:=zb 48 5 (by decide)
  have XwH:=zp true [19,28,35] [] 0 0 (by decide)
  have XwI:=zp true [13,47] [32] 0 1 (by decide)
  have XwJ:=zp false [15,27] [40] 0 0 (by decide)
  have XwK:=zp true [7,26,28] [] 0 0 (by decide)
  have XwL:=zb 26 2 (by decide)
  have XwM:=zp true [13,28,38] [] 0 0 (by decide)
  have XwN:=zc 0 (by decide)
  have XwO:=zp true [26,31,37] [] 0 0 (by decide)
  have XwP:=zp true [19,47] [32] 0 1 (by decide)
  have XwQ:=zp false [6,18,23] [] 0 0 (by decide)
  have XwR:=zp true [11,13,31] [] 0 0 (by decide)
  have XwS:=zb 35 1 (by decide)
  have XwT:=zp true [13,41,47] [] 0 0 (by decide)
  have XwU:=zp true [7,47] [32] 0 0 (by decide)
  have XwV:=zp true [28,31,41] [] 0 0 (by decide)
  have XwW:=zp true [28,37] [32] 0 1 (by decide)
  have XwX:=zp false [15,23,39] [] 0 0 (by decide)
  have XwY:=zp false [15,27,57] [] 0 0 (by decide)
  have XwZ:=zp true [28,47] [16] 1 0 (by decide)
  have Xxa:=zp true [11,14,31] [] 0 0 (by decide)
  have Xxb:=zb 38 2 (by decide)
  have Xxc:=zp true [14,19,47] [] 0 0 (by decide)
  have Xxd:=zp true [11,28] [32] 0 1 (by decide)
  have Xxe:=zp true [28,37,47] [] 0 0 (by decide)
  have Xxf:=zp false [23,27,30] [] 0 0 (by decide)
  have Xxg:=zp true [31,61] [16] 1 0 (by decide)
  have Xxh:=zp true [11,28,61] [] 0 0 (by decide)
  have Xxi:=zp true [14,35,47] [] 0 0 (by decide)
  have Xxj:=zp true [13,31] [16] 0 0 (by decide)
  have Xxk:=zp true [31,47,61] [] 0 0 (by decide)
  have Xxl:=zp true [7,13,28] [] 0 0 (by decide)
  have Xxm:=zb 14 4 (by decide)
  have Xxn:=zp true [13,19,28] [] 0 0 (by decide)
  have Xxo:=zc 3 (by decide)
  have Xxp:=zp true [19,28,61] [] 0 0 (by decide)
  have Xxq:=zp true [14,31] [32] 0 1 (by decide)
  have Xxr:=zp true [7,28,31] [] 0 0 (by decide)
  have Xxs:=zb 28 4 (by decide)
  have Xxt:=zp true [13,31,37] [] 0 0 (by decide)
  have Xxu:=zb 61 4 (by decide)
  have Xxv:=zp true [26,35,47] [] 0 0 (by decide)
  have Xxw:=zp true [26,38] [32] 0 1 (by decide)
  have Xxx:=zp false [6,27,57] [] 0 0 (by decide)
  have Xxy:=zp true [31,35] [32] 0 1 (by decide)
  have Xxz:=zp true [11,19,31] [] 0 0 (by decide)
  have XxA:=zb 41 1 (by decide)
  have XxB:=zp true [14,26,41] [] 0 0 (by decide)
  have XxC:=zp true [11,37] [16] 0 0 (by decide)
  have XxD:=zp true [28,47,61] [] 0 0 (by decide)
  have XxE:=zp true [37,47] [32] 0 1 (by decide)
  have XxF:=zp true [11,31,41] [] 0 0 (by decide)
  have XxG:=zb 47 4 (by decide)
  have XxH:=zp true [14,41,61] [] 0 0 (by decide)
  have XxI:=zp true [13,35] [32] 0 1 (by decide)
  have XxJ:=zp true [37,47,61] [] 0 0 (by decide)
  have XxK:=zp true [7,13,61] [] 0 0 (by decide)
  have XxL:=zb 19 3 (by decide)
  have XxM:=zp true [13,26,28] [] 0 0 (by decide)
  have XxN:=zb 59 0 (by decide)
  have XxO:=zp true [19,31,61] [] 0 0 (by decide)
  have XxP:=zp true [14,47] [32] 0 1 (by decide)
  have XxQ:=zp false [3,6,39] [] 0 0 (by decide)
  have XxR:=zp true [7,31,41] [] 0 0 (by decide)
  have XxS:=zb 31 2 (by decide)
  have XxT:=zp true [13,31,61] [] 0 0 (by decide)
  have XxU:=zp true [31] [16,32] 0 1 (by decide)
  have XxV:=zp true [26,38,47] [] 0 0 (by decide)
  have XxW:=zp true [26,47] [32] 0 1 (by decide)
  have XxX:=zp false [18,23,27] [] 0 0 (by decide)
  have XxY:=zp true [31,41] [16] 1 0 (by decide)
  have XxZ:=zp true [11,26,41] [] 0 0 (by decide)
  have Xya:=zb 42 0 (by decide)
  have Xyb:=zp true [14,28,41] [] 0 0 (by decide)
  have Xyc:=zp true [11,47] [32] 0 0 (by decide)
  have Xyd:=zp true [31,35,61] [] 0 0 (by decide)
  have Xye:=zp true [41,47] [16] 0 0 (by decide)
  have Xyf:=zb 13 1 (by decide)
  have Xyg:=zp true [11,41,61] [] 0 0 (by decide)
  have Xyh:=zb 48 2 (by decide)
  have Xyi:=zp true [19,26,47] [] 0 0 (by decide)
  have Xyj:=zp true [13,41] [32] 0 1 (by decide)
  have Xyk:=zp true [7,14,61] [] 0 0 (by decide)
  have Xyl:=zb 24 5 (by decide)
  have Xym:=zp true [13,26,47] [] 0 0 (by decide)
  have Xyn:=zb 59 3 (by decide)
  have Xyo:=zp true [26,28,47] [] 0 0 (by decide)
  have Xyp:=zp true [19,31] [16] 1 0 (by decide)
  have Xyq:=zp false [3,27,51] [] 0 0 (by decide)
  have Xyr:=zp true [7,47,61] [] 0 0 (by decide)
  have Xys:=zc 11 (by decide)
  have Xyt:=zp true [13,37,47] [] 0 0 (by decide)
  have Xyu:=zp true [7,28] [32] 0 1 (by decide)
  have Xyv:=zp true [28,31,35] [] 0 0 (by decide)
  have Xyw:=zp false [15,20,23] [] 0 0 (by decide)
  have Xyx:=zp false [18,27,51] [] 0 0 (by decide)
  have Xyy:=zp true [31,47] [16] 1 0 (by decide)
  have Xyz:=zp true [11,28,37] [] 0 0 (by decide)
  have XyA:=zb 44 1 (by decide)
  have XyB:=zp true [14,31,37] [] 0 0 (by decide)
  have XyC:=zp true [13,26] [16] 1 0 (by decide)
  have XyD:=zp true [31,38,47] [] 0 0 (by decide)
  have XyE:=zp true [47,61] [32] 0 0 (by decide)
  have XyF:=zb 14 0 (by decide)
  have XyG:=zp true [13,14,35] [] 0 0 (by decide)
  have XyH:=zb 51 3 (by decide)
  have XyI:=zp true [19,28,37] [] 0 0 (by decide)
  have XyJ:=zp true [13,61] [16] 1 0 (by decide)
  have XyK:=zp true [7,26,31] [] 0 0 (by decide)
  have XyL:=zb 26 4 (by decide)
  have XyM:=zp true [13,28,41] [] 0 0 (by decide)
  have XyN:=zb 61 0 (by decide)
  have XyO:=zp true [26,31,41] [] 0 0 (by decide)
  have XyP:=zp true [26,28] [16] 1 0 (by decide)
  have XyQ:=zp false [6,18,27] [] 0 0 (by decide)
  have XyR:=zp true [11,13,41] [] 0 0 (by decide)
  have XyS:=zb 35 2 (by decide)
  have XyT:=zp true [13,41,61] [] 0 0 (by decide)
  have XyU:=zp true [7,47] [32] 0 1 (by decide)
  have XyV:=zp true [28,31,47] [] 0 0 (by decide)
  have XyW:=zp true [28,38] [32] 0 1 (by decide)
  have XyX:=zp false [15,27,30] [] 0 0 (by decide)
  have XyY:=zp false [15,30,57] [] 0 0 (by decide)
  have XyZ:=zp true [28,47] [32] 0 0 (by decide)
  have Xza:=zp true [11,14,41] [] 0 0 (by decide)
  have Xzb:=zb 38 3 (by decide)
  have Xzc:=zp true [14,19,61] [] 0 0 (by decide)
  have Xzd:=zp true [28,38,41] [] 0 0 (by decide)
  have Xze:=zp false [23,27,51] [] 0 0 (by decide)
  have Xzf:=zp true [31,61] [32] 0 0 (by decide)
  have Xzg:=zp true [11,31,35] [] 0 0 (by decide)
  have Xzh:=zb 47 0 (by decide)
  have Xzi:=zp true [14,35,61] [] 0 0 (by decide)
  have Xzj:=zp true [13,31] [16] 1 0 (by decide)
  have Xzk:=zp true [35,41,47] [] 0 0 (by decide)
  have Xzl:=zp true [7,13,31] [] 0 0 (by decide)
  have Xzm:=zb 14 5 (by decide)
  have Xzn:=zp true [13,19,31] [] 0 0 (by decide)
  have Xzo:=zc 9 (by decide)
  have Xzp:=zp true [19,31,37] [] 0 0 (by decide)
  have Xzq:=zp true [14,47] [16] 0 0 (by decide)
  have Xzr:=zp true [7,28,41] [] 0 0 (by decide)
  have Xzs:=zb 28 5 (by decide)
  have Xzt:=zp true [13,31,38] [] 0 0 (by decide)
  have Xzu:=zb 61 5 (by decide)
  have Xzv:=zp true [26,37,41] [] 0 0 (by decide)
  have Xzw:=zp true [26,41] [32] 0 1 (by decide)
  have Xzx:=zp false [6,33,39] [] 0 0 (by decide)
  have Xzy:=zp true [31,37] [32] 0 1 (by decide)
  have Xzz:=zp true [11,19,47] [] 0 0 (by decide)
  have XzA:=zb 41 2 (by decide)
  have XzB:=zp true [14,26,47] [] 0 0 (by decide)
  have XzC:=zp true [11,38] [32] 0 1 (by decide)
  have XzD:=zp true [31,35,37] [] 0 0 (by decide)
  have XzE:=zp true [38,41] [32] 0 1 (by decide)
  have XzF:=zb 11 2 (by decide)
  have XzG:=zp true [11,31,47] [] 0 0 (by decide)
  have XzH:=zc 10 (by decide)
  have XzI:=zp true [14,47,61] [] 0 0 (by decide)
  have XzJ:=zp true [13,37] [32] 0 1 (by decide)
  have XzK:=zp true [38,41,47] [] 0 0 (by decide)
  have XzL:=zp true [7,14,28] [] 0 0 (by decide)
  have XzM:=zb 22 0 (by decide)
  have XzN:=zp true [13,26,31] [] 0 0 (by decide)
  have XzO:=zb 59 1 (by decide)
  have XzP:=zp true [19,47,61] [] 0 0 (by decide)
  have XzQ:=zp true [14,61] [16] 1 0 (by decide)
  have XzR:=zp false [3,15,51] [] 0 0 (by decide)
  have XzS:=zp true [7,31,47] [] 0 0 (by decide)
  have XzT:=zb 31 3 (by decide)
  have XzU:=zp true [13,35,47] [] 0 0 (by decide)
  have XzV:=zp true [7,11] [32] 0 1 (by decide)
  have XzW:=zp true [26,38,61] [] 0 0 (by decide)
  have XzX:=zp true [26,61] [32] 0 1 (by decide)
  have XzY:=zp false [15,18,23] [] 0 0 (by decide)
  have XzZ:=zp false [18,23,30] [] 0 0 (by decide)
  have XAa:=zp true [31,41] [32] 0 0 (by decide)
  have XAb:=zp true [11,26,47] [] 0 0 (by decide)
  have XAc:=zb 42 1 (by decide)
  have XAd:=zp true [14,28,47] [] 0 0 (by decide)
  have XAe:=zp true [11,47] [32] 0 1 (by decide)
  have XAf:=zp true [31,37,41] [] 0 0 (by decide)
  have XAg:=zp true [41,47] [32] 0 0 (by decide)
  have XAh:=zb 13 2 (by decide)
  have XAi:=zp true [11,47,61] [] 0 0 (by decide)
  have XAj:=zp true [19,26,61] [] 0 0 (by decide)
  have XAk:=zp true [13,47] [16] 0 0 (by decide)
  have XAl:=zp true [7,19,28] [] 0 0 (by decide)
  have XAm:=zb 26 0 (by decide)
  have XAn:=zp true [13,26,61] [] 0 0 (by decide)
  have XAo:=zb 59 4 (by decide)
  have XAp:=zp true [26,28,61] [] 0 0 (by decide)
  have XAq:=zp true [19,31] [32] 0 1 (by decide)
  have XAr:=zp false [5,23,39] [] 0 0 (by decide)
  have XAs:=zp true [11,13,26] [] 0 0 (by decide)
  have XAt:=zb 33 0 (by decide)
  have XAu:=zp true [13,37,61] [] 0 0 (by decide)
  have XAv:=zp true [7,31] [32] 0 1 (by decide)
  have XAw:=zp true [28,31,37] [] 0 0 (by decide)
  have XAx:=zp true [28,31] [32] 0 1 (by decide)
  have XAy:=zp false [15,20,27] [] 0 0 (by decide)
  have XAz:=zp false [18,27,54] [] 0 0 (by decide)
  have XAA:=zp true [11,28,38] [] 0 0 (by decide)
  have XAB:=zb 44 2 (by decide)
  have XAC:=zp true [14,31,41] [] 0 0 (by decide)
  have XAD:=zp true [13,26] [32] 0 1 (by decide)
  have XAE:=zp true [31,38,61] [] 0 0 (by decide)
  have XAF:=zp true [47,61] [32] 0 1 (by decide)
  have XAG:=zb 14 1 (by decide)
  have XAH:=zp true [13,14,41] [] 0 0 (by decide)
  have XAI:=zb 53 0 (by decide)
  have XAJ:=zp true [19,28,38] [] 0 0 (by decide)
  have XAK:=zp true [13,61] [32] 0 1 (by decide)
  have XAL:=zp true [7,26,41] [] 0 0 (by decide)
  have XAM:=zb 28 0 (by decide)
  have XAN:=zp true [13,28,47] [] 0 0 (by decide)
  have XAO:=zb 61 1 (by decide)
  have XAP:=zp true [26,31,47] [] 0 0 (by decide)
  have XAQ:=zp true [26,28] [32] 0 1 (by decide)
  have XAR:=zp false [6,20,23] [] 0 0 (by decide)
  have XAS:=zp true [11,13,47] [] 0 0 (by decide)
  have XAT:=zp true [13,47,61] [] 0 0 (by decide)
  have XAU:=zp true [11,13] [32] 0 1 (by decide)
  have XAV:=zp true [28,31,61] [] 0 0 (by decide)
  have XAW:=zp true [28,41] [16] 1 0 (by decide)
  have XAX:=zp false [15,27,39] [] 0 0 (by decide)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := (zi 0 0 (by decide))
  have u65 := (zi 0 1 (by decide))
  have u43 := (zi 42 0 (by decide))
  have u107 := (zi 42 1 (by decide))
  have u45 := (zi 44 0 (by decide))
  have u109 := (zi 44 1 (by decide))
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (zi 48 0 (by decide))
  have u113 := (zi 48 1 (by decide))
  have u56 := (R u120 (zs 55 (by decide)) 120)
  have u126 := (R u128 (R u127 (R u120 (zu 63 1 [62,61,55] (by decide)) 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 (zu 63 1 [62,55,47] (by decide)) 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 (zu 63 1 [62,55,31] (by decide)) 120) 127) 128)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have Xab:=bk65.1.2.1.1.2.1
  have Xac:=bk65.1.1.2.1.2.1
  have Xae:=bk1.2.1.2.1.1
  have Xag:=bk65.2.1.2.1.1
  have Xah:=bk1.1.2.2.1.1
  have Xai:=bk65.1.1.1.1.2.1
  have Xak:=bk65.1.1.2.1.1
  have Xal:=bk1.1.2.1.2.1.2
  have Xam:=bk1.1.2.2.1.2.2
  have Xan:=bk65.1.1.1.2.1
  have Xaq:=bk65.1.1.2.2.1.2
  have Xar:=bk1.2.1.1.2.2.1
  have Xas:=bk1.1.2.1.2.2.1
  have Xat:=bk1.1.2.2.2.1.1
  have Xau:=bk65.1.1.1.1.2.2
  have Xav:=bk1.2.1.2.1.2.2
  have Xaw:=bk65.1.2.1.1.1
  have Xax:=bk1.1.2.2.1.2.1
  have Xay:=bk65.1.2.1.2.1.1
  have XaF:=bk43.1.1.2.1.2.2
  have XaH:=bk107.1.1.1.1.2.1
  have XaS:=bk45.2.1.2.1.2.1
  have XaZ:=bk43.1.2.1.2.2.2
  have Xbb:=bk113.1.1.2.1.2.1
  have Xbi:=bk43.2.1.2.2.1.2
  have Xbk:=bk113.2.1.2.1.1
  have Xbl:=bk113.2.2.1.2.2.1
  have Xbn:=bk107.1.1.2.2.1.2
  have Xbo:=bk107.1.1.1.2.1.2
  have Xbr:=bk109.1.2.2.1.1
  have XbA:=bk43.2.2.1.2.1.2
  have XbH:=bk107.1.2.2.2.1.2
  have XbJ:=bk49.1.2.1.2.2.2
  have XbK:=bk1.2.2.1.2.1.2
  have XbL:=bk65.2.1.2.2.1.1
  have XbP:=bk1.2.1.1.1.1
  have XbQ:=bk107.2.1.2.1.2.1
  have XbS:=bk113.2.1.1.1.2.1
  have XbY:=bk43.1.2.1.1.2.1
  have Xca:=bk109.2.1.2.1.1
  have Xcf:=bk45.1.1.1.1.2.1
  have Xcl:=bk43.2.2.2.1.2.1
  have Xcp:=bk107.2.1.1.2.1.2
  have Xcr:=bk113.1.2.1.2.2.2
  have Xcs:=bk65.2.2.1.1.2.1
  have Xcu:=bk45.2.2.1.2.2.1
  have Xcv:=bk43.1.1.1.1.1
  have Xcx:=bk65.2.1.1.1.1
  have Xcy:=bk45.1.2.2.2.1
  have XcH:=bk107.1.2.1.1.2.2
  have XcJ:=bk45.2.1.2.2.2.2
  have XcK:=bk65.2.1.1.1.2.2
  have XcN:=bk109.1.1.2.1.1
  have XcO:=bk109.1.1.1.2.1
  have XcP:=bk43.1.2.2.1.2.1
  have XcU:=bk107.2.2.2.2.2.1
  have XcY:=bk43.2.1.2.2.1.1
  have Xda:=bk49.2.1.2.1.2.1
  have Xde:=bk43.1.1.1.2.1.2
  have Xdh:=bk45.1.2.1.2.2.2
  have Xdm:=bk107.1.1.1.1.2.2
  have Xdp:=bk109.1.2.2.2.1
  have Xdy:=bk45.2.1.2.1.1
  have XdF:=bk43.1.2.1.2.2.1
  have XdH:=bk113.1.1.2.2.2.2
  have XdJ:=bk1.2.1.2.2.1.1
  have XdN:=bk1.1.2.2.2.1.2
  have XdO:=bk43.2.1.1.2.2.2
  have XdQ:=bk113.2.1.1.2.1
  have XdS:=bk113.2.1.2.2.2.2
  have XdU:=bk107.1.1.2.2.1.1
  have XdW:=bk107.1.1.1.2.2.1
  have XdZ:=bk109.1.2.1.2.2.1
  have Xei:=bk43.2.2.1.1.2.2
  have Xep:=bk107.2.1.1.1.1
  have Xer:=bk49.1.2.2.1.1
  have Xes:=bk1.2.2.1.1.2.2
  have Xet:=bk65.2.1.2.2.1.2
  have Xeu:=bk45.2.2.2.1.2.2
  have Xex:=bk65.1.2.2.2.1.2
  have Xey:=bk107.2.1.2.1.1
  have XeF:=bk45.2.2.1.1.2.1
  have XeG:=bk65.2.1.1.2.1.2
  have XeI:=bk49.2.2.2.1.1
  have XeL:=bk45.1.1.2.1.1
  have XeM:=bk43.1.2.2.2.1.2
  have XeR:=bk107.2.2.2.1.1
  have XeX:=bk113.1.2.2.2.1
  have XeY:=bk65.2.2.1.2.2.2
  have Xfa:=bk109.2.2.2.2.2.2
  have Xfb:=bk43.1.1.1.1.2.1
  have Xfe:=bk45.2.1.1.1.1
  have Xfn:=bk107.1.2.1.2.1.1
  have Xfp:=bk45.2.1.2.2.1
  have Xfu:=bk109.1.1.2.1.2
  have Xfv:=bk109.1.1.1.1.2
  have Xfw:=bk43.1.2.2.1.2.2
  have Xfy:=bk113.1.1.1.2.1
  have XfF:=bk43.2.1.2.1.1
  have XfH:=bk49.2.1.1.2.2.2
  have XfL:=bk43.1.1.1.2.2.1
  have XfO:=bk45.1.2.1.2.2.1
  have XfQ:=bk49.2.2.1.1.1
  have XfS:=bk43.1.2.1.1.1
  have XfU:=bk107.1.1.2.1.1
  have XfX:=bk109.2.1.1.1.1
  have Xgg:=bk45.2.2.1.2.1
  have Xgn:=bk43.2.1.1.2.1.2
  have Xgp:=bk113.1.2.1.1.2.2
  have Xgr:=bk1.2.1.2.2.1.2
  have Xgu:=bk1.1.2.2.2.2.1
  have Xgv:=bk43.2.1.1.2.2.1
  have Xgx:=bk113.2.1.1.1.2.2
  have Xgz:=bk113.2.1.2.2.2.1
  have XgB:=bk107.1.1.2.2.2.1
  have XgD:=bk107.1.1.1.2.2.2
  have XgG:=bk109.1.2.1.2.1
  have XgM:=bk45.1.1.1.1.1
  have XgP:=bk43.2.2.1.1.2.1
  have XgS:=bk43.2.2.2.2.1.1
  have XgT:=bk1.2.2.2.2.2.1
  have XgW:=bk107.1.2.2.2.1.1
  have XgY:=bk49.1.2.2.2.1
  have XgZ:=bk1.2.2.1.2.1.1
  have Xha:=bk65.2.1.2.2.2.1
  have Xhb:=bk45.2.2.2.1.2.1
  have Xhe:=bk65.1.2.2.2.2.1
  have Xhf:=bk107.2.1.1.2.2.1
  have Xhn:=bk43.1.2.1.2.1.2
  have Xhp:=bk45.2.2.1.1.1
  have Xhq:=bk65.2.1.1.2.2.1
  have Xhv:=bk45.1.1.1.2.2.2
  have Xhw:=bk43.2.1.1.1.1
  have XhB:=bk107.2.2.1.2.2.2
  have XhF:=bk43.2.1.2.1.2.2
  have XhH:=bk113.1.2.1.2.1
  have XhI:=bk65.2.1.2.2.2.2
  have XhK:=bk109.2.2.2.2.2.1
  have XhL:=bk43.1.1.1.1.2.2
  have XhO:=bk45.1.2.2.1.2.2
  have XhW:=bk107.1.2.1.2.1.2
  have XhY:=bk45.2.1.2.2.2.1
  have Xid:=bk109.1.1.2.2.2.1
  have Xif:=bk43.1.2.2.1.1
  have Xih:=bk113.1.1.1.2.2.1
  have Xio:=bk43.2.1.2.2.2.1
  have Xiq:=bk113.2.1.2.2.1
  have Xiu:=bk43.1.1.1.2.2.2
  have Xix:=bk45.1.2.1.2.1
  have Xiz:=bk49.2.1.2.2.2.2
  have XiB:=bk107.1.1.2.1.2.2
  have XiD:=bk107.1.1.2.1.2.1
  have XiF:=bk109.1.2.2.1.2
  have XiO:=bk109.2.1.2.2.1
  have XiZ:=bk1.2.1.2.2.2.1
  have Xjd:=bk43.2.2.1.1.1
  have Xjf:=bk113.2.1.1.2.2.2
  have Xjn:=bk109.1.2.1.1.2
  have Xjs:=bk45.1.1.1.1.2.2
  have Xjy:=bk43.2.2.2.1.2.2
  have Xjz:=bk1.2.2.2.2.1.2
  have XjC:=bk107.1.2.1.2.2.1
  have XjE:=bk49.1.2.2.1.2.2
  have XjF:=bk65.2.2.1.2.1.2
  have XjH:=bk45.2.2.2.1.1
  have XjI:=bk43.1.1.1.2.1.1
  have XjK:=bk65.1.2.2.2.2.2
  have XjL:=bk45.1.2.2.2.2.1
  have XjU:=bk107.1.2.1.1.2.1
  have XjW:=bk45.2.2.1.1.2.2
  have XjX:=bk65.2.1.1.1.2.1
  have Xkb:=bk45.1.1.2.2.1
  have Xkc:=bk45.1.1.1.2.2.1
  have Xkd:=bk43.1.2.2.2.1.1
  have Xki:=bk107.2.2.2.2.2.2
  have Xkm:=bk43.2.1.2.1.2.1
  have Xkp:=bk65.2.2.1.1.1
  have Xks:=bk43.1.1.2.1.1
  have Xkv:=bk45.1.2.2.1.1
  have XkG:=bk45.2.1.2.1.2.2
  have XkK:=bk109.1.2.1.1.1
  have XkM:=bk43.2.1.1.2.1.1
  have XkO:=bk113.1.1.1.1.2.2
  have XkV:=bk43.2.1.2.2.2.2
  have XkX:=bk113.2.1.2.1.2.1
  have Xlb:=bk107.1.1.1.1.1
  have Xle:=bk45.2.1.1.2.2.2
  have Xlh:=bk1.2.1.2.1.2.1
  have Xlj:=bk1.1.1.1.1.2.1
  have Xlq:=bk113.2.2.2.2.2.1
  have Xls:=bk65.1.1.2.2.2.2
  have Xlx:=bk49.1.2.1.2.1
  have Xly:=bk65.2.2.1.1.2.2
  have XlB:=bk107.1.1.1.2.1.1
  have XlD:=bk65.2.1.1.2.1.1
  have XlH:=bk109.1.2.1.2.2.2
  have XlR:=bk45.1.1.2.2.2.1
  have XlS:=bk113.2.2.1.1.2.1
  have XlX:=bk65.1.2.2.1.2.2
  have XlY:=bk43.1.1.2.2.2.1
  have XlZ:=bk49.1.2.2.2.2.1
  have Xma:=bk65.2.2.2.1.1
  have Xmp:=bk1.1.2.1.2.2.2
  have Xmr:=bk113.1.1.2.2.2.1
  have Xmt:=bk109.1.1.2.2.1
  have Xmv:=bk113.1.2.2.1.2.1
  have XmB:=bk65.2.2.2.2.2.2
  have XmJ:=bk107.1.2.2.1.2.2
  have XmK:=bk1.1.2.1.1.2.1
  have XmT:=bk65.2.1.2.1.2.2
  have XmU:=bk107.1.2.1.1.1
  have Xna:=bk109.1.2.2.2.2.1
  have Xng:=bk1.1.1.1.2.1
  have Xnn:=bk113.2.2.2.2.1.2
  have Xnq:=bk43.2.1.1.1.2.2
  have Xns:=bk113.1.1.1.1.2.1
  have Xny:=bk65.1.2.2.1.2.1
  have XnB:=bk65.2.2.1.2.1.1
  have XnR:=bk1.1.2.1.1.2.2
  have XnS:=bk113.1.1.2.1.1
  have XnU:=bk45.1.2.1.1.2.1
  have XnV:=bk113.2.2.1.1.1
  have XnY:=bk65.1.2.2.2.1.1
  have XnZ:=bk49.1.2.1.1.2.2
  have Xod:=bk49.2.1.1.1.2.1
  have Xox:=bk65.2.2.2.2.1.2
  have XoA:=bk65.1.1.2.2.2.1
  have XoF:=bk107.1.2.2.1.1
  have XoG:=bk65.1.2.1.2.1.2
  have XoN:=bk107.2.2.1.2.2.1
  have XoO:=bk65.2.1.1.2.2.2
  have XoP:=bk113.1.2.2.1.2.2
  have Xpa:=bk113.2.2.2.1.2.2
  have Xpb:=bk1.1.1.2.1.2.1
  have Xph:=bk113.2.2.2.2.2.2
  have Xpl:=bk113.1.1.2.1.2.2
  have Xpm:=bk113.2.2.1.2.1
  have Xps:=bk65.1.2.1.2.2.2
  have Xpt:=bk65.2.2.1.2.2.1
  have XpE:=bk65.1.1.1.2.2.1
  have XpK:=bk1.1.2.1.2.1.1
  have XpL:=bk113.1.2.1.1.1
  have XpN:=bk45.1.2.1.1.1
  have XpO:=bk113.2.2.2.1.1
  have XpX:=bk45.1.2.2.1.2.1
  have Xqa:=bk113.2.1.2.1.2.2
  have Xqg:=bk65.1.1.2.1.2.2
  have Xqo:=bk113.1.2.1.1.2.1
  have Xqr:=bk109.1.1.2.2.2.2
  have Xqt:=bk107.1.1.2.2.2.2
  have Xqu:=bk113.1.2.1.2.2.1
  have XqC:=bk113.2.1.1.2.2.1
  have XqF:=bk65.2.2.2.2.1.1
  have XqH:=bk65.1.1.2.2.1.1
  have XqL:=bk107.1.2.1.2.2.2
  have XqM:=bk65.1.2.1.2.2.1
  have XqS:=bk113.2.1.1.1.1
  have XqY:=bk113.2.2.2.2.1.1
  have Xrl:=bk113.1.1.2.2.1
  have Xrm:=bk45.1.1.2.2.2.2
  have Xrn:=bk113.2.2.1.1.2.2
  have Xrr:=bk65.1.2.2.1.1
  have Xrs:=bk49.1.2.2.1.2.1
  have Xrz:=bk49.2.1.2.1.1
  have XrH:=bk65.1.1.1.1.1
  have XrL:=bk107.1.2.2.2.2.1
  have XrN:=bk113.2.2.1.2.2.2
  have XrP:=bk113.1.2.2.1.1
  have XrZ:=bk65.1.1.1.2.2.2
  have Xse:=bk107.1.2.2.1.2.1
  have Xsi:=bk113.1.2.2.2.2.1
  have Xsr:=bk113.1.1.1.2.2.2
  have Xst:=bk49.2.2.1.1.2.2
  have Xsv:=bk65.1.2.1.1.2.2
  have Xsx:=bk49.1.2.1.2.2.1
  have XsE:=bk65.2.1.2.1.2.1
  have XsF:=bk113.1.2.2.2.2.2
  have XsR:=bk113.2.2.2.1.2.1
  by_cases h94 : (∃ i, (z i).2.val=29 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1)
  · have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
    have u90 := (R (R (R u94 (R (R (zl 29 1 [28,31,25,13,61] (by decide)) u78 78) u93 93) 94) u96 96) u126 126)
    have u86 := (R (R (R u94 (R (R (zl 29 1 [28,31,21,13,61] (by decide)) u78 78) u93 93) 94) u96 96) u126 126)
    have u22 := (R u86 XaA 86)
    have u26 := (R u90 XaB 90)
    have good : Claims4 f s16470 := ⟨⟨⟨⟨⟨⟨(R u1 Xaa 1),(R (R XsT u16 16) u28 28),(R u1 Xaa 1),(R u1 Xaa 1)⟩,(R u90 XaC 90),(R u120 XaD 120),(R XsU u93 93)⟩,⟨XaE,XaF,(R u128 (R u127 XaG 127) 128),(R (R XsV u78 78) u126 126)⟩,⟨XaH,(R u120 XaI 120),XsW,(R XsX u93 93)⟩,⟨(zu 18 0 [19,26,2] (by decide)),(R u45 XaJ 45),XsY,(R (R XsZ u93 93) u112 112)⟩⟩,⟨⟨⟨Xab,(R Xta u28 28),Xab,Xab⟩,XaK,(R u127 (R u120 XaL 120) 127),(R (R Xtb u96 96) u112 112)⟩,⟨XaM,XaN,XaO,(R Xtc u93 93)⟩,⟨XaP,XaQ,Xtd,(R (R Xte u96 96) u112 112)⟩,⟨XaR,XaS,(R (R Xtf u78 78) u93 93),(R (R Xtg u96 96) u112 112)⟩⟩,⟨⟨XaT,XaU,(R u60 XaV 60),(R Xth u93 93)⟩,⟨(R XaW u88 88),XaX,Xti,(R (R Xtj u78 78) u112 112)⟩,⟨(R (R XaY u16 16) u30 30),XaZ,Xtk,(R Xtl u93 93)⟩,⟨(R u23 Xba 23),Xbb,(R Xtm u93 93),(R Xtn u16 16)⟩⟩,⟨⟨Xbc,Xbd,(R (R u60 (R Xbe u28 28) 60) u64 64),(R Xto u112 112)⟩,⟨(R Xbf u26 26),Xbg,Xtp,(R (R (R Xtq u78 78) u93 93) u126 126)⟩,⟨(R (R (R Xbh u78 78) u96 96) u112 112),Xbi,Xtr,(R (R Xts u96 96) u126 126)⟩,⟨(R u23 Xbj 23),Xbk,(R Xtt u96 96),(R (R Xtu u28 28) u88 88)⟩⟩⟩,⟨⟨⟨⟨Xac,(R Xtv u28 28),Xac,Xac⟩,(R u94 (R u90 (zu 25 1 [29,9,57] (by decide)) 90) 94),Xbl,(R (R Xtw u93 93) u112 112)⟩,⟨Xbm,Xbn,Xad,(R Xtx u126 126)⟩,⟨Xbo,(R u120 Xbp 120),Xty,(R Xtz u93 93)⟩,⟨Xbq,Xbr,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),(R (R XtA u93 93) u112 112)⟩⟩,⟨⟨⟨Xae,(R (R XtB u28 28) u88 88),Xae,Xae⟩,(R u90 Xbs 90),(R u128 (R u120 Xbt 120) 128),(R (R XtC u96 96) u126 126)⟩,⟨Xbu,Xbv,Xbw,(R XtD u96 96)⟩,⟨Xbx,Xby,XtE,(R XtF u126 126)⟩,⟨(R Xbz u88 88),(R u45 XbA 45),(R (R XtG u78 78) u96 96),(R (R XtH u112 112) u126 126)⟩⟩,⟨⟨XbB,(R u23 XbC 23),(R (R XbD u124 124) u126 126),(R XtI u78 78)⟩,⟨(R XbE u88 88),XbF,XtJ,(R (R XtK u78 78) u112 112)⟩,⟨(R XbG u16 16),XbH,XtL,(R XtM u96 96)⟩,⟨(R u23 XbI 23),XbJ,(R XtN u112 112),(R (R XtO u28 28) u88 88)⟩⟩,⟨⟨XbK,(R u113 XbL 113),XbM,(R (R XtP u93 93) u112 112)⟩,⟨(R u90 XbN 90),(R XbO u111 111),XtQ,(R (R XtR u78 78) u96 96)⟩,⟨(R u49 XbP 49),XbQ,XtS,(R XtT u112 112)⟩,⟨XbR,XbS,(R XtU u112 112),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Xaf 65),(R XtV u28 28),(R u65 Xaf 65),(R u65 Xaf 65)⟩,(R XbT u28 28),XbU,(R XtW u96 96)⟩,⟨XbV,XbW,(zb 0 5 (by decide)),(R XtX u93 93)⟩,⟨(R (R XbX u16 16) u28 28),(R u45 XbY 45),XtY,(R XtZ u126 126)⟩,⟨(R XbZ u87 87),Xca,Xua,(R Xub u96 96)⟩⟩,⟨⟨⟨Xag,(R Xuc u28 28),Xag,Xag⟩,(R (R Xcb u96 96) u124 124),(R u120 (R Xcc u88 88) 120),(R Xud u112 112)⟩,⟨Xcd,Xce,Xue,(R (R Xuf u96 96) u126 126)⟩,⟨Xcf,Xcg,Xug,(R Xuh u93 93)⟩,⟨Xch,(R Xci u16 16),(R Xui u78 78),(R (R Xuj u112 112) u126 126)⟩⟩,⟨⟨Xcj,(R u127 Xck 127),(R u60 Xcl 60),(R Xuk u96 96)⟩,⟨Xcm,Xcn,Xul,(R Xum u78 78)⟩,⟨(R Xco u111 111),Xcp,Xun,(R (R Xuo u93 93) u96 96)⟩,⟨(R u23 Xcq 23),Xcr,(R Xup u126 126),(R Xuq u28 28)⟩⟩,⟨⟨Xcs,Xct,Xcu,(R (R Xur u96 96) u126 126)⟩,⟨Xcv,Xcw,Xus,(R (R Xut u78 78) u126 126)⟩,⟨(R u113 Xcx 113),Xcy,(R Xuu u78 78),(R Xuv u112 112)⟩,⟨(R u90 Xcz 90),(R u60 XcA 60),(R (R (zp true [28,31] [16] 0 0 (by decide)) u93 93) u96 96),(R (R Xuw u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨Xah,(R Xux u88 88),Xah,Xah⟩,XcB,(R u120 (R u86 XcC 86) 120),(R Xuy u96 96)⟩,⟨(R u23 XcD 23),XcE,XcF,(R Xuz u126 126)⟩,⟨XcG,(R u109 XcH 109),XuA,(R (R XuB u93 93) u126 126)⟩,⟨XcI,XcJ,(R XuC u78 78),(R (R XuD u96 96) u112 112)⟩⟩,⟨⟨XcK,(zl 28 0 [30,24,20,12,60] (by decide)),(R u60 XcL 60),(R XuE u112 112)⟩,⟨(R XcM u16 16),XcN,XuF,(R (R XuG u78 78) u93 93)⟩,⟨XcO,XcP,XuH,(R (R XuI u93 93) u96 96)⟩,⟨(R (R XcQ u87 87) u93 93),(R u49 XcR 49),(R (R XuJ u78 78) u112 112),(R (R XuK u16 16) u88 88)⟩⟩,⟨⟨XcS,(R (R (R (R XcT u16 16) u28 28) u30 30) u64 64),(R u127 XcU 127),(R XuL u112 112)⟩,⟨XcV,XcW,XuM,(R (R (R XuN u78 78) u93 93) u96 96)⟩,⟨(R XcX u111 111),(R u60 XcY 60),XuO,(R XuP u96 96)⟩,⟨(R u23 XcZ 23),Xda,(R XuQ u112 112),(R (R XuR u16 16) u28 28)⟩⟩,⟨⟨Xdb,Xdc,(R (R Xdd u30 30) u64 64),(R (R XuS u78 78) u93 93)⟩,⟨Xde,Xdf,XuT,(R (R XuU u78 78) u112 112)⟩,⟨(R u90 (R u86 Xdg 86) 90),Xdh,(R XuV u112 112),(R (R XuW u93 93) u96 96)⟩,⟨(R u94 (R u90 (zu 25 1 [24,29,17] (by decide)) 90) 94),(R u120 Xdi 120),(R XuX u93 93),(R (R (R XuY u16 16) u28 28) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xai,(R (R XuZ u16 16) u28 28),Xai,Xai⟩,(R u94 (R u90 (zu 25 1 [27,29,17] (by decide)) 90) 94),(R Xdj u124 124),(R (R Xva u93 93) u112 112)⟩,⟨Xdk,bk43.1.1.2.2.1.1,(R u127 (R Xdl u111 111) 127),(R Xvb u93 93)⟩,⟨Xdm,(R u120 Xdn 120),Xvc,(R Xvd u96 96)⟩,⟨(R u23 Xdo 23),Xdp,Xve,(R Xvf u93 93)⟩⟩,⟨⟨⟨Xaj,(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Xaj,Xaj⟩,Xdq,(R u127 (R u120 Xdr 120) 127),(R (R Xvg u96 96) u126 126)⟩,⟨Xds,Xdt,Xdu,(R (R Xvh u93 93) u112 112)⟩,⟨Xdv,Xdw,Xvi,(R (R Xvj u96 96) u126 126)⟩,⟨Xdx,Xdy,(R (R Xvk u78 78) u93 93),(R (R Xvl u96 96) u126 126)⟩⟩,⟨⟨Xdz,(R u23 XdA 23),(R XdB u26 26),(R Xvm u78 78)⟩,⟨XdC,XdD,Xvn,(R (R Xvo u78 78) u126 126)⟩,⟨XdE,XdF,Xvp,(R (R Xvq u93 93) u112 112)⟩,⟨(R u23 XdG 23),XdH,(R Xvr u96 96),(zp false [17,18] [40] 0 0 (by decide))⟩⟩,⟨⟨XdI,(R u49 XdJ 49),(R u60 (R XdK u28 28) 60),(R Xvs u126 126)⟩,⟨(R XdL u26 26),(R XdM u111 111),Xvt,(R (R Xvu u78 78) u96 96)⟩,⟨(R u49 XdN 49),(R u60 XdO 60),Xvv,Xvw⟩,⟨XdP,XdQ,(R Xvx u96 96),(R (zp false [6,27,54] [] 0 0 (by decide)) u28 28)⟩⟩⟩,⟨⟨⟨⟨Xak,(R (R Xvy u28 28) u88 88),Xak,Xak⟩,(R u90 XdR 90),XdS,(R (R Xvz u93 93) u126 126)⟩,⟨XdT,XdU,XdV,(R XvA u93 93)⟩,⟨XdW,(R u120 XdX 120),XvB,(R XvC u96 96)⟩,⟨XdY,XdZ,(R XvD u96 96),(R (R XvE u93 93) u112 112)⟩⟩,⟨⟨⟨Xlh,(R (R XvF u28 28) u88 88),Xlh,Xlh⟩,(R u90 Xea 90),(R u128 (R u120 Xeb 120) 128),(R XvG u112 112)⟩,⟨(R Xec u87 87),Xed,Xee,(R XvH u96 96)⟩,⟨Xef,Xeg,XvI,(R XvJ u112 112)⟩,⟨(R Xeh u88 88),(R u45 Xei 45),(R (R XvK u78 78) u96 96),(R XvL u112 112)⟩⟩,⟨⟨Xej,Xek,Xel,(R (R XvM u78 78) u112 112)⟩,⟨(R Xem u88 88),Xen,(zb 17 3 (by decide)),(R (R XvN u78 78) u126 126)⟩,⟨(R Xeo u16 16),Xep,Xad,(R (R XvO u96 96) u112 112)⟩,⟨(R u23 Xeq 23),Xer,(R XvP u112 112),(R (zp false [27,39] [40] 0 0 (by decide)) u28 28)⟩⟩,⟨⟨Xes,(R u113 Xet 113),Xeu,(R (R XvQ u93 93) u126 126)⟩,⟨(R u90 Xev 90),(R Xew u111 111),XvR,(R (R (R XvS u78 78) u96 96) u112 112)⟩,⟨(R u113 Xex 113),Xey,(R XvT u93 93),XvU⟩,⟨(R (zl 24 0 [25,26,28,16,8] (by decide)) u26 26),Xez,(R XvV u112 112),(R (zp false [9,23,30] [] 0 0 (by decide)) u88 88)⟩⟩⟩,⟨⟨⟨⟨Xal,(R XvW u88 88),Xal,Xal⟩,(R XeA u28 28),XeB,(R XvX u96 96)⟩,⟨(R u23 (zu 6 0 [7,2,22] (by decide)) 23),XeC,Xaz,(R XvY u96 96)⟩,⟨(R (R XeD u16 16) u28 28),(R u45 bk43.1.2.1.1.2.2 45),XvZ,(R (R Xwa u93 93) u96 96)⟩,⟨(R XeE u87 87),XeF,(R Xwb u112 112),(R (R Xwc u96 96) u112 112)⟩⟩,⟨⟨XeG,(R XeH u30 30),XeI,(R Xwd u126 126)⟩,⟨XeJ,XeK,Xwe,(R Xwf u112 112)⟩,⟨XeL,XeM,Xwg,(R Xwh u96 96)⟩,⟨(R u23 XeN 23),(R (R XeO u16 16) u64 64),(R Xwi u78 78),(R (R Xwj u112 112) u126 126)⟩⟩,⟨⟨XeP,(R (R (R XeQ u87 87) u93 93) u96 96),(R u127 XeR 127),(R Xwk u112 112)⟩,⟨XeS,XeT,Xwl,(R Xwm u78 78)⟩,⟨(R XeU u111 111),(R (R u107 XeV 107) u111 111),Xwn,(R Xwo u93 93)⟩,⟨(R u23 XeW 23),XeX,(R Xwp u93 93),(R (R Xwq u28 28) u88 88)⟩⟩,⟨⟨XeY,XeZ,(R u127 Xfa 127),(R Xwr u112 112)⟩,⟨Xfb,Xfc,Xws,(R Xwt u78 78)⟩,⟨(R (R Xfd u22 22) u26 26),Xfe,Xwu,(R (R Xwv u112 112) u126 126)⟩,⟨(R u90 Xff 90),(R u60 Xfg 60),(R (R Xww u93 93) u96 96),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16)⟩⟩⟩,⟨⟨⟨⟨Xam,(R Xwx u28 28),Xam,Xam⟩,Xfh,(R u120 (R u86 Xfi 86) 120),(R (R (zp true [31,47] [16] 0 0 (by decide)) u96 96) u112 112)⟩,⟨(R u23 Xfj 23),Xfk,Xfl,(R (R Xwy u93 93) u96 96)⟩,⟨Xfm,(R u109 Xfn 109),Xwz,(R XwA u96 96)⟩,⟨Xfo,Xfp,(R XwB u78 78),(R (R XwC u96 96) u126 126)⟩⟩,⟨⟨Xfq,Xfr,(R u60 Xfs 60),(R (R XwD u112 112) u126 126)⟩,⟨Xft,Xfu,XwE,(R (R XwF u78 78) u96 96)⟩,⟨Xfv,Xfw,XwG,(R XwH u93 93)⟩,⟨(R (R u86 Xfx 86) u88 88),Xfy,(R (R XwI u78 78) u112 112),(R (R XwJ u16 16) u28 28)⟩⟩,⟨⟨Xfz,(R (R (R XfA u16 16) u30 30) u64 64),(R u60 XfB 60),(R XwK u93 93)⟩,⟨XfC,XfD,XwL,(R (R XwM u78 78) u93 93)⟩,⟨XfE,XfF,XwN,(R XwO u96 96)⟩,⟨(R u23 XfG 23),XfH,(R XwP u112 112),(R XwQ u88 88)⟩⟩,⟨⟨XfI,XfJ,(R (R XfK u30 30) u64 64),(R (R XwR u78 78) u96 96)⟩,⟨XfL,XfM,XwS,(R (R XwT u78 78) u112 112)⟩,⟨(R u90 (R u86 XfN 86) 90),XfO,(R XwU u112 112),(R (R XwV u93 93) u96 96)⟩,⟨(R u94 (R u90 (zu 25 1 [24,29,9] (by decide)) 90) 94),(R u120 XfP 120),(R XwW u93 93),(R (R XwX u16 16) u88 88)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xan,(R (R XwY u16 16) u28 28),Xan,Xan⟩,(R u94 (R u90 (zu 25 1 [27,29,9] (by decide)) 90) 94),XfQ,(R (R XwZ u93 93) u112 112)⟩,⟨XfR,XfS,XfT,(R Xxa u96 96)⟩,⟨XfU,XfV,Xxb,(R Xxc u112 112)⟩,⟨(R u23 XfW 23),XfX,(R Xxd u93 93),(R (R Xxe u93 93) u112 112)⟩⟩,⟨⟨⟨Xao,(R (R Xxf u28 28) u88 88),Xao,Xao⟩,XfY,(R u127 (R u120 XfZ 120) 127),(R (R Xxg u96 96) u126 126)⟩,⟨Xga,Xgb,Xgc,(R (R Xxh u93 93) u126 126)⟩,⟨Xgd,Xge,Xap,(R Xxi u112 112)⟩,⟨(R Xgf u28 28),Xgg,(R (R Xxj u78 78) u96 96),(R (R (R Xxk u96 96) u112 112) u126 126)⟩⟩,⟨⟨Xgh,Xgi,(R u90 Xgj 90),(R (R Xxl u78 78) u93 93)⟩,⟨(R Xgk u88 88),Xgl,Xxm,(R (R Xxn u78 78) u93 93)⟩,⟨(R Xgm u16 16),Xgn,Xxo,(R (R Xxp u93 93) u126 126)⟩,⟨(R u23 Xgo 23),Xgp,(R Xxq u96 96),(zp false [18,30] [40] 0 0 (by decide))⟩⟩,⟨⟨Xgq,(R u49 Xgr 49),(R (R u60 (R Xgs u28 28) 60) u64 64),(R (R Xxr u93 93) u96 96)⟩,⟨(R (zl 9 0 [11,13,1,25,41] (by decide)) u26 26),(R Xgt u111 111),Xxs,(R (R Xxt u78 78) u96 96)⟩,⟨(R u49 Xgu 49),Xgv,Xxu,(R Xxv u112 112)⟩,⟨Xgw,Xgx,Xxw,(R Xxx u28 28)⟩⟩⟩,⟨⟨⟨⟨Xaq,(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Xaq,Xaq⟩,Xgy,Xgz,(R Xxy u96 96)⟩,⟨(R u86 XgA 86),XgB,XgC,(R Xxz u96 96)⟩,⟨XgD,(R u120 XgE 120),XxA,XxB⟩,⟨(R XgF u87 87),XgG,XxC,(R (R (R XxD u93 93) u112 112) u126 126)⟩⟩,⟨⟨⟨Xar,(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Xar,Xar⟩,XgH,(R u128 (R u120 XgI 120) 128),(R XxE u112 112)⟩,⟨XgJ,XgK,XgL,(R XxF u96 96)⟩,⟨XgM,XgN,XxG,(R XxH u126 126)⟩,⟨(R XgO u88 88),(R u45 XgP 45),(R XxI u78 78),(R (R XxJ u112 112) u126 126)⟩⟩,⟨⟨XgQ,(R u23 XgR 23),(R u60 XgS 60),(R (R XxK u78 78) u126 126)⟩,⟨XgT,XgU,XxL,(R (R XxM u78 78) u93 93)⟩,⟨XgV,XgW,XxN,(R (R XxO u96 96) u126 126)⟩,⟨(R u23 XgX 23),XgY,(R XxP u112 112),XxQ⟩⟩,⟨⟨XgZ,(R u113 Xha 113),Xhb,(R XxR u96 96)⟩,⟨Xhc,Xhd,XxS,(R (R (R XxT u78 78) u96 96) u126 126)⟩,⟨(R u113 Xhe 113),Xhf,(R XxU u96 96),(R XxV u112 112)⟩,⟨(R Xhg u26 26),(R u60 Xhh 60),(R XxW u112 112),(R (zp false [9,27,30] [] 0 0 (by decide)) u28 28)⟩⟩⟩,⟨⟨⟨⟨Xas,(R (R XxX u28 28) u88 88),Xas,Xas⟩,(R Xhi u28 28),(R (R Xhj u22 22) u56 56),(R XxY u96 96)⟩,⟨(R u23 Xhk 23),Xhl,(zb 2 4 (by decide)),XxZ⟩,⟨(R (R Xhm u16 16) u28 28),(R u45 Xhn 45),Xya,(R Xyb u93 93)⟩,⟨Xho,Xhp,(R Xyc u112 112),(R (R Xyd u96 96) u126 126)⟩⟩,⟨⟨Xhq,(R Xhr u30 30),Xhs,(R Xye u112 112)⟩,⟨Xht,Xhu,Xyf,(R Xyg u126 126)⟩,⟨Xhv,Xhw,Xyh,(R Xyi u112 112)⟩,⟨(R u23 Xhx 23),(R (R Xhy u16 16) u64 64),(R Xyj u78 78),(zp false [6,18] [40] 0 0 (by decide))⟩⟩,⟨⟨Xhz,(R (R (R XhA u16 16) u28 28) u30 30),XhB,(R Xyk u126 126)⟩,⟨XhC,XhD,Xyl,(R (R Xym u78 78) u112 112)⟩,⟨(R XhE u111 111),XhF,Xyn,(R (R Xyo u93 93) u112 112)⟩,⟨(R u23 XhG 23),XhH,(R Xyp u96 96),(R Xyq u28 28)⟩⟩,⟨⟨XhI,XhJ,(R u127 XhK 127),(R (R Xyr u112 112) u126 126)⟩,⟨XhL,XhM,Xys,(R (R Xyt u78 78) u112 112)⟩,⟨(R (R XhN u22 22) u26 26),XhO,(R Xyu u93 93),(R (R Xyv u93 93) u96 96)⟩,⟨(R u94 (R u90 (zu 25 1 [24,27,29] (by decide)) 90) 94),(R u60 XhP 60),(R (R (zp true [28,31] [32] 0 0 (by decide)) u93 93) u96 96),(R (R Xyw u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨Xat,(R Xyx u28 28),Xat,Xat⟩,XhQ,XhR,(R (R Xyy u96 96) u112 112)⟩,⟨(R u23 XhS 23),XhT,XhU,(R Xyz u93 93)⟩,⟨XhV,(R u109 XhW 109),XyA,(R XyB u96 96)⟩,⟨XhX,XhY,(R XyC u78 78),(R (R XyD u96 96) u112 112)⟩⟩,⟨⟨XhZ,Xia,(R u60 Xib 60),(R (R XyE u112 112) u126 126)⟩,⟨Xic,Xid,XyF,(R XyG u78 78)⟩,⟨(R Xie u16 16),Xif,XyH,(R XyI u93 93)⟩,⟨(R u23 Xig 23),Xih,(R (R XyJ u78 78) u126 126),(R (zp false [15,30] [40] 0 0 (by decide)) u16 16)⟩⟩,⟨⟨Xii,(R (R (R Xij u16 16) u28 28) u64 64),(R (R u60 Xik 60) u64 64),(R XyK u96 96)⟩,⟨Xil,Xim,XyL,(R (R XyM u78 78) u93 93)⟩,⟨(R (R (R Xin u78 78) u96 96) u112 112),Xio,XyN,(R XyO u96 96)⟩,⟨(R u23 Xip 23),Xiq,(R XyP u93 93),(R XyQ u28 28)⟩⟩,⟨⟨Xir,Xis,(R (R Xit u30 30) u64 64),(R XyR u78 78)⟩,⟨Xiu,Xiv,XyS,(R (R XyT u78 78) u126 126)⟩,⟨Xiw,Xix,(R XyU u112 112),(R (R (R XyV u93 93) u96 96) u112 112)⟩,⟨(R u94 (R u90 (zu 25 1 [24,29,57] (by decide)) 90) 94),(R u120 Xiy 120),(R XyW u93 93),(R (R XyX u16 16) u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xau,(R XyY u16 16),Xau,Xau⟩,(R u94 (R u90 (zu 25 1 [27,29,57] (by decide)) 90) 94),Xiz,(R (R XyZ u93 93) u112 112)⟩,⟨(R XiA u22 22),XiB,XiC,Xza⟩,⟨XiD,(R u120 XiE 120),Xzb,(R Xzc u126 126)⟩,⟨(R u23 (zu 18 0 [22,2,50] (by decide)) 23),XiF,(R (zp true [11,31] [16] 0 0 (by decide)) u96 96),(R Xzd u93 93)⟩⟩,⟨⟨⟨Xav,(R (R Xze u28 28) u88 88),Xav,Xav⟩,XiG,(R u128 (R u120 XiH 120) 128),(R (R Xzf u96 96) u126 126)⟩,⟨XiI,XiJ,XiK,(R Xzg u96 96)⟩,⟨XiL,XiM,Xzh,(R Xzi u126 126)⟩,⟨(R XiN u88 88),XiO,(R (R Xzj u78 78) u96 96),(R Xzk u112 112)⟩⟩,⟨⟨XiP,(R u23 XiQ 23),(R u90 XiR 90),(R (R Xzl u78 78) u96 96)⟩,⟨(R XiS u88 88),XiT,Xzm,(R (R Xzn u78 78) u96 96)⟩,⟨(R XiU u16 16),(R u43 XiV 43),Xzo,(R Xzp u96 96)⟩,⟨(R u23 XiW 23),(R u113 XiX 113),(R Xzq u112 112),(zp false [18,54] [40] 0 0 (by decide))⟩⟩,⟨⟨XiY,(R u49 XiZ 49),(R (R u60 (R Xja u28 28) 60) u64 64),(R Xzr u93 93)⟩,⟨(R u90 Xjb 90),(R Xjc u111 111),Xzs,(R (R Xzt u78 78) u96 96)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R u60 Xjd 60),Xzu,Xzv⟩,⟨Xje,Xjf,Xzw,Xzx⟩⟩⟩,⟨⟨⟨⟨Xaw,(R (zp false [17,27,30] [] 0 0 (by decide)) u28 28),Xaw,Xaw⟩,(R Xjg u28 28),Xjh,(R Xzy u96 96)⟩,⟨(R Xji u78 78),Xjj,Xap,(R Xzz u112 112)⟩,⟨Xjk,(R Xjl u112 112),XzA,(R XzB u112 112)⟩,⟨(R Xjm u87 87),Xjn,XzC,(R XzD u96 96)⟩⟩,⟨⟨⟨Xli,(R (zp false [27,30,57] [] 0 0 (by decide)) u28 28),Xli,Xli⟩,(R u90 Xjo 90),(R u128 (R u120 Xjp 120) 128),XzE⟩,⟨Xjq,Xjr,XzF,(R (R XzG u96 96) u112 112)⟩,⟨Xjs,Xjt,XzH,(R (R XzI u112 112) u126 126)⟩,⟨(R Xju u88 88),(R Xjv u64 64),(R XzJ u78 78),(R XzK u112 112)⟩⟩,⟨⟨Xjw,(R u23 Xjx 23),(R u60 Xjy 60),(R XzL u93 93)⟩,⟨Xjz,XjA,XzM,(R (R XzN u78 78) u96 96)⟩,⟨XjB,XjC,XzO,(R (R XzP u112 112) u126 126)⟩,⟨(R u23 XjD 23),XjE,(R XzQ u126 126),(R XzR u16 16)⟩⟩,⟨⟨XjF,XjG,XjH,(R (R XzS u96 96) u112 112)⟩,⟨XjI,XjJ,XzT,(R (R XzU u78 78) u112 112)⟩,⟨(R u113 XjK 113),XjL,XzV,(R XzW u126 126)⟩,⟨(R XjM u26 26),(R u60 XjN 60),(R XzX u126 126),(R (R XzY u16 16) u88 88)⟩⟩⟩,⟨⟨⟨⟨Xax,(R XzZ u88 88),Xax,Xax⟩,(R XjO u28 28),(R u120 (R u86 XjP 86) 120),(R XAa u96 96)⟩,⟨XjQ,XjR,XjS,(R XAb u112 112)⟩,⟨(R (R XjT u16 16) u28 28),(R u109 XjU 109),XAc,(R (R XAd u93 93) u112 112)⟩,⟨XjV,XjW,(R XAe u112 112),(R XAf u96 96)⟩⟩,⟨⟨XjX,(R XjY u30 30),XjZ,(R XAg u112 112)⟩,⟨(R Xka u16 16),Xkb,XAh,(R (R XAi u112 112) u126 126)⟩,⟨Xkc,Xkd,(zb 48 3 (by decide)),(R XAj u126 126)⟩,⟨(R u86 Xke 86),(R (R Xkf u16 16) u64 64),(R (R XAk u78 78) u112 112),(R (zp false [15,18] [40] 0 0 (by decide)) u16 16)⟩⟩,⟨⟨Xkg,(R (R (R Xkh u28 28) u30 30) u64 64),(R u127 Xki 127),(R XAl u93 93)⟩,⟨Xkj,Xkk,XAm,(R (R XAn u78 78) u126 126)⟩,⟨(R Xkl u111 111),Xkm,XAo,(R (R XAp u93 93) u126 126)⟩,⟨(R u23 Xkn 23),Xko,(R XAq u96 96),(R XAr u88 88)⟩⟩,⟨⟨Xkp,Xkq,(R (R Xkr u30 30) u64 64),(R XAs u78 78)⟩,⟨Xks,Xkt,XAt,(R (R XAu u78 78) u126 126)⟩,⟨(R u90 (R u86 Xku 86) 90),Xkv,(R XAv u96 96),(R (R XAw u93 93) u96 96)⟩,⟨(R u90 Xkw 90),(R Xkx u56 56),(R (R XAx u93 93) u96 96),(R (R XAy u16 16) u28 28)⟩⟩⟩,⟨⟨⟨⟨Xay,(R XAz u28 28),Xay,Xay⟩,Xky,(R u23 Xkz 23),(R (R (zp true [31,47] [32] 0 0 (by decide)) u96 96) u112 112)⟩,⟨(R u23 XkA 23),XkB,XkC,(R XAA u93 93)⟩,⟨XkD,XkE,XAB,(R XAC u96 96)⟩,⟨XkF,XkG,(R XAD u78 78),(R (R XAE u96 96) u126 126)⟩⟩,⟨⟨(zu 3 0 [2,7,35] (by decide)),(R u23 XkH 23),(R u60 XkI 60),(R (R XAF u112 112) u126 126)⟩,⟨XkJ,XkK,XAG,(R XAH u78 78)⟩,⟨(R (R XkL u16 16) u30 30),XkM,XAI,(R XAJ u93 93)⟩,⟨(R u23 XkN 23),XkO,(R (R XAK u78 78) u126 126),(R (zp false [15,30] [40] 1 0 (by decide)) u16 16)⟩⟩,⟨⟨XkP,(R (R (R (R XkQ u16 16) u28 28) u30 30) u64 64),(R (R u60 (R XkR u28 28) 60) u64 64),XAL⟩,⟨(R XkS u26 26),XkT,XAM,(R (R (R XAN u78 78) u93 93) u112 112)⟩,⟨(R (R (R XkU u78 78) u96 96) u112 112),(R u60 XkV 60),XAO,(R (R XAP u96 96) u112 112)⟩,⟨(R u23 XkW 23),XkX,(R XAQ u93 93),(R XAR u88 88)⟩⟩,⟨⟨XkY,XkZ,(R u128 (R u127 Xla 127) 128),(R (R XAS u78 78) u112 112)⟩,⟨Xlb,Xlc,(zb 35 4 (by decide)),(R (R (R XAT u78 78) u112 112) u126 126)⟩,⟨(R u23 Xld 23),Xle,(R XAU u78 78),(R (R (R XAV u93 93) u96 96) u126 126)⟩,⟨(R u90 Xlf 90),(R u120 Xlg 120),(R XAW u93 93),(R (R XAX u16 16) u28 28)⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (init4 good) p16470 ok16470)
  · have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
    have u63 := (R u127 (zs 62 (by decide)) 127)
    have good : Claims4 f s36258 := ⟨⟨⟨⟨⟨⟨Xlj,Xus,Xlj,Xlj⟩,⟨Xgd,(R Xto u112 112),Xgd,Xgd⟩,⟨(R u23 Xjx 23),(R (R Xyo u93 93) u112 112),(R u23 Xjx 23),(R u23 Xjx 23)⟩,⟨Xdy,(R Xxx u28 28),Xdy,Xdy⟩⟩,⟨⟨Xlk,XxN,Xlk,Xlk⟩,⟨Xll,(R Xyg u126 126),Xll,Xll⟩,⟨Xlm,(zp false [6,9] [40] 1 0 (by decide)),Xlm,Xlm⟩,⟨Xez,(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),Xez,Xez⟩⟩,⟨⟨Xln,(R (R XwI u78 78) u112 112),Xln,Xln⟩,⟨Xlo,(R (R (R XAT u78 78) u112 112) u126 126),Xlo,Xlo⟩,⟨Xlp,XxQ,Xlp,Xlp⟩,⟨Xlq,(R (zp false [20,27,51] [] 0 0 (by decide)) u28 28),Xlq,Xlq⟩⟩,⟨⟨XcV,(R (zp true [31,37] [16] 0 0 (by decide)) u96 96),XcV,XcV⟩,⟨Xlr,(R (zp true [19,31,38] [] 0 0 (by decide)) u96 96),Xlr,Xlr⟩,⟨Xif,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xif,Xif⟩,⟨Xaz,(R (R (zp false [29,33,53] [] 0 0 (by decide)) u30 30) u94 94),Xaz,Xaz⟩⟩⟩,⟨⟨⟨Xls,Xxb,Xls,Xls⟩,⟨(R (R XaY u16 16) u30 30),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R (R XaY u16 16) u30 30),(R (R XaY u16 16) u30 30)⟩,⟨XjG,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),XjG,XjG⟩,⟨XkO,(R (R (zp false [9,24,29] [] 0 0 (by decide)) u30 30) u94 94),XkO,XkO⟩⟩,⟨⟨Xii,(R XvT u93 93),Xii,Xii⟩,⟨(R XbZ u87 87),(R (R Xzn u78 78) u96 96),(R XbZ u87 87),(R XbZ u87 87)⟩,⟨XeK,(zp false [9,54] [40] 1 0 (by decide)),XeK,XeK⟩,⟨XfQ,(R (R (R (zp false [17,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XfQ,XfQ⟩⟩,⟨⟨Xlt,(zp true [19,41] [32] 0 0 (by decide)),Xlt,Xlt⟩,⟨(R u23 Xgo 23),(zp true [14,25,38] [] 0 0 (by decide)),(R u23 Xgo 23),(R u23 Xgo 23)⟩,⟨(R Xew u111 111),(zp false [3,17,51] [] 0 0 (by decide)),(R Xew u111 111),(R Xew u111 111)⟩,⟨(R (R XbD u124 124) u126 126),(R (R Xxf u28 28) u88 88),(R (R XbD u124 124) u126 126),(R (R XbD u124 124) u126 126)⟩⟩,⟨⟨Xlu,(R XvG u112 112),Xlu,Xlu⟩,⟨(R Xlv u94 94),(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),(R Xlv u94 94),(R Xlv u94 94)⟩,⟨Xcp,(R (R (R (zp false [5,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xcp,Xcp⟩,⟨Xbw,(zp false [30,51,54] [] 0 0 (by decide)),Xbw,Xbw⟩⟩⟩,⟨⟨⟨Xay,Xtd,Xay,Xay⟩,⟨Xlw,(R (zp true [11,14,47] [] 0 0 (by decide)) u112 112),Xlw,Xlw⟩,⟨Xis,(R (R (R XxD u93 93) u112 112) u126 126),Xis,Xis⟩,⟨Xlx,(R (R Xyw u16 16) u88 88),Xlx,Xlx⟩⟩,⟨⟨Xly,(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),Xly,Xly⟩,⟨Xlz,(R (R XxM u78 78) u93 93),Xlz,Xlz⟩,⟨XdD,(R (R (zp false [18,29] [40] 1 0 (by decide)) u30 30) u94 94),XdD,XdD⟩,⟨(R Xhj u56 56),(R XvW u88 88),(R Xhj u56 56),(R Xhj u56 56)⟩⟩,⟨⟨XlA,(R (zp true [25,28] [32] 0 1 (by decide)) u93 93),XlA,XlA⟩,⟨(R u23 XcZ 23),(R XAC u96 96),(R u23 XcZ 23),(R u23 XcZ 23)⟩,⟨XfV,(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),XfV,XfV⟩,⟨(R (R u60 (R XkR u28 28) 60) u64 64),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),(R (R u60 (R XkR u28 28) 60) u64 64),(R (R u60 (R XkR u28 28) 60) u64 64)⟩⟩,⟨⟨XlB,(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),XlB,XlB⟩,⟨Xfh,(R (zp true [21,41,47] [] 0 0 (by decide)) u112 112),Xfh,Xfh⟩,⟨(R (R XlC u112 112) u124 124),(R (zp false [6,15,18] [] 0 0 (by decide)) u16 16),(R (R XlC u112 112) u124 124),(R (R XlC u112 112) u124 124)⟩,Xzm⟩⟩,⟨⟨⟨XlD,(zb 51 2 (by decide)),XlD,XlD⟩,⟨(R u113 Xhe 113),XxZ,(R u113 Xhe 113),(R u113 Xhe 113)⟩,⟨XeC,(R Xzk u112 112),XeC,XeC⟩,⟨XhH,(R (R XyX u16 16) u28 28),XhH,XhH⟩⟩,⟨⟨XfR,(R XAD u78 78),XfR,XfR⟩,⟨(R u23 XeN 23),(R (R Xzt u78 78) u96 96),(R u23 XeN 23),(R u23 XeN 23)⟩,⟨XlE,(R (R (zp false [29,39] [40] 1 0 (by decide)) u30 30) u94 94),XlE,XlE⟩,⟨(R u127 (R u120 XfZ 120) 127),(R (R (zp false [18,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u127 (R u120 XfZ 120) 127),(R u127 (R u120 XfZ 120) 127)⟩⟩,⟨⟨(R XaW u88 88),(R (R Xww u93 93) u96 96),(R XaW u88 88),(R XaW u88 88)⟩,⟨Xje,(zp true [19,25,37] [] 0 0 (by decide)),Xje,Xje⟩,⟨Xge,(zp false [3,30,33] [] 0 0 (by decide)),Xge,Xge⟩,⟨(R (R Xit u30 30) u64 64),(R (zp false [27,30,33] [] 0 0 (by decide)) u28 28),(R (R Xit u30 30) u64 64),(R (R Xit u30 30) u64 64)⟩⟩,⟨⟨XlF,(R Xyk u126 126),XlF,XlF⟩,⟨XlG,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u96 96) u112 112),XlG,XlG⟩,⟨XlH,(R XwQ u88 88),XlH,XlH⟩,(zb 25 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xai,(zb 33 1 (by decide)),Xai,Xai⟩,⟨XgM,(R Xzr u93 93),XgM,XgM⟩,⟨(R (R (R Xkh u28 28) u30 30) u64 64),(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),(R (R (R Xkh u28 28) u30 30) u64 64),(R (R (R Xkh u28 28) u30 30) u64 64)⟩,⟨(R u45 XbA 45),(R (R (zp false [6,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u45 XbA 45),(R u45 XbA 45)⟩⟩,⟨⟨XlI,Xyn,XlI,XlI⟩,⟨XlJ,(R (R XuG u78 78) u93 93),XlJ,XlJ⟩,⟨XlK,(R (zp false [6,27] [40] 1 0 (by decide)) u28 28),XlK,XlK⟩,⟨(R u60 Xfg 60),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),(R u60 Xfg 60),(R u60 Xfg 60)⟩⟩,⟨⟨XbV,(R Xvr u96 96),XbV,XbV⟩,⟨XlL,(R Xxc u112 112),XlL,XlL⟩,⟨XfD,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u88 88),XfD,XfD⟩,⟨XjZ,(R (R (zp false [20,29,33] [] 0 0 (by decide)) u30 30) u94 94),XjZ,XjZ⟩⟩,⟨⟨XlM,(R (zp true [31,38] [16] 1 0 (by decide)) u96 96),XlM,XlM⟩,⟨(R (R XlN u28 28) u30 30),(zp true [19,37,41] [] 0 0 (by decide)),(R (R XlN u28 28) u30 30),(R (R XlN u28 28) u30 30)⟩,⟨XdF,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),XdF,XdF⟩,⟨XlO,(R (R (zp false [29,39,53] [] 0 0 (by decide)) u30 30) u94 94),XlO,XlO⟩⟩⟩,⟨⟨⟨Xas,XvB,Xas,Xas⟩,⟨(R Xgm u16 16),(R (R XwR u78 78) u96 96),(R Xgm u16 16),(R Xgm u16 16)⟩,⟨XlP,(R (R XuW u93 93) u96 96),XlP,XlP⟩,⟨Xbb,(R (R (zp false [9,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xbb,Xbb⟩⟩,⟨⟨XlQ,Xwu,XlQ,XlQ⟩,⟨XjV,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),XjV,XjV⟩,⟨XlR,(R (R XwJ u16 16) u28 28),XlR,XlR⟩,⟨XlS,(R (R (zp false [17,24,29] [] 0 0 (by decide)) u30 30) u94 94),XlS,XlS⟩⟩,⟨⟨(R XlT u87 87),(zp true [21,25] [16] 1 0 (by decide)),(R XlT u87 87),(R XlT u87 87)⟩,⟨(R u23 Xeq 23),(R Xtz u93 93),(R u23 Xeq 23),(R u23 Xeq 23)⟩,⟨Xfc,(R (R (zp false [3,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xfc,Xfc⟩,⟨(R (R XlU u124 124) u126 126),(R (R XvF u28 28) u88 88),(R (R XlU u124 124) u126 126),(R (R XlU u124 124) u126 126)⟩⟩,⟨⟨XlV,(R Xwd u126 126),XlV,XlV⟩,⟨(R XlW u94 94),(R (zp true [21,28,38] [] 0 0 (by decide)) u93 93),(R XlW u94 94),(R XlW u94 94)⟩,⟨Xkm,(R (zp false [5,23,54] [] 0 0 (by decide)) u88 88),Xkm,Xkm⟩,Xue⟩⟩,⟨⟨⟨XlX,XtE,XlX,XlX⟩,⟨(R XhE u111 111),(R Xzz u112 112),(R XhE u111 111),(R XhE u111 111)⟩,⟨XlY,(R (R Xwc u96 96) u112 112),XlY,XlY⟩,⟨XlZ,(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),XlZ,XlZ⟩⟩,⟨⟨Xma,Xua,Xma,Xma⟩,⟨Xmb,(R Xwm u78 78),Xmb,Xmb⟩,⟨XiT,(R (R (R (zp false [23,29] [40] 0 0 (by decide)) u30 30) u88 88) u94 94),XiT,XiT⟩,⟨(R u120 XcC 120),(R (R (R (zp false [18,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u120 XcC 120),(R u120 XcC 120)⟩⟩,⟨⟨(R XcM u16 16),(R (zp true [25,31] [32] 0 1 (by decide)) u96 96),(R XcM u16 16),(R XcM u16 16)⟩,⟨(R u23 Xmc 23),(R Xzi u126 126),(R u23 Xmc 23),(R u23 Xmc 23)⟩,⟨(R u120 XdX 120),(R (zp false [3,23,54] [] 0 0 (by decide)) u88 88),(R u120 XdX 120),(R u120 XdX 120)⟩,⟨(R (R u60 (R Xja u28 28) 60) u64 64),(R (R (R (zp false [24,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R (R u60 (R Xja u28 28) 60) u64 64),(R (R u60 (R Xja u28 28) 60) u64 64)⟩⟩,⟨⟨XfU,(R (R Xxl u78 78) u93 93),XfU,XfU⟩,⟨Xdq,(R (zp true [25,26,31] [] 0 0 (by decide)) u96 96),Xdq,Xdq⟩,⟨XhO,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),XhO,XhO⟩,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨XcK,XAI,XcK,XcK⟩,⟨Xmd,(R Xyz u93 93),Xmd,Xmd⟩,⟨Xme,(R XzK u112 112),Xme,Xme⟩,⟨XfH,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u28 28),XfH,XfH⟩⟩,⟨⟨XiA,(R (R Xzj u78 78) u96 96),XiA,XiA⟩,⟨(R (R Xmf u87 87) u93 93),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R (R Xmf u87 87) u93 93),(R (R Xmf u87 87) u93 93)⟩,⟨Xmg,(R (R (zp false [29,57] [40] 1 0 (by decide)) u30 30) u94 94),Xmg,Xmg⟩,⟨(R u128 (R u120 XiH 120) 128),(R (R (zp false [18,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u128 (R u120 XiH 120) 128),(R u128 (R u120 XiH 120) 128)⟩⟩,⟨⟨(R XbE u88 88),(R XyW u93 93),(R XbE u88 88),(R XbE u88 88)⟩,⟨Xcz,(R Xwh u96 96),Xcz,Xcz⟩,⟨Xmh,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Xmh,Xmh⟩,⟨(R u128 (R u127 Xmi 127) 128),(R (zp false [27,33,54] [] 0 0 (by decide)) u28 28),(R u128 (R u127 Xmi 127) 128),(R u128 (R u127 Xmi 127) 128)⟩⟩,⟨⟨Xmj,(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),Xmj,Xmj⟩,⟨(R Xhr u30 30),(zp true [25,37,41] [] 0 0 (by decide)),(R Xhr u30 30),(R Xhr u30 30)⟩,⟨Xjn,(zp false [6,18,53] [] 0 0 (by decide)),Xjn,Xjn⟩,XwL⟩⟩⟩,⟨⟨⟨⟨Xau,(zb 34 4 (by decide)),Xau,Xau⟩,⟨Xhv,(R (zp true [7,31,37] [] 0 0 (by decide)) u96 96),Xhv,Xhv⟩,⟨(R (R (R (R XkQ u16 16) u28 28) u30 30) u64 64),Xvw,(R (R (R (R XkQ u16 16) u28 28) u30 30) u64 64),(R (R (R (R XkQ u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Xci u16 16),Xzx,(R Xci u16 16),(R Xci u16 16)⟩⟩,⟨⟨Xmk,(zc 1 (by decide)),Xmk,Xmk⟩,⟨(R u23 Xdo 23),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u23 Xdo 23),(R u23 Xdo 23)⟩,⟨Xml,(zp false [6,54] [40] 1 0 (by decide)),Xml,Xml⟩,⟨(R u120 XfP 120),(R Xtv u28 28),(R u120 XfP 120),(R u120 XfP 120)⟩⟩,⟨⟨(R u23 Xfj 23),(R XvP u112 112),(R u23 Xfj 23),(R u23 Xfj 23)⟩,⟨(R (R Xmm u88 88) u94 94),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R (R Xmm u88 88) u94 94),(R (R Xmm u88 88) u94 94)⟩,⟨Xmn,(R XzR u16 16),Xmn,Xmn⟩,⟨(R u60 XkI 60),(R (R (zp false [20,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u60 XkI 60),(R u60 XkI 60)⟩⟩,⟨⟨Xbf,(R XAa u96 96),Xbf,Xbf⟩,⟨Xmo,(R (zp true [21,25,28] [] 0 0 (by decide)) u93 93),Xmo,Xmo⟩,⟨XbH,(zp false [5,17,53] [] 0 0 (by decide)),XbH,XbH⟩,⟨Xfl,(R (R (zp false [29,51,54] [] 0 0 (by decide)) u30 30) u94 94),Xfl,Xfl⟩⟩⟩,⟨⟨⟨Xmp,XvZ,Xmp,Xmp⟩,⟨XgV,(R (R XAS u78 78) u112 112),XgV,XgV⟩,⟨Xmq,(R (R XsZ u93 93) u112 112),Xmq,Xmq⟩,⟨Xmr,(R (R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xmr,Xmr⟩⟩,⟨⟨Xms,(R XuV u112 112),Xms,Xms⟩,⟨XhX,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),XhX,XhX⟩,⟨Xmt,(R (R (R (zp false [15,29] [46] 0 0 (by decide)) u16 16) u30 30) u94 94),Xmt,Xmt⟩,⟨Xbl,(R (R (zp false [17,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xbl,Xbl⟩⟩,⟨⟨Xjq,(R (zp true [21,31] [32] 0 0 (by decide)) u96 96),Xjq,Xjq⟩,⟨(R u23 XjD 23),(R XtZ u126 126),(R u23 XjD 23),(R u23 XjD 23)⟩,⟨XfM,(R (R (zp false [3,20,29] [] 0 0 (by decide)) u30 30) u94 94),XfM,XfM⟩,⟨(R u60 Xcl 60),(R (R (R (zp false [23,29,51] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u60 Xcl 60),(R u60 Xcl 60)⟩⟩,⟨⟨XjI,(R (R XwD u112 112) u126 126),XjI,XjI⟩,⟨(R XeA u28 28),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R XeA u28 28),(R XeA u28 28)⟩,⟨(R u60 XkV 60),(R (R (zp false [5,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u60 XkV 60),(R u60 XkV 60)⟩,(zb 13 3 (by decide))⟩⟩,⟨⟨⟨Xao,XzH,Xao,Xao⟩,⟨(R (R Xmu u78 78) u96 96),(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),(R (R Xmu u78 78) u96 96),(R (R Xmu u78 78) u96 96)⟩,⟨Xbn,(R (R XuD u96 96) u112 112),Xbn,Xbn⟩,⟨Xmv,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u88 88),Xmv,Xmv⟩⟩,⟨⟨XfI,(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),XfI,XfI⟩,⟨Xmw,(R (R (zp true [13,28,35] [] 0 0 (by decide)) u78 78) u93 93),Xmw,Xmw⟩,⟨Xmx,(R (R (zp false [24,29] [40] 1 0 (by decide)) u30 30) u94 94),Xmx,Xmx⟩,⟨XhR,(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),XhR,XhR⟩⟩,⟨⟨Xmy,(R Xtt u96 96),Xmy,Xmy⟩,⟨(R u23 Xbj 23),(R XxH u126 126),(R u23 Xbj 23),(R u23 Xbj 23)⟩,⟨(R u45 Xhn 45),(R Xyq u28 28),(R u45 Xhn 45),(R u45 Xhn 45)⟩,⟨XjH,(R (R (zp false [24,29,57] [] 0 0 (by decide)) u30 30) u94 94),XjH,XjH⟩⟩,⟨⟨XgD,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),XgD,XgD⟩,⟨Xea,(R (zp true [25,28,38] [] 0 0 (by decide)) u93 93),Xea,Xea⟩,⟨XfO,(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),XfO,XfO⟩,XzM⟩⟩,⟨⟨⟨Xdz,Xvp,Xdz,Xdz⟩,⟨XhN,(R (R Xxh u93 93) u126 126),XhN,XhN⟩,⟨XhT,(R (zp false [3,23] [40] 1 0 (by decide)) u88 88),XhT,XhT⟩,⟨XkX,(R (R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XkX,XkX⟩⟩,⟨⟨Xbm,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Xbm,Xbm⟩,⟨XaA,(R (zp true [13,37,38] [] 0 0 (by decide)) u78 78),XaA,XaA⟩,⟨Xmz,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),Xmz,Xmz⟩,⟨(R u120 XmA 120),(zp false [18,54,57] [] 0 0 (by decide)),(R u120 XmA 120),(R u120 XmA 120)⟩⟩,⟨⟨XmB,(R XsU u93 93),XmB,XmB⟩,⟨(R XmC u93 93),(R XwH u93 93),(R XmC u93 93),(R XmC u93 93)⟩,⟨XgN,(R (zp false [5,6,27] [] 0 0 (by decide)) u28 28),XgN,XgN⟩,⟨(R u127 XmD 127),(R (R (zp false [29,30,33] [] 0 0 (by decide)) u30 30) u94 94),(R u127 XmD 127),(R u127 XmD 127)⟩⟩,⟨⟨XmE,(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),XmE,XmE⟩,⟨(R u23 XkH 23),(R (zp true [25,38,61] [] 0 0 (by decide)) u126 126),(R u23 XkH 23),(R u23 XkH 23)⟩,⟨XeF,(R (R (R (zp false [6,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XeF,XeF⟩,Xvt⟩⟩⟩,⟨⟨⟨⟨Xak,(zb 35 3 (by decide)),Xak,Xak⟩,⟨(R (R XmF u78 78) u93 93),(R (R Xur u96 96) u126 126),(R (R XmF u78 78) u93 93),(R (R XmF u78 78) u93 93)⟩,⟨(R u49 XiZ 49),XvU,(R u49 XiZ 49),(R u49 XiZ 49)⟩,⟨(R u49 XcR 49),(zp false [6,51,54] [] 0 0 (by decide)),(R u49 XcR 49),(R u49 XcR 49)⟩⟩,⟨⟨XcS,Xvv,XcS,XcS⟩,⟨XdY,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),XdY,XdY⟩,⟨Xed,(R (R (zp false [9,29] [40] 1 0 (by decide)) u30 30) u94 94),Xed,Xed⟩,⟨(R u120 XaD 120),(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),(R u120 XaD 120),(R u120 XaD 120)⟩⟩,⟨⟨Xds,(R Xwp u93 93),Xds,Xds⟩,⟨(R u23 Xig 23),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R u23 Xig 23),(R u23 Xig 23)⟩,⟨(R XdM u111 111),(zp false [3,17,18] [] 0 0 (by decide)),(R XdM u111 111),(R XdM u111 111)⟩,⟨XmG,(zp false [20,33,53] [] 0 0 (by decide)),XmG,XmG⟩⟩,⟨⟨XmH,(R (R Xvg u96 96) u126 126),XmH,XmH⟩,⟨XmI,(zp true [21,25,41] [] 0 0 (by decide)),XmI,XmI⟩,⟨XmJ,(R (zp false [5,20,27] [] 0 0 (by decide)) u28 28),XmJ,XmJ⟩,⟨XaO,(R (R (zp false [29,54,57] [] 0 0 (by decide)) u30 30) u94 94),XaO,XaO⟩⟩⟩,⟨⟨⟨XmK,(zb 42 5 (by decide)),XmK,XmK⟩,⟨XmL,(R Xvb u93 93),XmL,XmL⟩,⟨XmM,(R (R XtA u93 93) u112 112),XmM,XmM⟩,⟨XmN,(R (R Xuw u16 16) u28 28),XmN,XmN⟩⟩,⟨⟨Xes,XsY,Xes,Xes⟩,⟨XmO,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),XmO,XmO⟩,⟨XkK,(zp false [17,30] [40] 1 0 (by decide)),XkK,XkK⟩,⟨XbU,(R (R (zp false [17,29,53] [] 0 0 (by decide)) u30 30) u94 94),XbU,XbU⟩⟩,⟨⟨XmP,(R (zp true [21,47] [32] 0 1 (by decide)) u112 112),XmP,XmP⟩,⟨(R u23 XmQ 23),(R (R XuB u93 93) u126 126),(R u23 XmQ 23),(R u23 XmQ 23)⟩,⟨(R XmR u56 56),(zp false [3,20,51] [] 0 0 (by decide)),(R XmR u56 56),(R XmR u56 56)⟩,⟨(R u127 XcU 127),(R (zp false [23,33,39] [] 0 0 (by decide)) u88 88),(R u127 XcU 127),(R u127 XcU 127)⟩⟩,⟨⟨Xks,(zp true [7,11,21] [] 0 0 (by decide)),Xks,Xks⟩,⟨XmS,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u96 96) u112 112),XmS,XmS⟩,⟨(R u60 Xjd 60),(R (R (zp false [5,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u60 Xjd 60),(R u60 Xjd 60)⟩,XAG⟩⟩,⟨⟨⟨XmT,XuH,XmT,XmT⟩,⟨(R u49 XdN 49),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R u49 XdN 49),(R u49 XdN 49)⟩,⟨XmU,(R (R XAE u96 96) u126 126),XmU,XmU⟩,⟨XeX,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u88 88),XeX,XeX⟩⟩,⟨⟨XaE,(R (zp true [13,21] [32] 0 1 (by decide)) u78 78),XaE,XaE⟩,⟨(R XgO u88 88),(R (R (R XAN u78 78) u93 93) u112 112),(R XgO u88 88),(R XgO u88 88)⟩,⟨XmV,(R (R (zp false [29,30] [40] 1 0 (by decide)) u30 30) u94 94),XmV,XmV⟩,⟨(R u127 (R u120 XaL 120) 127),(R (zp false [18,27,39] [] 0 0 (by decide)) u28 28),(R u127 (R u120 XaL 120) 127),(R u127 (R u120 XaL 120) 127)⟩⟩,⟨⟨XmW,(R XtU u112 112),XmW,XmW⟩,⟨XdP,(R (zp true [19,21,47] [] 0 0 (by decide)) u112 112),XdP,XdP⟩,⟨(R u109 XhW 109),(R (R (zp false [3,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u109 XhW 109),(R u109 XhW 109)⟩,⟨(R XmX u64 64),(R (R (R (zp false [27,29,51] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R XmX u64 64),(R XmX u64 64)⟩⟩,⟨⟨(R XmY u16 16),(zp true [7,14,25] [] 0 0 (by decide)),(R XmY u16 16),(R XmY u16 16)⟩,⟨(R (R XmZ u96 96) u124 124),(R (zp true [25,31,35] [] 0 0 (by decide)) u96 96),(R (R XmZ u96 96) u124 124),(R (R XmZ u96 96) u124 124)⟩,⟨Xna,(zp false [6,17,33] [] 0 0 (by decide)),Xna,Xna⟩,Xul⟩⟩,⟨⟨⟨XbB,(zb 57 0 (by decide)),XbB,XbB⟩,⟨Xnb,(R XxF u96 96),Xnb,Xnb⟩,⟨Xnc,(zp false [3,54] [40] 1 0 (by decide)),Xnc,Xnc⟩,⟨Xgx,(R (R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xgx,Xgx⟩⟩,⟨⟨XgA,(R Xwi u78 78),XgA,XgA⟩,⟨Xnd,(R (R XuU u78 78) u112 112),Xnd,Xnd⟩,⟨XeT,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),XeT,XeT⟩,⟨XeI,(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),XeI,XeI⟩⟩,⟨⟨XeS,(R (R Xtw u93 93) u112 112),XeS,XeS⟩,⟨(R Xne u93 93),(R (R Xvq u93 93) u112 112),(R Xne u93 93),(R Xne u93 93)⟩,⟨Xhw,(zp false [5,6,54] [] 0 0 (by decide)),Xhw,Xhw⟩,⟨Xad,(R (R (zp false [29,30,54] [] 0 0 (by decide)) u30 30) u94 94),Xad,Xad⟩⟩,⟨⟨Xnf,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Xnf,Xnf⟩,⟨(R u23 XiQ 23),(R (R Xuo u93 93) u96 96),(R u23 XiQ 23),(R u23 XiQ 23)⟩,⟨Xfp,(R (R (R (zp false [6,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xfp,Xfp⟩,XtQ⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xng,Xws,Xng,Xng⟩,⟨XiL,(R Xvs u126 126),XiL,XiL⟩,⟨(R u127 Xck 127),(R (R XAp u93 93) u126 126),(R u127 Xck 127),(R u127 Xck 127)⟩,⟨Xgg,(R (R (zp false [6,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xgg,Xgg⟩⟩,⟨⟨Xnh,XzO,Xnh,Xnh⟩,⟨Xni,(R (R XAi u112 112) u126 126),Xni,Xni⟩,⟨Xnj,(R (zp false [6,15] [40] 1 0 (by decide)) u16 16),Xnj,Xnj⟩,⟨(R u60 Xhh 60),(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),(R u60 Xhh 60),(R u60 Xhh 60)⟩⟩,⟨⟨(R Xnk u78 78),(R (R XyJ u78 78) u126 126),(R Xnk u78 78),(R Xnk u78 78)⟩,⟨Xnl,(zp true [14,19,25] [] 0 0 (by decide)),Xnl,Xnl⟩,⟨Xnm,(zp false [3,6,54] [] 0 0 (by decide)),Xnm,Xnm⟩,⟨Xnn,(R (zp false [20,27,53] [] 0 0 (by decide)) u28 28),Xnn,Xnn⟩⟩,⟨⟨Xno,(R (zp true [31,37] [16] 1 0 (by decide)) u96 96),Xno,Xno⟩,⟨Xnp,(R XtM u96 96),Xnp,Xnp⟩,⟨Xnq,(R (R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xnq,Xnq⟩,⟨XjS,(R (R (zp false [29,33,54] [] 0 0 (by decide)) u30 30) u94 94),XjS,XjS⟩⟩⟩,⟨⟨⟨Xaw,Xzb,Xaw,Xaw⟩,⟨(R Xnr u30 30),(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),(R Xnr u30 30),(R Xnr u30 30)⟩,⟨Xct,(R (R Xwv u112 112) u126 126),Xct,Xct⟩,⟨Xns,(R (R (R (zp false [9,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xns,Xns⟩⟩,⟨⟨XkP,(R XxU u96 96),XkP,XkP⟩,⟨Xnt,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Xnt,Xnt⟩,⟨Xhu,(R (zp false [15,18] [40] 1 0 (by decide)) u16 16),Xhu,Xhu⟩,⟨Xiz,(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),Xiz,Xiz⟩⟩,⟨⟨(R Xnu u87 87),(R XuQ u112 112),(R Xnu u87 87),(R Xnu u87 87)⟩,⟨(R u23 XiW 23),(zp true [14,25,41] [] 0 0 (by decide)),(R u23 XiW 23),(R u23 XiW 23)⟩,⟨Xhd,(zp false [3,18,20] [] 0 0 (by decide)),Xhd,Xhd⟩,⟨(R (R Xnv u124 124) u126 126),(R (R (zp false [23,27,39] [] 0 0 (by decide)) u28 28) u88 88),(R (R Xnv u124 124) u126 126),(R (R Xnv u124 124) u126 126)⟩⟩,⟨⟨(R Xnw u78 78),(R XxE u112 112),(R Xnw u78 78),(R Xnw u78 78)⟩,⟨(R Xnx u94 94),(R (zp true [21,26,47] [] 0 0 (by decide)) u112 112),(R Xnx u94 94),(R Xnx u94 94)⟩,⟨(R (R u107 XeV 107) u111 111),(R XAr u88 88),(R (R u107 XeV 107) u111 111),(R (R u107 XeV 107) u111 111)⟩,⟨Xee,(zp false [33,51,54] [] 0 0 (by decide)),Xee,Xee⟩⟩⟩,⟨⟨⟨Xny,Xvi,Xny,Xny⟩,⟨Xnz,(R Xtx u126 126),Xnz,Xnz⟩,⟨XnA,(R XzD u96 96),XnA,XnA⟩,⟨XgY,(R (R XAy u16 16) u28 28),XgY,XgY⟩⟩,⟨⟨XnB,(R XvD u96 96),XnB,XnB⟩,⟨XnC,(R (R XzN u78 78) u96 96),XnC,XnC⟩,⟨XnD,(zp false [18,54] [40] 1 0 (by decide)),XnD,XnD⟩,⟨(R u120 XnE 120),(R (R (zp false [18,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XnE 120),(R u120 XnE 120)⟩⟩,⟨⟨Xht,(R (zp true [25,31] [16] 0 0 (by decide)) u96 96),Xht,Xht⟩,⟨(R u23 XnF 23),(R (R Xte u96 96) u112 112),(R u23 XnF 23),(R u23 XnF 23)⟩,⟨(R u120 XiE 120),(R (zp false [3,23,33] [] 0 0 (by decide)) u88 88),(R u120 XiE 120),(R u120 XiE 120)⟩,⟨(R (R u60 (R Xbe u28 28) 60) u64 64),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),(R (R u60 (R Xbe u28 28) 60) u64 64),(R (R u60 (R Xbe u28 28) 60) u64 64)⟩⟩,⟨⟨Xlb,(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),Xlb,Xlb⟩,⟨XhQ,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),XhQ,XhQ⟩,⟨XjL,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u88 88),XjL,XjL⟩,XtJ⟩⟩,⟨⟨⟨XeG,XyH,XeG,XeG⟩,⟨(R u113 XjK 113),(R XAb u112 112),(R u113 XjK 113),(R u113 XjK 113)⟩,⟨Xhl,(R (R XtH u112 112) u126 126),Xhl,Xhl⟩,⟨Xko,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u28 28),Xko,Xko⟩⟩,⟨⟨XnG,(R (R Xtf u78 78) u93 93),XnG,XnG⟩,⟨(R u23 Xhx 23),(R (R XtR u78 78) u96 96),(R u23 Xhx 23),(R u23 Xhx 23)⟩,⟨XnH,(R (R (zp false [29,51] [40] 1 0 (by decide)) u30 30) u94 94),XnH,XnH⟩,⟨(R u120 XnI 120),(R (R (zp false [18,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XnI 120),(R u120 XnI 120)⟩⟩,⟨⟨XdC,(R (R XAx u93 93) u96 96),XdC,XdC⟩,⟨XbR,(R (zp true [19,25,47] [] 0 0 (by decide)) u112 112),XbR,XbR⟩,⟨XiM,(zp false [3,30,39] [] 0 0 (by decide)),XiM,XiM⟩,⟨(R u128 (R u127 XnJ 127) 128),(R (zp false [27,30,39] [] 0 0 (by decide)) u28 28),(R u128 (R u127 XnJ 127) 128),(R u128 (R u127 XnJ 127) 128)⟩⟩,⟨⟨XnK,(R XAl u93 93),XnK,XnK⟩,⟨(R XnL u30 30),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u96 96) u126 126),(R XnL u30 30),(R XnL u30 30)⟩,⟨Xbr,(R XyQ u28 28),Xbr,Xbr⟩,(zb 25 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨Xan,(zb 33 2 (by decide)),Xan,Xan⟩,⟨Xjs,(R (R XtP u93 93) u112 112),Xjs,Xjs⟩,⟨(R (R (R (R XcT u16 16) u28 28) u30 30) u64 64),(R XyO u96 96),(R (R (R (R XcT u16 16) u28 28) u30 30) u64 64),(R (R (R (R XcT u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 Xei 45),(R (R (zp false [6,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u45 Xei 45),(R u45 Xei 45)⟩⟩,⟨⟨Xcj,XAo,Xcj,Xcj⟩,⟨XnM,(R (R XwF u78 78) u96 96),XnM,XnM⟩,⟨XnN,(R (R (zp false [6,29] [40] 0 0 (by decide)) u30 30) u94 94),XnN,XnN⟩,⟨(R u60 XhP 60),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),(R u60 XhP 60),(R u60 XhP 60)⟩⟩,⟨⟨(R u23 Xhk 23),(R Xxq u96 96),(R u23 Xhk 23),(R u23 Xhk 23)⟩,⟨XnO,(R Xzc u126 126),XnO,XnO⟩,⟨Xim,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u28 28),Xim,Xim⟩,⟨(R u60 XcL 60),(R (R (zp false [20,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u60 XcL 60),(R u60 XcL 60)⟩⟩,⟨⟨Xil,(R XtW u96 96),Xil,Xil⟩,⟨(R (R XnP u28 28) u30 30),(R (zp true [19,41,47] [] 0 0 (by decide)) u112 112),(R (R XnP u28 28) u30 30),(R (R XnP u28 28) u30 30)⟩,⟨Xgn,(zp false [5,17,20] [] 0 0 (by decide)),Xgn,Xgn⟩,⟨XnQ,(R (R (zp false [29,39,54] [] 0 0 (by decide)) u30 30) u94 94),XnQ,XnQ⟩⟩⟩,⟨⟨⟨XnR,XxA,XnR,XnR⟩,⟨(R XiU u16 16),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R XiU u16 16),(R XiU u16 16)⟩,⟨XhJ,(R (R XwV u93 93) u96 96),XhJ,XhJ⟩,⟨XnS,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),XnS,XnS⟩⟩,⟨⟨Xgq,(R Xyu u93 93),Xgq,Xgq⟩,⟨XnT,(R (R XtK u78 78) u112 112),XnT,XnT⟩,⟨XnU,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u28 28),XnU,XnU⟩,⟨XnV,(R (R (R (zp false [17,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),XnV,XnV⟩⟩,⟨⟨(R XnW u87 87),(R (zp true [21,28] [32] 0 1 (by decide)) u93 93),(R XnW u87 87),(R XnW u87 87)⟩,⟨(R u23 XgX 23),(R XvC u96 96),(R u23 XgX 23),(R u23 XgX 23)⟩,⟨XhM,(zp false [3,18,30] [] 0 0 (by decide)),XhM,XhM⟩,⟨Xel,(R (R (R (zp false [23,29,30] [] 0 0 (by decide)) u30 30) u88 88) u94 94),Xel,Xel⟩⟩,⟨⟨(R XnX u78 78),(R Xye u112 112),(R XnX u78 78),(R XnX u78 78)⟩,⟨Xgy,(R (zp true [21,28,41] [] 0 0 (by decide)) u93 93),Xgy,Xgy⟩,⟨(R u60 XcY 60),(R (zp false [5,27,53] [] 0 0 (by decide)) u28 28),(R u60 XcY 60),(R u60 XcY 60)⟩,Xwe⟩⟩,⟨⟨⟨XnY,XvI,XnY,XnY⟩,⟨(R Xkl u111 111),(zp true [11,21,25] [] 0 0 (by decide)),(R Xkl u111 111),(R Xkl u111 111)⟩,⟨XfS,(R (R Xyd u96 96) u126 126),XfS,XfS⟩,⟨XnZ,(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),XnZ,XnZ⟩⟩,⟨⟨XhI,(R Xwb u112 112),XhI,XhI⟩,⟨Xoa,(R (R Xym u78 78) u112 112),Xoa,Xoa⟩,⟨XbF,(R (R (R (zp false [23,29] [40] 1 0 (by decide)) u30 30) u88 88) u94 94),XbF,XbF⟩,⟨(R u120 Xfi 120),(R XzZ u88 88),(R u120 Xfi 120),(R u120 Xfi 120)⟩⟩,⟨⟨(R Xob u16 16),(R (zp true [25,47] [32] 0 0 (by decide)) u112 112),(R Xob u16 16),(R Xob u16 16)⟩,⟨(R u23 Xoc 23),(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),(R u23 Xoc 23),(R u23 Xoc 23)⟩,⟨(R u120 XgE 120),(R (R (zp false [3,24,29] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XgE 120),(R u120 XgE 120)⟩,⟨XbM,(R (R (zp false [24,29,30] [] 0 0 (by decide)) u30 30) u94 94),XbM,XbM⟩⟩,⟨⟨XiD,(R (R Xzl u78 78) u96 96),XiD,XiD⟩,⟨XfY,(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),XfY,XfY⟩,⟨Xkv,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),Xkv,Xkv⟩,(zb 17 5 (by decide))⟩⟩,⟨⟨⟨Xfq,(zb 53 1 (by decide)),Xfq,Xfq⟩,⟨Xfd,(R XAA u93 93),Xfd,Xfd⟩,⟨XcE,(R (R Xuj u112 112) u126 126),XcE,XcE⟩,⟨Xod,(R (R XuZ u16 16) u28 28),Xod,Xod⟩⟩,⟨⟨Xoe,(R (R XtG u78 78) u96 96),Xoe,Xoe⟩,⟨(R Xof u87 87),(R (zp true [13,35,38] [] 0 0 (by decide)) u78 78),(R Xof u87 87),(R Xof u87 87)⟩,⟨Xog,(zp false [33,39] [40] 1 0 (by decide)),Xog,Xog⟩,⟨(R u120 Xoh 120),(R (R (zp false [18,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u120 Xoh 120),(R u120 Xoh 120)⟩⟩,⟨⟨(R Xem u88 88),(R (zp true [28,41] [16] 0 0 (by decide)) u93 93),(R Xem u88 88),(R Xem u88 88)⟩,⟨Xff,(R Xyi u112 112),Xff,Xff⟩,⟨Xoi,(zp false [5,6,17] [] 0 0 (by decide)),Xoi,Xoi⟩,⟨(R u128 (R u127 Xla 127) 128),(R Xuc u28 28),(R u128 (R u127 Xla 127) 128),(R u128 (R u127 Xla 127) 128)⟩⟩,⟨⟨Xoj,(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),Xoj,Xoj⟩,⟨(R XjY u30 30),(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),(R XjY u30 30),(R XjY u30 30)⟩,⟨Xca,(R XAR u88 88),Xca,Xca⟩,XyL⟩⟩⟩,⟨⟨⟨⟨Xac,XuT,Xac,Xac⟩,⟨Xkc,(R (zp true [7,31,38] [] 0 0 (by decide)) u96 96),Xkc,Xkc⟩,⟨Xbd,(R Xxv u112 112),Xbd,Xbd⟩,⟨(R (R XeO u16 16) u64 64),(zp false [6,33,51] [] 0 0 (by decide)),(R (R XeO u16 16) u64 64),(R (R XeO u16 16) u64 64)⟩⟩,⟨⟨Xhz,XyN,Xhz,Xhz⟩,⟨(R u23 XfW 23),(R XAH u78 78),(R u23 XfW 23),(R u23 XfW 23)⟩,⟨Xok,(zp false [9,17] [40] 1 0 (by decide)),Xok,Xok⟩,⟨Xol,(R (R (zp false [17,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xol,Xol⟩⟩,⟨⟨(R u23 XhS 23),(R XxP u112 112),(R u23 XhS 23),(R u23 XhS 23)⟩,⟨(R Xfx u88 88),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R Xfx u88 88),(R Xfx u88 88)⟩,⟨Xom,(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),Xom,Xom⟩,⟨(R u60 Xon 60),(R (R (zp false [20,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R u60 Xon 60),(R u60 Xon 60)⟩⟩,⟨⟨XdL,(R Xuy u96 96),XdL,XdL⟩,⟨Xlf,(R (zp true [21,25,31] [] 0 0 (by decide)) u96 96),Xlf,Xlf⟩,⟨Xep,(R (R (zp false [5,18,29] [] 0 0 (by decide)) u30 30) u94 94),Xep,Xep⟩,⟨Xoo,(R (R (zp false [29,51,57] [] 0 0 (by decide)) u30 30) u94 94),Xoo,Xoo⟩⟩⟩,⟨⟨⟨Xah,Xya,Xah,Xah⟩,⟨Xop,(R (R XsV u78 78) u126 126),Xop,Xop⟩,⟨Xdc,(R Xvf u93 93),Xdc,Xdc⟩,⟨Xgp,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Xgp,Xgp⟩⟩,⟨⟨Xoq,(R XwU u112 112),Xoq,Xoq⟩,⟨XkF,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u78 78) u96 96),XkF,XkF⟩,⟨Xfu,(R Xtn u16 16),Xfu,Xfu⟩,⟨XdS,(R (R (zp false [17,29,33] [] 0 0 (by decide)) u30 30) u94 94),XdS,XdS⟩⟩,⟨⟨Xcd,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Xcd,Xcd⟩,⟨(R u23 Xcq 23),(R (R Xwa u93 93) u96 96),(R u23 Xcq 23),(R u23 Xcq 23)⟩,⟨Xor,(zp false [3,20,30] [] 0 0 (by decide)),Xor,Xor⟩,⟨(R u127 XeR 127),(R (R (R (zp false [23,29,53] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u127 XeR 127),(R u127 XeR 127)⟩⟩,⟨⟨Xcv,(R (R XyE u112 112) u126 126),Xcv,Xcv⟩,⟨(R Xhi u28 28),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Xhi u28 28),(R Xhi u28 28)⟩,⟨Xbi,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xbi,Xbi⟩,XuF⟩⟩,⟨⟨⟨Xav,Xug,Xav,Xav⟩,⟨(R (R (R Xin u78 78) u96 96) u112 112),(R (zp true [11,21,47] [] 0 0 (by decide)) u112 112),(R (R (R Xin u78 78) u96 96) u112 112),(R (R (R Xin u78 78) u96 96) u112 112)⟩,⟨XdU,(R (R XwC u96 96) u126 126),XdU,XdU⟩,⟨Xcr,(R (R XwX u16 16) u88 88),Xcr,Xcr⟩⟩,⟨⟨Xir,(R XuC u78 78),Xir,Xir⟩,⟨(R XiN u88 88),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),(R XiN u88 88),(R XiN u88 88)⟩,⟨Xos,(R (R (R (zp false [27,29] [40] 0 0 (by decide)) u28 28) u30 30) u94 94),Xos,Xos⟩,⟨(R u23 Xkz 23),(R Xux u88 88),(R u23 Xkz 23),(R u23 Xkz 23)⟩⟩,⟨⟨Xic,(R Xvx u96 96),Xic,Xic⟩,⟨Xot,(R (R XzI u112 112) u126 126),Xot,Xot⟩,⟨(R u109 XjU 109),(R (R (zp false [3,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u109 XjU 109),(R u109 XjU 109)⟩,⟨Xcu,(R (R (R (zp false [27,29,30] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xcu,Xcu⟩⟩,⟨⟨Xjk,(R XtI u78 78),Xjk,Xjk⟩,⟨XgH,(R (zp true [25,28,41] [] 0 0 (by decide)) u93 93),XgH,XgH⟩,⟨Xix,(zp false [6,17,18] [] 0 0 (by decide)),Xix,Xix⟩,(zb 23 1 (by decide))⟩⟩,⟨⟨⟨Xou,(zb 54 0 (by decide)),Xou,Xou⟩,⟨Xku,(R Xzg u96 96),Xku,Xku⟩,⟨XkB,(R (R (zp false [3,29] [40] 0 0 (by decide)) u30 30) u94 94),XkB,XkB⟩,⟨Xbk,(R (R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xbk,Xbk⟩⟩,⟨⟨Xov,(R XzJ u78 78),Xov,Xov⟩,⟨Xow,(R Xwt u78 78),Xow,Xow⟩,⟨XgU,(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),XgU,XgU⟩,⟨(R u128 (R u120 XgI 120) 128),(R (R (zp false [20,23,27] [] 0 0 (by decide)) u28 28) u88 88),(R u128 (R u120 XgI 120) 128),(R u128 (R u120 XgI 120) 128)⟩⟩,⟨⟨Xox,(R (R Xva u93 93) u112 112),Xox,Xox⟩,⟨(R Xoy u93 93),(R XyI u93 93),(R Xoy u93 93),(R Xoy u93 93)⟩,⟨Xjt,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u30 30) u94 94),Xjt,Xjt⟩,⟨(R u127 (R Xdl u111 111) 127),(R (R (zp false [29,30,39] [] 0 0 (by decide)) u30 30) u94 94),(R u127 (R Xdl u111 111) 127),(R u127 (R Xdl u111 111) 127)⟩⟩,⟨⟨Xoz,(R (zp true [7,25,28] [] 0 0 (by decide)) u93 93),Xoz,Xoz⟩,⟨XaU,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),XaU,XaU⟩,⟨Xhp,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Xhp,Xhp⟩,Xxs⟩⟩⟩,⟨⟨⟨⟨XoA,XsW,XoA,XoA⟩,⟨(R (R XoB u16 16) u30 30),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R (R XoB u16 16) u30 30),(R (R XoB u16 16) u30 30)⟩,⟨(R u113 XbL 113),(R XxV u112 112),(R u113 XbL 113),(R u113 XbL 113)⟩,⟨Xfy,(zp false [6,53,54] [] 0 0 (by decide)),Xfy,Xfy⟩⟩,⟨⟨XoC,Xxu,XoC,XoC⟩,⟨XoD,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),XoD,XoD⟩,⟨XgK,(zp false [9,33] [40] 1 0 (by decide)),XgK,XgK⟩,⟨(R Xdj u124 124),(R (R (zp false [17,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R Xdj u124 124),(R Xdj u124 124)⟩⟩,⟨⟨Xga,(R (zp true [19,31] [16] 0 0 (by decide)) u96 96),Xga,Xga⟩,⟨(R u23 XkN 23),(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),(R u23 XkN 23),(R u23 XkN 23)⟩,⟨(R Xgt u111 111),(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),(R Xgt u111 111),(R Xgt u111 111)⟩,⟨XdB,(zp false [20,39,51] [] 0 0 (by decide)),XdB,XdB⟩⟩,⟨⟨XbN,(R (R Xxg u96 96) u126 126),XbN,XbN⟩,⟨XoE,(R (zp true [21,25,47] [] 0 0 (by decide)) u112 112),XoE,XoE⟩,⟨XoF,(R (R (zp false [5,20,29] [] 0 0 (by decide)) u30 30) u94 94),XoF,XoF⟩,⟨Xdu,(zp false [30,33,39] [] 0 0 (by decide)),Xdu,Xdu⟩⟩⟩,⟨⟨⟨XoG,Xwz,XoG,XoG⟩,⟨XoH,(R Xxa u96 96),XoH,XoH⟩,⟨XoI,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u93 93) u126 126),XoI,XoI⟩,⟨XbJ,(R (R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XbJ,XbJ⟩⟩,⟨⟨XgZ,(zp true [11,25] [16] 1 0 (by decide)),XgZ,XgZ⟩,⟨Xdx,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),Xdx,Xdx⟩,⟨XoJ,(zp false [17,51] [40] 1 0 (by decide)),XoJ,XoJ⟩,⟨XeB,(R (R (zp false [17,29,54] [] 0 0 (by decide)) u30 30) u94 94),XeB,XeB⟩⟩,⟨⟨XoK,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),XoK,XoK⟩,⟨(R u23 XoL 23),(R XwA u96 96),(R u23 XoL 23),(R u23 XoL 23)⟩,⟨XoM,(zp false [3,20,54] [] 0 0 (by decide)),XoM,XoM⟩,⟨XoN,(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),XoN,XoN⟩⟩,⟨⟨Xde,(R Xth u93 93),Xde,Xde⟩,⟨XcB,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u96 96) u126 126),XcB,XcB⟩,⟨XbQ,(zp false [5,33,54] [] 0 0 (by decide)),XbQ,XbQ⟩,Xti⟩⟩,⟨⟨⟨XoO,XwG,XoO,XoO⟩,⟨(R u49 Xgu 49),(R (zp true [11,25,47] [] 0 0 (by decide)) u112 112),(R u49 Xgu 49),(R u49 Xgu 49)⟩,⟨Xjj,(R (R Xtg u96 96) u112 112),Xjj,Xjj⟩,⟨XoP,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u88 88),XoP,XoP⟩⟩,⟨⟨XoQ,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),XoQ,XoQ⟩,⟨(R Xju u88 88),(R (R (R Xtq u78 78) u93 93) u126 126),(R Xju u88 88),(R Xju u88 88)⟩,⟨XoR,(R (R (zp false [29,33] [40] 0 0 (by decide)) u30 30) u94 94),XoR,XoR⟩,⟨(R u120 XoS 120),(R Xyx u28 28),(R u120 XoS 120),(R u120 XoS 120)⟩⟩,⟨⟨XoT,(R XvV u112 112),XoT,XoT⟩,⟨(R XoU u56 56),(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),(R XoU u56 56),(R XoU u56 56)⟩,⟨XkE,(R (R (zp false [3,29,53] [] 0 0 (by decide)) u30 30) u94 94),XkE,XkE⟩,⟨(R (R Xkr u30 30) u64 64),(R (R (R (zp false [27,29,53] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R (R Xkr u30 30) u64 64),(R (R Xkr u30 30) u64 64)⟩⟩,⟨⟨(R (R XeD u16 16) u28 28),(R XzL u93 93),(R (R XeD u16 16) u28 28),(R (R XeD u16 16) u28 28)⟩,⟨(R (R XoV u96 96) u124 124),(R (zp true [25,31,37] [] 0 0 (by decide)) u96 96),(R (R XoV u96 96) u124 124),(R (R XoV u96 96) u124 124)⟩,⟨Xdp,(zp false [6,17,39] [] 0 0 (by decide)),Xdp,Xdp⟩,Xwl⟩⟩,⟨⟨⟨Xej,XtL,Xej,Xej⟩,⟨XoW,(R (R XzG u96 96) u112 112),XoW,XoW⟩,⟨XoX,(R (zp false [5,15] [40] 1 0 (by decide)) u16 16),XoX,XoX⟩,⟨Xjf,(R (R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xjf,Xjf⟩⟩,⟨⟨XoY,(R Xyj u78 78),XoY,XoY⟩,⟨XoZ,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),XoZ,XoZ⟩,⟨XhD,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),XhD,XhD⟩,⟨Xpa,(R (R (R (zp false [20,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),Xpa,Xpa⟩⟩,⟨⟨XhC,(R (R Xvz u93 93) u126 126),XhC,XhC⟩,⟨XaB,(R (R Xxp u93 93) u126 126),XaB,XaB⟩,⟨Xkd,(R (zp false [5,15,18] [] 0 0 (by decide)) u16 16),Xkd,Xkd⟩,⟨XdV,(R (R (zp false [29,30,57] [] 0 0 (by decide)) u30 30) u94 94),XdV,XdV⟩⟩,⟨⟨XkD,(R XwK u93 93),XkD,XkD⟩,⟨(R u23 XbC 23),(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),(R u23 XbC 23),(R u23 XbC 23)⟩,⟨XhY,(R (zp false [6,27,30] [] 0 0 (by decide)) u28 28),XhY,XhY⟩,XvR⟩⟩⟩⟩,⟨⟨⟨⟨⟨Xpb,Xys,Xpb,Xpb⟩,⟨Xbx,(R (R Xxr u93 93) u96 96),Xbx,Xbx⟩,⟨(R (R (R XeQ u87 87) u93 93) u96 96),(R XuP u96 96),(R (R (R XeQ u87 87) u93 93) u96 96),(R (R (R XeQ u87 87) u93 93) u96 96)⟩,⟨XiO,(R (R (zp false [6,29,33] [] 0 0 (by decide)) u30 30) u94 94),XiO,XiO⟩⟩,⟨⟨Xpc,Xun,Xpc,Xpc⟩,⟨Xpd,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Xpd,Xpd⟩,⟨Xpe,(zp false [6,17] [40] 1 0 (by decide)),Xpe,Xpe⟩,⟨(R u60 XjN 60),(R (zp false [15,39,51] [] 0 0 (by decide)) u16 16),(R u60 XjN 60),(R u60 XjN 60)⟩⟩,⟨⟨(R Xpf u78 78),(R (R XAK u78 78) u126 126),(R Xpf u78 78),(R Xpf u78 78)⟩,⟨Xpg,(R XsX u93 93),Xpg,Xpg⟩,⟨Xkk,(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),Xkk,Xkk⟩,⟨Xph,(R Xta u28 28),Xph,Xph⟩⟩,⟨⟨XfC,(R (zp true [31,37] [32] 0 0 (by decide)) u96 96),XfC,XfC⟩,⟨(R (R Xpi u28 28) u30 30),(R (R XvO u96 96) u112 112),(R (R Xpi u28 28) u30 30),(R (R Xpi u28 28) u30 30)⟩,⟨XkM,(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),XkM,XkM⟩,⟨Xpj,(R (R (zp false [29,33,57] [] 0 0 (by decide)) u30 30) u94 94),Xpj,Xpj⟩⟩⟩,⟨⟨⟨(R u65 Xaf 65),Xty,(R u65 Xaf 65),(R u65 Xaf 65)⟩,⟨(R (R Xpk u16 16) u30 30),(R XAs u78 78),(R (R Xpk u16 16) u30 30),(R (R Xpk u16 16) u30 30)⟩,⟨XeZ,(R (R Xyv u93 93) u96 96),XeZ,XeZ⟩,⟨Xpl,(R (R (zp false [9,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xpl,Xpl⟩⟩,⟨⟨Xbc,XzV,Xbc,Xbc⟩,⟨(R XeE u87 87),(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),(R XeE u87 87),(R XeE u87 87)⟩,⟨Xkb,(R (R XuK u16 16) u88 88),Xkb,Xkb⟩,⟨Xpm,(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),Xpm,Xpm⟩⟩,⟨⟨Xpn,(R XwP u112 112),Xpn,Xpn⟩,⟨(R u23 Xpo 23),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u23 Xpo 23),(R u23 Xpo 23)⟩,⟨XjJ,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),XjJ,XjJ⟩,⟨(R (R Xpp u124 124) u126 126),(R (R Xze u28 28) u88 88),(R (R Xpp u124 124) u126 126),(R (R Xpp u124 124) u126 126)⟩⟩,⟨⟨(R Xpq u78 78),XzE,(R Xpq u78 78),(R Xpq u78 78)⟩,⟨XdR,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),XdR,XdR⟩,⟨Xpr,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),Xpr,Xpr⟩,⟨XgL,(zp false [51,53,54] [] 0 0 (by decide)),XgL,XgL⟩⟩⟩,⟨⟨⟨Xps,Xap,Xps,Xps⟩,⟨(R Xco u111 111),(R XvA u93 93),(R Xco u111 111),(R Xco u111 111)⟩,⟨XkZ,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),XkZ,XkZ⟩,⟨XjE,(R (R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XjE,XjE⟩⟩,⟨⟨Xpt,XxC,Xpt,Xpt⟩,⟨Xpu,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Xpu,Xpu⟩,⟨Xpv,(R (R (zp false [20,29] [40] 1 0 (by decide)) u30 30) u94 94),Xpv,Xpv⟩,⟨(R u120 XjP 120),(zp false [18,20,57] [] 0 0 (by decide)),(R u120 XjP 120),(R u120 XjP 120)⟩⟩,⟨⟨(R Xpw u16 16),(R (zp true [25,31] [16] 1 0 (by decide)) u96 96),(R Xpw u16 16),(R Xpw u16 16)⟩,⟨(R u23 XfG 23),(R (R Xvj u96 96) u126 126),(R u23 XfG 23),(R u23 XfG 23)⟩,⟨(R u120 Xbp 120),(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),(R u120 Xbp 120),(R u120 Xbp 120)⟩,⟨(R u60 (R XdK u28 28) 60),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R u60 (R XdK u28 28) 60),(R u60 (R XdK u28 28) 60)⟩⟩,⟨⟨XaH,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),XaH,XaH⟩,⟨Xky,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xky,Xky⟩,⟨Xcy,(R (R XuR u16 16) u28 28),Xcy,Xcy⟩,(zb 17 1 (by decide))⟩⟩,⟨⟨⟨Xhq,(zb 51 4 (by decide)),Xhq,Xhq⟩,⟨(R u113 Xcx 113),(R Xuz u126 126),(R u113 Xcx 113),(R u113 Xcx 113)⟩,⟨XjR,(R XvL u112 112),XjR,XjR⟩,⟨Xda,(R (R XAX u16 16) u28 28),Xda,Xda⟩⟩,⟨⟨Xpx,(R (R Xvk u78 78) u93 93),Xpx,Xpx⟩,⟨Xke,(R (R (R XvS u78 78) u96 96) u112 112),Xke,Xke⟩,⟨Xpy,(R (R (zp false [29,53] [40] 1 0 (by decide)) u30 30) u94 94),Xpy,Xpy⟩,⟨(R u128 (R u120 Xpz 120) 128),(R (R (zp false [18,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u128 (R u120 Xpz 120) 128),(R u128 (R u120 Xpz 120) 128)⟩⟩,⟨⟨(R Xgk u88 88),(R XuX u93 93),(R Xgk u88 88),(R Xgk u88 88)⟩,⟨Xhg,(R (zp true [19,25,61] [] 0 0 (by decide)) u126 126),Xhg,Xhg⟩,⟨XpA,(zp false [3,30,51] [] 0 0 (by decide)),XpA,XpA⟩,⟨(R u128 (R u127 XpB 127) 128),(R (zp false [27,30,53] [] 0 0 (by decide)) u28 28),(R u128 (R u127 XpB 127) 128),(R u128 (R u127 XpB 127) 128)⟩⟩,⟨⟨XpC,(R (zp true [7,19,31] [] 0 0 (by decide)) u96 96),XpC,XpC⟩,⟨(R XpD u30 30),(zp true [25,35,41] [] 0 0 (by decide)),(R XpD u30 30),(R XpD u30 30)⟩,⟨XdZ,(R (R (zp false [6,18,29] [] 0 0 (by decide)) u30 30) u94 94),XdZ,XdZ⟩,XAm⟩⟩⟩,⟨⟨⟨⟨XpE,(zb 33 4 (by decide)),XpE,XpE⟩,⟨Xcf,(R (R XvQ u93 93) u126 126),Xcf,Xcf⟩,⟨(R (R (R XfA u16 16) u30 30) u64 64),(R (R XAP u96 96) u112 112),(R (R (R XfA u16 16) u30 30) u64 64),(R (R (R XfA u16 16) u30 30) u64 64)⟩,⟨(R u45 XgP 45),(R (R (zp false [6,29,54] [] 0 0 (by decide)) u30 30) u94 94),(R u45 XgP 45),(R u45 XgP 45)⟩⟩,⟨⟨XeP,XuO,XeP,XeP⟩,⟨Xiw,(R XyG u78 78),Xiw,Xiw⟩,⟨XiJ,(R (R (zp false [6,29] [40] 1 0 (by decide)) u30 30) u94 94),XiJ,XiJ⟩,⟨(R Xkx u56 56),(R (zp false [15,54,57] [] 0 0 (by decide)) u16 16),(R Xkx u56 56),(R Xkx u56 56)⟩⟩,⟨⟨XjQ,(R Xzq u112 112),XjQ,XjQ⟩,⟨XpF,(zp true [14,21,25] [] 0 0 (by decide)),XpF,XpF⟩,⟨XpG,(R (R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XpG,XpG⟩,⟨(R u60 Xfs 60),(R (R (zp false [20,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u60 Xfs 60),(R u60 Xfs 60)⟩⟩,⟨⟨XpH,(R XvX u96 96),XpH,XpH⟩,⟨XpI,(R (zp true [19,41,61] [] 0 0 (by decide)) u126 126),XpI,XpI⟩,⟨(R u43 XiV 43),(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),(R u43 XiV 43),(R u43 XiV 43)⟩,⟨XpJ,(R (R (zp false [29,39,57] [] 0 0 (by decide)) u30 30) u94 94),XpJ,XpJ⟩⟩⟩,⟨⟨⟨XpK,XzA,XpK,XpK⟩,⟨(R XbG u16 16),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R XbG u16 16),(R XbG u16 16)⟩,⟨Xkq,(R (R (R XyV u93 93) u96 96) u112 112),Xkq,Xkq⟩,⟨XpL,(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),XpL,XpL⟩⟩,⟨⟨XpM,(R (zp true [7,31] [16] 1 0 (by decide)) u96 96),XpM,XpM⟩,⟨XcI,(R (R XvN u78 78) u126 126),XcI,XcI⟩,⟨XpN,(R (R (R (zp false [15,29] [40] 0 0 (by decide)) u16 16) u30 30) u94 94),XpN,XpN⟩,⟨XpO,(R XtV u28 28),XpO,XpO⟩⟩,⟨⟨(R XpP u87 87),(R (zp true [21,31] [16] 0 0 (by decide)) u96 96),(R XpP u87 87),(R XpP u87 87)⟩,⟨(R u23 XpQ 23),XxB,(R u23 XpQ 23),(R u23 XpQ 23)⟩,⟨Xkt,(zp false [3,18,51] [] 0 0 (by decide)),Xkt,Xkt⟩,⟨(R u60 XgS 60),(R (R (R (zp false [23,29,33] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u60 XgS 60),(R u60 XgS 60)⟩⟩,⟨⟨(R XpR u78 78),(R XAg u112 112),(R XpR u78 78),(R XpR u78 78)⟩,⟨(R Xjg u28 28),(R (R (zp true [21,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R Xjg u28 28),(R Xjg u28 28)⟩,⟨XfF,(R (zp false [5,27,54] [] 0 0 (by decide)) u28 28),XfF,XfF⟩,Xyf⟩⟩,⟨⟨⟨Xab,(zb 47 3 (by decide)),Xab,Xab⟩,⟨(R XcX u111 111),(zp true [11,21,26] [] 0 0 (by decide)),(R XcX u111 111),(R XcX u111 111)⟩,⟨XpS,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),XpS,XpS⟩,⟨XpT,(R (R (R XuY u16 16) u28 28) u88 88),XpT,XpT⟩⟩,⟨⟨Xkp,(R Xyc u112 112),Xkp,Xkp⟩,⟨XpU,(R (R XAn u78 78) u126 126),XpU,XpU⟩,⟨Xen,(R (R (R (zp false [23,29] [46] 0 0 (by decide)) u30 30) u88 88) u94 94),Xen,Xen⟩,⟨XpV,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),XpV,XpV⟩⟩,⟨⟨XpW,(R XyP u93 93),XpW,XpW⟩,⟨(R u23 Xip 23),(R XtF u126 126),(R u23 Xip 23),(R u23 Xip 23)⟩,⟨(R Xjl u112 112),(R (R (R (zp false [3,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R Xjl u112 112),(R Xjl u112 112)⟩,⟨Xeu,(R (R (zp false [24,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xeu,Xeu⟩⟩,⟨⟨Xbo,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Xbo,Xbo⟩,⟨XiG,(R (R (zp true [25,28,31] [] 0 0 (by decide)) u93 93) u96 96),XiG,XiG⟩,⟨XpX,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),XpX,XpX⟩,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨XhZ,Xtk,XhZ,XhZ⟩,⟨XpY,(R Xtc u93 93),XpY,XpY⟩,⟨XpZ,(R (R Xwj u112 112) u126 126),XpZ,XpZ⟩,⟨Xqa,(R (R XwY u16 16) u28 28),Xqa,Xqa⟩⟩,⟨⟨Xqb,(R (R XvK u78 78) u96 96),Xqb,Xqb⟩,⟨(R Xqc u93 93),(R (R XzU u78 78) u112 112),(R Xqc u93 93),(R Xqc u93 93)⟩,⟨Xqd,(zp false [51,57] [40] 1 0 (by decide)),Xqd,Xqd⟩,⟨(R u128 (R u120 Xbt 120) 128),(zp false [18,51,54] [] 0 0 (by decide)),(R u128 (R u120 Xbt 120) 128),(R u128 (R u120 Xbt 120) 128)⟩⟩,⟨⟨XgT,(R XAW u93 93),XgT,XgT⟩,⟨Xqe,(R XAj u126 126),Xqe,Xqe⟩,⟨Xby,(zp false [5,6,18] [] 0 0 (by decide)),Xby,Xby⟩,⟨(R u128 (R u127 XaG 127) 128),(R (zp false [27,39,54] [] 0 0 (by decide)) u28 28),(R u128 (R u127 XaG 127) 128),(R u128 (R u127 XaG 127) 128)⟩⟩,⟨⟨XcG,(R (zp true [7,21,31] [] 0 0 (by decide)) u96 96),XcG,XcG⟩,⟨Xfr,(R (zp true [25,37,61] [] 0 0 (by decide)) u126 126),Xfr,Xfr⟩,⟨(R (R u109 Xqf 109) u111 111),(R (R (zp false [6,20,29] [] 0 0 (by decide)) u30 30) u94 94),(R (R u109 Xqf 109) u111 111),(R (R u109 Xqf 109) u111 111)⟩,XAM⟩⟩⟩,⟨⟨⟨⟨Xqg,XwS,Xqg,Xqg⟩,⟨XcO,(R XxR u96 96),XcO,XcO⟩,⟨(R u49 XdJ 49),Xzv,(R u49 XdJ 49),(R u49 XdJ 49)⟩,⟨(R (R Xhy u16 16) u64 64),(zp false [6,33,54] [] 0 0 (by decide)),(R (R Xhy u16 16) u64 64),(R (R Xhy u16 16) u64 64)⟩⟩,⟨⟨Xqh,XAO,Xqh,Xqh⟩,⟨Xqi,(R (R Xtj u78 78) u112 112),Xqi,Xqi⟩,⟨Xqj,(zp false [9,18] [40] 1 0 (by decide)),Xqj,Xqj⟩,⟨(R u120 Xiy 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Xiy 120),(R u120 Xiy 120)⟩⟩,⟨⟨(R u23 XkA 23),(R XzQ u126 126),(R u23 XkA 23),(R u23 XkA 23)⟩,⟨(R (R Xqk u88 88) u94 94),(zp true [14,21,41] [] 0 0 (by decide)),(R (R Xqk u88 88) u94 94),(R (R Xqk u88 88) u94 94)⟩,⟨Xql,(R (zp false [3,15,54] [] 0 0 (by decide)) u16 16),Xql,Xql⟩,⟨(R u60 XaV 60),(zp false [20,33,39] [] 0 0 (by decide)),(R u60 XaV 60),(R u60 XaV 60)⟩⟩,⟨⟨Xjb,(R (R Xyy u96 96) u112 112),Xjb,Xjb⟩,⟨XaC,(zp true [21,25,35] [] 0 0 (by decide)),XaC,XaC⟩,⟨XgW,(zp false [5,18,54] [] 0 0 (by decide)),XgW,XgW⟩,⟨XhU,(R (R (zp false [29,53,54] [] 0 0 (by decide)) u30 30) u94 94),XhU,XhU⟩⟩⟩,⟨⟨⟨Xam,XAc,Xam,Xam⟩,⟨Xqm,(zp true [11,14,21] [] 0 0 (by decide)),Xqm,Xqm⟩,⟨Xqn,(R (R Xxe u93 93) u112 112),Xqn,Xqn⟩,⟨Xqo,(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),Xqo,Xqo⟩⟩,⟨⟨Xqp,(R XyU u112 112),Xqp,Xqp⟩,⟨Xqq,(R (R (zp true [13,21,47] [] 0 0 (by decide)) u78 78) u112 112),Xqq,Xqq⟩,⟨Xqr,(R (zp false [15,57] [40] 1 0 (by decide)) u16 16),Xqr,Xqr⟩,⟨Xgz,(R (R (zp false [17,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xgz,Xgz⟩⟩,⟨⟨Xqs,(R (zp true [21,47] [16] 0 0 (by decide)) u112 112),Xqs,Xqs⟩,⟨(R u23 XeW 23),(R Xyb u93 93),(R u23 XeW 23),(R u23 XeW 23)⟩,⟨Xiv,(zp false [3,20,33] [] 0 0 (by decide)),Xiv,Xiv⟩,⟨XhB,(R (R (R (zp false [23,29,54] [] 0 0 (by decide)) u30 30) u88 88) u94 94),XhB,XhB⟩⟩,⟨⟨Xfb,(R (R XAF u112 112) u126 126),Xfb,Xfb⟩,⟨(R XjO u28 28),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R XjO u28 28),(R XjO u28 28)⟩,⟨(R u60 XdO 60),(R (R (zp false [5,29,51] [] 0 0 (by decide)) u30 30) u94 94),(R u60 XdO 60),(R u60 XdO 60)⟩,XwE⟩⟩,⟨⟨⟨Xae,Xwg,Xae,Xae⟩,⟨(R (R (R XkU u78 78) u96 96) u112 112),(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),(R (R (R XkU u78 78) u96 96) u112 112),(R (R (R XkU u78 78) u96 96) u112 112)⟩,⟨Xqt,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),Xqt,Xqt⟩,⟨Xqu,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u88 88),Xqu,Xqu⟩⟩,⟨⟨Xqv,(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),Xqv,Xqv⟩,⟨(R Xbz u88 88),(R (R XwM u78 78) u93 93),(R Xbz u88 88),(R Xbz u88 88)⟩,⟨Xqw,(R (R (R (zp false [27,29] [40] 1 0 (by decide)) u28 28) u30 30) u94 94),Xqw,Xqw⟩,⟨(R u23 Xqx 23),(R (R (R (zp false [18,27,29] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R u23 Xqx 23),(R u23 Xqx 23)⟩⟩,⟨⟨Xqy,Xxw,Xqy,Xqy⟩,⟨Xqz,(R (zp true [19,21,28] [] 0 0 (by decide)) u93 93),Xqz,Xqz⟩,⟨(R u109 XcH 109),(R (R (zp false [3,29,33] [] 0 0 (by decide)) u30 30) u94 94),(R u109 XcH 109),(R u109 XcH 109)⟩,⟨(R u127 Xfa 127),(R (R (R (zp false [27,29,33] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R u127 Xfa 127),(R u127 Xfa 127)⟩⟩,⟨⟨XqA,(R (R XvM u78 78) u112 112),XqA,XqA⟩,⟨Xjo,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Xjo,Xjo⟩,⟨Xle,(R (R (zp false [6,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xle,Xle⟩,(zb 23 2 (by decide))⟩⟩,⟨⟨⟨Xgh,Xxo,Xgh,Xgh⟩,⟨XqB,(R XtD u96 96),XqB,XqB⟩,⟨XaN,(R (R (zp false [3,29] [40] 1 0 (by decide)) u30 30) u94 94),XaN,XaN⟩,⟨XqC,(R (R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XqC,XqC⟩⟩,⟨⟨XqD,(R (zp true [13,38] [16] 1 0 (by decide)) u78 78),XqD,XqD⟩,⟨XqE,(R (R Xyt u78 78) u112 112),XqE,XqE⟩,⟨XjA,(R (zp false [3,5,27] [] 0 0 (by decide)) u28 28),XjA,XjA⟩,⟨(R u128 (R u120 Xjp 120) 128),(R (R (R (zp false [20,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u128 (R u120 Xjp 120) 128),(R u128 (R u120 Xjp 120) 128)⟩⟩,⟨⟨XqF,(R (R XwZ u93 93) u112 112),XqF,XqF⟩,⟨XqG,(R XAJ u93 93),XqG,XqG⟩,⟨Xcg,(zp false [5,6,39] [] 0 0 (by decide)),Xcg,Xcg⟩,⟨XfT,(R (R (zp false [29,30,51] [] 0 0 (by decide)) u30 30) u94 94),XfT,XfT⟩⟩,⟨⟨XhV,(R (zp true [7,25,31] [] 0 0 (by decide)) u96 96),XhV,XhV⟩,⟨(R u23 XdA 23),(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),(R u23 XdA 23),(R u23 XdA 23)⟩,⟨XjW,(R (zp false [6,23,51] [] 0 0 (by decide)) u88 88),XjW,XjW⟩,Xzs⟩⟩⟩,⟨⟨⟨⟨XqH,(zb 37 3 (by decide)),XqH,XqH⟩,⟨(R Xie u16 16),(R Xwr u112 112),(R Xie u16 16),(R Xie u16 16)⟩,⟨(R u113 Xet 113),(R XzW u126 126),(R u113 Xet 113),(R u113 Xet 113)⟩,⟨Xih,(R (R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xih,Xih⟩⟩,⟨⟨Xfz,Xzu,Xfz,Xfz⟩,⟨(R XgF u87 87),(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),(R XgF u87 87),(R XgF u87 87)⟩,⟨Xjr,(zp false [9,51] [40] 1 0 (by decide)),Xjr,Xjr⟩,⟨XqI,(zp false [17,20,53] [] 0 0 (by decide)),XqI,XqI⟩⟩,⟨⟨XiI,(R Xyp u96 96),XiI,XiI⟩,⟨(R u23 Xba 23),(R (zp true [14,25,31] [] 0 0 (by decide)) u96 96),(R u23 Xba 23),(R u23 Xba 23)⟩,⟨(R Xjc u111 111),(R (zp false [3,17,27] [] 0 0 (by decide)) u28 28),(R Xjc u111 111),(R Xjc u111 111)⟩,⟨Xgj,(zp false [20,54,57] [] 0 0 (by decide)),Xgj,Xgj⟩⟩,⟨⟨XqJ,(R (R Xzf u96 96) u126 126),XqJ,XqJ⟩,⟨XqK,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),XqK,XqK⟩,⟨XqL,(zp false [5,20,53] [] 0 0 (by decide)),XqL,XqL⟩,⟨Xgc,(zp false [30,33,51] [] 0 0 (by decide)),Xgc,Xgc⟩⟩⟩,⟨⟨⟨XqM,XyA,XqM,XqM⟩,⟨XjB,(zp true [11,14,37] [] 0 0 (by decide)),XjB,XjB⟩,⟨XqN,(R (R XvE u93 93) u112 112),XqN,XqN⟩,⟨Xer,(R (zp false [15,18,39] [] 0 0 (by decide)) u16 16),Xer,Xer⟩⟩,⟨⟨XjF,Xve,XjF,XjF⟩,⟨(R Xgf u28 28),(R (R (zp true [13,25,47] [] 0 0 (by decide)) u78 78) u112 112),(R Xgf u28 28),(R Xgf u28 28)⟩,⟨XaX,(zp false [17,53] [40] 1 0 (by decide)),XaX,XaX⟩,⟨XqO,(R (R (zp false [17,29,57] [] 0 0 (by decide)) u30 30) u94 94),XqO,XqO⟩⟩,⟨⟨XqP,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),XqP,XqP⟩,⟨(R u23 Xkn 23),(R XyB u96 96),(R u23 Xkn 23),(R u23 Xkn 23)⟩,⟨(R u120 XaI 120),(R (R Xwq u28 28) u88 88),(R u120 XaI 120),(R u120 XaI 120)⟩,⟨(R u60 XfB 60),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R u60 XfB 60),(R u60 XfB 60)⟩⟩,⟨⟨XfL,(R (zp true [7,11,31] [] 0 0 (by decide)) u96 96),XfL,XfL⟩,⟨XqQ,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),XqQ,XqQ⟩,⟨Xey,(zp false [5,39,54] [] 0 0 (by decide)),Xey,Xey⟩,Xvn⟩⟩,⟨⟨⟨Xag,(zb 49 4 (by decide)),Xag,Xag⟩,⟨(R u49 XbP 49),(R XtX u93 93),(R u49 XbP 49),(R u49 XbP 49)⟩,⟨XqR,(R (R Xvl u96 96) u126 126),XqR,XqR⟩,⟨XqS,(R (R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XqS,XqS⟩⟩,⟨⟨Xdk,(R (zp true [13,25] [32] 0 1 (by decide)) u78 78),Xdk,Xdk⟩,⟨Xch,(R (R Xvu u78 78) u96 96),Xch,Xch⟩,⟨XqT,(R (R (zp false [29,33] [40] 1 0 (by decide)) u30 30) u94 94),XqT,XqT⟩,⟨(R u127 (R u120 Xdr 120) 127),(R XAz u28 28),(R u127 (R u120 Xdr 120) 127),(R u127 (R u120 Xdr 120) 127)⟩⟩,⟨⟨XqU,(R XxW u112 112),XqU,XqU⟩,⟨Xgw,(R (zp true [19,25,31] [] 0 0 (by decide)) u96 96),Xgw,Xgw⟩,⟨XaQ,(R (R (zp false [3,29,54] [] 0 0 (by decide)) u30 30) u94 94),XaQ,XaQ⟩,⟨(R (R Xdd u30 30) u64 64),(R (R (R (zp false [27,29,54] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R (R Xdd u30 30) u64 64),(R (R Xdd u30 30) u64 64)⟩⟩,⟨⟨(R (R Xhm u16 16) u28 28),(R Xuk u96 96),(R (R Xhm u16 16) u28 28),(R (R Xhm u16 16) u28 28)⟩,⟨(R (R Xcb u96 96) u124 124),(R (zp true [25,31,38] [] 0 0 (by decide)) u96 96),(R (R Xcb u96 96) u124 124),(R (R Xcb u96 96) u124 124)⟩,⟨XfX,(zp false [6,17,51] [] 0 0 (by decide)),XfX,XfX⟩,Xyl⟩⟩,⟨⟨⟨XgQ,(zb 57 4 (by decide)),XgQ,XgQ⟩,⟨Xdg,(R (R Xuf u96 96) u126 126),Xdg,Xdg⟩,⟨Xgb,(R (zp false [5,23] [40] 1 0 (by decide)) u88 88),Xgb,Xgb⟩,⟨XbS,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),XbS,XbS⟩⟩,⟨⟨(R XqV u78 78),(R (R XAk u78 78) u112 112),(R XqV u78 78),(R XqV u78 78)⟩,⟨XqW,(R (R XwT u78 78) u112 112),XqW,XqW⟩,⟨XqX,(R (zp false [3,6,27] [] 0 0 (by decide)) u28 28),XqX,XqX⟩,⟨XqY,(R (zp false [20,27,33] [] 0 0 (by decide)) u28 28),XqY,XqY⟩⟩,⟨⟨XqZ,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),XqZ,XqZ⟩,⟨Xra,(R (zp true [19,31,35] [] 0 0 (by decide)) u96 96),Xra,Xra⟩,⟨XcP,(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),XcP,XcP⟩,⟨XgC,(R (R (zp false [29,33,39] [] 0 0 (by decide)) u30 30) u94 94),XgC,XgC⟩⟩,⟨⟨XaP,(R XyK u96 96),XaP,XaP⟩,⟨Xek,(R (zp true [26,28,38] [] 0 0 (by decide)) u93 93),Xek,Xek⟩,⟨XkG,(R (zp false [6,27,39] [] 0 0 (by decide)) u28 28),XkG,XkG⟩,XxS⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Xaa 1),XAt,(R u1 Xaa 1),(R u1 Xaa 1)⟩,⟨Xef,(R (zp true [7,28,35] [] 0 0 (by decide)) u93 93),Xef,Xef⟩,⟨(R (R (R XhA u16 16) u28 28) u30 30),(R XwO u96 96),(R (R (R XhA u16 16) u28 28) u30 30),(R (R (R XhA u16 16) u28 28) u30 30)⟩,⟨(R (R (R Xrb u78 78) u112 112) u126 126),(R (R (zp false [6,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R (R (R Xrb u78 78) u112 112) u126 126),(R (R (R Xrb u78 78) u112 112) u126 126)⟩⟩,⟨⟨Xrc,Xwn,Xrc,Xrc⟩,⟨Xrd,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Xrd,Xrd⟩,⟨Xre,(zp false [6,18] [40] 1 0 (by decide)),Xre,Xre⟩,⟨(R u60 XcA 60),(R (zp false [15,39,57] [] 0 0 (by decide)) u16 16),(R u60 XcA 60),(R u60 XcA 60)⟩⟩,⟨⟨(R Xrf u78 78),(R Xtm u93 93),(R Xrf u78 78),(R Xrf u78 78)⟩,⟨Xrg,(R Xvd u96 96),Xrg,Xrg⟩,⟨XcW,(R (zp false [3,15,18] [] 0 0 (by decide)) u16 16),XcW,XcW⟩,⟨Xhs,(R (R (zp false [20,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xhs,Xhs⟩⟩,⟨⟨Xrh,(R Xzy u96 96),Xrh,Xrh⟩,⟨(R (R Xri u28 28) u30 30),(R (R XxO u96 96) u126 126),(R (R Xri u28 28) u30 30),(R (R Xri u28 28) u30 30)⟩,⟨XaZ,(R (zp false [5,15,51] [] 0 0 (by decide)) u16 16),XaZ,XaZ⟩,⟨Xrj,(R (R (zp false [29,39,51] [] 0 0 (by decide)) u30 30) u94 94),Xrj,Xrj⟩⟩⟩,⟨⟨⟨Xal,(zb 39 2 (by decide)),Xal,Xal⟩,⟨XdE,(R (R XuS u78 78) u93 93),XdE,XdE⟩,⟨Xrk,(R (R XAw u93 93) u96 96),Xrk,Xrk⟩,⟨Xrl,(R (R (zp false [9,29,39] [] 0 0 (by decide)) u30 30) u94 94),Xrl,Xrl⟩⟩,⟨⟨XdI,(R Xuu u78 78),XdI,XdI⟩,⟨Xho,(R (zp true [13,19,38] [] 0 0 (by decide)) u78 78),Xho,Xho⟩,⟨Xrm,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u88 88),Xrm,Xrm⟩,⟨Xrn,(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),Xrn,Xrn⟩⟩,⟨⟨(R Xec u87 87),(R (zp true [19,61] [32] 0 0 (by decide)) u126 126),(R Xec u87 87),(R Xec u87 87)⟩,⟨(R u23 XbI 23),(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),(R u23 XbI 23),(R u23 XbI 23)⟩,⟨Xcw,(R Xuq u28 28),Xcw,Xcw⟩,⟨(R Xro u124 124),(R (R XtB u28 28) u88 88),(R Xro u124 124),(R Xro u124 124)⟩⟩,⟨⟨(R Xrp u78 78),(R Xud u112 112),(R Xrp u78 78),(R Xrp u78 78)⟩,⟨(R Xrq u94 94),(R (R (zp true [21,28,31] [] 0 0 (by decide)) u93 93) u96 96),(R Xrq u94 94),(R Xrq u94 94)⟩,⟨XhF,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),XhF,XhF⟩,XzF⟩⟩,⟨⟨⟨Xrr,Xzh,Xrr,Xrr⟩,⟨(R XeU u111 111),(R Xxz u96 96),(R XeU u111 111),(R XeU u111 111)⟩,⟨XaF,(R Xub u96 96),XaF,XaF⟩,⟨Xrs,(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),Xrs,Xrs⟩⟩,⟨⟨XeY,XzC,XeY,XeY⟩,⟨Xrt,(R Xum u78 78),Xrt,Xrt⟩,⟨Xgl,(R (R XtO u28 28) u88 88),Xgl,Xgl⟩,⟨(R u120 Xru 120),(R (R XxX u28 28) u88 88),(R u120 Xru 120),(R u120 Xru 120)⟩⟩,⟨⟨(R Xka u16 16),(R (zp true [25,31] [32] 0 0 (by decide)) u96 96),(R Xka u16 16),(R Xka u16 16)⟩,⟨(R u23 Xrv 23),(R Xxi u112 112),(R u23 Xrv 23),(R u23 Xrv 23)⟩,⟨Xrw,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),Xrw,Xrw⟩,⟨(R (R u60 (R Xgs u28 28) 60) u64 64),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),(R (R u60 (R Xgs u28 28) 60) u64 64),(R (R u60 (R Xgs u28 28) 60) u64 64)⟩⟩,⟨⟨Xdm,(R Xvm u78 78),Xdm,Xdm⟩,⟨XaK,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),XaK,XaK⟩,⟨Xfe,(R (R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xfe,Xfe⟩,(zb 17 2 (by decide))⟩⟩,⟨⟨⟨XjX,(zb 51 5 (by decide)),XjX,XjX⟩,⟨Xrx,(R (R Xwy u93 93) u96 96),Xrx,Xrx⟩,⟨Xry,(R (R XxJ u112 112) u126 126),Xry,Xry⟩,⟨Xrz,(R (R XsT u16 16) u28 28),Xrz,Xrz⟩⟩,⟨⟨XrA,(R (R Xxj u78 78) u96 96),XrA,XrA⟩,⟨(R (R XrB u87 87) u93 93),(R (R (R XxT u78 78) u96 96) u126 126),(R (R XrB u87 87) u93 93),(R (R XrB u87 87) u93 93)⟩,⟨XrC,(R (R (zp false [29,54] [40] 1 0 (by decide)) u30 30) u94 94),XrC,XrC⟩,⟨(R u120 XrD 120),(R (R (zp false [18,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XrD 120),(R u120 XrD 120)⟩⟩,⟨⟨(R XiS u88 88),(R XwW u93 93),(R XiS u88 88),(R XiS u88 88)⟩,⟨XjM,(R Xuh u93 93),XjM,XjM⟩,⟨XrE,(zp false [3,30,54] [] 0 0 (by decide)),XrE,XrE⟩,⟨(R u128 (R u127 XrF 127) 128),(R (zp false [27,33,39] [] 0 0 (by decide)) u28 28),(R u128 (R u127 XrF 127) 128),(R u128 (R u127 XrF 127) 128)⟩⟩,⟨⟨XrG,(R XuL u112 112),XrG,XrG⟩,⟨(R XeH u30 30),(R (zp true [25,35,47] [] 0 0 (by decide)) u112 112),(R XeH u30 30),(R XeH u30 30)⟩,⟨XgG,(zp false [6,18,51] [] 0 0 (by decide)),XgG,XgG⟩,XuM⟩⟩⟩,⟨⟨⟨⟨XrH,(zb 33 5 (by decide)),XrH,XrH⟩,⟨XeL,(R (zp true [7,31,35] [] 0 0 (by decide)) u96 96),XeL,XeL⟩,⟨(R (R (R Xij u16 16) u28 28) u64 64),(R (R Xts u96 96) u126 126),(R (R (R Xij u16 16) u28 28) u64 64),(R (R (R Xij u16 16) u28 28) u64 64)⟩,⟨(R Xjv u64 64),(R (R (zp false [6,29,57] [] 0 0 (by decide)) u30 30) u94 94),(R Xjv u64 64),(R Xjv u64 64)⟩⟩,⟨⟨XrI,XwN,XrI,XrI⟩,⟨(R u23 Xld 23),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u23 Xld 23),(R u23 Xld 23)⟩,⟨XrJ,(zp false [6,51] [40] 1 0 (by decide)),XrJ,XrJ⟩,⟨(R u120 Xdi 120),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),(R u120 Xdi 120),(R u120 Xdi 120)⟩⟩,⟨⟨(R u23 XcD 23),(R XtN u112 112),(R u23 XcD 23),(R u23 XcD 23)⟩,⟨(R (R XrK u88 88) u94 94),(zp true [14,21,26] [] 0 0 (by decide)),(R (R XrK u88 88) u94 94),(R (R XrK u88 88) u94 94)⟩,⟨XkT,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),XkT,XkT⟩,⟨(R u60 Xib 60),(R (R (zp false [20,29,53] [] 0 0 (by decide)) u30 30) u94 94),(R u60 Xib 60),(R u60 Xib 60)⟩⟩,⟨⟨XkS,(R XxY u96 96),XkS,XkS⟩,⟨Xkw,(R (R XzP u112 112) u126 126),Xkw,Xkw⟩,⟨XrL,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u30 30) u94 94),XrL,XrL⟩,⟨XcF,(R (R (zp false [29,51,53] [] 0 0 (by decide)) u30 30) u94 94),XcF,XcF⟩⟩⟩,⟨⟨⟨Xax,XtY,Xax,Xax⟩,⟨(R Xeo u16 16),(R XyR u78 78),(R Xeo u16 16),(R Xeo u16 16)⟩,⟨XrM,(R (R (R XAV u93 93) u96 96) u126 126),XrM,XrM⟩,⟨XdH,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u88 88),XdH,XdH⟩⟩,⟨⟨XiY,(R XAv u96 96),XiY,XiY⟩,⟨Xfo,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Xfo,Xfo⟩,⟨XcN,(R (R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u30 30) u94 94),XcN,XcN⟩,⟨XrN,(R (zp false [17,27,54] [] 0 0 (by decide)) u28 28),XrN,XrN⟩⟩,⟨⟨XgJ,(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),XgJ,XgJ⟩,⟨(R u23 XrO 23),(R XzB u112 112),(R u23 XrO 23),(R u23 XrO 23)⟩,⟨Xdf,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),Xdf,Xdf⟩,⟨(R u60 Xjy 60),(R (R (R (zp false [23,29,39] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u60 Xjy 60),(R u60 Xjy 60)⟩⟩,⟨⟨Xhc,(R XuE u112 112),Xhc,Xhc⟩,⟨(R XbT u28 28),(R (R (zp true [21,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R XbT u28 28),(R XbT u28 28)⟩,⟨Xio,(R (R (zp false [5,29,30] [] 0 0 (by decide)) u30 30) u94 94),Xio,Xio⟩,XAh⟩⟩,⟨⟨⟨Xaj,XxG,Xaj,Xaj⟩,⟨XfE,(R (zp true [11,21,28] [] 0 0 (by decide)) u93 93),XfE,XfE⟩,⟨XiB,(R XAf u96 96),XiB,XiB⟩,⟨XrP,(R (R (R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u30 30) u88 88) u94 94),XrP,XrP⟩⟩,⟨⟨Xdb,(R XAe u112 112),Xdb,Xdb⟩,⟨XrQ,(R (R (R XuN u78 78) u93 93) u96 96),XrQ,XrQ⟩,⟨XrR,(R (zp false [23,39] [40] 1 0 (by decide)) u88 88),XrR,XrR⟩,⟨(R XrS u126 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R XrS u126 126),(R XrS u126 126)⟩⟩,⟨⟨Xft,(R XAQ u93 93),Xft,Xft⟩,⟨(R u23 XkW 23),(R XvJ u112 112),(R u23 XkW 23),(R u23 XkW 23)⟩,⟨(R u45 XbY 45),(R (zp false [3,27,39] [] 0 0 (by decide)) u28 28),(R u45 XbY 45),(R u45 XbY 45)⟩,⟨Xhb,(R (R (zp false [24,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xhb,Xhb⟩⟩,⟨⟨XdW,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),XdW,XdW⟩,⟨Xbs,(R (zp true [25,28,37] [] 0 0 (by decide)) u93 93),Xbs,Xbs⟩,⟨Xdh,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),Xdh,Xdh⟩,XxL⟩⟩,⟨⟨⟨XaT,(zb 53 4 (by decide)),XaT,XaT⟩,⟨XrT,(R (R Xvh u93 93) u112 112),XrT,XrT⟩,⟨Xfk,(zp false [3,9] [40] 1 0 (by decide)),Xfk,Xfk⟩,⟨Xiq,(R (R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u30 30) u94 94),Xiq,Xiq⟩⟩,⟨⟨XrU,(R XxI u78 78),XrU,XrU⟩,⟨(R (R XcQ u87 87) u93 93),(R (R Xut u78 78) u126 126),(R (R XcQ u87 87) u93 93),(R (R XcQ u87 87) u93 93)⟩,⟨XrV,(zp false [3,5,6] [] 0 0 (by decide)),XrV,XrV⟩,⟨(R u128 (R u120 Xeb 120) 128),(zp false [18,53,54] [] 0 0 (by decide)),(R u128 (R u120 Xeb 120) 128),(R u128 (R u120 Xeb 120) 128)⟩⟩,⟨⟨Xjz,(R (zp true [28,41] [32] 0 0 (by decide)) u93 93),Xjz,Xjz⟩,⟨XrW,(R (R XuI u93 93) u96 96),XrW,XrW⟩,⟨Xeg,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Xeg,Xeg⟩,⟨(R u127 XrX 127),(R (zp false [27,51,54] [] 0 0 (by decide)) u28 28),(R u127 XrX 127),(R u127 XrX 127)⟩⟩,⟨⟨Xfm,(R (zp true [7,21,47] [] 0 0 (by decide)) u112 112),Xfm,Xfm⟩,⟨Xia,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Xia,Xia⟩,⟨XrY,(R (R Xtu u28 28) u88 88),XrY,XrY⟩,Xtp⟩⟩⟩,⟨⟨⟨⟨XrZ,XyS,XrZ,XrZ⟩,⟨Xfv,(R (R XzS u96 96) u112 112),Xfv,Xfv⟩,⟨(R u49 Xgr 49),(R XtT u112 112),(R u49 Xgr 49),(R u49 Xgr 49)⟩,⟨(R (R Xkf u16 16) u64 64),(zp false [6,51,53] [] 0 0 (by decide)),(R (R Xkf u16 16) u64 64),(R (R Xkf u16 16) u64 64)⟩⟩,⟨⟨Xkg,Xtr,Xkg,Xkg⟩,⟨Xbq,(R (R Xvo u78 78) u126 126),Xbq,Xbq⟩,⟨Xbv,(R (zp false [9,27] [40] 1 0 (by decide)) u28 28),Xbv,Xbv⟩,⟨(R u120 Xlg 120),(zp false [17,18,54] [] 0 0 (by decide)),(R u120 Xlg 120),(R u120 Xlg 120)⟩⟩,⟨⟨XaM,(R Xup u126 126),XaM,XaM⟩,⟨(R (R Xsa u88 88) u94 94),(R (zp true [14,21,47] [] 0 0 (by decide)) u112 112),(R (R Xsa u88 88) u94 94),(R (R Xsa u88 88) u94 94)⟩,⟨Xbg,(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),Xbg,Xbg⟩,⟨(R u60 Xsb 60),(zp false [20,33,51] [] 0 0 (by decide)),(R u60 Xsb 60),(R u60 Xsb 60)⟩⟩,⟨⟨Xsc,(R (R Xtb u96 96) u112 112),Xsc,Xsc⟩,⟨Xsd,(zp true [21,25,37] [] 0 0 (by decide)),Xsd,Xsd⟩,⟨Xse,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Xse,Xse⟩,⟨XkC,(R (R (zp false [29,53,57] [] 0 0 (by decide)) u30 30) u94 94),XkC,XkC⟩⟩⟩,⟨⟨⟨Xat,XuA,Xat,Xat⟩,⟨Xsf,(zp true [11,14,25] [] 0 0 (by decide)),Xsf,Xsf⟩,⟨Xsg,(R Xzd u93 93),Xsg,Xsg⟩,⟨(R u113 XiX 113),(R (R XzY u16 16) u88 88),(R u113 XiX 113),(R u113 XiX 113)⟩⟩,⟨⟨XbK,(R XAU u78 78),XbK,XbK⟩,⟨XaR,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u126 126),XaR,XaR⟩,⟨Xid,(R (R (zp false [17,29] [40] 1 0 (by decide)) u30 30) u94 94),Xid,Xid⟩,⟨Xjh,(R (R (zp false [17,29,51] [] 0 0 (by decide)) u30 30) u94 94),Xjh,Xjh⟩⟩,⟨⟨XeJ,(R (zp true [21,47] [32] 0 0 (by decide)) u112 112),XeJ,XeJ⟩,⟨(R u23 XhG 23),(R (R XAd u93 93) u112 112),(R u23 XhG 23),(R u23 XhG 23)⟩,⟨Xlc,(zp false [3,20,39] [] 0 0 (by decide)),Xlc,Xlc⟩,⟨(R u127 Xki 127),(R (R (R (zp false [23,29,57] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u127 Xki 127),(R u127 Xki 127)⟩⟩,⟨⟨XhL,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),XhL,XhL⟩,⟨Xsh,(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),Xsh,Xsh⟩,⟨Xgv,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u30 30) u94 94),Xgv,Xgv⟩,XyF⟩⟩,⟨⟨⟨Xar,Xyh,Xar,Xar⟩,⟨(R (R (R Xbh u78 78) u96 96) u112 112),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R (R (R Xbh u78 78) u96 96) u112 112),(R (R (R Xbh u78 78) u96 96) u112 112)⟩,⟨XgB,(R (R XyD u96 96) u112 112),XgB,XgB⟩,⟨Xsi,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u88 88),Xsi,Xsi⟩⟩,⟨⟨XkY,(R XwB u78 78),XkY,XkY⟩,⟨(R Xeh u88 88),(R (R XyM u78 78) u93 93),(R Xeh u88 88),(R Xeh u88 88)⟩,⟨Xsj,(R (zp false [27,54] [40] 1 0 (by decide)) u28 28),Xsj,Xsj⟩,⟨(R (R Xsk u56 56) u63 63),(R Xwx u28 28),(R (R Xsk u56 56) u63 63),(R (R Xsk u56 56) u63 63)⟩⟩,⟨⟨XkJ,Xzw,XkJ,XkJ⟩,⟨Xsl,(R (zp true [19,21,31] [] 0 0 (by decide)) u96 96),Xsl,Xsl⟩,⟨(R u109 Xfn 109),(R (R (zp false [3,29,39] [] 0 0 (by decide)) u30 30) u94 94),(R u109 Xfn 109),(R u109 Xfn 109)⟩,⟨(R u127 XhK 127),(R (R (R (zp false [27,29,39] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R u127 XhK 127),(R u127 XhK 127)⟩⟩,⟨⟨(R (R XbX u16 16) u28 28),(R (R XxK u78 78) u126 126),(R (R XbX u16 16) u28 28),(R (R XbX u16 16) u28 28)⟩,⟨(R Xsm u96 96),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u93 93) u126 126),(R Xsm u96 96),(R Xsm u96 96)⟩,⟨(R u45 XaJ 45),(zp false [6,17,30] [] 0 0 (by decide)),(R u45 XaJ 45),(R u45 XaJ 45)⟩,(zb 23 4 (by decide))⟩⟩,⟨⟨⟨XiP,Xzo,XiP,XiP⟩,⟨Xsn,(R XvH u96 96),Xsn,Xsn⟩,⟨Xdt,(zp false [3,30] [40] 1 0 (by decide)),Xdt,Xdt⟩,⟨XdQ,(R (R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u30 30) u94 94),XdQ,XdQ⟩⟩,⟨⟨XdT,(R Xui u78 78),XdT,XdT⟩,⟨Xso,(R (R XAu u78 78) u126 126),Xso,Xso⟩,⟨Xcn,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u30 30) u94 94),Xcn,Xcn⟩,⟨(R u120 (R Xcc u88 88) 120),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),(R u120 (R Xcc u88 88) 120),(R u120 (R Xcc u88 88) 120)⟩⟩,⟨⟨Xcm,(R (R XyZ u93 93) u112 112),Xcm,Xcm⟩,⟨(R Xsp u93 93),(R Xtl u93 93),(R Xsp u93 93),(R Xsp u93 93)⟩,⟨XeM,(zp false [5,6,51] [] 0 0 (by decide)),XeM,XeM⟩,⟨XiC,(R (R (zp false [29,30,53] [] 0 0 (by decide)) u30 30) u94 94),XiC,XiC⟩⟩,⟨⟨Xsq,(R (zp true [7,25,47] [] 0 0 (by decide)) u112 112),Xsq,Xsq⟩,⟨Xgi,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u112 112) u126 126),Xgi,Xgi⟩,⟨XcJ,(R (zp false [6,23,53] [] 0 0 (by decide)) u88 88),XcJ,XcJ⟩,Xaz⟩⟩⟩,⟨⟨⟨⟨Xaq,Xvc,Xaq,Xaq⟩,⟨(R (R XkL u16 16) u30 30),(R (R Xyr u112 112) u126 126),(R (R XkL u16 16) u30 30),(R (R XkL u16 16) u30 30)⟩,⟨(R u113 Xha 113),(R Xuv u112 112),(R u113 Xha 113),(R u113 Xha 113)⟩,⟨Xsr,(R (R (zp false [9,17,29] [] 0 0 (by decide)) u30 30) u94 94),Xsr,Xsr⟩⟩,⟨⟨Xss,XtS,Xss,Xss⟩,⟨(R Xjm u87 87),(R (R Xxn u78 78) u93 93),(R Xjm u87 87),(R Xjm u87 87)⟩,⟨Xce,(zp false [9,53] [40] 1 0 (by decide)),Xce,Xce⟩,⟨Xst,(R (R Xvy u28 28) u88 88),Xst,Xst⟩⟩,⟨⟨Xbu,(R XAq u96 96),Xbu,Xbu⟩,⟨(R u23 XdG 23),(zp true [14,25,37] [] 0 0 (by decide)),(R u23 XdG 23),(R u23 XdG 23)⟩,⟨(R XbO u111 111),(R (R (zp false [3,17,29] [] 0 0 (by decide)) u30 30) u94 94),(R XbO u111 111),(R XbO u111 111)⟩,⟨XiR,(R (R (R (R (zp false [23,27,29] [] 0 0 (by decide)) u28 28) u30 30) u88 88) u94 94),XiR,XiR⟩⟩,⟨⟨Xev,(R (R XtC u96 96) u126 126),Xev,Xev⟩,⟨(R Xsu u94 94),(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),(R Xsu u94 94),(R Xsu u94 94)⟩,⟨XjC,(R (R (zp false [5,23,27] [] 0 0 (by decide)) u28 28) u88 88),XjC,XjC⟩,⟨XiK,(zp false [30,39,51] [] 0 0 (by decide)),XiK,XiK⟩⟩⟩,⟨⟨⟨Xsv,XAB,Xsv,Xsv⟩,⟨Xsw,Xza,Xsw,Xsw⟩,⟨XfJ,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u93 93) u126 126),XfJ,XfJ⟩,⟨Xsx,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Xsx,Xsx⟩⟩,⟨⟨Xcs,(R Xxd u93 93),Xcs,Xcs⟩,⟨Xsy,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),Xsy,Xsy⟩,⟨Xsz,(zp false [17,54] [40] 1 0 (by decide)),Xsz,Xsz⟩,⟨(R XsA u56 56),(zp false [17,30,54] [] 0 0 (by decide)),(R XsA u56 56),(R XsA u56 56)⟩⟩,⟨⟨XsB,(zp true [25,26] [16] 1 0 (by decide)),XsB,XsB⟩,⟨(R u23 XsC 23),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R u23 XsC 23),(R u23 XsC 23)⟩,⟨(R u120 Xdn 120),(R (R (R (zp false [3,23,29] [] 0 0 (by decide)) u30 30) u88 88) u94 94),(R u120 Xdn 120),(R u120 Xdn 120)⟩,⟨(R (R u60 Xik 60) u64 64),(R (zp false [23,33,54] [] 0 0 (by decide)) u88 88),(R (R u60 Xik 60) u64 64),(R (R u60 Xik 60) u64 64)⟩⟩,⟨⟨Xiu,(R (zp true [7,11,47] [] 0 0 (by decide)) u112 112),Xiu,Xiu⟩,⟨XsD,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),XsD,XsD⟩,⟨Xhf,(zp false [5,51,54] [] 0 0 (by decide)),Xhf,Xhf⟩,Xxm⟩⟩,⟨⟨⟨XsE,(zb 51 1 (by decide)),XsE,XsE⟩,⟨(R u113 Xex 113),(R XvY u96 96),(R u113 Xex 113),(R u113 Xex 113)⟩,⟨XbW,(R (R (R Xxk u96 96) u112 112) u126 126),XbW,XbW⟩,⟨XsF,(R (R (R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u28 28) u30 30) u94 94),XsF,XsF⟩⟩,⟨⟨XsG,(R XyC u78 78),XsG,XsG⟩,⟨(R u23 XsH 23),(R (R Xxt u78 78) u96 96),(R u23 XsH 23),(R u23 XsH 23)⟩,⟨XsI,(R (R (zp false [29,39] [40] 0 0 (by decide)) u30 30) u94 94),XsI,XsI⟩,⟨(R u120 XsJ 120),(R (R (zp false [18,29,30] [] 0 0 (by decide)) u30 30) u94 94),(R u120 XsJ 120),(R u120 XsJ 120)⟩⟩,⟨⟨XsK,(R XzX u126 126),XsK,XsK⟩,⟨XsL,(zp true [19,25,35] [] 0 0 (by decide)),XsL,XsL⟩,⟨Xdw,(R (R (zp false [3,29,57] [] 0 0 (by decide)) u30 30) u94 94),Xdw,Xdw⟩,⟨(R (R XfK u30 30) u64 64),(R (R (R (zp false [27,29,57] [] 0 0 (by decide)) u28 28) u30 30) u94 94),(R (R XfK u30 30) u64 64),(R (R XfK u30 30) u64 64)⟩⟩,⟨⟨(R (R XjT u16 16) u28 28),(R Xwk u112 112),(R (R XjT u16 16) u28 28),(R (R XjT u16 16) u28 28)⟩,⟨(R (R XsM u96 96) u124 124),(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),(R (R XsM u96 96) u124 124),(R (R XsM u96 96) u124 124)⟩,⟨XiF,(zp false [6,17,54] [] 0 0 (by decide)),XiF,XiF⟩,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨Xjw,Xad,Xjw,Xjw⟩,⟨XfN,(R Xwf u112 112),XfN,XfN⟩,⟨XsN,(R (R (zp false [5,29] [40] 1 0 (by decide)) u30 30) u94 94),XsN,XsN⟩,⟨XsO,(R XyY u16 16),XsO,XsO⟩⟩,⟨⟨(R Xji u78 78),(R (R XuJ u78 78) u112 112),(R Xji u78 78),(R Xji u78 78)⟩,⟨XsP,(R (R XyT u78 78) u126 126),XsP,XsP⟩,⟨XsQ,(R (R (zp false [3,6,29] [] 0 0 (by decide)) u30 30) u94 94),XsQ,XsQ⟩,⟨XsR,(R (zp false [20,27,39] [] 0 0 (by decide)) u28 28),XsR,XsR⟩⟩,⟨⟨Xkj,(R Xxy u96 96),Xkj,Xkj⟩,⟨XsS,(R Xzp u96 96),XsS,XsS⟩,⟨Xfw,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u88 88),Xfw,Xfw⟩,⟨Xap,(R (R (zp false [29,33,51] [] 0 0 (by decide)) u30 30) u94 94),Xap,Xap⟩⟩,⟨⟨Xdv,XAL,Xdv,Xdv⟩,⟨(R u23 XgR 23),(R Xwo u93 93),(R u23 XgR 23),(R u23 XgR 23)⟩,⟨XaS,(R (zp false [6,27,51] [] 0 0 (by decide)) u28 28),XaS,XaS⟩,XzT⟩⟩⟩⟩⟩
    exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
