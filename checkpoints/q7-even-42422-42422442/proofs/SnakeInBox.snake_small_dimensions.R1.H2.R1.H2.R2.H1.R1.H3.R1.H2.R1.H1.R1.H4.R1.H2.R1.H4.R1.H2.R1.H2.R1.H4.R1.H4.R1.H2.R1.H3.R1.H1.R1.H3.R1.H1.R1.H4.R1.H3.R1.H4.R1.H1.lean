import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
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
private def s30437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342667) (lf 57349) (lf 57349)) (node (lf 3959676955) (lf 774702701744455704) (lf 3959676955) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 8456732736) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15906709733) (lf 103366039699506) (lf 15906709733) (lf 15906709733))) (node (node (lf 22541666230281) (lf 3506559) (lf 22541666230281) (lf 22541666230281)) (node (lf 15503532199) (lf 927828389891653660) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 7674485120582419595272) (lf 1630279) (lf 1630279)) (node (lf 15906668716) (lf 103365233475622) (lf 15906668716) (lf 15906668716))) (node (node (lf 94567664820356) (lf 107212987940894) (lf 94567664820356) (lf 94567664820356)) (node (lf 11068532859376786292748) (lf 7379472335485979164702) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1071971074416656526) (lf 936836692819181580) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523849851) (lf 936856487249707076) (lf 8523849851) (lf 8523849851))) (node (node (lf 12013723795) (lf 684626312492679184) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 94563100786732) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007699) (lf 936836693356052500) (lf 1007699) (lf 1007699)) (lf 3522845))) (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 6346436649659320827928) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 9224227823600260169882) (lf 950352989259120652) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6912794663) (lf 134153036365940) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499205) (lf 107212584484888) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 94562295316508) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933166948361) (lf 8560027915313891016712) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315726417) (lf 1062952877561839658) (lf 7315726417) (lf 7315726417))) (node (node (lf 113810124972175) (lf 94568939765804) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877763625100) (lf 954849988058808350) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027399313) (lf 855760899175481356) (lf 14027399313) (lf 14027399313)) (node (lf 1711436585663037532) (lf 8560226103384309628990) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 99516071190661) (lf 6198817656675055681552) (lf 99516071190661) (lf 99516071190661)) (node (lf 103916265447573) (lf 954857687458938924) (lf 103916265447573) (lf 103916265447573)) (node (lf 1810525) (lf 9002839851673342902292) (lf 1810525) (lf 1810525)) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3342691) (lf 4630814725) (lf 4630814725)) (node (lf 303139) (lf 7822230218754297856024) (lf 303139) (lf 303139)) (node (lf 69823216705567) (lf 950360687853895722) (lf 69823216705567) (lf 69823216705567)) (node (lf 15638241449) (lf 6789149506826970382372) (lf 15638241449) (lf 15638241449))) (node (node (lf 5033271307) (lf 107213926793244) (lf 5033271307) (lf 5033271307)) (node (lf 128104447385737) (lf 927843783054671900) (lf 128104447385737) (lf 128104447385737)) (node (lf 1044945627757707400) (lf 7674674271766769500168) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727329415221) (lf 936856480001851440) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 44533509398543) (lf 107214866989114) (lf 44533509398543) (lf 44533509398543)) (node (lf 3288703017) (lf 7822194198753371848744) (lf 3288703017) (lf 3288703017)) (node (lf 102762974726248130400632852) (lf 738678309348737038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3514795)) (node (node (lf 10268893319) (lf 7379472327789397770256) (lf 10268893319) (lf 10268893319)) (node (lf 3825623079) (lf 927840487606960180) (lf 3825623079) (lf 3825623079)) (node (lf 876645) (lf 1044925284241702948) (lf 876645) (lf 876645)) (lf 3424565))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 125905692598437) (lf 900803496814116888) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 1044951125986181200) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 846777896021721124) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 8322048028) (lf 42333143965709) (lf 42333143965709)) (node (lf 102815948431499) (lf 8456339484) (lf 102815948431499) (lf 102815948431499)) (node (lf 100344237589254090412032012) (lf 720654015100207116) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2023543) (lf 1098981675117740082) (lf 2023543) (lf 2023543))) (node (node (lf 88520417976457) (lf 10939777100) (lf 88520417976457) (lf 88520417976457)) (node (lf 133603213615283) (lf 900812292907139112) (lf 133603213615283) (lf 133603213615283)) (node (lf 103367511432038938879508502) (lf 8560117990604973473806) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3457297)) (node (node (lf 101715094462601) (lf 954842291477413904) (lf 101715094462601) (lf 101715094462601)) (node (lf 3825639449) (lf 954865384040333370) (lf 3825639449) (lf 3825639449)) (node (lf 1990891) (lf 882798996190953514) (lf 1990891) (lf 1990891)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3490125) (lf 548871) (lf 548871)) (node (lf 12550627475) (lf 83567984214040) (lf 12550627475) (lf 12550627475)) (node (lf 105016045559979) (lf 113258019799116) (lf 105016045559979) (lf 105016045559979)) (node (lf 16443613413) (lf 103366442352696) (lf 16443613413) (lf 16443613413))) (node (node (lf 79790579942186610048679940) (lf 878285499884830736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 774711497837576220) (lf 31338833174565) (lf 31338833174565)) (node (lf 6912860231) (lf 765699906710355976) (lf 6912860231) (lf 6912860231)) (node (lf 7449927759) (lf 8560118003799113007142) (lf 7449927759) (lf 7449927759))) (node (node (lf 17043571204103) (lf 92367298560035) (lf 17043571204103) (lf 17043571204103)) (node (lf 130303739125925) (lf 774706005782396958) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535523156041) (lf 738667307924226060) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523833459) (lf 1044949475376562256) (lf 8523833459) (lf 8523833459))) (node (node (lf 46730922074131) (lf 684626316653428752) (lf 46730922074131) (lf 46730922074131)) (node (lf 11363716797751741415444) (lf 94566456229932) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1007643) (lf 6567779561946705330196) (lf 1007643) (lf 1007643)) (lf 3473695))) (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 756688305382555672) (lf 105014166282395) (lf 105014166282395)) (node (lf 12685099188) (lf 116009886548010) (lf 12685099188) (lf 12685099188)) (node (lf 15638257831) (lf 1044942876427747396) (lf 15638257831) (lf 15638257831))) (node (node (lf 110511187435657) (lf 107212584878104) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728186064937) (lf 954857684640038940) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135164195684672269221896) (lf 7674593206973476683784) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1657385143260479568) (lf 855785088431358000) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13892706443) (lf 927848737702264884) (lf 13892706443) (lf 13892706443)) (node (lf 12819193999) (lf 900806795349000222) (lf 12819193999) (lf 12819193999)) (node (lf 679955) (lf 1062926485121531916) (lf 679955) (lf 679955)) (node (lf 14093884494345342271550) (lf 8707908152260916215888) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 810731505810817156) (lf 711647910256951312) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702591025301) (lf 837768495193604148) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369933) (lf 1044938477575929876) (lf 8389369933) (lf 8389369933)) (lf 3195179))) (node (node (node (lf 13221568645) (lf 3342697) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 837753098675372056) (lf 1351843) (lf 1351843)) (node (lf 35738356228145) (lf 950373881993625642) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925227) (lf 765702099828031524) (lf 1925227) (lf 1925227))) (node (node (lf 9597722763) (lf 102259078152220) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 109955995140124) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 5302231115) (lf 936852085713534984) (lf 5302231115) (lf 5302231115)) (node (lf 13724936101522781798452) (lf 1071971067906097200) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 44533509398537) (lf 10939367488) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737416572945) (lf 7822230227550390878248) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653364932) (lf 1071944681774759950) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260681)) (node (node (lf 1253401) (lf 774698309201002512) (lf 1253401) (lf 1253401)) (node (lf 4228325399) (lf 102259682181178) (lf 4228325399) (lf 4228325399)) (node (lf 942187) (lf 765703206855852070) (lf 942187) (lf 942187)) (lf 3522871))) (node (node (node (lf 13355786375) (lf 3375485) (lf 13355786375) (lf 13355786375)) (node (lf 99517413499013) (lf 927825094444171288) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505183301) (lf 6051162634893771505672) (lf 55530505183301) (lf 55530505183301)) (node (lf 8389501035) (lf 855787294299766820) (lf 8389501035) (lf 8389501035))) (node (node (lf 81000833945388945089052676) (lf 878300893987373086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913990596238000266) (lf 116556554731548) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114897932) (lf 846754804666581004) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2023667) (lf 1062952878501363768) (lf 2023667) (lf 2023667))) (node (node (lf 720655664502898824) (lf 113262784921678) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1089973376486105250) (lf 927833890537193512) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 2023623) (lf 1098981672701820942) (lf 2023623) (lf 2023623)) (lf 3326229)) (node (node (lf 720660063086346376) (lf 7600959357463881646096) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35737953542185) (lf 954873077803057216) (lf 35737953542185) (lf 35737953542185)) (node (lf 8929278100447367282850) (lf 1098971778305130538) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 6198817661073102192664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 138001394393267) (lf 8456732748) (lf 138001394393267) (lf 138001394393267)) (node (lf 16443547813) (lf 1062950677867495480) (lf 16443547813) (lf 16443547813))) (node (node (lf 79791760605869320014209028) (lf 89619861864464) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786663433) (lf 900812289282998300) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 1044923083607834632) (lf 13490512007) (lf 13490512007)) (node (lf 16040911055) (lf 8560226090190170095654) (lf 16040911055) (lf 16040911055))) (node (node (lf 9961593089371192508422) (lf 107213659029544) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 130304812884133) (lf 810734802667208734) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465169) (lf 8560027917512914272268) (lf 5436465169) (lf 5436465169)) (node (lf 16846250171) (lf 1062977068025610344) (lf 16846250171) (lf 16846250171))) (node (node (lf 46730922074117) (lf 810727101253779472) (lf 46730922074117) (lf 46730922074117)) (node (lf 134702591025331) (lf 900814491796176940) (lf 134702591025331) (lf 134702591025331)) (node (lf 1810587) (lf 103364025516052) (lf 1810587) (lf 1810587)) (lf 3195173))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 855771900802187406) (lf 774702703086764056) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4362592315) (lf 14161510560) (lf 4362592315) (lf 4362592315)) (node (lf 15503777959) (lf 1062963872007028816) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 107212585271320) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 101716168335525) (lf 98960341893148) (lf 101716168335525) (lf 101716168335525)) (node (lf 110514274869385) (lf 103363220209672) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990771) (lf 104466221613104) (lf 1990771) (lf 1990771))) (node (node (lf 13892837519) (lf 102265520652346) (lf 13892837519) (lf 13892837519)) (node (lf 16040583335) (lf 927828392979054622) (lf 16040583335) (lf 16040583335)) (node (lf 1728659) (lf 936852085981970444) (lf 1728659) (lf 1728659)) (node (lf 3195139) (lf 8781713156148537688168) (lf 3195139) (lf 3195139))) (node (node (lf 954862087049461892) (lf 6641584550441164013584) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 134702322458773) (lf 954862082686713908) (lf 134702322458773) (lf 134702322458773)) (node (lf 778319) (lf 747687708834709540) (lf 778319) (lf 778319)) (lf 3457325))) (node (node (node (lf 11074183301) (lf 3457393) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 837753102030815256) (lf 1351717) (lf 1351717)) (node (lf 175926223028272) (lf 1098994318964588586) (lf 175926223028272) (lf 175926223028272)) (node (lf 7449960491) (lf 828752495148138532) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403045515) (lf 10939367452) (lf 10403045515) (lf 10403045515)) (node (lf 58827831861259) (lf 8322023452) (lf 58827831861259) (lf 58827831861259)) (node (lf 13893197963) (lf 7231979435594699227144) (lf 13893197963) (lf 13893197963)) (node (lf 16443662549) (lf 1071986461069115440) (lf 16443662549) (lf 16443662549))) (node (node (lf 10035389090457605750792) (lf 113262784528448) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11215908654132547092496) (lf 837761897989619752) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 729159) (lf 8781388847497343172622) (lf 729159) (lf 729159)) (lf 3195149)) (node (node (lf 10330573011789929414664) (lf 810727106220032016) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437260579666500304918) (lf 102263037624378) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 1925349) (lf 936839992696242214) (lf 1925349) (lf 1925349)) (lf 3440955))) (node (node (node (lf 11208417415) (lf 3473789) (lf 11208417415) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 83571340443672) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681115943859833552900) (lf 7674476113383164837896) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389501005) (lf 1098981674178215972) (lf 8389501005) (lf 8389501005))) (node (node (lf 81000834017453136398098436) (lf 927848736225869854) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416811) (lf 6862945487022662680606) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465414) (lf 8781289767206029213708) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023609) (lf 8560226100085774745656) (lf 2023609) (lf 2023609))) (node (node (lf 936836693155233928) (lf 10939777148) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1482805) (lf 6862999537914772619308) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 9002947934765865107470) (lf 5973385289) (lf 5973385289)) (lf 3473689)) (node (node (lf 828750302635262088) (lf 79173159321616) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11511056563710483300376) (lf 116553870311488) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 7047258181) (lf 104464342564912) (lf 7047258181) (lf 7047258181)) (lf 3375433)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 1279072873654419468) (lf 711652308303462424) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 9224227824150620029098) (lf 950349690455752712) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274567) (lf 114361827065936) (lf 7047274567) (lf 7047274567))) (node (node (lf 92919001325703) (lf 79173293203472) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112241161) (lf 92367298560028) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259987013) (lf 6789140484234552836104) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449976881) (lf 936842186350526506) (lf 7449976881) (lf 7449976881))) (node (node (lf 87420906365063) (lf 900827139401121836) (lf 87420906365063) (lf 87420906365063)) (node (lf 1062952877763674276) (lf 837756400565698590) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436416017) (lf 765688905688498188) (lf 5436416017) (lf 5436416017)) (node (lf 1711436586065756268) (lf 1099008064067895404) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 83418980840614172431630340) (lf 79169937702928) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 94566456328236) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056395) (lf 846777894947979284) (lf 2056395) (lf 2056395)) (lf 3326245))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 10805829785) (lf 774702707247513624) (lf 10805829785) (lf 10805829785)) (node (lf 8523358271) (lf 1044951123033391140) (lf 8523358271) (lf 8523358271)) (node (lf 7047028777) (lf 1099005863165591656) (lf 7047028777) (lf 7047028777))) (node (node (lf 7379454317793767399556) (lf 107212585287704) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160359) (lf 98964368424988) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595131529) (lf 1044909887320358920) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846315699) (lf 129754989428784) (lf 16846315699) (lf 16846315699))) (node (node (lf 26939175854093) (lf 102262903357475) (lf 26939175854093) (lf 26939175854093)) (node (lf 130854635782310) (lf 86869875327006) (lf 130854635782310) (lf 130854635782310)) (node (lf 64327672045637) (lf 1098981672567603212) (lf 64327672045637) (lf 64327672045637)) (lf 3285391)) (node (node (lf 204823) (lf 756683910691487760) (lf 204823) (lf 204823)) (node (lf 9002839869819446395028) (lf 927840484519936052) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810593) (lf 828752502127525924) (lf 1810593) (lf 1810593)) (lf 3309873))) (node (node (node (lf 1105927) (lf 3178869) (lf 1105927) (lf 1105927)) (node (lf 88255274414891845003001860) (lf 954846689523925016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 114361826435152) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 1062939679261065252) (lf 15906726091) (lf 15906726091))) (node (node (lf 1155085) (lf 116559171977244) (lf 1155085) (lf 1155085)) (node (lf 90068884532266470469812234) (lf 109959619084316) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59928820162629) (lf 8560226073697495678984) (lf 59928820162629) (lf 59928820162629)) (node (lf 16443547829) (lf 855787295239290930) (lf 16443547829) (lf 16443547829))) (node (node (lf 114908697059469) (lf 13087244352) (lf 114908697059469) (lf 114908697059469)) (node (lf 3959840787) (lf 927833887450071080) (lf 3959840787) (lf 3959840787)) (node (lf 974931) (lf 855761998687109134) (lf 974931) (lf 974931)) (lf 3162383)) (node (node (lf 10330573028832560971784) (lf 837748703984304144) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11437512784544167936022) (lf 102263037722682) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1925351) (lf 93469226172458) (lf 1925351) (lf 1925351)) (lf 3375425))) (node (node (node (lf 22541129293831) (lf 3383707) (lf 22541129293831) (lf 22541129293831)) (node (lf 6912548903) (lf 837756396002066460) (lf 6912548903) (lf 6912548903)) (node (lf 954873085387358340) (lf 6124958618387998687240) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906717924) (lf 8560226089090658467876) (lf 15906717924) (lf 15906717924))) (node (node (lf 79174300680324) (lf 107212987924510) (lf 79174300680324) (lf 79174300680324)) (node (lf 26941055082509) (lf 756691607138664478) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644899552838074382) (lf 87970325856268) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443580601) (lf 936853188714823742) (lf 16443580601) (lf 16443580601))) (node (node (lf 82814444134824463330082835) (lf 6198790635077291409424) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 29140480991253) (lf 7379535393577343860780) (lf 29140480991253) (lf 29140480991253)) (node (lf 1007709) (lf 87970862727188) (lf 1007709) (lf 1007709)) (lf 3391773)) (node (node (lf 1946378251) (lf 954842294296150032) (lf 1946378251) (lf 1946378251)) (node (lf 12416524441) (lf 113258019799104) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 129753110380592) (lf 7315693605) (lf 7315693605)) (lf 3490121))))) (node (node (node (node (node (lf 90117) (lf 3375437) (lf 90117) (lf 90117)) (node (lf 10671579283) (lf 810731499300290584) (lf 10671579283) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 927851479636213832) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16443580645) (lf 1062947379332612146) (lf 16443580645) (lf 16443580645))) (node (node (lf 40133852274697) (lf 3539327) (lf 40133852274697) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 954849988058529820) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5302198343) (lf 8781289765007005958152) (lf 5302198343) (lf 5302198343)) (node (lf 1957999) (lf 936839987327270950) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 837761900606865448) (lf 1171471) (lf 1171471)) (node (lf 11068532859376786243596) (lf 774706002426953758) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1071971074416623758) (lf 1062937482385784844) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389615731) (lf 1044942878306795588) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 684626313297985552) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 927836086473326636) (lf 64325255864341) (lf 64325255864341)) (node (lf 679963) (lf 1062937482922655764) (lf 679963) (lf 679963)) (lf 3359007))) (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 10551960982613777367054) (lf 6641584554839210524696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 103916399665325) (lf 950352989393338382) (lf 103916399665325) (lf 103916399665325)) (node (lf 16040927463) (lf 936853186835775550) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325701) (lf 878288798956634136) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 900814488306286620) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259970569) (lf 8781388844198808289288) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315726385) (lf 9002947950159027896362) (lf 7315726385) (lf 7315726385))) (node (node (lf 13892722831) (lf 107213927465004) (lf 13892722831) (lf 13892722831)) (node (lf 12819194023) (lf 86869740617758) (lf 12819194023) (lf 12819194023)) (node (lf 114912791167120) (lf 882782497342357516) (lf 114912791167120) (lf 114912791167120)) (node (lf 14093884496544902529118) (lf 8781587032269226901566) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108257235077) (lf 6346391609265000529936) (lf 117108257235077) (lf 117108257235077)) (node (lf 134702859493557) (lf 94566456721452) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241820749) (lf 855787293226024980) (lf 6241820749) (lf 6241820749)) (lf 3326247))) (node (node (node (lf 9463472261) (lf 3178857) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 810731504132325400) (lf 319523) (lf 319523)) (node (lf 8523341855) (lf 116011094589482) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 846768000416923684) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 2885804043) (lf 98966985670684) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160329) (lf 954865381221548060) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249747592) (lf 8560117987306438590472) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68727329300565) (lf 1044942872669356080) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 26939175837705) (lf 109962102112320) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605713) (lf 774711503206318120) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 765699907113009166) (lf 121510330671253) (lf 121510330671253)) (lf 3547567)) (node (node (lf 10671546515) (lf 774698305845559312) (lf 10671546515) (lf 10671546515)) (node (lf 3825623063) (lf 954862085371232308) (lf 3825623063) (lf 3825623063)) (node (lf 876647) (lf 1062939682751217700) (lf 876647) (lf 876647)) (lf 3359031))) (node (node (node (lf 9597689991) (lf 3449251) (lf 9597689991) (lf 9597689991)) (node (lf 99517145063557) (lf 954846689524023320) (lf 99517145063557) (lf 99517145063557)) (node (lf 1663171) (lf 1071972723750453328) (lf 1663171) (lf 1663171)) (node (lf 15772246187) (lf 8560118002699601379364) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217707533) (lf 13087244316) (lf 42334217707533) (lf 42334217707533)) (node (lf 129205167038635) (lf 954876376337989660) (lf 129205167038635) (lf 129205167038635)) (node (lf 100344827885064449117683724) (lf 6051171644292049518604) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523800691) (lf 855787295641944120) (lf 8523800691) (lf 8523800691))) (node (node (lf 114908697043081) (lf 13087260748) (lf 114908697043081) (lf 114908697043081)) (node (lf 133602810945683) (lf 954855485617045544) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728711) (lf 936852086116188174) (lf 1728711) (lf 1728711)) (lf 3358995)) (node (node (lf 88520954912905) (lf 79173159223312) (lf 88520954912905) (lf 88520954912905)) (node (lf 4362543145) (lf 102263038115898) (lf 4362543145) (lf 4362543145)) (node (lf 1925315) (lf 1044928582776586282) (lf 1925315) (lf 1925315)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 12550627467) (lf 927825091356753944) (lf 12550627467) (lf 12550627467)) (node (lf 105016045559963) (lf 113258154016844) (lf 105016045559963) (lf 105016045559963)) (node (lf 15906676933) (lf 855785095008075832) (lf 15906676933) (lf 15906676933))) (node (node (lf 79791760605864921497911300) (lf 107212047613968) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 22542605918217) (lf 810740295393411100) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302181895) (lf 87970057420808) (lf 5302181895) (lf 5302181895)) (node (lf 8523735119) (lf 936852087726800934) (lf 8523735119) (lf 8523735119))) (node (node (lf 43431850270727) (lf 92369916493864) (lf 43431850270727) (lf 43431850270727)) (node (lf 130304812884139) (lf 810734798640676894) (lf 130304812884139) (lf 130304812884139)) (node (lf 5436465229) (lf 846766899294666764) (lf 5436465229) (lf 5436465229)) (node (lf 8523833451) (lf 1062963873886077008) (lf 8523833451) (lf 8523833451))) (node (node (lf 46731190509587) (lf 711647907975233552) (lf 46731190509587) (lf 46731190509587)) (node (lf 103916265447603) (lf 900814488574951468) (lf 103916265447603) (lf 103916265447603)) (node (lf 104576584825608356753915930) (lf 6789140490831622602772) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282383) (lf 7822176175558769311768) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685099180) (lf 14161281072) (lf 12685099180) (lf 12685099180)) (node (lf 16040911047) (lf 1062957274937262148) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261177481) (lf 927848735823216664) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 94566321848348) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135754527527676485877768) (lf 8560036922513145774088) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1657385143260282928) (lf 936849882931986480) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 10671480967) (lf 107214464319540) (lf 10671480967) (lf 10671480967)) (node (lf 16040583339) (lf 954849988058906654) (lf 16040583339) (lf 16040583339)) (node (lf 1745107) (lf 8707664920497642422284) (lf 1745107) (lf 1745107)) (node (lf 115457101795695841518534718) (lf 8781695128555888640080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 954846693886673028) (lf 7822131135164449013776) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 103915996881045) (lf 900818886352961588) (lf 103915996881045) (lf 103915996881045)) (node (lf 6241755165) (lf 1062952876085444628) (lf 6241755165) (lf 6241755165)) (lf 3244331))) (node (node (node (lf 10000375941) (lf 3285391) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 7600896311467144855576) (lf 1368227) (lf 1368227)) (node (lf 1441187619047669808) (lf 1044951123436044330) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7449976939) (lf 846770199440212004) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403029131) (lf 10939269148) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468488) (lf 5100797980) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7181295691) (lf 1044938476770623496) (lf 7181295691) (lf 7181295691)) (node (lf 13724904574675183108148) (lf 1098992666072973360) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10035244958226898321416) (lf 5100822592) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 4362477609) (lf 810740300225347624) (lf 4362477609) (lf 4362477609)) (node (lf 990909030104334484) (lf 6125057700878335901710) (lf 990909030104334484) (lf 990909030104334484)) (lf 3293449)) (node (node (lf 31337759301641) (lf 6862999522521609830416) (lf 31337759301641) (lf 31337759301641)) (node (lf 7986470969) (lf 927843783054721082) (lf 7986470969) (lf 7986470969)) (node (lf 876611) (lf 91270202916902) (lf 876611) (lf 876611)) (lf 3277113))) (node (node (node (lf 10134610055) (lf 3391869) (lf 10134610055) (lf 10134610055)) (node (lf 125906229502117) (lf 927825094578389016) (lf 125906229502117) (lf 125906229502117)) (node (lf 55531042086981) (lf 630578717843881992) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315742797) (lf 936852087592583204) (lf 7315742797) (lf 7315742797))) (node (node (lf 81000834017446539126980612) (lf 837759151492251678) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1417261) (lf 116556688949276) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7010402336126691033100) (lf 1695823) (lf 1695823)) (node (lf 2023655) (lf 1098981675520393272) (lf 2023655) (lf 2023655))) (node (node (lf 7674566190327676371080) (lf 116559172304980) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1089970077883973778) (lf 927833890671411240) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1630359) (lf 7674728318260832927758) (lf 1630359) (lf 1630359)) (lf 3375385)) (node (node (lf 828750302635278484) (lf 900799098633388048) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35737953542169) (lf 109959484866624) (lf 35737953542169) (lf 35737953542169)) (node (lf 1876069) (lf 97867272699952) (lf 1876069) (lf 1876069)) (lf 3260741)))) (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 1279072873654468628) (lf 6346391613663047041048) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 138001394393259) (lf 113258154393678) (lf 138001394393259) (lf 138001394393259)) (node (lf 15369543845) (lf 1071957877122252856) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 107212047908880) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128487) (lf 92364077334556) (lf 57727649128487) (lf 57727649128487)) (node (lf 13893165191) (lf 1062937482117349384) (lf 13893165191) (lf 13893165191)) (node (lf 131407344877774) (lf 9002947947960004640806) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 87420906365067) (lf 94568939257900) (lf 87420906365067) (lf 87420906365067)) (node (lf 130303739076749) (lf 810734802801426462) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436448841) (lf 8707601870102859120652) (lf 5436448841) (lf 5436448841)) (node (lf 138004951548090) (lf 1071984267280367720) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 46732801155093) (lf 837748699420655632) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995749) (lf 900814491930394668) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728715) (lf 6789203541226405904404) (lf 1728715) (lf 1728715)) (lf 3227941))) (node (node (node (lf 2483101701) (lf 3490139) (lf 2483101701) (lf 2483101701)) (node (lf 855771900802154638) (lf 7379472332187444281368) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738356244511) (lf 130852622024787) (lf 35738356244511) (lf 35738356244511)) (node (lf 9076870068535266164902) (lf 1071971071261786192) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454313395251101828) (lf 83571339714584) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 92919941079177) (lf 900818886352863260) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 855758700152225800) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852679219) (lf 107764756545584) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600770206283894702214) (lf 102259078201402) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16040386703) (lf 927828393113272350) (lf 16040386703) (lf 16040386703)) (node (lf 1744981) (lf 1044938477039058956) (lf 1744981) (lf 1744981)) (lf 3219847)) (node (node (lf 954862087250813060) (lf 6862945479326081286160) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 6936804533563976614036) (lf 98964368523316) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1040479) (lf 765702107344224292) (lf 1040479) (lf 1040479)) (lf 3178801))) (node (node (node (lf 13221666949) (lf 3482023) (lf 13221666949) (lf 13221666949)) (node (lf 88253503491431971867082756) (lf 900803493190172696) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1441187619047669808) (lf 116012436029488) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7181262891) (lf 103365099257892) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 5100822556) (lf 11476787339) (lf 11476787339)) (node (lf 10994520700901422022666) (lf 8456241180) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 1053955576127045770) (lf 7674701293364533772296) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662517) (lf 846777896961245234) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035389090457605734408) (lf 116559171977280) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1466419) (lf 837761898123837480) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 846767998940528654) (lf 974937) (lf 974937)) (lf 3244301)) (node (node (lf 10330573028832560988180) (lf 837748699823554576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11437512784544570687526) (lf 900822188377571386) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1990885) (lf 1044926383753330726) (lf 1990885) (lf 1990885)) (lf 3506491))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 756691601501437980) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125908377215173) (lf 8707493781512778776584) (lf 125908377215173) (lf 125908377215173)) (node (lf 8389500973) (lf 7674701308757696561188) (lf 8389500973) (lf 8389500973))) (node (node (lf 95117487743115) (lf 954852741804097566) (lf 95117487743115) (lf 95117487743115)) (node (lf 24741897609229) (lf 756691603112132638) (lf 24741897609229) (lf 24741897609229)) (node (lf 100948774286038799349235726) (lf 8707529812508821061644) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577798329) (lf 8707800052675719594040) (lf 16577798329) (lf 16577798329))) (node (node (lf 936836693155217544) (lf 13087260796) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 31339638579237) (lf 810742495222071340) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 8781695092272004923406) (lf 5973385241) (lf 5973385241)) (lf 3490073)) (node (node (lf 1269787) (lf 79173293539344) (lf 1269787) (lf 1269787)) (node (lf 101716973658265) (lf 8322121792) (lf 101716973658265) (lf 101716973658265)) (node (lf 7047258149) (lf 107762877497392) (lf 7047258149) (lf 7047258149)) (lf 3408201)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 950352988990685192) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7047274535) (lf 127555966599272) (lf 7047274535) (lf 7047274535))) (node (node (lf 110511187370119) (lf 89619862372368) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061861) (lf 92367432777756) (lf 31339370061861) (lf 31339370061861)) (node (lf 40136939708425) (lf 846766899026231304) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449944145) (lf 1062942977795948586) (lf 7449944145) (lf 7449944145))) (node (node (lf 9731956871) (lf 94563100622883) (lf 9731956871) (lf 9731956871)) (node (lf 1062944631225090188) (lf 900806791725056030) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027448521) (lf 846770197829599244) (lf 14027448521) (lf 14027448521)) (node (lf 1711436586065756252) (lf 1099009163579523182) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 99516071190675) (lf 954842291477118992) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573477) (lf 927836089560449068) (lf 134702322573477) (lf 134702322573477)) (node (lf 1663131) (lf 7674674278363839266836) (lf 1663131) (lf 1663131)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 10805829777) (lf 810731500105793560) (lf 10805829777) (lf 10805829777)) (node (lf 69823350956063) (lf 950352991003951142) (lf 69823350956063) (lf 69823350956063)) (node (lf 13282128667113555558440) (lf 1071986464424575084) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1006739467) (lf 107212987154460) (lf 1006739467) (lf 1006739467)) (node (lf 128104447402121) (lf 98964502642716) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035209) (lf 846774595607740424) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224480056519836713138) (lf 130854501072944) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44531361898509) (lf 102262903431226) (lf 44531361898509) (lf 44531361898509)) (node (lf 130853293572238) (lf 6862963506918730334248) (lf 130853293572238) (lf 130853293572238)) (node (lf 64327135043605) (lf 8707718963693170966540) (lf 64327135043605) (lf 64327135043605)) (lf 3293443)) (node (node (lf 253975) (lf 6641602564839673528336) (lf 253975) (lf 253975)) (node (lf 9002857884217955877012) (lf 954862082686812212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1712289) (lf 103365100175396) (lf 1712289) (lf 1712289)) (lf 3162419))) (node (node (node (lf 1006706695) (lf 3277173) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414894044026257412) (lf 83571205734424) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 581699) (lf 129754989428819) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 6789203550022498926628) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944059559947) (lf 116561319460892) (lf 15944059559947) (lf 15944059559947)) (node (lf 12550774955) (lf 113254932774940) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 8707800026287440527368) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443416757) (lf 936852088532107314) (lf 16443416757) (lf 16443416757))) (node (node (lf 88520417992841) (lf 10939777088) (lf 88520417992841) (lf 88520417992841)) (node (lf 7718002739) (lf 92367298756648) (lf 7718002739) (lf 7718002739)) (node (lf 974919) (lf 936826793187737614) (lf 974919) (lf 974919)) (lf 3375377)) (node (node (lf 84122774184073) (lf 900799095143661584) (lf 84122774184073) (lf 84122774184073)) (node (lf 1515577) (lf 927843786141843514) (lf 1515577) (lf 1515577)) (node (lf 1990887) (lf 801734202898137130) (lf 1990887) (lf 1990887)) (lf 3408193))) (node (node (node (lf 22541666164743) (lf 3408255) (lf 22541666164743) (lf 22541666164743)) (node (lf 6912532487) (lf 86865713807388) (lf 6912532487) (lf 6912532487)) (node (lf 1026930679425286276) (lf 639585917098639368) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 130307833233580) (lf 8781587017975575740452) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 774698310208405636) (lf 86869874597918) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926672416805) (lf 756691607272882206) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405666967751) (lf 828750301762093068) (lf 131405666967751) (lf 131405666967751)) (node (lf 1908921) (lf 1044939579771912254) (lf 1908921) (lf 1908921))) (node (node (lf 10134659219) (lf 6346364587667236257808) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 837764097012875308) (lf 64324987412517) (lf 64324987412517)) (node (lf 761883) (lf 801728704534691860) (lf 761883) (lf 761883)) (lf 3440925)) (node (node (lf 3959660571) (lf 79173293932560) (lf 3959660571) (lf 3959660571)) (node (lf 101716906541208) (lf 113258154016832) (lf 101716906541208) (lf 101716906541208)) (node (lf 7852564549) (lf 130852622024752) (lf 7852564549) (lf 7852564549)) (lf 3539273))))) (node (node (node (node (node (lf 90119) (lf 3391821) (lf 90119) (lf 90119)) (node (lf 10671579275) (lf 837753097467166744) (lf 10671579275) (lf 10671579275)) (node (lf 94905178124557991190806554) (lf 109959619117128) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15638241477) (lf 1071954578587369522) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926016521) (lf 13086515228) (lf 40134926016521) (lf 40134926016521)) (node (lf 1384489) (lf 86869740339228) (lf 1384489) (lf 1384489)) (node (lf 6912811079) (lf 7674512142180183867400) (lf 6912811079) (lf 6912811079)) (node (lf 8523735147) (lf 1044926379994775590) (lf 8523735147) (lf 8523735147))) (node (node (lf 17043571204107) (lf 92369916002344) (lf 17043571204107) (lf 17043571204107)) (node (lf 103915460059301) (lf 7600833264370896437278) (lf 103915460059301) (lf 103915460059301)) (node (lf 1071970524325265550) (lf 6125057699778824273932) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615723) (lf 1062957276816310340) (lf 8389615723) (lf 8389615723))) (node (node (lf 7748434236364146507923) (lf 7822104113566684741648) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 954857684640202796) (lf 64324987297813) (lf 64324987297813)) (node (lf 1007691) (lf 1071944682177413140) (lf 1007691) (lf 1007691)) (lf 3408159))) (node (node (node (lf 1335435) (lf 3359063) (lf 1335435) (lf 1335435)) (node (lf 88521357615255) (lf 756688304577249304) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916332548268) (lf 950352989795991572) (lf 103916332548268) (lf 103916332548268)) (node (lf 16577798375) (lf 1071961175657136190) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370117) (lf 878304192119652376) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 94563100622876) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729796874249) (lf 747672308155727880) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315529777) (lf 103366038798384) (lf 7315529777) (lf 7315529777))) (node (node (lf 10671480971) (lf 98966985769012) (lf 10671480971) (lf 10671480971)) (node (lf 11476983951) (lf 86869874835486) (lf 11476983951) (lf 11476983951)) (node (lf 1728595) (lf 936825693676109836) (lf 1728595) (lf 1728595)) (node (lf 14093884496544902398014) (lf 8707800059272789360708) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 117110136316053) (lf 6641539514444890226704) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973625493) (lf 837768491032854580) (lf 101716973625493) (lf 101716973625493)) (node (lf 8389369941) (lf 882808890990297108) (lf 8389369941) (lf 8389369941)) (lf 3424553))) (node (node (node (lf 10000343173) (lf 3211625) (lf 10000343173) (lf 10000343173)) (node (lf 352291) (lf 810731504266543128) (lf 352291) (lf 352291)) (node (lf 12819325087) (lf 950363986388828202) (lf 12819325087) (lf 12819325087)) (node (lf 15638012073) (lf 7674593222366639472676) (lf 15638012073) (lf 15638012073))) (node (node (lf 5033287691) (lf 102258473984028) (lf 5033287691) (lf 5033287691)) (node (lf 828755251310133384) (lf 102262903357468) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1044949476249731208) (lf 8707691939896383438856) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 68727329300533) (lf 1044949469739221040) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361882121) (lf 109964249595968) (lf 44531361882121) (lf 44531361882121)) (node (lf 4362477613) (lf 774711503340535848) (lf 4362477613) (lf 4362477613)) (node (lf 134705007206549) (lf 87970460073998) (lf 134705007206549) (lf 134705007206549)) (lf 3178761)) (node (node (lf 10671546503) (lf 7600833256674315042832) (lf 10671546503) (lf 10671546503)) (node (lf 7986421811) (lf 98964503232564) (lf 7986421811) (lf 7986421811)) (node (lf 942183) (lf 1071946882005975076) (lf 942183) (lf 942183)) (lf 3424567))) (node (node (node (lf 10134560903) (lf 3187075) (lf 10134560903) (lf 10134560903)) (node (lf 125906229469349) (lf 83571205832728) (lf 125906229469349) (lf 125906229469349)) (node (lf 1613893) (lf 5239505895649074839560) (lf 1613893) (lf 1613893)) (node (lf 9224444023324234301610) (lf 8707691955289546227748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 10939777052) (lf 42334217805837) (lf 42334217805837)) (node (lf 12550758539) (lf 113258019799068) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947084) (lf 6124958620587021942796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523800679) (lf 936852088934760504) (lf 8523800679) (lf 8523800679))) (node (node (lf 114909770817677) (lf 954876383787122766) (lf 114909770817677) (lf 114909770817677)) (node (lf 133603213598867) (lf 92367298854952) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 1044938477173276686) (lf 2023635) (lf 2023635)) (lf 3277077)) (node (node (lf 101715631349909) (lf 79173293441040) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362543129) (lf 109956263641152) (lf 4362543129) (lf 4362543129)) (node (lf 1925283) (lf 1062942981286101034) (lf 1925283) (lf 1925283)) (lf 3178821)))) (node (node (node (node (lf 548875) (lf 3359055) (lf 548875) (lf 548875)) (node (lf 837756402512576650) (lf 83571205439512) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528627387) (lf 116556554731596) (lf 138001528627387) (lf 138001528627387)) (node (lf 15906676901) (lf 936849888300892216) (lf 15906676901) (lf 15906676901))) (node (node (lf 79791760605869319544422404) (lf 837759150552727568) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241189) (lf 837761893560287260) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893181639) (lf 103364831543304) (lf 13893181639) (lf 13893181639)) (node (lf 69826438291535) (lf 1044938478783889446) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 43432789811215) (lf 92367298781224) (lf 43432789811215) (lf 43432789811215)) (node (lf 130303739125901) (lf 810734799445983262) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523155985) (lf 7231862344203410636812) (lf 44535523155985) (lf 44535523155985)) (node (lf 8523833403) (lf 1071971073140834384) (lf 8523833403) (lf 8523833403))) (node (node (lf 29139004497941) (lf 756683904920027152) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973740197) (lf 7600959372857044434988) (lf 101716973740197) (lf 101716973740197)) (node (lf 1810635) (lf 846766899831537684) (lf 1810635) (lf 1810635)) (lf 3522847))) (node (node (node (lf 1089541) (lf 3539287) (lf 1089541) (lf 1089541)) (node (lf 720663361889681550) (lf 756688308603781144) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 12685050028) (lf 116010826072120) (lf 12685050028) (lf 12685050028)) (node (lf 16040911015) (lf 1071964474192019524) (lf 16040911015) (lf 16040911015))) (node (node (lf 110512261243017) (lf 954870333587488792) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 94566456066076) (lf 57728185999369) (lf 57728185999369)) (node (lf 99135754527527676485861384) (lf 7674611221371986198536) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1657385142991847472) (lf 1044936275599491120) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 113810124955783) (lf 107214464335924) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040419471) (lf 86869740716062) (lf 16040419471) (lf 16040419471)) (node (lf 1728707) (lf 8707691942095406694412) (lf 1728707) (lf 1728707)) (node (lf 3162371) (lf 9003056057440805912656) (lf 3162371) (lf 3162371))) (node (node (lf 954862087250813074) (lf 711647914283483152) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 134702859460773) (lf 98961147297844) (lf 134702859460773) (lf 134702859460773)) (node (lf 8389369885) (lf 1098981673104474132) (lf 8389369885) (lf 8389369885)) (lf 3309867))) (node (node (node (lf 11074117765) (lf 3375473) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 7822257240352062128152) (lf 1400995) (lf 1400995)) (node (lf 1441187619047669808) (lf 1062965521945559082) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7315742795) (lf 7674611236765148987428) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 13086752796) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 113254932676636) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 99740291179273090748661770) (lf 1062952875280138248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 112434676543674628493180980) (lf 1062977062656868400) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10035389073414974177288) (lf 13086851136) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 3288670225) (lf 810740300359565352) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269653364884) (lf 7231862345302922264590) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326217)) (node (node (lf 31337759285257) (lf 810727102059282448) (lf 31337759285257) (lf 31337759285257)) (node (lf 4228276263) (lf 954865381221597242) (lf 4228276263) (lf 4228276263)) (node (lf 106994141370981130044981282) (lf 828753601639153702) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3416479) (lf 11208351879) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 954846692208443416) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681079912863791333380) (lf 7010393326728413020168) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389501029) (lf 1044938478649671716) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017453136398098442) (lf 89620801388574) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055131685) (lf 8456732700) (lf 26941055131685) (lf 26941055131685)) (node (lf 43435743043599) (lf 7674485122781442850828) (lf 43435743043599) (lf 43435743043599)) (node (lf 2023669) (lf 7674728341350577111096) (lf 2023669) (lf 2023669))) (node (node (lf 936828446616682632) (lf 116561319788628) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8929061900174174208146) (lf 954855488435683368) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023575) (lf 8781532962685419290638) (lf 2023575) (lf 2023575)) (lf 3408153)) (node (node (lf 828746454143238280) (lf 900799098767605776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 31339638497305) (lf 109959619084352) (lf 31339638497305) (lf 31339638497305)) (node (lf 7315726437) (lf 101165807632432) (lf 7315726437) (lf 7315726437)) (lf 3293509)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 1279072873654468620) (lf 6641539518842936737816) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 105015911276715) (lf 116556689277012) (lf 105015911276715) (lf 105015911276715)) (node (lf 7449944167) (lf 104466222415934) (lf 7449944167) (lf 7449944167))) (node (node (lf 92918464454791) (lf 89619862355984) (lf 92918464454791) (lf 92918464454791)) (node (lf 31338833174537) (lf 927833887449874460) (lf 31338833174537) (lf 31338833174537)) (node (lf 8486430125394151096454) (lf 6125057697579801018376) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449976937) (lf 9003083055948826001446) (lf 7449976937) (lf 7449976937))) (node (node (lf 9731956875) (lf 107213926957100) (lf 9731956875) (lf 9731956875)) (node (lf 130304812884109) (lf 837756396404949022) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388905489) (lf 8781388846397831544844) (lf 44535388905489) (lf 44535388905489)) (node (lf 68727732084845) (lf 1099005865044639848) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 46731190509573) (lf 79169132396560) (lf 46731190509573) (lf 46731190509573)) (node (lf 103915996995733) (lf 927836086473424940) (lf 103915996995733) (lf 103915996995733)) (node (lf 2056403) (lf 846774596413046804) (lf 2056403) (lf 2056403)) (lf 3260709))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 855771350710796430) (lf 774702703892070424) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956091) (lf 950352990869733412) (lf 69823350956091) (lf 69823350956091)) (node (lf 1908841) (lf 1062977066146562152) (lf 1908841) (lf 1908841))) (node (node (lf 7379454317793297612932) (lf 89620399243288) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447402149) (lf 98961147199516) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 882780298319101960) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662515) (lf 114361826410544) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 107214866481210) (lf 1187857) (lf 1187857)) (node (lf 16040583311) (lf 954849990743326750) (lf 16040583311) (lf 16040583311)) (node (lf 64327403610181) (lf 1062952875548573708) (lf 64327403610181) (lf 64327403610181)) (lf 3227907)) (node (node (lf 1237015) (lf 756683906530738192) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759972) (lf 98964502741044) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 778271) (lf 90170691289124) (lf 778271) (lf 778271)) (lf 3211569))) (node (node (node (lf 13221798021) (lf 3506545) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 83567984508952) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 175926222979120) (lf 127557509644336) (lf 175926222979120) (lf 175926222979120)) (node (lf 16040960235) (lf 936838887815643172) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624500363) (lf 13086851100) (lf 13624500363) (lf 13624500363)) (node (lf 10994736881380184383522) (lf 109956263641116) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 44535388921869) (lf 8560145008904202862600) (lf 44535388921869) (lf 44535388921869)) (node (lf 134706483601589) (lf 8560118010396182773810) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 79724190736521) (lf 116561319460928) (lf 79724190736521) (lf 79724190736521)) (node (lf 3959857203) (lf 900812289283194920) (lf 3959857203) (lf 3959857203)) (node (lf 729111) (lf 7231871352502177021966) (lf 729111) (lf 729111)) (lf 3293453)) (node (node (lf 84628054252196339615170568) (lf 7822257235954015617040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11437512784544570687510) (lf 900822188511789114) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1876163) (lf 1062940782262845478) (lf 1876163) (lf 1876163)) (lf 3522875))) (node (node (node (lf 7305658333200028598407) (lf 3539325) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 774706000279355420) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853765) (lf 720654014831771656) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315497005) (lf 7674728330355460833316) (lf 7315497005) (lf 7315497005))) (node (node (lf 95117487743109) (lf 954870333990141982) (lf 95117487743109) (lf 95117487743109)) (node (lf 59926403964965) (lf 756691603917439006) (lf 59926403964965) (lf 59926403964965)) (node (lf 100949364644900102929465358) (lf 738678309214519308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2007273) (lf 8707908139066776682552) (lf 2007273) (lf 2007273))) (node (node (lf 1204243) (lf 684626310076760080) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 810742496027377708) (lf 31339638579221) (lf 31339638579221)) (node (lf 5973286937) (lf 738678309751390228) (lf 5973286937) (lf 5973286937)) (lf 3522841)) (node (node (lf 2080612379) (lf 927820696397660176) (lf 2080612379) (lf 2080612379)) (node (lf 12416622761) (lf 8456339520) (lf 12416622761) (lf 12416622761)) (node (lf 7852630117) (lf 114359947362352) (lf 7852630117) (lf 7852630117)) (lf 3424585)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 10551960965571011592206) (lf 711652312329994264) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227824150619963546) (lf 950373879711924232) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7449927751) (lf 129754989854828) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 79173293465616) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 810742494416699420) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729796874309) (lf 7231862342004387381256) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944113) (lf 936852087995236394) (lf 7449944113) (lf 7449944113))) (node (node (lf 113809185431687) (lf 94568939356204) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062952877763674252) (lf 86866519392286) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 114912858284177) (lf 8707628891700623392780) (lf 114912858284177) (lf 114912858284177)) (node (lf 1711436586065690716) (lf 7674728344649111994430) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 117108257235091) (lf 79173158928400) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702322573461) (lf 927836089694666796) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056347) (lf 8560117993903508357140) (lf 2056347) (lf 2056347)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3228003) (lf 2483200005) (lf 2483200005)) (node (lf 10805780625) (lf 7379508360984463310872) (lf 10805780625) (lf 10805780625)) (node (lf 4228341791) (lf 116009885630506) (lf 4228341791) (lf 4228341791)) (node (lf 15638257865) (lf 1099009161700474990) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 92369915805724) (lf 1812045835) (lf 1812045835)) (node (lf 101716168319113) (lf 102258876825628) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249747652) (lf 7674647250169005228040) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 2007157) (lf 134153036005424) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 107214866972730) (lf 26939175854089) (lf 26939175854089)) (node (lf 130854635782286) (lf 774711499179786280) (lf 130854635782286) (lf 130854635782286)) (node (lf 102762974726248130400632900) (lf 8707800028486463782924) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163)) (node (node (lf 10268893331) (lf 6862963493724590800912) (lf 10268893331) (lf 10268893331)) (node (lf 9002857885867424645268) (lf 98964368621620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14765654176) (lf 882795697656070180) (lf 14765654176) (lf 14765654176)) (lf 3195187))) (node (node (node (lf 2617319431) (lf 3309941) (lf 2617319431) (lf 2617319431)) (node (lf 99517413531813) (lf 83571339952152) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 129756533588076) (lf 614467) (lf 614467)) (node (lf 16846282987) (lf 846774597486788644) (lf 16846282987) (lf 16846282987))) (node (node (lf 15944059559941) (lf 8321785884) (lf 15944059559941) (lf 15944059559941)) (node (lf 11611234443) (lf 116553870311452) (lf 11611234443) (lf 11611234443)) (node (lf 59928551661581) (lf 8781587002582412951560) (lf 59928551661581) (lf 59928551661581)) (node (lf 134705544077493) (lf 1044938479589195826) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 114908697059465) (lf 13087260736) (lf 114908697059465) (lf 114908697059465)) (node (lf 92487031319405306755432466) (lf 92367432974376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 581655) (lf 1044913185855242254) (lf 581655) (lf 581655)) (lf 3408145)) (node (node (lf 101715094462613) (lf 79169937997840) (lf 101715094462613) (lf 101715094462613)) (node (lf 4362543157) (lf 927843786276061242) (lf 4362543157) (lf 4362543157)) (node (lf 1892547) (lf 828755800662409258) (lf 1892547) (lf 1892547)) (lf 3440961))) (node (node (node (lf 40133852209159) (lf 3441023) (lf 40133852209159) (lf 40133852209159)) (node (lf 10847144904496058220550) (lf 900806791724777500) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412670170696942895236) (lf 846754804398145544) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906717868) (lf 9002947946860493013028) (lf 15906717868) (lf 15906717868))) (node (node (lf 94567664820362) (lf 89620801896478) (lf 94567664820362) (lf 94567664820362)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 1071971074416656582) (lf 103364831576076) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 135256306679992) (lf 1062953978281427006) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 10403094675) (lf 6641512492847125954576) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 837764097147093036) (lf 64324987412501) (lf 64324987412501)) (node (lf 1007711) (lf 828750302298963988) (lf 1007711) (lf 1007711)) (lf 3473693)) (node (node (lf 2080595987) (lf 711652306021744664) (lf 2080595987) (lf 2080595987)) (node (lf 1531963) (lf 116556554731584) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 134151156957232) (lf 7852564517) (lf 7852564517)) (lf 3244363))))) (node (node (node (node (node (lf 155655) (lf 3457357) (lf 155655) (lf 155655)) (node (lf 12550660251) (lf 83567178907672) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559987) (lf 109959619510344) (lf 105016045559987) (lf 105016045559987)) (node (lf 15638241445) (lf 1098976176351641650) (lf 15638241445) (lf 15638241445))) (node (node (lf 40134926082057) (lf 734170311808974864) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663461) (lf 86869874556956) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899528711) (lf 747685508200841224) (lf 4899528711) (lf 4899528711)) (node (lf 8523735143) (lf 1062940778772693030) (lf 8523735143) (lf 8523735143))) (node (node (lf 43431850270731) (lf 107213658619944) (lf 43431850270731) (lf 43431850270731)) (node (lf 95119232770189) (lf 774706005648179230) (lf 95119232770189) (lf 95119232770189)) (node (lf 1712209) (lf 6272631652368769122316) (lf 1712209) (lf 1712209)) (node (lf 8389615675) (lf 1098986073835339844) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 684626316519211024) (lf 1220629) (lf 1220629)) (node (lf 11363716797751741530132) (lf 94566322012204) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 614427) (lf 1098966279941685268) (lf 614427) (lf 614427)) (lf 3440927))) (node (node (node (lf 1597579) (lf 3408215) (lf 1597579) (lf 1597579)) (node (lf 88521357615247) (lf 7379454317788934766616) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916332548268) (lf 116009618112550) (lf 103916332548268) (lf 103916332548268)) (node (lf 15638257863) (lf 936856485370658884) (lf 15638257863) (lf 15638257863))) (node (node (lf 92919001391241) (lf 107212584779800) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 927836086473162780) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527527676485877828) (lf 846767998537875464) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7047094321) (lf 103366441500720) (lf 7047094321) (lf 7047094321))) (node (node (lf 113810124955787) (lf 107214463828020) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419495) (lf 900806795214782494) (lf 16040419495) (lf 16040419495)) (node (lf 696403) (lf 1044912086343614476) (lf 696403) (lf 696403)) (node (lf 14093884496544365527102) (lf 9002947964452679057476) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 117110136283269) (lf 6862900443329807499280) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025317) (lf 837768495059386420) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241820701) (lf 936852086518841364) (lf 6241820701) (lf 6241820701)) (lf 3162411))) (node (node (node (lf 11074084997) (lf 3309929) (lf 11074084997) (lf 11074084997)) (node (lf 417827) (lf 837753097870065688) (lf 417827) (lf 417827)) (node (lf 12819316894) (lf 950367284923760682) (lf 12819316894) (lf 12819316894)) (node (lf 1049465172316979368) (lf 8560036937906308562980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5033517067) (lf 102265520603164) (lf 5033517067) (lf 5033517067)) (node (lf 1044936279962468516) (lf 102263037575196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1663051) (lf 882808890184990728) (lf 1663051) (lf 1663051)) (node (lf 68727329169461) (lf 1062963868517138480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 44533509398541) (lf 5100797987) (lf 44533509398541) (lf 44533509398541)) (node (lf 3288702993) (lf 810740297004122152) (lf 3288702993) (lf 3288702993)) (node (lf 134704470204565) (lf 936836692953399310) (lf 134704470204565) (lf 134704470204565)) (lf 3211529)) (node (node (lf 711652314142883974) (lf 774698309066784784) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228325415) (lf 900822184887844922) (lf 4228325415) (lf 4228325415)) (node (lf 843843) (lf 1098968479770247204) (lf 843843) (lf 843843)) (lf 3506487))) (node (node (node (lf 11208302727) (lf 3219847) (lf 11208302727) (lf 11208302727)) (node (lf 125905424130181) (lf 83571340050456) (lf 125905424130181) (lf 125905424130181)) (node (lf 46734412161093) (lf 720652915320127496) (lf 46734412161093) (lf 46734412161093)) (node (lf 1941613) (lf 9002839860469435924516) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 13087260700) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15772115115) (lf 113258154016796) (lf 15772115115) (lf 15772115115)) (node (lf 100344827939107644646129676) (lf 639588116121894924) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1040503) (lf 1044938479991849016) (lf 1040503) (lf 1040503))) (node (node (lf 114909770817673) (lf 113262784905294) (lf 114909770817673) (lf 114909770817673)) (node (lf 837768498751226002) (lf 92367433072680) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1728663) (lf 1062952875682791438) (lf 1728663) (lf 1728663)) (lf 3293461)) (node (node (lf 101715094446217) (lf 900799095412162576) (lf 101715094446217) (lf 101715094446217)) (node (lf 3825541145) (lf 927851479636181056) (lf 3825541145) (lf 3825541145)) (node (lf 1990851) (lf 1071950180540858410) (lf 1990851) (lf 1990851)) (lf 3195205)))) (node (node (node (node (lf 548883) (lf 3408207) (lf 548883) (lf 548883)) (node (lf 1279038238836817932) (lf 83571339657240) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 103916399648939) (lf 116556688949324) (lf 103916399648939) (lf 103916399648939)) (node (lf 16443547845) (lf 1044936279357980728) (lf 16443547845) (lf 16443547845))) (node (node (lf 79791760605869320014209030) (lf 878304191582781456) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061863) (lf 92363272028188) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503794375) (lf 936836692550746120) (lf 15503794375) (lf 15503794375)) (node (lf 16040943823) (lf 1062952877293404198) (lf 16040943823) (lf 16040943823))) (node (node (lf 43432789794823) (lf 107213659013160) (lf 43432789794823) (lf 43432789794823)) (node (lf 103915460010125) (lf 7822230222052832739358) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 7674584201973245181964) (lf 5436465225) (lf 5436465225)) (node (lf 16846315707) (lf 1098992670905106512) (lf 16846315707) (lf 16846315707))) (node (node (lf 46731190542357) (lf 774698303697944592) (lf 46731190542357) (lf 46731190542357)) (node (lf 101716973740181) (lf 7822320301741961707564) (lf 101716973740181) (lf 101716973740181)) (node (lf 2056413) (lf 9002749779680795328532) (lf 2056413) (lf 2056413)) (lf 3178789))) (node (node (node (lf 872488965) (lf 3359067) (lf 872488965) (lf 872488965)) (node (lf 855771900802187414) (lf 756688308737998872) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 1564735) (lf 12617777235) (lf 1564735) (lf 1564735)) (node (lf 16577781927) (lf 1044949473497514064) (lf 16577781927) (lf 16577781927))) (node (node (lf 6198790635083801870468) (lf 89620399226904) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 89462576903014139050622984) (lf 837768490630152220) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 128106595147973) (lf 828737101985349640) (lf 128106595147973) (lf 128106595147973)) (node (lf 1657384043480219696) (lf 1062950674377408560) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13892706439) (lf 102258876825635) (lf 13892706439) (lf 13892706439)) (node (lf 12819161231) (lf 86869874933790) (lf 12819161231) (lf 12819161231)) (node (lf 1990867) (lf 882808890453426188) (lf 1990867) (lf 1990867)) (node (lf 3187075) (lf 8781713142954398154832) (lf 3187075) (lf 3187075))) (node (node (lf 7822230218758660702340) (lf 711647914417700880) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702859460757) (lf 927840484519837748) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810645) (lf 8781587009179482718228) (lf 1810645) (lf 1810645)) (lf 3326251))) (node (node (node (lf 13221601413) (lf 3408241) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 837753101896597528) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 1071972721200316458) (lf 175926223028280) (lf 175926223028280)) (node (lf 7315742763) (lf 8707628904894762926116) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 5100560412) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 116553870213148) (lf 1400875) (lf 1400875)) (node (lf 15772278987) (lf 1098981672299167752) (lf 15772278987) (lf 15772278987)) (node (lf 13724936101521842143284) (lf 1071984262045827120) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10035389090457605750796) (lf 113260637044800) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 837761893963087912) (lf 4362477585) (lf 4362477585)) (node (lf 1098995421161226388) (lf 7674584203072756809742) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3178765)) (node (node (lf 10330428896601853558792) (lf 810727106085814288) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3422871575) (lf 102262903406650) (lf 3422871575) (lf 3422871575)) (node (lf 1892581) (lf 103365234393126) (lf 1892581) (lf 1892581)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3441021) (lf 13355835527) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 954846692342661144) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115941660810297348) (lf 7231754255613330292744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693645) (lf 1062952877159186468) (lf 7315693645) (lf 7315693645))) (node (node (lf 81000834017453136196747268) (lf 107212987531294) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 26941055131661) (lf 6346436652957855711262) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028197523471) (lf 8707502790911056789516) (lf 61028197523471) (lf 61028197523471)) (node (lf 2023657) (lf 8707746009480191049784) (lf 2023657) (lf 2023657))) (node (node (lf 936836693155233932) (lf 116561319805012) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1089973376418857106) (lf 92367433465896) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 135254024700054) (lf 8781587005880947834894) (lf 135254024700054) (lf 135254024700054)) (lf 3424537)) (node (node (lf 828750302635278472) (lf 927820693310636048) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35737953443865) (lf 113254932774976) (lf 35737953443865) (lf 35737953443865)) (node (lf 7852597349) (lf 12617777200) (lf 7852597349) (lf 7852597349)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 10478164980977407000588) (lf 6862900447727854010392) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7010609527555859234970) (lf 116009886015530) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7986815079) (lf 107764757299268) (lf 7986815079) (lf 7986815079))) (node (node (lf 110510650499207) (lf 107212048400400) (lf 110510650499207) (lf 110510650499207)) (node (lf 57728185999399) (lf 954855485616750620) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 738665108900970504) (lf 1646665) (lf 1646665)) (node (lf 7449976913) (lf 103365501911082) (lf 7449976913) (lf 7449976913))) (node (node (lf 113809185431691) (lf 900814494413422636) (lf 113809185431691) (lf 113809185431691)) (node (lf 846771849111306380) (lf 837756400431480862) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436448785) (lf 846767998806310924) (lf 5436448785) (lf 5436448785)) (node (lf 14020088513050675347548) (lf 1071986466303623276) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 46732801187861) (lf 900799095143366672) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460787) (lf 94566322110508) (lf 134702859460787) (lf 134702859460787)) (node (lf 1728667) (lf 9002812830075578630164) (lf 1728667) (lf 1728667)) (lf 3309861))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 88521357598865) (lf 774702707113295896) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592287) (lf 950373881590972452) (lf 4362592287) (lf 4362592287)) (node (lf 7047274569) (lf 1071984265401319528) (lf 7047274569) (lf 7047274569))) (node (node (lf 7379454317793767399558) (lf 83571339976728) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 101716168335497) (lf 927840484519739420) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912455598217) (lf 936823494652854280) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577880243) (lf 127555966140464) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 927848738104918074) (lf 9346855575561) (lf 9346855575561)) (node (lf 104465014505614) (lf 954849990877544478) (lf 104465014505614) (lf 104465014505614)) (node (lf 64327403610133) (lf 1071960074803331084) (lf 64327403610133) (lf 64327403610133)) (lf 3252619)) (node (node (lf 2080579607) (lf 756683910557270032) (lf 2080579607) (lf 2080579607)) (node (lf 9002857885867424759956) (lf 900818889842688052) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810641) (lf 801730904363253796) (lf 1810641) (lf 1810641)) (lf 3244337))) (node (node (node (lf 7231862348606289805445) (lf 3539313) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 88255274378863047984037892) (lf 927825091357048856) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 1044936275599810616) (lf 1597507) (lf 1597507)) (node (lf 16846266603) (lf 1044925280483147812) (lf 16846266603) (lf 16846266603))) (node (node (lf 7453250302387237781643) (lf 113262784528412) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736873683535806474) (lf 109959484866588) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 42336231399437) (lf 7674728314962298044424) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443547861) (lf 9002839868166017318962) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520417992845) (lf 10939760704) (lf 88520417992845) (lf 88520417992845)) (node (lf 7717953587) (lf 92364077531176) (lf 7717953587) (lf 7717953587)) (node (lf 680007) (lf 103363622862862) (lf 680007) (lf 680007)) (lf 3326221)) (node (node (lf 10330573028832560988168) (lf 837748703850086416) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 11437512784544570589206) (lf 102262903504954) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1876131) (lf 1071947981517602854) (lf 1876131) (lf 1876131)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3359103) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 810734797835190300) (lf 1368103) (lf 1368103)) (node (lf 1026937276696404162) (lf 6051171642093026263048) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 68726792233005) (lf 8781532974780047196196) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 774698310208405636) (lf 89620801880094) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964941) (lf 7822176178857304195102) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 765699906978791436) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2007225) (lf 9003056044246666379320) (lf 2007225) (lf 2007225))) (node (node (lf 3422724115) (lf 5829855753602429288464) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864371) (lf 810742499248603180) (lf 64325255864371) (lf 64325255864371)) (node (lf 761931) (lf 765699907515662356) (lf 761931) (lf 761931)) (lf 3375389)) (node (node (lf 1946378259) (lf 954842294161932304) (lf 1946378259) (lf 1946378259)) (node (lf 12416622745) (lf 954876376337989696) (lf 12416622745) (lf 12416622745)) (node (lf 7315693637) (lf 127554087092272) (lf 7315693637) (lf 7315693637)) (lf 3457353)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 10551960982613777399830) (lf 711652312464211992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224218816401005428890) (lf 1044951121154342920) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 7449927719) (lf 130854501482606) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 107212048416784) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 837764092583575580) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535120437257) (lf 7674584199774221926408) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449747505) (lf 1044938479052324906) (lf 7449747505) (lf 7449747505))) (node (node (lf 10671497359) (lf 94563100811308) (lf 10671497359) (lf 10671497359)) (node (lf 8707709974640019669132) (lf 927828389891932190) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027448465) (lf 103363488645132) (lf 14027448465) (lf 14027448465)) (node (lf 14020088513050675347548) (lf 8560172060188781084734) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 117110136283283) (lf 79173293146128) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916265447589) (lf 954857687324721196) (lf 103916265447589) (lf 103916265447589)) (node (lf 1126020867216195738) (lf 8707691946493453205524) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3309923) (lf 4630683653) (lf 4630683653)) (node (lf 88521290481808) (lf 810731500911099928) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341883) (lf 950357389318963242) (lf 8523341883) (lf 8523341883)) (node (lf 15638257833) (lf 747687701318516772) (lf 15638257833) (lf 15638257833))) (node (node (lf 2885787659) (lf 94568939094044) (lf 2885787659) (lf 2885787659)) (node (lf 128105521160357) (lf 102259682131996) (lf 128105521160357) (lf 128105521160357)) (node (lf 936859236700815496) (lf 846777894142672904) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68727329415253) (lf 936853181466918960) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 44531361898505) (lf 102265521160250) (lf 44531361898505) (lf 44531361898505)) (node (lf 130854635749518) (lf 774711499985092648) (lf 130854635749518) (lf 130854635749518)) (node (lf 102762089264516544363790356) (lf 9002947933666353479692) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 10671562903) (lf 774698305040252944) (lf 10671562903) (lf 10671562903)) (node (lf 4228325427) (lf 98964502839348) (lf 4228325427) (lf 4228325427)) (node (lf 843877) (lf 936838893184614436) (lf 843877) (lf 843877)) (lf 3227955))) (node (node (node (lf 2617368583) (lf 3342709) (lf 2617368583) (lf 2617368583)) (node (lf 95119098552453) (lf 900803496679899160) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 129754989428831) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 9002812838871671652388) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 10939760668) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 8322121756) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947140) (lf 9002947931467330224136) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1103514964915290292) (lf 1062952878098710578) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 114909770817679) (lf 13087244364) (lf 114909770817679) (lf 114909770817679)) (node (lf 102816485367955) (lf 7822320299542938452008) (lf 102816485367955) (lf 102816485367955)) (node (lf 974871) (lf 1062927584633159694) (lf 974871) (lf 974871)) (lf 3440913)) (node (node (lf 88520954929289) (lf 927820693310537744) (lf 88520954929289) (lf 88520954929289)) (node (lf 3825639465) (lf 954865383906115642) (lf 3825639465) (lf 3825639465)) (node (lf 1892515) (lf 103365502828586) (lf 1892515) (lf 1892515)) (lf 3473729))) (node (node (node (lf 40133852209157) (lf 3473791) (lf 40133852209157) (lf 40133852209157)) (node (lf 11342766215) (lf 86866519113756) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276495052932) (lf 7010402333927667777544) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307833233580) (lf 828753594659766310) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 94567463469188) (lf 86869874860062) (lf 94567463469188) (lf 94567463469188)) (node (lf 59926403915789) (lf 774706001621647390) (lf 59926403915789) (lf 59926403915789)) (node (lf 936862535504150670) (lf 882793497290637324) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 2056315) (lf 1098982775300456510) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 6862873421732043227152) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 900814488306450476) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 103364831641620) (lf 680011) (lf 680011)) (lf 3490077)) (node (node (lf 2080595979) (lf 756688302966538264) (lf 2080595979) (lf 2080595979)) (node (lf 34638576115755) (lf 116556688949312) (lf 34638576115755) (lf 34638576115755)) (node (lf 6778560549) (lf 828760198708920370) (lf 6778560549) (lf 6778560549)) (lf 3293515))))))
set_option maxRecDepth 524288 in
private def p30437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb40288cad18e2336c6428245017e193c26e853b05ae11c43d388650fc9099e43387b481df184412480ef1f4d016641e805919be03be7da826680b30dc402c82490bda09cc0288c85009a31c4016883d05d6246c66b845905b217ec6648305062232b466d8357017e137416b8f9901dd17b630685ec9efb3e0466c483d80b20dc4124826f0c1a20f202ccfb1197a3edc16c805907fa0dc41248f7c9f6f32dc7dd8fb69f8f0c447c04fc39f6a336a7ddcfb1197a0b6402c83fd06e23f0c66f83831f7632127e1cfb1197a0b6402c83fd06e2092435a83689f630b641aa80589f5733747c4c3351901103e432879a85b309146568faf048e32f4122840f195901661b88cb70492016416c82eb04de09b4306804d19b60bf463842d986e2016412482d90c1a3ed413742d986e2016448d8cd708b2092466d826719be17d41ab883d1f5e32b42f68273005a01340288c71190a02fc26e80ef1f320b622f6ccdb0bda32da7bdcc71061e332248dc24900aa184c139483d99b60dc465b824904de17b63038fb086af336c1b88cb70492192c3278cdd195a3ebc7c6826d19ae0134638832d09ba3dea133ccdb196e1a8c37a8cd880b3016465e826719823f0c664831119b632dc3518cd9056a0f04654426784ce3ebc1338fab057e33641588ca90c36016465e8285195a3ecc1ab87a90e661e7413e8009107a336c2f68840907b3ed4133cfab057e33641588ca90c36016465e8371196e09247e38015002e00b4026805504ce01446388cd7190a11642f88cc9123632b47d68f8906ae1eac26e873719b620f42e686490cfd246e7e58cd718e2336c26e891a9f8f3eac15f8cd9056232a430d8059197a0dc412482750ba217ac30686130c22336c66b8cdf08b21acc6648841195a2cfc0668fc89f8b1cdc3cf4b3f849209d43098cd70c1a336c65b8c7109ba2cfa420cf830c9e1ebc2e6873f10813eae1b88cb704920bac7e28fab19593f1617582b11952016465e837104923f147e682750ba20ba47e38cc89f9b0dc47e282eb056232a402c8cbd196e09240268c7105fa336c6648fcb8cb63f261748fc788120f346694fc585d632dc1248015019a09d4638860d05fa336a7e1c37104920dd41bb8c8519be014430882749f830bc47dccf8719593e0e32782d480b33e0c642824906e2014402c82750ba63cd202ccf83190a05fc028828506e209247d78cad1f723f0466082b1057e32a466c8fb30c363cd43d487ab0bce1ac435a870f0e661cdc66f879d107a17bc13e8c030012016464085cd00561944327820b19ba336c188833508393f067dc8cb719920c442038cdb19a61a8c66c82b5078e32a27dfc6791f7b195c32c859e9f670bac7d98cb69f733e0c642817f06e23ee27ddc17f1f7309241b34f839f0632b42078faf860a3322207c37104923ebc2e885d31992103c1b6802305d13ebe1b8824904ea005400b8f8706da17841744767881e1d9a7c1c371196e09247d78f831f570bbc1788c7119b6013430682749f070dc47d78fab19be0e0c66082bf19b232dc7c183711f56337c2f7824904ea005c016804d00aa0dac6388cd70bc211647c484dd0cfe336a7d7ccb71f5e3ede66082bf19b23e047dac31119913ece7d682d518e2193c1898cda9f5f32dc1c18cc919be0c4466d8faf056a3ec63518cd89f5f0f6c37a82ca9f5b02fc17782d29f57092435a861104ea005c1b54fa987fe3e6e7cd8cbc9f4f09bc1d68cc89f4b0f1c6694fa39efe33227d0cf990e9d3dfe12483931efd3e7e22f80550c2611ea7cec5330a76335c22f80550c2611f23b3c65b05d11cf639e87669f370e4c6644f9990ca1e9a7cbc65b0cf53e563ce88670f793e4e1e08cbc8eab20d43aa47e98ea621843f44f918d6a0db27c7c39f19913e3612480550c2609c25bac8610f2524762fc803d04b5246e5ba891d06ea0de46608c9f04ea09bc65b82bf0562246c66c4f87881e332259fc91d123f3e0c13a491b995218d41498b3f05963e1c5ba891b123a247c00b802d009a01540288c711ef6335c64285f11f1232b41968f8b8d3a33727c4c0bf01de1cbc3d382d306aa0ff41b38cbc81df1d3c3f280ef032e11c27c3c29307ea2cfa7c2c737107a17327c1c60d1f031a8c66d4f7f880e3df61b38369002e174c13a4f7b98e232040b6813913853de62d785bc9eef0c5433ec67d0ba21a02601c24500be09f24f7c75b13d321e43c149e793d2146428989e693d327bc4f3850b13d127be28b85111805279e4f7850f13cd3dd673683851b513dce02e861b04f91fde42987f69ee314842de4f6f8a5615ba7b6c293050e32827b5c4af0add3abe75786a70d4a3bd2757cead0d423aba7b4c65d0d253d9e20f8f658e221c3c2f44f639e8e08d47b0c20500553d7e22f85470c1e11fa32ec65f0cba167a7aec86d10353d6e2d3853f04223d6640e8f5790c61dea7aac4c909c1205626885048e831d0440a4f53888a2f527a8c51b1e9f12342814f4d891a146c27f4f4b8f0621e43b54f498e4a16763c58837110110660fd8400882f10642ce84169e8f070c10182349e8b0d3c28b80e1029d3d0e2da81f51e793d06103822e9e7f0f74218835507a93cf621b8f3b8376087a79cccdd19b61a6465b4f378196033c2cf4f3582fe0daa686c24104ad31be6868039006631ba686cd0d005e3272799c04b01f1) (ReplayFast.packedGroup 6 0x1e9c41c87b5001a3374198833319a608d464080c305ae1d442e5801108620d440848b0a801b194430a800c8e7f07741938b708d6f217c1b341dd996e093c0048c9f0482307439f88650f1e33241c587671ef6095c0168041007a00e466b8c8518e2117c0bf81a9036207742a18f7f0ba61ae435b8f370ade00ac248847a9eff093c79a4f7b8012327c2fe8f7b19bd1d9e1278009193e0bac17c82ed05f631c46568cdb019a1d9a7bdc009193e2bf62f989bb8df2336248fc009193e00b4020803d19ae32142a3817f036111fe3048009193e00b4020803d19ae321422f854708fd1cfe39f885f87163322421ccdd05a3187c32882d0908302ec09c80e68eeb1e9c3cd82d505a6170c002827c8e7f1e9c65b87750e7e002464f884105da3ee2420c3fd0012327c12082d51f711dd60048c9f0f4e1e6c6548cb70482170c13e80050e7e0ff47dc875184820bb4169473f8852332239bccc10e671bec66c472f8d6e15ba16cc073050503be0298f5e80130024664405986663202004c0ef00b2002415a873680b300243ba8cad04920164327865119b6337430682d904ea01341998fca85b300243ba8cad00b2194466e80ef056233046648393197a0efc16c46818e7e217a02cccc901de002415a8cd900b2185466e8cb704921a041998fcb009a247a340c0ef00120ad466c8393197a016430a8cdd05b203bc00482b11f510166664805907261cbc65e405981de00241588cc1196e1ccc66984490d0201645b94733801203bc15a8cd9196e0cc47c5472f81de002415a8cd90eea32b4122868107560eb46428cdf0d6617bc399872f0f4e20e4006c2d7001a1732399c0ef00120ad466c85ef050a016442188590c761b2c24b8f9c884b082c104802a801333243408009084a0e3402c87510e662dca3a8c0ef00120afc39bccd91f8e32da399c4251efe0024212838d0eea1a0402c8cb719a60cdc21b8afd023e0d3c4dd4425997a32a407782850eea32b400482bf19b2186c21287a90e661e741e68cd31806320465b83351f15109665480ef00120afc66c861b0eea32b4340828500b21cdc3a883fd19920e7c2124751848a0b5416985c9000a002c13e8f9506b900266548cc100123e4a39bc775195a3dec7c74009998232a47d280091f450b46122879b0f4e09f400282d6801300247da8f3880131dd4656824500123ecc39b82d11f5d1cde3ba8cad048a0024420427b90ce1d42004c0ef00121dd46548cad050a1ea4399879d18063e22004ccc10eea32a465682450b86171c30f8cdd1f360f0413d83c7197a334c7d787a90f561ccc39b879d0e6a3324187800918e205d40bf80bf002200dc6424faf8eea32b412286811f5d3dee05f8f7a9f3732a430f8cdd01de33047cd804d04c63f2c19a8fa49f37092407782cb0c0e09d47cd8ca89f5f0b5c0618f889f1f1dd4656824510831a0416b864f1f8500261888cdb01de09743ba8ca9195a1a04142824906ce0dac1fe84070d621ad46698cdf0bea002430d8cd9057e3f02004c24504fa002442047bd8e5a00423bacfc919a61dd47c787bd1f3733041e08f9a9f1f3ebc1248f8f0c0e09d40268fcb06523f246694fcb98e21a0402c8cb7190205b409c89ba9f9303bc7c782b519521ef47e0c3c719813e3e3de80ef196e33641658f81864e3e2a59fc3c700be334c7c0827c8f7b3ebc7e086611f1e1ef41fe80ef057e3364340824905d200540668b3e8e631cc40084fc19f8203ba3dec0ef0f7a3f0615f8b7199b23e2c65b47bd8f7a32f41c6868100b20cb47e08f8716e13f066408059196e0c1c16d8c7102da04e44e547bd8f7a3f2407782b119520f346698faf1f813f2607782b11952090c02c83a7074a337c64286b302ee0d727e0c68100b22dc42048cc88f7b03bc14282b119520afc66c861b0f7a1ccc3ce8fbb848609f41e6805f19a60ca4640468181de32dc12482eb0d0217443068cdb05fa0bc46388cad199203341748fc1081232f46698fbb19820ac47d84fbb996e1a043068cdb05e232b42e882eb04920bf463880cd05d23f047dd8cbc9f03187c7c04fbb877e0f046698775864632a2340c2eb196e1dd417586809f6f11642fd853b08e13ec61e68ca89f530efc6604fa7849201441d5827481df32dc12480ef05d63e9c138804d18e20bbc17e8cad1f2e336a7d3c0ef05d632dc306877599b60bf41788c71195a013406680fe81df03bc66447438e861dd27c0c32b19b91cf639e885c9efb1bbc2b74b4188be11fa42dc0730add20f631186468f7f1fac182c84b10b50b661988cd281df03bc66f8cb70492307416c83ab073e32146608305009a0c3c1388f8d0c0e335c66c853b0552153c5a0430585b20e4c65e83ab190a03bc66f805918e200dc1828f8d19ae11642fd853b0e7211c43df84dd19b618347cb47bf98e20c147c68cd701de337c2fd82d90756321429d8059072632f43598cad0f7e1cbc42c86ca8f7f02fc16c8393197a091c1cf8cc1196e1e9c7d682d71f5219441e08cd319ba0cc465447398d6617b63f5873910b61b2a182c2d9075632141c98cbd02ee03bc66f86b3048e0e7c6608059060a0c446568cdb0c9e02fc16b87ab0e6e1efc1ae8fa90782334c65483311e710b6665b82d90c0e18347be435784920134187826c85b303bc66f891b19ae17ec22c824904de09cc182830f0622)) (q (ReplayFast.packedGroup 6 0x16cc380838b0e4a1e4e435886d10f51dd62a081d30ee7206c436876c8ecf087c2af87248ea31504399c81d10c61dec109467f8d7a1c6a318c8370f1518be43687788c2b10dc7a185c9889e11fe3c1839790f21f621c5c7010e350d760fa8f430617084c3c182d990f21dda168c1bf1e81095e020825684cf13447a6425581161e6c4328744820318c4317856e81ef092c31882d88017003465e8009193e090465b847f00160bac17682fb05f232b466d8c710cb603340078c85007a0de40bb82d101ee09643c788650f760d743598c1d19bd03de65b8009193e002c17d8cdb05da32b4175865b0bd619fa007c04b01fd002e23f8cb7001a32f40048c9f0482099c09a8397071632a412a8cd9053e17cc080878f10ca1e9c3dd88390b920d74007800b02ee1d446428cad064e0c9466e8c810c2a04e42e68c710c9603340258cdb19920c2c07b45c9872e32dc0048c9f04aa336414f81010f1e21943d3838b195211fc12085c905aa3e0465645cb85be17a22e0c8370ee5095612a8cd3001a32f437d8fa8872f002464f800d197a0dcc39b8cc084cf0e5c12a8cd3196e099c2248cc1001a32f40048c9f0dee1bec66f8cd906f6170443087328b8311fc65b8009193e1eac34e8cdd064e0ccc65685cb1901099e1338cc1001a32f40048c9f0b822184399873786f61bdc66f45c184ce330465b8009193e1edc2e083508e6732dc0048c9f0f2604042e0c29f0e65099e65b800d197a002464f837305360d44133810088ff32dc12a8cd3001a32f41ff8cad072e0c9c66e8cc91e721a7432d830b19b2180433d439784aa334c0068fb119790e2e12a8cd3001a0f3465e425584aa0b460048c9f196e0a6c14f873684ab003465e8009193e090412a8ca906460cc41978cb7195a337464082ed0b821eac430879302020dec1b98cdf19822bf40068cbd0012327c080837b19be090412b847f1e7109560068cbd0012327c12a8cad05a2336c17a838b06f60dcc66f8cc106aa002464f82f50bf209047c187750f562194430878f0f3e095c000827d0c3626ea168c255195a002464f82d119920e5c1fe8255195a003465e8009193e09041c5877506f20dec4328c8519be1e3c5b8847f04ad0e5e1cb838b06e210a21c5c255195a002464f810107161e3c6408865066a210a1cbc255195a002464f82d185da32da12ac00d197a002464f824d065632dc66e861f1f761e6c432878f04aa0be417d8c711992336c20482e884ab04041b88cc908123ce418584268203002464f824104a609540168041007a17f466b8c851ebe337a006c009193e09040068cc1196e0a6c08087ed0ece0e5c3c788650f361ea4654885f19a60b446568329167e3202168c85f19a61ea465481010fda1d9c1cb878f10ca00346608009193e32dc14d82d107163eaa42fc7a9195200347e047a990be334c08087ed0ece0e5c3c788650f4e002464f824106460cc419787a91959217e08087ed0ece0e5c3c888670f6a1e3c43287a7001a33040048c9f196e0a6c120844906a2247c638813919020ccc1928cdd195a194442f491f923e1d9e65b87671991247e65b8101001a330422487ed0012327c14d83970f22219c3da8351123e32b479a8c8106663ce47bb8cc89e6b04d408087ed072e1e3c43287a70012327c12080c319920b5c3278f3519b5247e080824f064e3ce4174c65b019a0c34174426784ce1e42080cfb9199204046698cb70012327c176800d198211241fe829b0482247c1cb878f0f22219443387a70f6a3eb47c1835118e2336c09a8f35862a03f248fccb70012327c176800d19820a6c120837106fe0e046428cdf123e2dc412b878f10ca1e9c7d68f8305aa31c466d8649062a3076304867e96e3002460e8c9e872f33240068cc10012327c65b829b072e2dc2080c407199103f607e8015020130762ff80ef19ad2dc60048c9f0482095412985fd123e337a42fc0bf05ad0e5e0048c9f04820e5c1ca8cdf190a17f401e82588fdb00346608009193e0dfc1c08c8519be1cbe127872e8f53337464085c18ca21cb21c5c05f0482170413e85bf0b8609541c5872c8b8309043cd879d10ca219c3c787a904aa1704396473f80d615ba397c17f073a3e42396c0c305ad1ade2d7854c8823116426e847087173e643c742d3906a1fb20eec40f0f1d060e22c853b08dd003665b8009193e00341438ca9050a093c14f8cd90c520a0c0388073003e307439786b680b3090417680c305a61eac430879304b5003665b824f0012327c12081dd03060ff442f8cad05da1cb45b8828319920ae41c58f7b0822336439f85e70d620d9435a8cdf1e6a1e3c43287a710721d4400680c300b2337279ac009193e090460e825504ae0e140168041007232140158cd718e23cdc2a181b08e7f002464f82ed049e090479a873f190a337401e833304ae32043c780c310ca1e9c1694b718012327c2ed862d0c52337466c85f30e7d1cb660e807300e21cbc396485f9f0e060a39fc24f0012327c12082ed0ca20b543d588610f26095412b8371007a3cd4642472d849e007c35bc85f06d5172e06187508307093c2e58183003e1ada2e5c24f0bb6217c1b44183996e07741278009193e090414182b919b217cc39f8cad05da33241c5836906ce1ac435a8175030606040bf8cdf190a00f41c282530f1e1e4443288670e5a) (ReplayFast.packedGroup 6 0x3e4213ac24904e909ce124827288ef117c23b447d88be11f235dc52f0d750616298818484e30924138426d849209b2141c24b0505152e295854a89a7118c269447988be11e265ec0cb1e6511ee22f847a892b118424a4c9f8012327a006c00d19790db6127836c86df093c1b7436b849e0daa1b3c24f06cd0da6127836885d309341745075837a07a2838c48d0a3a130a82dcb81170619c426484de815f010c057454d8a7e16bc3c583f7085a15345bf902920b115362d7852b0df61bdc2a6863903ca386a7f7c383070a398243bc1eb03de06747f2453f970e1e2c5c2853f20b628c45c48fef0b7621da7eac4b30add21de38085b30ae60f9c0dc86e71faa1dac43c8877167a1c8c57f86830d1640d45c1505b970e41c47f7485f8d8e217a7f7c53f170e2e0433e90590ce23dc4290858d20b638c23c1c78310f23fba82cd0590f1521ae38085b30a4e16b438b886b20ea21b42a0887b0aa61c8a83ac7010b5a210a839c6830d162e0c82bc48d0a3613f480bc58d0b79206e2d68f948a7f2e145bf85710a4e2e1c2d6878b20e628c40c780870c72415c80b886d103614fc2338b80a02f1fcc3b681d10aba06dc2558aff0a32405a839cb8720ae41c611c8aff03ea41c23a8c6c70ea141c611c8aff20df28845c45057970a1e2c5bf8b870c7224545c0867108ce19f471a90571c5541b657f906b83ea2882834c873101320dc404485f8a4e16b442f5067904221ca832c4831eaa12a43d3c7a71009418e3038646a0c31c042d6871a90bf1c6c0cb885ea0bf1ea42535059937e0d3482c505d82260464015505ba032142c5c15059937e2e1c5c0867d01fa19c40708d28a0af181423b47518b5a1d4282acf93039d414e2da81b7043d41462d3818f1f2909be124826ea09f061c7d5504d872e11327c3c87706963e1a3fac8630fe9412e2259049a016075a3bcc86d030e1de47ca5047a05e112a3c0c7e30f0141160fa8f3aa08721e42d988770e49410643c8877207f1c342d9843f0dce1c9281ec70d087e335a81dc0e11a0140e606c84e4a06f07643f8503582623d3a819c5270a7d401e08f82328edf401c3b75031831e1dd27d8c4371f623eea817c62f0fb51d7e3fa88630ebd3f1e2d38fc6a05b120c255502b83b21d6a7f8c5ab1fe140a611e8f70a04f0d2c2295025832e084a3a8c1970ea11cee00888350e75408e1f18452a04306dc0e94f3b8b6a110c79d501f830e0364108501d815205cc0b880c901fe013c02584bf0ad607a280dc62f0eb9401e4319006a033048c7a64821906e2082406cfcf0ebd076643c880c839f07642aa81cea02f08ec4df501584723ee2809ccad109940461a58454a01f16242bc8212a01b074c805cfcf0fb94026070850d029d21464298850a00f1f7422a500587c6113a3e1c7c310f23eea801c5731fa940060df8237045a07bc0f5811303363f927ffc7e108a53f1e0c782128b9316d42e4491f8a563f1a23fc433036e113c23f891e9ffb26ec3ed4ffb8b5a06345778f8f03a53fe62208f498b663d227abc76f1eae084260ec5b318393fde0c381d09feb3fcc1db86d50dba17a27f9c1a7033e00aa7f8c0e104213fbe3bb82149fdb1dfc41b88729e933d2410f4feb872e11427f4c18704253f9e05481ee9fcb0274049802a8f9f21b43e74fe38a4e119c29e4fe190f21f0a412c879104a15827efc58918e11f863f187e09fbb21fc409c85310253f6e2c382149fb3020c0eb4fd7869e11527eac18f03a528862da844314413f360708d029f9310c42274fc7834a15327e1c38303a12d16297859e96873cdc0154b3d8e0231c2577c18d04251d9e04181d084df181c13742d983ea1c04220821305b21d9a544c21305b221da510c7011f9a3cea3c5cb45167a2bbc3c5823914420f947e3478b968a2cf43c58a88967721e443b8c8095df2cf45448fc9168a10e45a18a2107ca3f0c7058b3b088a18545774b43967a2a245a28fd50f172bbc7a1878b106e2204638870116853f5659e8a891f922d140df81eb030e2d0c38085ad190221dc43c87771f2a3ee459d46b78a561ada3c6c7e30f193f4e7048e21070236ea7e8c3d50f8b218c3e24fcf90c61dba375c6eb0dd217a27e6c59d18e13f2e436886b0e393f2659e83db168a3f1e5a1870116e13f0e3868b709f8315843b58879104917262e4821e96e310e45b88c80872f0e5c43b4fbb8fb211327dcc44505a13ed602581a91f67008c07f454f8a56153a7d8c8790f063d0a7d7c4810add3eae295854c9f5310c42284fa58206085406c81689f4719c439045498a5615227cec17f06cd3e6e0dc81d29f2b07ec1094f9384263e3e317876c861707d40db830b043d3d2e7a581d2817306dc48f40b7816e004c05c4f8b869e11427c4c7831f0f21e47c1c7d908a13e0636986d90bd13dee0c787518a4e1d427afce09089237ba79cc7070e353cd61f083d48ecf16cc3c188770ecd33762d68b3e99b70814089822c99af0d5420c47758ae6149c3ba47c98fc61f22656c87910ed32a643c887718e132163808c818b661b9c21c872498e316cc37384430e4930763928b7190ee21e43ec844e967f1b9c21c879a95fb123426149bb90da21aa48fc5b50866080410f485f90de1e7c2a04843904220dc439871a903b19f43f6c0e10ce2340a3ddc4ad0f53206c3d3c86d0fe51e7e431881c8f37))) (q (q (ReplayFast.packedGroup 6 0x35fc6dd837f0a9a3822489c53f10d716bc321c6db1f5516d60dd8ff88a7f2e045c28f6d0fe62e1c2da8aff037e2a8429f886b030e244c5b986430ae22dfc056854d03dd244e29f87f3037e2e142d183f3122607bc66d820500ee02b44df822d16fe038428a81270ae2119c8328b8290d72a8429f8b81170a1fcc0f481eb015a028c1f98b7f08f22dcc2168467032e36922dacb8717022e147b68915030e2a842da8b730d8e190c2b88b7f171241cc338886a8c871b1c2d185410f3e21bc7d145b5970a2e1c48a8aa10a7e1fcc0d085b51706190c5bf847917022e1c7b684670ce219f471546438a3602b424684bf0c86130a2dacaa103ea2e0426485a30a4e16d45c44915970a3db448a8b73154210b40cb8d7e8a7b14f440f84e8923b202444049159eda2e045c287f3154214fc1f981f1014e02b405189bf01fa2dfc23c80e108ce33fa2dac5b50e02247459e49138fe6244c48a819b03422a84015853f01320fcc0f750fb840a049411650f983762cf4373880110f943de3bb89e903b2433e867821ca1eb402434c84e49edb1fcc11c8f6c8a9b1fcc1fc854c8fab10043ea8874a1e7181416650f1891a13f27d7cfaf094d422631789bb211143be2c284e4a1db13243eb46bb8dd21aea875c04f08f143a62b681eaa1cf120c836411d823a00aa872c23502570494095802aa1c719343eb50e187f2437e05381f0a1bb13dc09e86aca1b715ac0f650d98dce422a429c68b10a5435e32085e89e4b119c79250d58c262d026dfce2f1ba20a346df50d38ada07ba868c1bf03dd433e2ae84f2a19b32b40ec87010d161c8c2ad84f6a143019c163481d8c5e08423f9cb870fe626fc55090a1170203f440e50cb902621fc39447bb88ce168c3dd9032a1931a0c39150c78882414a862c04f08f5430e2d981b90dce1ffc4408722a18313c47ee8722a17f1d0c43a40fb819203ea36bc6d708e6152285ec4e52177201c3be509da13a400a85cc6450c8211ea85bc063016142862dd90a0a16b02c400f81a8a16721f40dc8800a163204c3c450af8e021c8a856c5ab0c5e201410890ab8b0e1382321c643168142a62c28722a14f162439250a585ca10727efc9e9195a3cee7ef8f3aa1431fcc85050a3840e08d2850c9bf1702145c5508b87137e2e0407e867d01c219c469e509f804606a284ec74311051ea63d4853ca12b110c84a8c70a09f1af4827509b83720f840eb5099890613ca414c8291089425e0248478909715ac27f47f39702212c3f985130a162dfc82f8b82a12b220431882229edb2bfc7b68aa0a127048c2805091824605c2847c1b703ea087282fc0ab0c8a41c282cc4672066137c40fc807103d28c62d1846720be40ca48ec58b11011d063a088548f4f129c3d384de9097212c28f8b8317021484518891d03722e1c33885a916fe120c2ba84c9211e2e240e8868b20b21daa847c48309922e2434584f1101e0764402884d09be128c354491d94622a840c78b850b5e2472846c1c30055422e3808724a113403c38d5087823e05a282dc6710d552186322905b0981212e4258861170d421631a86fc8c1f183c23d50838b0e13ca840c4671dd941fe37b8faaa0fb1cec416507b8c0a11ea83cc69509e141de2d68f38a0df01543098274a0db1324278505b8ad21bf282cc1d909e13eb62a48fab034e11ea7bdc4df0b0a1c727b9c05308f5218e43180ea923b061c0c6891d1f553db60fa906f170d3d6e34584f095df191426248678c0a11da431c0110ea51cc6018818901161cc43a347f395424164431884b1462219c5bf85750f16021c5508b870b5a14fc31c87f308ca2e0433e86711c6a16bc37a85488fe7141c25687f3100a147c82d491d8db62dca43cc0450092152a436c0690add219e29088639096218c55048658de215ba431cf790a7d21865c0867d0ce238c2429c6e70e45212e5508b87047641b45c448498a1619c426f84f1107f076440142d98b5a0b62185c5b5061520ee2d38f7a8e730ddc39c48398a4e3d6a41bc5ad15dd095e2ff82568e5b090c39644118bee104241ac2911ed920ce14c8f72906309147d6482b848224723f1c23914f508862da822084fb090c13e42d7848a0b5a16ac24505a911b622c846c88df1164237447188b211c212dc24104b513ce2d884f28a83149c2a0453d8a4e14f2392c5b30e4908762da821c844716d411147278b661c9a391c5b30e451cae2d9872a89f316c427c44f78b6213da278c5b109e113d62d884f484b3090412c42538482094a3eac7e30fa9162e41b858a8fff20dc3ff477f906e1dfa3fcc8370ff1004643080109053219c415473190ce1cc23f3c8670fcd1e464338790900f214c40347b190a61ec23b0c8530ec1200643188008f4b218c3d247c190c61f02413c86d104d201643688048faf21e4414417990f205e23e6c8790f991cd63eb8734905f1f5c42447ef8fae1fba266c83509991d2e41a874a8f97212c3e5476590961d922e6c8650b991ef643287bc8eb321943ac45cd90721732416c83f0b9920ae41d85cc8b1720cc2c54829905e162a413c8310b1515864168560900320a42b047ff905615823fec8270ac113363ff84cc8ec71ff42664735900213320bcc76302f1004639a80109ff31c341008ff8843f16d410f47298b661ca279ec5b51e793e761278f9c9f6f00fc7db4f91849e) (ReplayFast.packedGroup 6 0x146c2de51338d16142c35551258a3e16f288ac5a322293bc62ef824b049a179434983389d5f3abc778511b8b5244ca79dc1b91e7542562b8911a995f06ec84a47bb8ae21eea518c57114611cd61518cae87a70e0c1e9452985da44920bcc52902f1133622e84cc84af117439a42418482095a208c03b082145be345916f0e4d1f4e20087d30f9e18c443d91e6a3e33e2411051638a0614042499162a3df21443574849899216a442451ed8ea2162442f51eb840e08b28f4c237037e07bc66d8fe4a3bf029c32348438d8e210a795c87b13761c5a48ec50b12393ca62d785489b43118c230851f024613fa6c7cf291d8a1a647954cab9b1236841b98d8e906b32948ef88351c8e0a7465551e784024796220872523c7157c10f51e18a2a14f28efcca51972395c1458e84a3bb097416651db832e169c1ae51d99af60dec6ba51d7822e134427f5059890616ac2ba8467031e40cc518881903b2416282dc51720b547562d7854aa3a7037c0708b02a1af108c16d826b062d20ee31f90d68e4315cc41d47198e3215e439051d18f1a220c39351a7827a469a8e7c04f239b182c5a051cb812a2e021ecc6e707b1472633285e89067090c41951c7872e1ca28e2c65506753b5e0268ed684e3181c0268270a3870a7c17c878aa3830eb437e51bf8c0e0b048dec04704e146c615d91b0a3771d2c3cb51b989ba2e2a8ced19d066d18b63168282a36f12ec059425b807202ec895825aa36b18a414151b380ce018c19d51a19642119c58d519fa342467c59251b18c5246be0338282a35b193c16b51ab80b6022a8d4c137234f016c04445b58dce16d28d2c24f04fe45f42f3802aa3470a04163512ba256039a8d0c443087e2c528cac05d2329467e21e8bd0a33b18b4349519b826a03e28ccc05f04f9465e32a8692a32b187c13e482f80be186c13e47a3905e1e8a1ecc1bb08861f1c1ec43d386fe39c21e8c3d30abe0f42657c29f054a32ba8c9c3b50a8e0eca074c03b08da1fa40745191807234328c7c4b71f3d46363f7874ca2eb010c0aa9174a317195433c518989721814024847c829b14340a6453d8ae214f2068c17d01a200aa8c3c68b1eb61b9c86551859a3e394c17f8eb8a307012430284b908f53bc67798eab0d463bc233dc65b0c1a0c2433d4d979c7637ec3518e36994b329414f829305563252652cd97054a0a346524d979b2e325a8c0c01701f13a7e74f8e6d05da3ada8bfc3bd22fb05fc1b7517b851a0a4c7294ed78c1a09c272fc0e102a5396e3b6862f041d365e14c8e3e9b27008c0d84d899b26365c72f83831b11365e1c0837f1b2d364e76b8d93070a396a10cc04b0361083e107857b043145e6029802aa2ef013c8bac0c901f145ce02880550a95207640e8784a2e31e1407085ab103945be2c284f0923b132434584e5123a1c8a8b6c5af22d315248b48faaa2d73eac2a4817f22d3014c0d451678b1e164420e516585b60c625c4c443171241127a3cf47038a08d47b1859b092613fa0e2c56b038a13fc8b1c4d10055458628185010ad6457e2cd8234a2bb145c0708d24a2b7012c027854aa2b3025408d8168a0bb453c82e8231a29e08cc11881c51ec1455e08a811b0055445e02691169f47145c7d151558ba60da28a9c207046145462b584c083bb17cc68681dd04f9453e10181c3045d453637383d4a2971e64236514985b60c728a3c2030b3d451602180f8a287132427a4fdb9fb613928a0c2db082d44fe3458728a27b08241b5508d8d720daa83cc1c521193d6e28984c909063d6a82cc513099241e482c513b831e15cc0fa8f4aa07b40f43e7887b207d44e629084c2a063169c0dc9030a26f07d482951338ce244ca89ac0e10b560852899c7070e3944c6338871c8eeb064c3ba512f89a6167a29ec5a308ce14f2896c58b10e5210e4218540a2572dd43a951298cee1c72891d123225644a474b512b85da0be468d512985e6347a891ce532246392a893c2ed05f63a82892c2f51d71448e1778d0aa24305ec0e3511f8c2209d27a5c1b71e96414a88ec0531681189e31386250add446688c84fea237144c3dd5119866a13f2888d1111c41445e306831304e944562339032a227419c1c547758b4a1dd2888ce0106f636ea887c2db0839443616d831685c70b8c2f447c98f92220a885d04110d13f463738fd110f944260fd85ad0429441e6708c7502863512882cda50979440e1f08ffaa2033e6416b4f3b831a3cea0d9cf9303a106b60d9801703591dd60dc86c70ee943fe317881aa1fb26ec3c250cd8fae1dda863c57120b141ce0c785a708860c2a416c73b10594196069802a8ec73e143b14a89951240fa3d7c7af05ad3e8e33884e49edb1c0442f482d8d0a20b23bac3e10ee93cee1f081d29b4b01245a04cff88c6167a5c4c59d0e512e1e3638f388f8f1f1c3e28631170b21f479d4b83809a09d25c0c27f05892dfe41682d308d90b9e173841c829b04340a64b738402431a57fc67115491e663f787989543182c23d47f3832e28c22a6c02b024f0814093822c8a7f1fcc29f854d034a2e1c2168b811eda19c433e8e1c937f1a2c3808cad219a1c9c081842f0465244e0fa821e8a9b3db429f8913154216bc2a5842d137e3e7c2a649bf8fe614fc4898aa1170e10b45c085af205226fc07e867d122b03843388d34892b12542b7454d96e6)) (q (ReplayFast.packedGroup 6 0x1b7a864c4810ab6432428251e5840232b44f4870d23c94cde21d868b23c54c8e0dd9322a66b0fa47534817821a205c27a533387ba113a821d0430fb1478e4f48cad0e4e1ca42c491e2a6631c04997c3dd16e1342e17e8d0aa5731b1c95c42cb85020b2a996c6090dbd4cae380871c9f873f0c0eb4ced99da050c6ad53298a6214bc1b545cd8b9a1b228b7c7290ab645ba993c7010e4d0b9617280d6a64b20ec166532181024c82991c6e71e914c861f381d6a10707644f4810d044608842ae9082a63f06dc1115151815a4542919c51d246545468a881ec99ff14b467f5231849e48c298ec7650fd54c6e38392378ce61c7203ac27f00e904a60949236a6331f9c4225317868e480a98ac673068e1aba5a2c5e91eca2d12867c4c9021a433a66cccd91cf20a2c74852c787e64b1a5a1c56703822d0a865c68b219641b2852c425214a00aa989c1bd033607a2988c68b15994c3e0c78540a61b135c35648118a263d6c34584c909062044860858110014c2e0c381d4a4cb0d049325309806617e412c5307983a4be697c844ea60b48040b45303868a1142980c43308762b1a97fc1151e6e05a297ec7db08a906160cd81849fd33fa47d552fb82d205cc081850709e54be63ed862f201d4bde0fa85c8a5eb1af435b52f3832a41f2978c69f1c19465614891949f27169c801818f1f254bbe0558170a5db093c1268416a5d72fe4974c51f23ad4b9e0c3881aa5cb04540b8473f8e7e3f9a254c4830a1212a2971c06d05054b8630586090a914b7e02581aaa5bb119c96dc5131c4d205e40b878d04394b6616e8ff2a5af097416d842306314b562d6867725864b4e7f6871ca5a3480418b473f8ad6236a0c9c5a5032501be037873ea59f11448178214a59b16d456252cb81c2119c41c420995d22b5c2338ade830b08240c252c98056480408a8168a58f028c0d081f0a58b19d46fc45cd8b9a2162961c5ab01ca08524f7c9ef04414b06049920102dd459e2119166a57f037c10a52bd886648a295dc34508a94ae63398718a4eb10dc93a52b7a2b2113a95ac42322814ace8ad80f8a563137c94087169f1311d443c915b22e6015a10fcf89043d4abe33885ad01c2145c10a90ef8efa1e04403887521dd439e28490e6a177132485d84e0a4531c1c914871aa3e30d3c08691f0a55b14847bc44fb89f615ba955d2810e314aa60db821c9ef716a47bd52a79fda085287bc10d099243dc10a52a585b60c6a951c0e113e942f607090bd2269459e16d9166a4c30fcc9304663821a132433144778c1611da950c5a922514a6e6f985bb1d813f1612e80d9062d1d4e7e28752a527120c518503986320c5c3339038a1633e7c949847a8cc7088c858929a89a7198c2694f558a1a3d5294fc07725294a7642786ae89cf41a4273529b8a1a13ca94cd28109cd4a5e3388675138d4a56246851b097d4a4e30583189adf35bc2dd8d48a5231194271528f91b6013c25f528da2b6183a882c51b091a441457e528b84f61d1a944c7dd08a54a1e28b80e30cea1392942c6831ea127be4f7814ea507389c4338e2ea503119435e8f28a4ff119426f48438a3e3de20c9c193108549f6380870717a149ee26486aca4f320cc02e8254a4ef16a433b9275889e17248acc7db0b123f2a174c11b04fe4564174833a8e771cec3d04f4f8a3a3d3a939c08703ad49c67308ed306f236623eac7d51e7149be0808282a497173c925526d8b0a1382935c05521a943ce23c84771f3e01248795269874a499e0288272a4cb19d435752638a3a4242202c245048e1012920c0512481498612e83bca2ff45fc1da525f9f3a444292ec5d10ba61c4a1b6c17f06d9183e35b860f23a9496e25b887908f513a6124824d062d138e271857709d1496608d827f0675495e12e8316a3df47bc43852558a3e05ca83dd2510c16167c3888678896b12d483d525382fe0e3c1b552518c16196433c524f8c1a09ca926c65b0cf1492e2ec86789deb09fc1644e658a3e134a6c1c3130cf9331677a8e65054a3312649cd83039a324a924c04f1681491e2e985e10cf1491628b8e30a487048c8b152418c1a09d27a5c4431e9504760918f4e822f045c08e523f824605ba91ec61104e52e163c38b84a477124c282523985b60ce291bc12f005548d63098b82a1430b3485080b0a23b182c88e5233891a475a918c249076548be43c81e8a45b06dc7fc522b887210c458c52299ffa114257ec51b15f9489e70a85bb1df148961a5834f12f1488e1a583430f1548867558deca43f0d2c1a2878aa417482c704521d8686115290dc43b0b92162460e4f4b8372074c7a5876b0b1232a290ccdf90b763b1a877d0ef0e3948369068e10a42f483c70e50ef8af243ba90ac6710e31484e6f792118b763ad2907c5bb1e153aae2dd8eaaa41b16ec779520b8b763b92904c80910a9481e12e82c4a40b1184296856ea40719d4355520181e603d40155075833a41d20c2c35f037a06128ffc56703d501d60e08074a3fb3acc75e853b1b21236e26184bf11b318145a047a980c6010c059474190f61f3c20046ad8a4e168c413466f91b2236c01544a78e821ab2048c7a9094d023e0d291f88003023c000809088d3144c337846909bd47ee34587291fba450a8fcc3f321bd47de1de83b30d6a0dba40ac129102947d647b88f9005547ce2229152a3cf) (ReplayFast.packedGroup 6 0x1c1c3218a67037e4d1466d822d177e10a41018cd706aa47a47f283670fa21bec1fc8cbb0f8a3b745b3829907a1190e227902f0c854fb605393d8a7d710c49338bd8a0470d2481153e9809e4a52605c4f318154eee22787dd1f9e3e6a2a6c1bf258e0fcc9dd81ef03d6148c04c819b0a99478e0d286b68c87414460785af03f620dc40d8bbf030e190a3c4c43b23c513d63c688830f12204c086868b09e94f9e34187288f3317fc237879904814f9621d91e31f754f8e2a981d6a27710dc1f2913aa7c341e42b753df887647947c153dd8402087a9edc0e30cee138a9ecc3f903dd44a62d69128a7af063c8195069a0d21c7294cc77d0f02201c43a871d0e32161494c53d5a586162495053d384ba4432987c5a7261d4f460c683eb27a2083c3bd862f1f9e1f6c0e7814908a94f460a38145279f1154805d00b039d053607090cf0eb605327c4c1a71f114f3602180b12797007407c53c9830e083a9e3c5a7031e08429e2c64509853d562d580e11ea943362d985a70a4e07ec828870d21994f0e7f98faaa783028c0f6491f8db6247a9dfc6270c8d43de0fa80e10a1a43da944d0cf0eed052e081814a9efb01940348f7ca4cf047c8f9472d9f9e4a22328c1bd03d503460df80d08c3f1844933427d8c3e194413e45c3881e3e6460185c30e5933669df8e45053233629dfc251054a3362804c4c9201213ca6b9cd731ada128c6414c6f806a31ba9dec6010cf14eee1f993b9815a07ba9dbc1bd03364e3a9d9c43908a61f646568c8527654ed60c386b6a7672c1c7d88aaaa76306fc11653af8d8e4e421a0c341068e26d29d6ccf9026e322a9d5c1c110d9392617b8e48a24f092c126833a968706f45a14fef885637ba725c5751f3515863c085608a53392c89385291d2d392e7298e6f05e2392a3c1d04501be1e0a775c205045936667758d989da73b4c1bb83811cb93b4e730837b1da53bae7f78eeaa7530f7430a50258b4e40929d3c5e91eca1b4c1b086baa36b0ae48da5319806217bc251853b08de4c6431d51eb837e08e48f54fdb8b5a038499588730efe20247ed53a58d161444380905b109a4e8e0ec8cad20da4e862ad8722a46f16b491b539f8f26446a4fcc4e520d21c7a4f0c98513c11f4e386820108821f4a3a0c3550e8240fa20cc707083127de6568c84935741dc0c383530d7a0ee24cdc3f504ba20ec163498593ee27e44c289ab20d6266a9cec43b272f11447ef87d893ab1c049c540d1847203449a8498593f227dc380939713aa4e2c80a8984a7370fac0c693078dce10e49835397a72e27da9ccc70d27154e5e21889f921b2220c3f0939681a30344117539788623f249b683db130a27e42da90d9135621ec0df82390c5e07ac973899aa72b0b3c18d539387d240423eac7070fa94e4638383550fa94e3e1fb81eaa14f154c853538d888a106a04dc1c1013607ba9c5c3e516e14e261cb903ea70f10ec8f18f82a70b16bc5bfc8790c1d116622c8b7e9ebf3d7c70a51c98a5a14bc2c9859523914e0e6bf8e2107063822367c5fb0d9d1efe302847c8d9f14ec0c187bf0d9d17b629d85ed0305371e1bc837d1b8d0ffe70a83ff1bbd4e062ec8646a4931814924534fa69e09ca9bfc62926f91a0634086caa6fb03dc14180710add20ae1c2882aa6f7030c83e53799b7637bc1438dce9dc33b846c68e7106fa3972770cee11b2a0dec6d64ee1870a0de47705377827633e29bac17703314dce2fe8385007a09628ddc0352376022a9b8c5f304b109f613e800505ad4dbe8bb9175097d3c8e79185bb1c494db61f28fc89f370f947cd536b8376088a7ecc5751fb14da62219186a63b080c1164fcb8ce216b43808f5b1f96203a867c1d913d207d486750bb8b561adc794818708ca42ec10744f98a3e13e208cc1c1046e046411651fb8a1647ea39ec30f04e11b360bb853b0d66066439e86cc88e3066498e8470a197142c865536795f219c457a51bba37609029b2c23b1ee119fe33f86b6a31b17c42518001231a11b29b1d24f063a09b2068c1ef03d6018c02280d0a6c3011c9afc60704e54d76298852b036148be0d1922ea4cf0ec4933535b80b600bc09b808aa0573fcc35b4d0ba056342a9accee11ce20dcc775535787823b7a821c701087607d410f84510abe410a2cec43b0e021c9c2ce9052a6ab169499f52f58b5a18bc4dd881b25ea3ce29a9c77710d2206c83b92f5830e4bd28c8c65b0cae10728c2c29f2321449603382b3016943d67288e63052639026c5cd8b06fa399a815d02b230a0be469a502b85fe0bec68f4d0b9cde342c8c24495820212521ebc6e707ad40268159008a15305f40d448178a5614bc36f44f78c8a02b457e44f589ee13d42ad90a889f30484892823b0b1a164427f856b0459088611182210aba157c2c3858909f23f74395421d8992143408685ab01c207d410e88170f0a1e24402876121e94d460df823904654d3e00b801306d6176c141534d88723fac642534b886e06ec9a4c1f5043d4d1e3f08fc8a68b0fdc800d001040647a23cdc5530f354d0e21d83eb089d4d0607e8fcca67f063c18547af87ba112a12bc2570f5d4cf63458bd0a45710dc91551258476449288ac57122291ea60aa87a8a1bb144486e51a582fe46920e2c1c30389440e0dc91028fe715c43f950f98b6643e282cc50b20b14cee1cd93398d6a)))) (q (q (q (ReplayFast.packedGroup 6 0x26f44e180fd0856271c33e929722361c1c62f8c5b1a6a21cc2c584c909aa271428d8f0a946728cc0df811f045928ce33e853f160e2c0c338922b088e3bf24e0c34f1fae11441ed842f01a1088634584f5021a088248bc53f15462e4448b89c117262e2c48cc6710a2e3f6a48bcaa3172216b448b89190b3a2e2c33e86711c3a10b45c9934526562c044348d79266e147c5c6459d973a2e2c5ce859d160237245c88a330a7e499c5bc911b07ca4d1c43a459d9b922e745c88a330a7e2e4c21d8b8f0a3e2e34345859d03ea2a8a5c7cb9d14663de45c79355154537265ce8b910ce2270428b8b931fb62a8a6dac13123e52e7629f8b9d146a28042d58a370ce228e46d9d32b1b0327dc4344d79a0861e2434f8e309aef1a2c373872899ff3fac3934b9d8a7e2e748f38f7101fa19f46bc8d771b021fb467f4d818a7e27544e44d798a7e2a94553898f069e2aac9d28aac9aef03f429f8b971556271c65dc0e1069e33e25ceccbb173a14fc2db8d770b5e2e7c0c78b971b6635e45cd850b1b02012c7d981aa9af312348eb905f01fe487c0258d789b6732ec29f8b9d0b6e35dc5cb85af0b4216346d9850b20322e6a6d9cb9f031e15cc5cb867d1c62340426e93d710461d0c7cd4d77972e03f44e38d438a2e40ea5ceccbb0a7e19f42d785a10b6e2e7407e8d430ce23f347188d03130a136c2b993d70f3e21bc99589c89a8733fc29f4b9d8a7e2e7467fc9d517312e762db867d0b1a19c4718850b0a7e40644ea8b9c997719f42c68aab154a19c42db9245131e3226718850b20322a9a601d21f19f12e0e896871c944f1a0c28d9034908b19c4422485d836e087242dc1f525123fc23b3c5750ecd190e321909703e1125642d8494812315c4233850909060242423c3e52061211609a93408fd707d4364d0450d921e12366c5a50d991f9e6e982a31b611f467c781d08f473f8479f479d808a42d23b9c0c91e651da60548fe7013607c40de91788e9b0f940dc90510e733e3c801472d83720f943968fd88d9f3a2414f8e7e8d9b15c42a046c98c5e44d20d7c045035d190e02984788beb06e4990420d804e00a41068cfe8b8b021c0c787ba83ab1dcc0ea44718b4e4cfa122c5ab21ed003e9fc873905e2003c6da40fb8c0a4312007c00f0e720bc46f9874d01f61ce417882eb0c2601547c68fa704ea25841c98ded1bfa35e46f585f50d6609146fa86a11bee0ad41e08dca848b0154175861304ea0dc47c682851f3e43548c793eb092e14cc64581350d960734000874b10b903ee007873905ee0bc49fc82eb1bde36d41cf8df3246a33e2007c73905ee0bc49fc82eb0e9a003c07d8db5073e33e4a028df681f71ce417893f901f636d20bbc2450186016c3de40fb801e1ce41788df701f61d3439c82f705e2199c32182eb0c0e3e9c01a85f7009a2e0c4b08371072637b46bc8dfd1bd6073429d81770d9a19dc23840fb801e1ce417880fb19160bac8df8df681f74fe439c82f11b69003e007849d09461ce417b82f10cce33e46458df502c632ea007c74d0e720bdc17893f905d6003c6da8cf9009a0d5c4b08371075637f43678d78801f1ce49fc800f006a0a142fb82f705e236d464582b301f6372c30d87a31805003e3a6873905ee0bc49fc82eb001e171430d8db519f2372c02682b1056625846f68c8b1bfa1b241b8838306ee2e0c6bc8deb0ba63dfa007c2850e9a17dc39c82f705e24fe417587691b6a33e407d804d191625846fe93190c7635e442283ab001d1da614287690e72300c3ce88470e960a1439c82f127f236d46e593eb056604d48d58c8a8f3b0a142fb863a8ed317dc9fb879c81f70bac6da8cf91a8a011c07d474d8e720bc46f746cf807e19cc36746c98bee00d49fa87eb060a19cc36447399bbe4fe46d987e71bc217dc3a684970e72199c17587d11bb2190c3b48b82830700fc0c147398e720eac01f8d768fcf289c3f38ddc944f4fe46d9805505d6184c13a839f1bbd1f9e9fc8db305d63e343f38dc9056a4fea3f3d3f91b660154175861304ea0f046ed83931bbd003e3f3800e8e730eac1d68d771bd2060c1d68de90a760e4c1cf8ddb0e7237723a6d3fd19124fe46d9866705d61f446ec8643009a377c3a6873d1f1a09b46f18de107560e7c25182ab1aee37740f881cd144d1d3617593f91b6637646ef874d1f4e1da63039400801f00d4251846f0a6606c4011800e8e9b4fe46d993fd191235dc3a68f9f1bc11a0634087688e9b00c414282eb27f236cc33387d10c8601346ec8ddf12c237a42fa853b27fe1fbc3a694031bba073439c8d431bb6128c1c98de3280b181c5c15403857e50063518de2a7ff00c417593f91b66199c3e88643009a377c4b08de90bea060c7db84a30cee378c30382bf04ea37741b88393039a1b346ed53fda7f236cc17591bf27f7378c3518dd881f7055407d53f985f60bd46ec4d43811a000402d813501f6350a9fbc7e727eb19d423644118a761ce420847a38f4618ea9f9c40f10654fc626e853b14c54fbe67e82ef1bbd4fae65d91e985d619f288fc2eb01f933de24b80b099770bac3e880fd0c8525861d6911e8fa31f4417e82f71bb11f466f282ef1bf1190e67c8d0305e233da1e8cae112c625843218a67268a2efc1ee83d08c874fac60883e524ce190c5ec43d192c625846088615165e4fac08f926717b2) (ReplayFast.packedGroup 6 0x4b3a4b2c5ad10361e0443a8f38925708dc80349279e5a16ec71c458b8e0e16c4264858a92271e4c995490fa3620cfa483c45f030e063c51b896e8ec71d8c6c4837706f6362a451ced326b11c4e1bf8dfe841b083445585b1129a25642648671119a1c1c22f81fb0e26255479486db124e40f44ae47138b52149c5c145e78d1613321e1c8d712a9083610683c31146259445585e712be238c30a93a90b5643dc1f1892b06ba225c4878187047a47e22f3c5b5117108361e188a3115608340dd8707040210cc8f888d512264d243c283450c5e1f3c4dd8403006f1c1c2d6910910361c7401b80bf01d63e848d6420d8e0e08042d884c9041a1ab43c28f3c841b0ff42f185e70e26241c2d7820c920f16a45c6896e878710c41e148e9a1fe21ea456c6c7167d0f0e4b288ab0b620f0c46b88a1115a07ec29385a7115222c426487070b150f0e45585e30bba1a4c1e14535846e2e7a276c239173e241a1e1c23907fa00a42f3836f037e4814474897311ce1c1c0fd85ad0a6a061c40d84ed0786389229ac97308be47540f5896f07ee271449644ed8c5e1e043ed887508a21a6438e43c392e616b40fd87070dc216c422f8c331c0a38b437686f11e5238f40f58e1312de061c1e183c10a6a206c6eb8777065e1f5c41284ed1a9123a611c83fd0052179c1b781bf240a117c2968021207e1a2c43d8e0513761bb437886ef1e5243447098e370782375c9378dfb014e0d3c35189e1112e169499548a39156259445188bb0042009c00d802923ea10c447488f50b4a149c38381fb1912446c4774c898b6221a43eb84c911dd27162d293ae91d3117c8ea8f291176069435e81fb0b5a4e444744969886a1c34345872688ff0f9423f496592ca4e644b9496787d617324b2c9650e0e072446b938b12dd2596383874d2716239a4a8c68b1b0924de1fa920690b31b2c880885891af117c00d802923aa3ca436d81a8915725a44b388d7115627544a841938ae6064a494c6db1e5123c60c78f9a91af235c49488f112d22544822878d110632144b34929837e481422f892912ca1bb4794492992d2254421c8239037e259c90286e1211621ec4dd862f0b4a2714363892907ee235c0f58187202a3e5449b49c592d2418446b47ad8db627123b1cd8919560dd41bc8e668ea30b049b0468da0821dda326c5710ea118de0fa9171122517be0b280fc830717bc2518182899b120c2338848890b184499d42d7890612143b140c78a3221ec4dd85a5263621fc428881310fa1fd43e7870d0b6615c429381fb083241dc202882722361c7420186b30d86117432680c705ae1eac3d68f85099a1214346863721ba40b262fc13918cd13ce2418467099212a481b84f298b706940f54c03a2aa09ca5d1cc9b0522390a235c46b20f92e7e0df93ec97371a2c9d147c9887e1b9c3e4903e972f08ec9334b958132066c5c8c02b02563baa5c7cfeb207d2dee500823d131d2dde1a78439108a3eea583c18d279d1fce24187f2960b0a2475645cda61e4f5c2fd85cc955716ec75f4a338e1a33fa3e4c7c9146528de36d854e946706e41aa8f34938f1f847c549c5834a153a3e3c1bb0f8e0f5a48bc4391fbe0f947dd455d8aba2aac29f89c5138e08f448b459d8a222e4a2aec55d0a7e13545cb85130cfa125c5d1859d230e2e6c27c851f160e3de47188b9f08ce4a0c3518695270d271609a855c922f28dc1f289168abb14fc4e38ba3069e16742ae8f82922f2e8c4e28b07122e1dac7e781d90fba28cc7eb89c6946708ec27c84d517363d6c5cb49c5836e167497b4917922e073c03b89c50476271c041808117221e2c3228afd1736167422787d9108a2e8a4e2c9171c96135248bc187031a063c5bb886b173d157629f89c7195a21145cd8fdf160e15742dd89168abb04c48f9855c922f08e451b891727322dea48bc34f088a0f9422987d9195a21145cd813122c21b9c9f34845995a0764345851122dd16765d184390a7d157681f8b7a829b14340a644d5922e167429f855d09aa211462d81f5144203f44e389c523ce16f45cd8507172527162db8a32923315ac9e2484589aa2a9442290290a421634555867d0ce23222422c98f154a14fc21d851704422a9c28d884489ab316c26a8aa5131e2e3c2158aab0cfa317a26acc5b138a07cc48c89c3134616ac10384d49233271462d8b05037e2c0c48c8b06960b14fc5ca8b05243d2e5607e853f160a300c8e982071fdd271662d8d430a0e146c4e280fd0a7e2e5465d8b96972b14fc380891916062e540df822f069e1a2c2178cfe938b270c4d189c5037e08b4117868b020610bc8a1881310fe1c9c38089c69a87316c07e85bd0b1a16845198d431386268c0df822d171a04c44e24d438e0214fc48c8b03037e08bc1a7842f19fe1a0c34590f117292c1605693d89467271c6a18b968abb245c2ce8d790aba40a42c88b051f7210ac5194d79922e16744e4855d173203f45568b0901c233f47dc842a98bf145c33892168abb2e642ae89c918b7148480e4b9da6962ab22aec53f0aba146c28b8845869e37d22aec67d0aba2a9c4228b9a8abb1434556810d069e08742ae9008972710ec1104b8f9f7229d2582d0290b1a2c0c5c7901916092e3e5838a750b562c245c6c50b0ce21c04995868b17174e8c4344b7990061392580c881207d162e896911a89ab)) (q (ReplayFast.packedGroup 6 0x271c60d81431446125c0038867188d001e01c8b0504a61e5c3a587550f2a0c143b2803d0bfe02f40e68089000a001c0758467033102f624f8c170a4a309406083af072a314461f86b30d96126c250853908ce03ac00280bd0112084c0e583c50ac1288e0a1800107ca0d424e3c629187a308417c82510a560aec8c4878b188e0c6c3008647092e12ec38984db1891164e6108039160a30f414d82f904a61e5c3a583db1896271c5c38593188e3224389849d1445322626d8a238b7631222c9c4071876019c12585970b2614b429880490056288c06b447d809214ac23e860b12012e1e6258c3d184209442958c1b059a050c8e180010636125c2518477188d271e6258c3d007a0f6c2b289c71836073461283af0df9271e0e48c21080e30ec12585970b2614b4295853100ce271c5c38c47009200ac06b815b216e278425b814718912e1e610829b05f2101c61d852b0f321274624816713c204e45c349c7938e309401c8b0505360be412987970eaa101c61d818f10822e1e6118a238d3a0ccc627403d807a306c2038c3b236230f46258b87102e24063518c4c807b24046128b0507b614ac2b38077054207340f68a23148200f462893730a761e5c623874b170e30f46378c210286000424b90f298df14ac02787bf096a125c622cc49029200025c3c3db0ccb159437e403d960a24041ed856700ee07b461281cd0542288c01e84071876094440b8c4d26121e5c3a586651846016c044813d1879199603b824b0b2a164c19986650a5e14b49924901960a14ac0d681c907b6159c29881b1008a07bc60d82a100a6311c2ff8b87184200e412c87970e961d542168901184614ac1758c3d028602240008005093e03ac624846718892e1e025935c880f2e1c1e08c3f0a5e14c41b784071885271e2958531008a271a060cc490a56039c07880bb018213744508c23188b057c4f04b87878e3112582c37106e64ca461f49c783c606aa4c2c52b0a624b7a17bceb91a3e0bdc74b497392e60be417e82ef1c9d25ce4b98d1305da34724b9c2f105f6341a4b7cf9f0c3e152240bc609102d258e3388b2e863f09ac18f476387a6101c3b149558ae23f8a4a8c18722290e5e22983970e4d0f4e6cc83d31b1a0e046d6494597d6119c5fe493d9786119c5db492b892e2a82488c17f0355053e1a3814e920f15b49be4035806a4632389c0410e25240601791a891f316b499540918b46024203ac09900e91e66020879891df15cc9eb48bb85f2461245cc07718dd22b60ac91769157011c89248a79b420082269c3131dad035606a84d2902316cc40848a58a2e4c5a450c5a3218d222e2d28b86910b16bc94648778b5621dc2c3858525a644d243bc5ab01c2139485e88070b1221c438e47ed83ea4afa398ca45031e2aea046c1cd01191c4e2ff914b04811b3e36787131caa0a4c73c4713851a0a1c76246cf9d223a0c14f8e448d5b17ec2f6466f8d5a19bc87a828f052e395a356c6ad0d9e0a6c1518e848d5b390471f82a91c8d19be143828d160917766cb85dd0d321a7471a45dd9bf21a546fb45bf86f21c4a2adcd0d0b7e46622a5d11b006d115e0d8802b038221da1e1c5a701ba065410843a98e024b52111c68b1711053e06f814e841b47541d48f28821f15241d8854a805306fc4954021841a00844558901117623e42d68b8d11dd0086087895d021e22ac4a6850b021e00842d78955119a07d445585b112b21c044a684c90d5a21ec407868b20da156c8574021821e083445585e3004e177401086930d1600a40998893021a14446b74029844600a4814894526d22532111c50b129900a634583c3114e2334299801b0052063c0d58c8884431444110410f9156043c0fa8f4313d21e343ec8883044616b4642835d030e241c45c843723e2401444f8911047a4382111c7ed12e5043e47188e7086e06ec64288810c62043c45585e30bba1754111810d11aa222c11e86790d261a2c67f410f990a220c3f088810c6221f47e78437037622ac22b801b0052009c01088a1110a235c1f290530cde088c3e384530b0607fc2b9810d021e43e47cd81d709060a4439848898b4a22b227ac51109e91fb621d90450dce1e34441913e89db038c69e420d8fda08e446b895109da083445585e30bba1a4c49e868b114a2614444888b08721b9c1f281b9213a1ca2452c68b047214446c288a508721114791493d91ae227c473896f11720d3c48388a98ae61dbe1f2876f1f351fb64a884ed1af222a44b9801b0bc6009c2ea88e701f219e43f68962915335e410688a9127a22c621c8c85138e220a454cd7911563ee44548d85116122a61a793a5115236161f28b769af3083444788971f7222244ea889e92a313b44a84cff8ce238ea4a8c20d126a33fc7dc88a71156006c2f180290bba233446b89550356063c4a8895c99ff224c4558511003600a411c88a711ae06ac4668955031e22ac2f185dd0b762574349868b1b5d13b6276820d0476499c49a44ed841a22ac6bc84ed0476499c49e895f8b522e32276c95f19fe10e444187e113aa22a480284ec9af308345cb8940992f0aa41518c969a871c046574cff990a258a4a8c69312a132ee31c902c925b108c9e94907831a241c4964cab869e4d2a644cd850b7636ba619c7930e392e7e15f9268970708dc0df8fe6946f40bc7eb49c58862) (ReplayFast.packedGroup 6 0x144c90f86390d5e21344fb8aac878306c43c583e307260e8c30a83c11f720f144de89c9086240fc44187e1243e11321e2c1b10f160f8c1c983a30aba18541e08fb9005210bc80287d90fb632b44dd8c8516fa446c5cc43c183621e2c1f18393074613542ae8b030ce2144c90f86390d5e21346568c8516110e8e0e4823d04722dec30a89a2872706c43c583e324460e4c1d1823907810e8e1c981b124461e2c1f183a31f720f069d98b08874710ac1cfd2231bdd0e4e0d892230f160f8c21b934b08a61f647ef8aac860b19c48f7911a83630e4c0d88305069e0fe4172898e860b0e4c556830507264e7453a439387f206c417283050aba0df49a5934d16110df61be81f514420d3c4e4437d869e268a172c23d21bd06c61828187036208f418a81870aba263c5568a750b3a2a9c27b8aa326623f7c54e8819034a2aa488a8aa48363061c18283f90aba13541be8393131e0e7c03b80450132230455688bf036229d41a785190e0243640dd8b9327ba21fc9988a21195e2a9c54f8761153a07cc081818502a600ac06c84d105c90e7e26a90d30dfa18d42ae8aad03620d3c28c90d910fe214457f86ae872713540538aad03622a948c38aa70707147c848437d860a0c521abc69911f10c562ae85ad06ba2c2421c90d910f626ec47c867116050c1611c85351f7210ac182830f869e37ba182c9c9087215744e489bd21b221ec4dd911b13850bee22290e485f31bec16242d387ee1bf2163c69d18c50aee25b90968487090c14f829d183d090e60c82ab187106c6556844314e90666149882e8307017c121840f0f7a171c8cc40eb85261d4c41740bd858e19bc3c540b38a5649aa01ad24b007900b624b8646800f14ac0038c35188600b401a91bf0ea246241878311075a0e7c1d58393188e30846268c511882309461f85fb082100d60038c35005a011c621852f0a5614c401a8c470166308405e8c51030603ac1cf82bd184a493c29d8c4d09ba2eec1be836b187d060e0038c351886199405ec52f0a5618441d686de8167001c61a8c43061e02f4059813501f902f60038c35005a011c621830f12c215941ab82bd0df902ce0038c35005a011c621830f12c231446258035188e17c4295837107560e4c6128c3f0a7600fc35989e10bda058c24e8c48806b14ac003926b186900b66218c3d000e30d460d819918820e7c01681c9017a312c05982ab03620c446108c4d028600d462383f9123500d626e8034817b001c61a8c43033231041cf8c1b187a14ac30386f9057e0be4628835704de246c934801318420c446238c25189a137429d8b63052246d461d402d800e30d4621819918820e7c60d8c3d0a5602f430386f9057e0be4628835704de246c934802d18420bac1888c47184a050c62684dd0a764fc47db8bbb0fde06343ab80f0817b001c61a8c43187a312c18a80b3989606c40038c3518860664620839f1836158c8378c470982128c0c180bd248231440598c248307311c6108c3d189a0bf48dc40b39836001c61a8c43033231041cf906f188e128c61e82ab0a5614ec0c18b5f0fca0ac405941b1987a001c61a8c43033231041cf91171201066660d8c43000e30d42b383db036230940f681cd0576312c17d83051842013418782d30332258451e838318a10c1617d82bb1896001c61a8c43187a0c14837831586222402182cc3d1836050c17d82bb1896001c61a8c4307b606c461281cd0ace07b41538563188e130401a84a309ba28f46268383102e314217dc2bb000e30d462183db0aca470215dcc1b000e30d462183db036230940e6856703da30f4153852b05760bec15a8a2b060a0eb4628853b24d6311a182cc211886001c61a826f12360c446238c4d09ba28a20d8c52b0a6201441d581b085f7101c61d42bb800e30d43038c43009a0c3c39e8275056a0e4c15d8c3a85f30afc9af42d38a56158c93584c085770f0461f4259809247320e5c163063506be24b80b6800f30f40d78006807b18043234007800e310462486a7007906be2dd8c28833314ac0e540eb8a5614c41d081e7035d02f61d1881681674fcc61d403d8df6312a003cc43185230f4003803d02c2447c0b084071876010c033829b0a5603ac05e8c4b057646243c580b3188e0c5425d8713189a136462440bd817a1a9c62440eb880e30ec033804302c2125c05982bb189611f4623849d189202f605e8900807b001c61e829b160a14ac60d80eb007a312c0cc81cb892e128c8758c46833300cc582829b04a61e5c3a5840718761a740608c4f0666308a075c0330a560bac17d8c4d239e02f46238c490bfe127c12c87970e960304611815701f900f660d803305362c142038c3b049614b429882530f2e0b4c3a5803d0182308c03680c90056012c61280eb039a3112075c52d0a62092c03680c90056012c6128629017a31342fc88ad0666311c8e4846f0c0614ec62840c180b604f4045403d983600cc582829b04a61e5c3a58407187614ac24b803d184a261402581c90f7e311c24f8c49017a313434c8c4f0666469c611403d983600cc582829b04a61e5c3a5840718760f6c2b38187039a07b46378c47093e312401e813d18460ccc62780bd0d32313205ec3150bdd00f624f8c4902ca14ac4f084671305001e61e829b160a101c61d852b184200e417c82530f2e1e443a587b50b26))) (q (q (ReplayFast.packedGroup 6 0x2a762868a9c9883476c4e74c3f937626aa1c3c1970d8e0e1a61ec3e31bd9303e3ec87db04ba1f343178bbb9376303a4cdc83b13361bf41408f8092e718bc3e789bb1775240e11b8535037e0fdc800938f21a2175c2ef824b0492061c4b982891f2a240a3d1c597045915562aa85530f4530ee2c8822c98734edc05393d9258e07049644c35886e30ce0dd821e8a971c1c0fd84510fb21f6c3e6862f1376100c98d854a984b065c3638c25272530a60cb83dd0d8e1154612c5250fb5308e3a689d69843063c2b98c189837409481787ae98330d3c3b746cda0ce1b3260bc3e32021303e21889aa981b19c42f7c18f0ae6169c7cd876d0c5e26ec2f747e78a1e1f9a31dc3e52775186685f871c8c2f18ec30b861910492fc6434871c97432e843c24bbb84ba26aa5d0c9bb100a19c490a853b1ef504b6093812d005526ae20c89ab10352e760dc83e50872412a396c4390e592e4e37391fa970f145c81c4b7f84ba0fcc11e82e5014e472c963819b259127160fd89c496fb0b6c0c283f3084627da5bdc3e50c292cae098915f1e9921664529209250d193e2d681fb0e0e10c45958fc903621f643ed87cd0c5e26ec20c8403221241dc38e835b0c9e02fc336885896f3142c8a14b63972e27825afcfd7205e1582491c5ad12452cae2d6931b1ffa4aea587c6bd21092c160e081ee887b10f443d4b03a1de085a56ec0a924c50ea60fa83a89553004c9e54a9d81c216ac26490cf16f1298e3b08152947b0d1c6944a2b85b64b5c12e86790c120c5c1de804b122121de338851710ed288e4dd862f27a927de12e91cb25a1270e4e18a6c938f1c042bfc57509061a2c373857e938741ac53749bd8d363ada4d1c20f2036054a4c2c5ad246e3fb495f44078cce101a119d14f025608ca4c1c0df06864b3a4b9c0a923bd25be33392d692c32cdc58793311669141628289558ad6428a491d2bf0b1248da474cbf1181a303c21c8c8511061f844ea8a6311d22cac8028b630a6a3e2c4f049218e0e06c2480c0a920e123a66078add03ea2884606464b836e10ec38093430d821b141f587d90fb61f7460e85c913d21e244dd8fcf0aa61b940fe81ff263e4cac7e190210c96016c018907c9183320445fc3e520991f9643387e4915b0c8418b92e12499219e7cf810e90c716a4417c671102f1c046198c708aff43042bf90c28fdf1a2c38085a90ce213249d1880310d24ac23f3c575010e32ea06ac0d50b3d1f968b9896f247a3eaa22bc1a308ad1f5697084dc83d308e40df81e881ff03fc10c47b58b22107a0f3c1e716fd0bb61768e6a8c5b18b419b429989460a62176ce9d05da3ad23cacdbb1bbe0bb46f7476588c2118c27e80208e730afc13845a3819a1d9224cc49909bd0bf62d1895485ef07d40db8739278d0bc62d8927a85df0bdc17882fd05de34d217ecea105e30bf41788d1a81ff008c00b80fe846304ac11847578a26119c2714755801e1d5c3aa8df88ecb010c07f4757801e37923aac2ed1b850bce4b982f285ff04c401042f5888211c2179c2f305ea0bfc72442f59a120bd468c47539fbe1dda39ec0151b2509b6023826c8e5f132445046df829204f467642978d261772144c2890fce3732144c2971c1e0a246e04297851a0a5c6dc46cb83d606f48fb461f834a07c21cdc023230101461bb80511fa61cbc1cd405180a20dde7048e0106e60ddc1ba8e211b76187c6bf4665909a1aaa32ec417211a10721cdce091b760dfc6bf436d90e61dfc107405180a24e0c7c8801707350146028836d0ba609ca1c0cee31cd219741c0837f1dfe1cbc6d1465d9dc639a41b98ed88c2307ec3ea46038c060a841538e568c073ab414e8e628bff4e7c81f45fb91d240fa0d8c43119ae06c4999443d8f9e106201bc70703ea10f47a187850f9e100c4dd862f22364d2c1a780368bf3145c338847c8bdf403c38e45ed8e0a438c38e45c7a15e404c35442f392e6396474d82f31a5101ee1078213039e00bc0fc81f7010201ec431459381c21dfc40490ab226915862d6851701c219c423e91348a9306b448883b48a730fcc9e0452d8aca197437545258b5a422226ecf291ee61ada26cc239037e4e3a25bcf5922290e6e1cd923c894312840a0814918e91286645813f1a89126e2f982a51a190a6614c802f24f111f62c3858920d21392237c1fb255d109e28f9092817b0c6c05e441183f616b4953907687ff0ffc700440781b24e521e2d2e10cf10f0600a909e874716b489a867101c243ba1cfc6050c0615221c9c519164d08be0df8239045d07960f2907e86fb16b437f858f0c5e26ec109904f0e350c563e68cd683631f343ec408f83621af42ae8393167e0df411e808f16fa499c5848b9d06fa08f40478b7d24ce487c8708187062a2ab2047c1b106fa0e4c35e855d011e48a495e842f086a00a458443938aba16b42d48aa4811f15741be81b10d7a3ce44348cad207e157479c887310420ff433e823d09aa2e64338851312aa487c90b8ba1011e109a1bec3930aba0e7c11c8b09155a0df49a5439f872627241d183f707f210b41cf43a3872627240d886bd155a0d3c2ae85ad1242248c9a58b091f7203445be842f24510e4e0d886bd0aba33744c7834f03621af42ae843921b2220c3f08b3f089a16941ee8aa90db62a720d8c1b10f160f8c1c983a309aa15741e08aa50ce2) (ReplayFast.packedGroup 6 0x200c1f18585145a299412e8b868bdf108c21c844512064ad437f87111902220c3f090050bde28b2414c4390aba11444c188238fb2162459d4775880205442b08c210c751c561f7808120163f5a29bd2b506c20fd429b463b930e10e431d456194e230844fd41518802054445885608bdf108c1fa8a2a86db037c1b692368ac31c044ea8889087232144be887b110626ec3f088f9246e4014333897b25ae25e20a8c4010bde05442f7834f0ac211420a8c1510c2f0d3c9a58c21143d05460a885618fb61f743178fcf0ac223c4533457d832e312a0a8c42f069e305c7eb83db07ca0f741e583c9148a185c0a887770af9185e3c0857d8ac2299a0bbc0df0d5e053c0bb81528a6f108c96b91911335054651785370b4e21d441181510e3114de333867325ae28e20a8c7050b0a15f442b81d9145e22cc45b85270d7a1afc361871502a214dc41287750dfa15b48518103026229ac288909909121abc41486168eeb18d432286af0a3229820a8c6bd0b0a1dd480786fd0efa15b42b4876121463d0408181310b7629ac288909902a229844b7c0772789208e91b871d12de28e23bac8230c8a298488a8a668bdf26240c785730eea17bc3b789d10cce19cc1a589c925ae26e24b3c34f08722e3a481c207088a443a40cc13123d51fce1a78c288e633d0c4d7445d832e1cc2200c8190802117411e88a70fe6111c915890312ce284a51ad3892009284e5098e1508520fdc70585b514530f8c57c4a13962e311c5a84967847a0fe470a80a7085210ac3d48b7e920748ac22385a716720d748ed8187178a43841fb8b6f07c6382a3f9c4f90a6a02f43f988f70e1a07ec81f903d10f62ef41788bc091ef2f6c5a8868b06960f8c21c86e7238e11323f9c0bd037e14d427c823d1822304c5b78bc50a16047c11685912052301c31c87f291d725445d340bd89f208f445393450bbe092c2f280bd0d26449a22ec8f710321004475843508ba08f445384471c2a10a42158435026a169c2a5834b20d6240c2ff8af492070fdc05387a9187123ae22e823d114e111c9158e15085210ac1fb8e0b20d623ac1f18c3915e123de40c840108ba08f4453844724563854214842b07ee382c47b85a7006e0f8c47e8c6e91ef2d8458c445d914e11742d3870a8f370f8c5b8470b8a6a13e49988c85087221ec3cd862f1205117611e84f9114e169c293845d0ca707ec29a83d12236162c43a8b6b0fc2305a22ec535127e4d142148ba900a21b1c37b8e20877317fc21a81fb0e0228fc6428b3f10f6220c35e862f0f9e26ec3f08419080623e491b900506a60b3c3338a3514520fd412e831b203e0ee2202c8f7142d100638588191426100452781fb080a16d450e44058e1a13e4534896916d22992200c8190e16284c5a381fb20a210d438690cd0e421ddc3bd862f08ba1f34656879f0fb6100c20084050ca61acc2b985a70e4a113c3728966968f20643858a1308721b9c89d88f112e21dac27c8cad227e2f6a509c9d5168e284a5b4c2f110f52d1e21a82f30b4e292e09a84350a960d141a585ff145228fc51a8c8507ea097443d862f14931f3c5dd4a138b4e23dc8358a1691ef13e45258b8d14911c2e40c870b17c61d34538470b9032169c29388f714a207ec01b870b123313e411d8a6b0b160f4247bd13b0e1608ec60683d0916b1c042d39051086a1ddc3c0854b06af32b443a83570e4d1ea6125824905891e6e3808c7517722d1c7c3885285e7169c363879b1ed902f629a83f7268a2e0c86885d70bbe092412685e50f5219e432382f301791cce39991148a83444c2a04819903222d448c88a70b4e23dc485c6e717121a0c7ef87d908721a2c802823d06ba18540c383db05ca07c40f5890b16d202740de851f248523de5cb88f7162225460cb8c5091ef2e5c59688f7047a0fdc4a88af9069630f24a8c23d16fa023c33e83452589206645a8919114e2062478c57311e120663738439172e25c48ed8fdf171244ec3ec88190d1622bc5219005260629a4516855d20be0fd46318a6512a2297a4b8c4390c76287248cc8a7123229c46088971172e2ce40fa91db086e3d0c5e2878513d218bc3ec92c3200a023c5bf8b6e923344ec5cb8b38916b2e5c45a8889032e1b1c29287db23da15c450991db047a2ca460b80a90a422bec48c93d89427476c38548b5916a41ac5098b970b4e2e845868c75990a19c44894ba1972e169c3808c8516e221ec1f189bb265648dc333936725ae023a509d06b172e284c50ac9d51429284e5cb85a714231c044ea8c8516e221ec1f189bb14224cac91b866725ae284a45ac8b518ea18541ed8b61847a169c9a5835d0696061c17281f116ce02a45d0851316c131d611e8b9716262cbc1fb867118ea108c047867d068a37e263ac8fd047a229c7048e1d07c619f4637cb7f15f522d65cb88a70e16169c89d88b526960d7430a834b068a061c1ed8a2f14722914631c2db084609744fb835f07651c2e50f89630bdd173638585cc98a30f749834c4f995a18bc626d00f190118ee0c785730c752e860fa85a71e7a2e841ae4c4b8d8e1492624c6390959311e1f18614988b15c49654c3f8c5e1f3c61f41778b4e16240fb871d10e621c43bf87b1041e0c04181819502ee1e3c9b84539834214e201bcf430f0a26ec98d8036924718bc4dd8922988735fc70b853b1c41)) (q (ReplayFast.packedGroup 6 0xc0e008830187ca193a179c5a70e650b5e61d85bc858b15c428484f2855f1c040c942798042455a0bcc23d037e336c27c802102f1095e1f980a721a1088e2d890ec82f33f9401581a103d104b60708178824f21ec642410b837e049c096810b0055085621c92cf104611420cac515010a397a0bcc4b7041d05463cd8978829f1c043cd414ba08e3e52082c3dd2099036e3738b888147061c9c7408d8dce088a01bc349171d0046008808d0802169c293803700f20d3c05181fb01b607ec1a785a70862306c5e2843103f630d42288b390fb61de426c40a388020234008803717c601e41a788eb08724d2c2288b170fb21f6c26c8cad0c5e061c626407993f6275c21a8897112a40fc81e88811106273c31887e11e8640144d689b7014606fc11c93d90a722e5201bc5a70a4e00dc1a7807903f6041406dc5b3086a1c3451992cf08a2260c342868b01c2036c3ec87cd0fae095c2014105984229c203cca4f17c624e449d83d4806f308c4c34011802222c401b8011011a1004082807882171e8c9d54105886a0bcc2d3854b06960d14835808f01363e540c380a3134a26841fb825d207e292443d40a3837e08e426c81eb07f226c204dc7010eee1e041ab4079911a223c4448439190a272c44088830c621f847a19005134e26cc0df8239258e4f649db8099172100de008808d080200dc21a82f30b4e22d42a5897d244a0d1481f83f512f625cc43d403793aa25fa008c037011a004430b8079069e111c91584510fb615f49a58b1315f60fdc1f18ea880f30fe41a78447245611443ec87db0f9a18bc4dd8923011e37c475885bb08523afc12e85190a2226ac5ea84f717b900461a785a7002208e40518079013611bc0828197177d04162d38f9512ca18bc36387db182e2d3204dcb53184a2ea203cc23907ee13649db8187034243440df8105128224fc5a9807904660f8c04d80691ea630b42b786390dde383a051c1bf0b4e0fe49ec93b903d6028c04c8187020a2f5403c8571276e47b45d441059f2a18bc3ed8fa880f3250449f8b9080230044214845d0a6606b41a78d90802304141a785a71842294445b88b3145e07ec38389c5086240141f1898501ba036c91487d90fb61f7435f86c30f9a18bc4dd87a5080610647ca871d06b219a48d687ab16ea3e14008882b04f201e4157410587ea0d3c6108a5103f61c1c218898508a2303c51c40c5813600aa01bc401011a27642d380c5006e26ba062c9d90e9a262438381fb0b4e03144e8888b10be155443440c5847206fc4ec8707113e227444c889b0a4e0fdc26c93b701a243440c381a1085e01dc095822d0b22165c10285bd0056141c04d809900ce4eac4f689b90dc21ba437686ef0ae218e480283e322fa3bdc76a8c570f763a243ec87db0fba358435f86c3079e1f5c4dd8801018a17b416b408d811a0544200810b029e052c80a810508721b9c4a88b1103ea16740dd8fdf17823d2440184f70b0a2edc28c8bbd0b4e14cc070893d09c1052e2008151011a053c085901502960412084c5170ae2021431c84671cbe1d7c2564105869e169c21c86e702ee07d47d881bb1fbe2e241f18f490eb61ddc40186850d0e243448485850e120f0c5b280e10a2e3fc47a284e103160424082846a82ef1b9c21c834f15f228a48028b770fb21f7c5988cad0ec21ca43418b2d0a2e3d1472f8103010a3d44593414b87ee0d3c2d3853308721b9c414842305b6097496b83170cce03648e7815302ee07d47ef8b890eb61ddc3418211030e0ecc1a983d904ee0b1419d8077029505de59884f7164e146459684672535054e288868b108a19920a7c14f178a40548ed8b38829f042c80a8b3903ea169c7a187850c5e201495f855d188e2dbc16d842325ae0974333831701b2304454e8757182613dc603410b8216310480a89ac821727ec80a89ad08761b9c7ef8b890fb2200c3459303200a27d42ae89b709ee108c16d825d25ae27ac18b866701b21d5c4f8408d82a2100404688b10b4e042c80a906b11122692085d015269a0d2c085906b1341042e1a2808f25ae199c6d9408d82a2100410a834f011a40549a587f3162502362008151042a40541fb834f011a4d2c1a78afb07c6305c3ed89231612108c753408d869e4d2c1fb8371069e14cc0bc8187011a2c24211825d05b64b5c1de83172426473c37a851922a22ca2046c8fb11fe0a141a7867312461f6c3ae884f1fae11441e483cb011a2ccc27b8b290a3205dc1d18b2e811b213c3ae80df0316065429385b10a221aac0a7815309de041c08587fd0f7a15c43a2808c82f30d3c29981791612108c12e82db25ae36446f783172426473c2dd81e30a322bbc594417991f623fc1a785a70ce6037c491836d041e1f6c3ae884f0b121c0c38287770ef61df43c08fd708a21e7c3d88875077e0f24181871902f217f41808b3309ee2ca42b885192066268c25193148603037c107877d0f620c0c180851113461aac0a7805b00661a249bd4215842a27448ed9015135d08562d39015135e1cc40fa934b0f0a0d2c1a2862f1372272410a82db08463f121eac5b30a4e06e42b986e711e21dac412843907ca3f841eb8621108e0f54359876d1eba32b42d389510b9a32020a8c1510eea10042b0863b12a2290c2d3834f1052108c37384390a660b6c2f7897103ea06ec7ef8fb11e92) (q (ReplayFast.packedGroup 6 0x142c424869d1b1d0c0650f8b131ef208fc3768547080a2ca40558aee84a309440d8c1b1143a4e6c58842519626287c59c825107a210840f9840084a32c4c2908b29029615d433884b6802301440a786db0d6e061c1b88251062a3de411f801107aa287450b85ad149500460088a1f16720c0458c431580a2053c128922b088e16ec225834f1be109461288f79047e1b6c35b818711ae0c541ea8a1d0b5a284218ac187143e2ce41f285ad062a138622a87db0c5e26ec80789630e390c5647e834b068a2bec584842308d5094636d86b7030e112c18a86db0d6e061c50f8b3907ca0942225c5bb0db61adc0c3835d135e0f544bb435d8db61adc0d382979e52147c29084dd154212d42e785d1052d053e02880110896053c21b81f526960d744b68c15069e4c8c4f0857912150d7630a83db2696311c2d6906b06ba2db40c3834f05ca27820a7cb3511ea23cc59b8961029e4d3457b834f068a27845bf808e889700442258b7b1385112e0288011166a286c4ea8b3688030fac51b883687a326bc4d6933113490ee61fb81a58db606943d681f121d20ee21d1c5ad06b90e3e6238b4c861f06dc1f585c88607142484c41b1a66228520a8c67701ca4b54894858709cd052e59793311619049e20b913d083904069d48a4481370d149a6407988722302028c0510022026c11c81b11ef2141c0808151024e01e40a5896708522e9c62883dd0605052e2148be3178a0d3c1ee814b0607482c0c386f70d6d049e0d8810102a210a40938239061d085622e822c824f08540939331139508564ec892113a106c64f08101036225b44b58bdf182a4e244e041b193c204040e488b103622f8204dc01100a2040410a809b06060e3c4b38a4f27360f542798ba6871f2f8c53881fb069e0f94218844b0fb618bc89a8c10860727ec4eb9399130d026e10a801100a2040404d8101060622c41c74127a5ea049a1c7c1b114a10c0e08089d506064bd41d1430387ca2d7c5ec409b80a2026c0c386b70db60c0c1e88988813716b4181898912fe10e404d430393aa0c0a04dc81b0136152a181c30313b1085600880510202085453684ef18290856008805113c2040410a89d5071d08560088051020208521c7c1b1149908560088be1060629ba080d015020105460d284d882030e3c08081510802138410a8a4308724ccc99787db0b1218bc89a8a64842b4e6c10a8bbc89c3261c9cd89ce88031b6c35b818708020c544c344018db6100435b415182020e3c458815113aa0f46998897c82a3235c36d86b7034e067c380820713aa4d340a88887068a25ec22282fb0ada14da1c7c9e1020223a410ac5ab01c20d3c10a4389888a04c44aa84fe8203405408043598d7a1e641c4410187a204041c783d106b204042708bc5069e06341f584550fb618bc10780e118211386103842189c2063421093d1031a0f942d685af069e115438a8c19017a2c1c3ec87db0aa22d9c03b81d90c5e0df4322820f15fa04dc60544e18b5a02f45df44218b5a306405e857518090d660808359071f29c42d680bd14cd0d6636d8f2908ca1adc0c383e506b20d3c60880e10a2e42b497e435987ca1b6c35b818704a316b405e87151fae2d9c3ed87dd07ea18bc4918fcf041e2e640e78423028a482a080c38f13f616bc10383c9131227441f589f306b22724338818d11360b6c25b857513da040435e921510e621bc3bf87c1041e0e2406c8251063504062d786d7088a235c29582070d6e45a48b5817b08422cac1ab87111eca1bac313848f020218ca25bc18d0b5a440c7cd84198b121862202c18d0b5a16bc295857522063e6c3b785890eda1dc44dd85250fee1c7435e86a50d461adc794916908ca05ec7d7438f8db61adc79489890b5e0f944fd852b040e41ec4f983590ce227242228423256a0e3c77443d1982a27841e1c5ad017a23a218ac34f06290f0636d93c2862b10e425b845082970f7421887af02961f642bc83148773460c37e41b1886216b438381b1069e48a44e2845101ba1f643ed87cd0c5e26ec20c8f950e3a0d6c9ba866d0d0106760ce81a302550df62958587098e0df42cf43578a5a3da4315856e817b03842fc92ae80a300440288b97078202f411d92ad09f20ee421c83c30a6a0d5c47b903d146a2d2a1e1ca6914ca138452f43b9914e086c2d68c8510f64bd43858404817b00440288b97078210e41dc8a6d17be02f40fd870d0e822f0a1dcc01111d216ac0288b9707824cc41e180bd077229321e0cb97047613e427792ad07ca10e41e083d109e71b6c9da44ef93aa4e645ef44e18872461a25bc7d9189e1f6a235c19f07ea09744fb91cb25b111762c881f31fd110060c383d588720f941e8d2f9079f3074227855f0aa640321e1c14f26622d2429a8a4080a30f0c1e78b97047610a461785af255a13e41e083d507a229c40288bc487a307ec11d83d10b5613e4329891887ab29445d480518a6a1f9402843c1885216bc29581c907ca382437b86b722d213741e082030ba2497489743cf87860f2e11d85af255a13e436d8fad0b9e17441cf92e1052d0f2629592e11f7d0f0e00888e9182a0f0c537853516da305c3ed89bb223640545f043c3802230545cb830317c10e8e3ed936c86b3288c3ed92ba86af06fc11b81a5271d0d2627f8020866f092c126833680a3014437b925f1f55) (ReplayFast.packedGroup 6 0x417c57983ed039e01dc89c92950dde1bec37a8f6b1b3e05ec8b4435980222c2c2ba8f3a852f00442f6407b802201ec5d98bb50b5a1c040fc89cd09f22ebc5d6850b0d1619c49d18bf083f300445d985ad017a2eb203dc0110392063403d81ad03f22ff414b89e309f22fe45f9850b20b22fac2908da7172e10a214bc07b002207e45fe8573031a004479d876d0c5e083c0708bf283f3074c3808193002240f45e68b630e02064c1e1407b83a601ec00883e103721b9c0fc89e309f208ec9568bf917e62fac2ba881083f306e4299818d00222fcc070820f0ef61df43e08fcf100e1d9c0e78beb00ee02045ad864515fa2fe42868f5506b242ea03dc1d30e0216b42d7801100f603749b289dd0dce19c40fb871d13be21a428d8cad03f21c8a06ec01101ba276c5f284f917ce07de28587ee81bb1c042d680110aea037427c81f713b903762ba87010b5a004406e8bef03ef3cec338861881bb15d4380868b0906430c2c1910280f7074c38085ad0b5e063400880bd128e252c373903d07c22f2410380dd17ca07dc5f7851b091a07e4391887b10fa18bc7e7807b039e25bc5ab41f98d0640d20fbc6e70e0207da06ec6e703721c042d9818d0aea03720fbc8530d16144443d887d06fa3f3c86085511e75037679d91030ed61db42c181f703f232b44128525052e1c8c30e84870d821b1406e882c83a7004460081d317fe10662b991ec83a700446008011031a06e41f085af0b5a139c4f2936517ea2fb4338857503a610647fd44e780220e1e2d68355817a2fd217fc0110a7d08ce28b85f9160506762be80110a9615340df8239020208540ce8233085e4d4411781310b2216f428382ff087e2e9217fd03d00222f345e586c7137e21a48304233846600445d285ff175908ce00890d9207a21ec5e689bb0d8e41820cec355047206fc2d7819d245e10bc9a882ff04650d560088931207a249210ac011179e40f45d9419d802243640ce8cad26a62e920cec5ad047206fc008903d21b224d4498887b0c5e26ec83086bd0d6e067410a410180222ed4600895b17a20d542aa8bff0d8e222c080886f085e1f0427383db070d15560088bb517a249f44ae895b047206fc2d7922f046610bc2aa454d802215322bec57d202a00445858b23164a1b9c38085850e461a0c2f785fd16423db42b88b1b10a6415c58f45fd8e0216b40088f790a0e214c58f814b13522c7407086710bf21c741d1821710e6061c404929123a917be80a8011047a26a42f6c5ad0b9b02f458e45858e0216b4008887b13761c743388b1c8afb004450c8011172e26042b0ca5b0b5a00442afc0bd14a9155666b87cd26a5153658a8b25207a2c2a2a5c011148e28ec81e8a5c8a8f30045fc8b9317e5115e053852b25fe029c83a845721bd14de61f887a85f7081c17d45358e0248da296c5a70b5623a2277c439227d139e9a882ff01a113869608170896f061c44242e385c61072253c79d2709126e286885a88d7110c3e3403f807e1ab212bc76522c508de11b825688bf159c483444b8066126a210c5a711dd101e2f988ba880b095c2a644018b524a621ead2ed21490f463d49324874716a4877439388be1da21c7c07719b10d762d687ec86af441c9d6813d18bd043608689ee863f3cdc95943158cee0b92182c87d19010c0e81f8cad26a50c0634584a71eb50b962d680e525324b0a14bc5ad0c5e26ec9e4867e84ab456c8b9831a84a3132418141b18806101c38e41a3869e4f7a0bbd2812429053e1a58639060904062d6861080a316ec7844011829e0144008810102ee16bc48f81a3275232ac4e741a39e861e34441843702964ea45e28d77178105de7a1878d110606ec21b85af123e0e8c9a48c85275218540c3834f07b60e3c17289d0820304042d7891f16722c44373843907ba4ccc3ec8cad227e2cc40a583d1069e05dc1fc84f7072648820a5c23d108504062d7891f02021af466e8b1307ba068c1e886f70dea052a0d1c5ad0345052e2d7823d2052052c7bc8e0f1c122ca433892150a3e18e4708886916662bec7bb81d90992120c05392fa820316b408083d1034702f40a541018d6e068c11e82971ef1004600881b102024ea45bd8a42820341ac5bd81008363053c0288011036248ac36d86b7034e061c79481f51e860e8c3c2878713d218bc7e787d9200a4c0c2ae8301092e094499185b50af2293c5eb821101c20952128cf430f0e3f3c1d181bb062a0942180c3010b6a293c7258bd2836306c47bc823f026a1b6c35b81a7030e3ca446b85af086e3d0c1d1878713d23f3c3ec9005260615742118315063e125c12a88af08d628b212acf430f0a18bc0fa8437264615e410880db0f0e3f3c1f28fb10f8e073c02e9195005e095218fc42310ce2a848b2431596de0c041fa90b901564772180ca711c96301a0d8c6db0d6e069c0c38f290b7606c40fa85af086e06ec7a1878513d218bc3ec930307461574128932301b615e4345821101b20c048f392a318110c06211847b15420b6c18f425193f618dc60841b18b760d72008c0510022053c12881b11626287c59c83dd031a16b42708b13143e06341ee83010d6e1bdc37a8d9b0d4e3672180c34b15f62ce447e8a1f16263de411f88d70b5e14ac1808f2922d21194029817b02fa2cbc85c83c90ce212dc2a8857516521b5c82f8b3306ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4dc07346338c960e2c7fe93428c5b4e644ba461da6222b4a218c61d086210e4563461d957a10fc56946199302294c0428a248c2f42fc7ec4615940a16d45074611a6022af42208ad28173446c87e80b88bfb16a499545ef963a19c459144338bde2fd42198bd88bf3110421d8bce8bdf10ec2208bc88bdb17b42ae867515bd17b63398afe875b0eb41d58faa8b0b00442d585ad17e50ea60088bfd11d20ea4590457f847a02a4290873e823308f41dc8185268a081c08c89488aab28845f9454ba3422c720d8c1fb0b5a40fc21f887b0c5e1f3c4dd81b1042d132e27c8bf917e605e6264868b0a1601ea08ccb8309f206fc8688119045a01dc0bc810312a6250c162894e88b315cc0c7852703f616cc81f90c310f6120c244862f1eba209c10b8421099600ec22c453797960d64278c50b2745139e88d91e510d1135e2ff88e8846716b433880e1046510f60c7852703f616b488d886910e61f5c3bf8821042e135c21042e5837217d40e8876716ba01dc4308bec842b00442ff8b1c83a740fc21f843c81bb40fc21f853680f716cc413880f10f64e84278400f801e387201ec3df00f6037401e418d8086428206ec0dd039200440c681ad1762063c0e9418d802203745da8bb303920bac339818d175a19f40e98fb501ca34d20c6c01117661c042d6818723aa11940a88bac81bb072406e81ad031a00440e9c2eb0a8e139a06ec5af031a074c2a582e5042a1c041b6854d26ca03722a5c1d3031a00442a58b230e0248dc439877f041e039458e42e5972e15320e9c0111802074c59281f50ce60b945fa43df807a0bac216410185d604021e1c79321b106760fa81978ea64b0a07fc0df147901ee03d803d033a0bac008867d0a8e0f0c2aa82eb085a00441ef8bfd17e6065c0728dab01fe34d21efc52d102d0f0e00882eb085a15342a383c307be16b440b454d85d600442a6457d8b5a19cc40b4555a0d62eca2a6c0fd080219f469a85478ce619d45f944e78cfa36aa25bca5503ee295a206cbad08ce2eaa200c01101be03944ee41019a16448c9708f9680f700f403d801114ba04040088bb503ea0bac600842d0b5a10045ff8197042e1e0443a92b88803004460085ad020207d417585af0ce6139c4f2902917ea19f42008d35096e085a080c01101ca2fd203dc011164a297480a801114ba0404592403d80f600f42a3801120d610340c68bb28a9706342064547807a01ec0088bb518020f840c681b7039207d410d80110b5a10647fd883720aa2ffc2ba877700ee16bc5f689e9211e040c2a392ad23ce2fd44f2885d17f5151e008823f0b7605b406c8bf50ce21002292c2dd0c5a0cf226ec187081b07d41f68fdf0eee403a205c6ff07db110c991431f8a560c7a01ec07b007a00445d9906b176906561a68194871f02f45e443118b5e13741cf86fc839747945e6403d802214fc0e5803d07860c444ab840d07da278c11e83df071e02a42908fe703e215ac39e8393097d0e3e1ef8bfd17e608f45f5864326d2144c2338bf90a3e3c02188c0110a7e072c835803c84ab47949a9403d80222974600803d0dee1bec1fc8b5d09ce279411e8bf504aa02a429092ad120244e42628bff17f603dc48d86c70a160e3c667425597ea19c45f685130c723c447848f150b6e1b1c3ea8bfe807b004460085ad14ba102c4f2825518022fd4338823d1dd2492c01e80a90a423f9c95681f10ad6447425f403d97ea19c4774823d12ba256c5f685131dca147c5fd84c9007a437c9f680a7030e06f40e088a1260a2ffc0818310807b2fb45ae803d0c723b9a205c01114ba095490585190a222fb45fd84f716ba0d3475341cb839610342054487a0d62fca206c0110df60f0c1f683f920d6278c5ad84430dce08f45f983df17fa065c2068beb0152240489c8bf908af1204865440d88864da4289863914622fe4240851f0b7a3c842c6911887bf2fcc11e814b255a0f7a205c01114ba30040fa86f70df60fe427389e500222fd411e8b5d081602a4290890122724ab42628bfb01ee49ac2858dbe881700445fa867117da193431c8bff1c6a16bc3ea43df97d64da45fc41cb802214fc0e5825507860fb4835895912ae278c22183df047a2d6c9f680a7037a070422b920124a909560088c0112b629744ae85ad07be2d7427389e5047a437c9f680a717ea061c0de81c10ce2480498281730206141c28f852106222fec5f6872f17fd072e12a83c30886072a204c68b16f1072e1f680110a7e41ac4f1823d1c1600445f9823d12ae2564214840b081a10240e58bfd08ae147c56e8beb0c86144c840445797e608f45fc8547230e040c5f580a9080f14840b843ed83ea004483586c917e50f0e008906b14b50956008853f08520ff46008a5d09ce279411e8bf50ce20b6c12a431197ea08f40a592ad1ef22fec5f6850709920944407880513764aac26f4255985a37747088ded1eee492c1888cfb1b7220c43d58f9916ea1ecc20383511c1e0a1414386ef26fa37320e5c23d0b5e4ab47bc845707921f9412a92a503962d0c0f7437d86fa26d404389da86fb020c0408b5486b34cf45e542e39eca0b8a14bc18f025901ee03d819c839f143c2bf407b8022072403d8b0b16462c940c685ad0e02064c590852b0b5e0a5c4d48b1d0ce207dc38e8b1f10e61dfc2e0883703e60f241ac8b1b091a) (ReplayFast.packedGroup 6 0x1c04319886910e632b440484b5162a108c29f80e50dce214c3918b1f0d06048c2138f4f098e2c6c28984e4896b2c7431988730efe1c042d9843d16424b9c43543ad972e08ec27c85ad24fa0eb45fa894717922fbc0e9835b207e1a2c43d89bb265619b422c84d71ef24ab428389c717c90eb693e823b09f216b445386710a6e1c742d7886b0db60eb47bc8f29255a21cc1d081a70a0e11947b98aa1096a202426f85d10ba6175c66284c9264a2d6229bd27d09f216b4338871d10d21d9429b8bd08ecb13e42d681fb0eca2fec5ff87698a4e162a3b2c5b3087a135a2feca7b15962b4c27c86710bfa1c04566861d09e313c44344341820a1cfc1a084230ebd0d0629f867d01fa19cc2008d2d07ea0d04694475f8b5a1d4c05e8bf5179206e481f887d195a3f3c9a9900309ad1d4e4f289dd0bfe274a39fca7b15962b4c319870110d232b43738853207e43643918acd157a10bc341813122c216ec8a9473d8b5249d238dc437043d1b8e21b81bb043d0f5e53f911b14f1087e339834526060f5c10f457b8d16282a2bbc011269a0d3c9988990885b4cc450143d78af64562187d34d04a300441a2834f131d08be008934d069e264c2da898a834700441a5834f131904160d18011045e229c1eb8429085a2e5c08288e515762a1c570830f141e08f421b838315ce142c0bb87db101e401454d90e127da07040bd93052402040c0b982510a422b620bbc9bb02ee1cfa187c6710b520fac21b92b7061d041600887010e6629fc55a868514121cf411e814b255a3de456d8ad50a0e31c437381050d16120c43d834b218226ec54985770e360fe435e90d306210f5e453801107ae1b8c4728a8715c21d4c50783f7047a434c98983b903de07c4575856b0382061c0d083af0afe00ac37e8ad90c6a144c94992e915cd1d4e0088ae1036e02e45638423155a10dc1f292768dc70044380873311a229fc21d89d5141208f41dc88e918e2169443d888313761f8499590050bda2dfc54943d7802213e411d83d715c22b9c264850b172e004433885a9158e446c439880909ca036484343d78d9200443998a090e6608ec00881b907ca321421c887d11061f143f083d7200a499c13b8a93126e10aa117c1a3002208bc37187530ebe2a1c570899f0b5219c41a78437186a4564228475f802222c43aec73313311d4e00886c9141e2824399cd810c651b8e0d180110dc62b844cf86710a2e0d3c3a089bb0e5a104c90a8aeb0a7622a2371c22f0346004438086e3084622c44c789990ea64a82371c0111162264c4cc8753223508be0d184290dc61ccc3ad822f13761cb439f422f840e00443ed887b190a283c0df822f04724f64217900515351d6e0088ae1156a26643a6c34f02091cce0d187330e9a1cfc3a9c9bb0e811d360d187330e5a1d0643d87db00220f946428fd7133d1cce0088ae1156a1c041f58b708dc70044371873d0ce21cfc439887110ea208442887e10e662a1c53b898b1506257c1a785170d8e2a0435782fd0c6a2bf453e473f802218cc90a8abb0d8e2baa39ec01115c22ad444488e88dc70044371872d10f61cf46428a868e7b1cb43ed87338ce216a4008843708a20d3c372472d802226ec0bb86330a2e267a372c817133d05de33889bb02ee104a371c01115c24cc455a468580222b8446988cf14fe101c55a4413900a26ec7bd40d588260352203c43b080d19d66428439117d18ce33885fc820b321421c81048b1319c443d89bb0bf9101e319857b061d068e2c4801115da068c20385c9a02a2a12203c01115da10ec2c485c9047a2b7c373838315ca4da420391fa8b930044576843b133a0d3c9cb41a38022238c46f842b08522b143648435150a068c51a8b7f1531068e00881a3133916260088a0d15da0f3c542858907ca00442e48b97133917260088aed08ab0d3c22a87d9195a004437384390e5a2ddc3948ad7144e2b922c4c01108d32bb4227d3991589101e56b8103080d0f3e1f281fd887606dc00888e111ba486c2e4844f0aa61b8c372857b0b0e16240fe81ff0fb21f6c3ee83cf13d24cdc3c488051f9e4c7c57286830d0a075c081805b00623d4483e8ad708d22b7a276c5170cea13b2398d30b0d6d1b2611c86c88aab07d438092d50aa91c563c1853e8e2707d47a4470b94ba1c1652d906b14311c0e2d986e721663212379c5a911d11ba60a0814718c905160a28ce68daf2c8c9168bce8d9307a41d090d08d8b06dc21d84510fba3f3c9f1921a8d5b405c28046878d5a1a1a360d2311f011a1e7848cc909463c02231c04704e511860e1931c86931184231834886cf005c1b3428b85161a1c74046898d12394c65882a51d6d19fe152867e8d7f0194436428b8d0e0a2c72946b38c0e20f2356c6ad1e06129466346ad893a127c665437f86fe39741ba8d8c86ff0dcc1bf8d9485170a2c658423583be15ba0c6cedb1cd60de46d340f1a0f208d2076c18d0599000e076800301e101ae035813284fb3e6413e463b8c5218ea344c68919360aac7364689853e0a74665468797460a741438ca68d03125c291467f89461c4a23dc49708f503ee24b849f01f63c1233bc1651c3919a625d864a8ccb00cc895844a8ca7010c0b191b68c9f001404540e9817604ec074464d8b861e3c120464b8c460b0483140e9893a136c2f880e88c771bcc9be46378176)) (q (ReplayFast.packedGroup 6 0x2c6c94a8b1e85e704142a3803d03ea084c5fa80e5062a4b0c5ff83a30ae6063c17988390a162fb4232929517f5084e2c2932b10e61dfc1098187031e21ac1d441cb807a06c4006823b01a604142c280d50326072c082927d226209520c9c1f510d221cc4f4877f226e084c0c3818f10d6064c5ff400d81a606c40068105007a0ebc211853f0cfa151c6498395172e14fc2a3867d1926061c2c28383164630041d0830a8707151c64981870b0a0efc5928b1d0e020394373891d07062c7a1dfc58506160efc70143af8362034c08283af09f20f846008bcf17e62fe4265870d0d161324285855887c306c406983af001a0f6c082927d0b0a229c01e835b0a5616bc43586db1ef24ab40c381a71f5a0c442e885d724ba15b4370905d19b610bc73290870b3e03640f982170eee1e046568875211617e438e435ba4fa13e429b8bf51792251c5f788e903a61a2c2b9818f06b615043618458875f161401e810501aa0ebc0e5cc01179e072c17a878906150ebe0fa8585020a49f412a86710e3a21a443989e90efe3e9484740d5807a2c9459184b51629034e0d8800d07b6041401e80d3047643443ba8a5a81a706c408280d3047a1c2a069c03d020a034c211853f01aa286452e857d14b50c6e6548868845716145928b1d0a961c040a840d5836200f400683db0c3e07c40d0857f21a60ebc37e81ef0382159c1d59313020a108c29f867d114e08ac015842525ca16dc28f80d50ea9034e0d881050856034c50c8a5d14b6218c52a40d3914e00f400683db03e2434c0f7861f26260eac1d781a103821bf42bf81f1034208ac5bf9201005605a40698035063508ae2eb85df0f52191a0d8c1050362086c115873f15a10b961f08ab0845706c40068105007a1b2411589e3130227944ee86710c6621cc3bf82e508461d4a172c53f01fa19f42008c73039a083a115c03d0362003408282e5084614fc06f855f01fa19f42a38d0318e616ec0e68d3d19e604fc1ca8cef1a5608ac3cd455f820a00f40d886c90ac113762d6855e85cb06c408284dd007a0414172886b030e1c4c390c1fb0b0a084c3bb8cad207e0d5460042e5801a0f6c08282e50e272f3c1c7c5ad071d0b961728bff09ae2ff2172c58503f615cc0c7872104261af43bb877b1f9e1e7c210846520820b9226ec03d0d921d9452d41b1820a06c4568810503621cc456941b187be04140d88a7b07732b4c3c68ad086bb2b4c55e91e510d20ee20d8c35d036204146008b2320e613721aec1050efa16b408285cd020a1c4c211853f06ba1e0443a88770a6a2fd2389c1b1020a21dc12a466d83ea2c520d8c1b1047e0414336878313c519b6082877d020a16b405e838797ea06d68358b1c836304140d889e30f06296a0d8c00d07b604142d6866d0c3e07c40f78187075606d40d8836d870e27920d8c7010362108c29f867306da185a0d8c42b233e1c040d886e70e262c523cdc3bf1a7513d627a90448ef334fc66f81431d951cde6e38e07070a36da30bc9a913ca278c4f08b3d0b4a244a2fcc67117e9072e0e58c008743110c59141cb8bf22c8a0c9cb2108822f32006c3a1020a1e6c50381cb15622b4c30b842915a21c040c98acf001a08ec398c78d14f5003656885b90b76281c4ca823f040e00345648acb079219c428b81f71de62b3437d8afc801b14640418779193e1cdc0064617820a0e84569879b140e072c558842915a21c040c98acf1ef2185c28f8acb03ee2b3230bca0715622b443808193159e3de428385af132a185c53d820703721e8c56691e715960f2456486710c6648342ba808310e61bdc2e087308c2f26542d78a07036e1e8c56691e715962b2430b86328f4707dc565479d940e2b4c55887c915791e6e08281cb07422b4c2148ad10f330b443f1878d90c62b2a168c2d110f626ec1dcc63315950b46373908b167a10bc1688a7a8743072c1ef4341a26a2fca118d14f0461072e08281cb15a230041a083a107722c8c2c9c4f917e62fe434584c90a162e5c5e7870d099615662ab85592181132e2c281fb0e1a132a1dcca5b09ba06dc0fa8f9287431b241fb823d17e62c8c0f890d3077206841d786fd17fa15fc22187bf17d6461c289846717f2147c7764341839604146008ad113c61e0c52d834108462f3c1d08bfd0db63ca4232858517e6145c2c98b00874307ec2d3818f15110d064f18ad10a7e037c0dc834117fa21ac1d0867d01fa151c696478989e62ff226ecbfd09ba21aa3c1c10518022b4436483f716461e0c2dc891f17fa169c38a84230b6a2f3a38acad103ea1c523c1c4dd03e11df64d4906b13c91de628c808319810d060c78e5b2005072e1a081050ede072c8358bf48397072c3b781f510c629741fb887713ca08f41dc81f117fe061c0d0857f05e62fb23b7c76f1595072e0e5877884ab2fd42198bc908e2095447441cb8b5219c43b781f50396108c29f80e525aa0c5417b870117fd072e0fa81b724fa1c7443488730efe17041099003030e21ac0e58bfe8ef32b2c243c48717e91dbe4318ad286830d04082876f0eea28645928b1d047a0fdc31983b903e221cc59081870342208488a857f16351dd636484f914ba29544af8a5689e318cc34584f08edf041439f85ad0eca2c7405e89a88ecb16b4364866d94aa0eb605e8980868304141a085fd0b5a0eb45928b1d0bde) (ReplayFast.packedGroup 6 0x61c0c7886b11d202f44f040d581ba026c03385ad01aa0f2c1ad40dd813616b406e875f0ea602f40c9c3e716ad03760c9842b07ea09743a980dd0429064e006807713ca2f440fd81b901fa03145ff41778ae6063c0e840c590d6061c390409b8b5a019c01a8a1914ba1c0404d84230a7e48dc4348a55195a214c52b84f90759026e01a8a5d00ce28642d68a4703f6026c27c8a57096e29543b484d6813713744c0406780ce026c0bb80c502ee06dc033809b0022086c4ea8abb07d61a14338873c82ef026c0338011006a28342168a0e818b004455c8aed07d607f204dc09b018a019c04d814f80220f3c57640c5836e019c00880c50846275438d8aac818b019c00880c508fe2b1a062c9d500cd026e0338011006a28340338011006a283c062842301362802062c03500ce004430a4067818a019c01e876e818b0ee406281f5084614fc01a800d00ee053c5f981971801053e0fa814f14ba2fd40db831501fa2ffa0a7c54703ea086c08cc70104264b5452a40fd8ae63f1c0c787d0818b0314214821b006a03f46008a5d17a216b40c9911b04a903f6214821b006a003403b906b14b62f3c0db86d705ea47942a98bfd0ed63fdc43540c586ba2b4201ac03508520314006807701fa029c0548011029e2ae45768adf02322a6456b843b07d20d2c2898639089a0c043ee8ae50fea052c57482090ae212b20a7c011172e06740a78a7314fa05dc53f419d80222b8454d8ad902ef19c41a585130c7205dc94e414f847a1c0421d814f0a3e052c2de858d0b42079c3198869195a067439341e780222ad454988e907d20d2c363844d1ffa0e2a0a7c7010022053c4af8633156e2a5443a83e906963ffa0a7c011156a2b6c549868b07d2045e1a5839681fb00d421480c5002203f408c81170eba267a08cc0110b91045e0088117202a2a1a08bc75b190a042c43d40fd802203f44ce89990ce216a437240fd802203f43ec81171fbe2bb208bc0fd0fb6004408588b115c1042e28b817681fb0d3c21b845081a34d3454340c5806a10a403383df0f322b4a033c03d15a100d601a800d00ee019c00880c5114e029c04e80a9047a03f41fb93b715da237c5748a9915ae2b7c7f2834b0c72144c3dd8301030e2b940f5851f09a2045c42540c5806a019c008800d018a08e41fb84d9276e237c47180d1008a40540088ac5085e238c46f8aed037e04ac51a822d07522a62062c067002200d4576899d150a0d3c9ce4067806a003403b80c500ce229c05380a9047a0fdc9db8c0112ae2d6c5f58bf31fca18e428984670ae21eec25681870fe207ac0ec856b1eb64baa033c03515a2019c80a803515a2019c11c80c50b4e00341fb84d9276e30045e7895912ae278c0688187008a1c340fd842f17e6038410b8777195a21143928bf90dc2042a033c0c50b4e019c2118c0113c61c5459140c5818e2ff2033cc01179e16d45914035801a031403380a7015203f484b8035084619f41fb811900222bac56c85ed15c22a6c23383e31ddd046629f8bff16ba2fd45f6867308ce144c31c8413109e499201ac23d006a00445638ad915c22a6c289814e806b2ffc5ae8bf517da119c33886391c5200d471540fd847a02a42d781e70349019e033901500ce108c06280fd00222ab43718a8680cf03140068119047206fc1fb93b709b201141d5822b0022239c472812b045a165c102802b00ce4eac04c86ef05122a6a115c1bf047200344ad895d025608b42cb82050056019c9d580990dde19bc5ae411981fa00449158ac7150e267c100834f186503f61b68ad2818b0fdc06380c5114e03f4211822b268a04643998394845708f400680a9045617b416883370b7a16846d94337801a029c11e80a904560b4490f85ed0cfa141c90c422b802214fc2aa822a81fb08f49db80fd114e4d141ca87330bfe24c207ec42b001a08f4049809d014e229c223833701f9041651a8abe81fb03f408281231de10cde453815d020b0cdc292802a81fb455c27040c78b5e247a062c0c50846031c11c85bb01fa19f41c785ed07463604082808e87472b2c29f84ed13290e3e00885ad0a7e151c2aa85cd0c2d031e21180fd018e17b41688d810c662a94082c70125420412063c67d002214fc2a384011a05031606380c4842b00441c740c784720852062c21509b2061c1d1842f018a0d640638011157e08ce1e18632818f2af41198bc8818b0e8c10a842f09ae003426c8045276e031400881bf207e28d443d89bb0c660e5446a8a930256101416b40c5801a13640228187037e086c9db83f70e7e1d4c1198395129a04ac81f822d018e08140628be4875f2b0c0088bcc875302647b043a387ee08541d1863310d232b481f8c85126a24c406843a3872a03444a6801111a90e564a4801111a108be5908011150508561178395042a40fc3c983d6872b16d4117c22f07072c540088a7886b3274c0088992845f08bc18dd06b15790bce4d480111315072e58d801114f906c64ed8011132d0676341842681a72ffc38080d282a32f445e4835927462f2a069cbff11d2034c5fb4105a656169447440d38d162e2c319400d820a00340d88ad315a21c0456585fd063618ca006c1b1001a08ec0698105007a072c211853f02a22c8c600819d17e5054608285470b0a00f41798b25163a1c0410980e502a211f423285130a16))) (q (q (ReplayFast.packedGroup 6 0x220439443df87be023a0ebc29103ad14e63e1844d887245320f5c1bf07e614e40f5844d033600842bbceeb0055159e2ae86fc84fb103c13e42e38cc213a200dc01b05c5082e00d820a87bf006c1ef4129803604a2118c01b0461158600d86c08abf006c9f040f1803603c21e0c01b0781157600d86ea8ab3006c87242fb80360bea2aac01b20f1154e00d8b4287ab006c1ea455180364e9a2a5c01b2055150600d8b4487a3006c1e8453f8036480229bc01b1075109600d84248a6b006c7c0452980363fca144c01b0511149600d8f648a1b006c7b144ed80363d9a274c01b0bd100ae00d802a83130c840c442db85b6023a1bacb1d002229fa1b9c3730b7e0dd21b9cd7b1afa0dcc6ba44dd8c124ce21f8c32502d1081610283f089ab30dc2cf431d8022231a18cc319063a1374008933111bd0c764ad801111c90c6601e88ca85ff093412484e92246023a177c3190a52023a132c7dd1f9e1f6465689e920a6429c810425180360934832401b914e006a0ffc70123a1064624e8cd48037064400d85e30baa224c4668959001a253433c89148323004447188d50e66239a0c4cd0b011d009e177831d011d006e00d802701f1047613283ce80c31c042b9852707ca11ac3818f4b144232bc0308621031206440ff873b2331023e17f808f0cfa17b41c7408f8a1a2a9c1288a9f155a14fc2768a750a0e023c2898aa4811f023c26a8aa3047a417c500878b243e0fbc9f28683023914362858aa489db2e5c0474251811e094453a823b09f213542878aa684a314fc2ae808f154a144c05c8a01047a1352047c53f155a09442ae8701011e01e450044ad895a12d2270c01115b5137649280111185135e48280111179132e579801114e512de1de8ec51d9a1a5c76743bd877a1a8434d8ed0877b0ef476344b59b1e1a7c3528f30895b1a743538f2e895309e419e41cb8aea072a23ecf5d0c5e4f1c986842088d307d440e913688b3142c1d9868b109a1aa222ac5130c72171203dc68b00f509e6091827888a310ac89b42cb8c7e0b2a227c6a11d6d106e4518f9d07a5082e10582e39eca1094015841b06ca0b8a226c099160910b617a817f05cd0ed61da9076885706dc3c38fcf02ed0efe1df93be8853099c8a244238ad607ba209c0870f7510160db850d2106198c3b5855103ad0d9e1b38c0287770e947d5420b8416008c1dd4401803e0daa1f4c1bb08863f4459e43e18526321a1bcce6906f23b621bacdb706ea36e21efc321063a09ac2e54075825e01d21ebc047008a0bd21dbc1a1076d0f3e36c82f480eb124c03a43cb810a31220c5c18b25e5074e1a981d28787093c12482e6877f1bbc7ea43bd8d2a3b221ddc2e10cb90ee61fa82f4876f098c17a43b58d7a0d4c17e43b38a162e6a1d6c2b90c7501460068050875700348bf43a9801a47da1d1d25b05750e3e0069216871700349074349801a482a0e2c34903890db61a48f46833b00440ce435d8b5e1f921adc02f0c6d0d560069260866f003492b4315801a464a187c23921a10c0600683ba85fb00341db42f5801a0ef2173c00d07690b4600683b2851300347fa4109869a042212ac00d244d08ae006921282570034908402182620084095421b801a09a41de804b062d085e38882e684272a1c0088b24841f004456342058f961d22100cc0100222bb20fec5a90b15079e23385091c4d072e1f39272833b0f941ee8a02832f1c3499741198fe212a2085c6bd05f90416380870d158903f61008abc81cb00441a840df95ca00445fc40dd9646004454240d5a456467a068c1f5036e03f205ec5a50de502c6264868b10b1026e43c80350161019e8ce833c806b01940348f6e801b02f404d8067006a00340688011141a2bb454284f915ca2b7c06a8b9715890356285868b002210d43868969274621fc3ec88131eb62b5c0558a9907de409a068c09b006a00340688b9709f2004403b80d5141e2b9c5708ac70a16446c218886910e621d41f281d90ff21f842269005153602ac56c857521ce1a7481640d589f20044380873314122b6c0088abf086a04140e78a9301562b52068c06701360044543809b0022019c01a89d513f902f605e809b00ce034400880d515da039454240d5802215dc4cf874102162b82068c09b002200d45068a0312ea1d3450740bd8136004403380bd01aa037421180d101be2bb4072c99d07ca115206fc011061e1d043968ae081a3094400880d1150903764358187017a026c008800d00ee10c406e89d5089d0376008899f1f160f9480540d5817a026c008800d00ee0354211825101ba2bb4574857317390376008830f133e2bac556857307ca06e4824921c81ab02f404d801108d2026c05e8011001a01dc4ea899f15d615cc00884311f160f940dc9048818b19cc6d940bd806a026c0088975002228344588a0e8137026c56883df013602f40338b230b26300205ec09b006a003403b8a5b13c602f45e784230a7e0d1c06f81b9018a2ff4435818717e6145c4d140c58ae6063c3e8820e817b278c00680bd018a2ff205ec1fb14b601dc0dc80fc8137026c033873e81370f7c033803501aa108c04d853f172e19cc2d68b250e0214d43738869195a214c3918b1f0d06048c7a88b1d0232072c072851308f9026e06a809b084614fc2d68401017a083c3c088750a6a0d544f240bd8b5a) (ReplayFast.packedGroup 6 0xa6424b8f9f1e091d76006875b82ca1d563538f0a8ea700343a9800d0e82055c0138f0b1d720cb434f8f168ea7057c70e474d82ce38723a4c6fb1dd11d060068e1c8a9b00342a6473f89e2447c8f48d028e7b00444cf901506b21c346408011133240541ac887b1376446c4ce4687801a1a1a0c6c00d03191cee0068e1a801f00340074739801a1e5239bc00d031119b60068026807f00346d58f19007e3c1230fc61f0cd9118e15e84628c7700e431d4735a0d62d6a0d8c51f0a3606c2399ceb5137a3aea2ebc5d70bca19e432e473195262a5454c895f15351cbe1b7836b05c209a4015472d95a6110c53d41918322334c78e84a31e4106460c88cd1094a3c7a0c8c49f032117e615e85f88e530a34743444f8e521a9422747299e121a8c75a47259d723c4434e8f168c6f4fbc6f7437386e61bdc31b4721a4fa1c345e7466d99861cd464c40fd81fa07ec33640fd81fa29ea38dc0a7228909d6026860704e91c560df844684bf03d412f44598e0219c422c46f38de62b32389cbaf0a2227322acc5550ab109be15f826e8dd7038437546c9800a46ea1a3c347068a0bea32ec249049a0bba2f6c6f121a50ace15991ae8a8f2b2c2858acc8a0b295c2858a5489e3151c00885ec86db144428c8be685f727944ca82fb0d9226a2094c129247600aa188c23903d50bee17d89e10622279217dc9e305f61c6a188c53313c61c044ee850509e2277a17dc9e513ba0bec4ef81f713c50bee11c82fb0e2a274c28d85af132a224434289cd088a04c47c4836c85f714744ee89951122276c2ba85130cba21f47e78f3b039627344da886b0db60fd4389819f034e0c4417d89d28cbb277481f89d313c6081c2d7867107920e2a282c9dd13ca26542ff89d30dce19c438089e1202a14740dc818f0cba1c8c8458683085e04c42828f5122c2131c4ed8507114119764f0887b10fa3d747e7842102ee119494f865c8e3727744f285ff13a61c044f291f31b6a040c4ef84091fba214a389c87b0c5e32b44ca81fb0e26278a38ac51d13ca26540fd89e3207e21ec656862f0e274d4c7e389e08e1704a412b43a187423002379c01115ca4cc4573437d816e0df4005437f86fe49c2375c67123c10a5665882951d4d1ba6330865505dd159646f801112ad147628e898085f715b417d42d38aca0b4a2bdc57b141d0ab61568c968dcb1a6c3538eba825f124c09784fe8dc71bbc9bf46e188ae2ac236fc457007a2ac236ac32705dd1ab621d8fdf0fb2408a33ed115103e1d5a2c0c4810a05115e0088ab515762ae464288830fc221fc42886e70cfa1c042c08a77087632bc80281031516115c4c8859d069e416c9428ab688af1914290905f01562adc22b84c28cfb004455d8ab90cfa22c44c8467d80222acc2c08a77157604d436a86830d162adc091851f0a061ab4240867d0daf15d42b346d580222aec55c87010b0229dc21d872710f626ec3198ab489df1b9c277458180221b5455b84f913220d3c2c08a0300222aec33a8ab88dab004455a80111572257c55d4581a02a12dc0088abb207e21ec4dd8ab522362ae22b3c1bb0b01026e2d7809a883710b420d43c38786159a1e5c51907951b2e9b183168b07142439741cb8372072a2b0c1570ee501b6125806c85c70934171411d87ea04721dbc3f3076d0c5e891831687870f0c18c4477849e1ad4274445b801a1b2a1f4c00d0ac1091e23b926b21d60622030c5730daa0f941f4845b048e01822c0c6d70b0616041f646d78b661b9c4008b848dab28842c187028b1f163c3da426584ca114a364d06b13c51a161b8803c8c332b5c0088bea86fb0df430c4617807a2b22128c06304a112860c784688643185c1908ce1028e3512190c14126ed04fe2508df51a8e04f4647413b827e0024342813b18f5097e12f83208cfb280c11e8990828b04fc005813b0cfa31ea09fc13f02891b0e36a91e280db0324036802a8d83109420f46858cfa1b7c004459f98aa167a33ec6df0dd10b8e31182e28cdf3dfc87040b5892e02d2331ce770946328a32ec9e113b6119c4ee42e5853632e209dc141027631aa09fc13f05c905166768149028918ee8958d0c8c6f1cdc8ec8d868c3f180c30f82a51ca118861fc81ac8c3f0aac30146179bea340409c8d468a3b00444ba4393815214742468901246612fc37d83928c2b004450745fd8066094a25bcaaf00222e92172c6df19da04dc692419d833a0b9450344b58aaa08b2256c4b7095a1a8c25a4295852a3a02047c87d0f8a113200dc01b011d082e105808e8b474504047421b8436023a175c2eb0b4517e617591bc8bdb0bac2f6435586aa023a2f4c92d011d0cde19b808e8bc7240c047426d85d609b22efc2eb0e7109be175826e8bab40e404745cda472023a2e5d149011d17268b2808e8b8b443404745bfa2ce023a2c9d2d7011d162e858808e8a7f14fc047446ba1ae023a1dac2eb237d09c6175827086270c4c047425f84be023a134c269011d09d61758274860f0c1c047430d861a023a184c309011d0b7e16f808e85bb0b74047425d84ba023a190c321011d0986130808e84d709ac0474317862e023a079c0f3011d03d607a808e85c30b8404742d985b247943e9818710d20ed20ebc5b30dce06e47e0876682030404456808e80c306dc380857307ca3f7c235807900c21dac0eb457d8ffe)) (q (ReplayFast.packedGroup 6 0x18cc56a40c5818a321444187e1087236cc802837c88831bfc1a987ba86fb199c2c980fa86db1a0c38541ff96e611040ff40ed89ce135c58d8beb128613744ed861717da1b9c29c8a530b1215345e382070b46178c10b86b901da16ec6da852281db178c2cc838906da0df41fa85370bd20974076454d959207ec81f887b195a15322c4c4d716362fac564842f088a422c5e3887b195a07ec2a6c62f26a63f1c5f4453997da185c26b8b1b15922fac80a84d9178e061c2fd44e79592153426ecbed09ae2c6c5f58b97178e17fc5f244d797d62fb48358ac889970fd41c9c25d05990d7612e85d4834710e41f281b90a71023e64283e50372023a07dc0fb00222d6c0d189b510ee2d5a1a2c5bb1b69068e07d801116b6068c5ab895f16b213e457980fb0346004439a41a381f600445ae40fb95322a6c5478c8511061f841a2843b09ae068c39880fb0a3e245c3d789ff08ae08f40a583f707262a5c549864325ba2a421a2ca73034613e439840fb951e2a6c0d1873109f2132c21d8a990e02048c54980fb1e9e1a0c2c4872681f72a3c0d18731068a048c28f80fb06ba48fc11e84dc81f72a640d18731152613e42658a9b09ce03ea1aeca8f068a068c07a873115262a442898a990ce2147c16d858b06ba17242e28a970b5e183c794814b07921b6c85445c58a26119c3af435d95222a4c1ae84d31e4a2a5a26ec2db02da172c2e288ab0c1a462c19d41a395322a6c54781a3269912e602180470e6d121601784b9053e1e3221ad175056e0cea200c4010505105620a848509ba00c21dcc25d077106f60de819b03d900de21a8036882718e420947338ba24e02007c4d3001d00360068732889f00342274637801a18da2ebc00d0bad1976006865c8dcb003437247bb801a4e3214ac00d05291ba600686e8848f0034123441b801a106a2c7c00d0b1d1b0600686c08bc700342f142ff801a0bfa00dc00d0035082e006820a87bf00341ef45a3801a168a3dcc00d26f1085e00682168d13003434447b5801a47f23d8c00d1885049e0068126820300340804381801a0e022a4c00d0a910dde00683768d97003436547ad801a4cd2176c00d05d90ffe00683fe8bab00342ea43d5801a0f523d2c00d1dc10f4e00683d28b9700342e545c9801a17222e2c00d0b891e8e0068f5e8f430034976437f801a0dfa2c5c00d0b151e6e0068e9e8f3300348884795801a3dd2276c00d09d91e4e0068c588f23003468b478d801a390a3c5c00d1a651e260068e8c8f0f00347364783801a34e23bec00d1e1d1dee0068efa8eeb00347834773801a34ba3b7c00d1d651da60068e168ecb0034781475f801a3c023aec00d1ac51d6e0068f0c8eab003475d4753801a3c6a3a6c00d1e251d260068d368e83003470f4725801a36ea389c00d19351b8e0068e608dab003476e46b3801a3642358c00d1d6119de0068ef8883b003420e4673801a3a92330c00d1d6d192e0068f148bbf003475e45c3801a333a2adc00d1ce112e60068e8088930034729441f801a3ad220bc00d1d150f360068d30878f003467e438f801a36a21c5c00d1aa50de60068dce86b700346f7432b801a323218bc00d1dc90bbe0068d1e85c7003465842c1801a35a2145c00d1ac90a1e0068ce884eb003420f4271801a105a137c00d1d39097e0068c7c840b003475341cd801a32fa0d4c00d1dc506260068d56830719cc0004175801a0c5a0a4c00d1e11051e0068207088a10720a0c00d1c31043600683791b4503ee5a78011151903960068e0881130034618405f8dc2115c4e68b0b175e1c4c0fa810c805f00348bd8eb7050e39b2013c00d051500060068001004e0bec008899f133a00bc02f898d08723bf43808f1706563ae4177834704ba4cbc22b405f804e000417d800d06963ae2013c027001a3ae478581471a6a05046b3814922ea3332018c00d05dd00be0068eb9004e1a7c78540278a0e0e3a000c00d00023c5c75c802703121a7c33b8f0a804f1d4c00080270676003475c80011e2e1a7c3928f0b006200fc3a6802e807f09c41834031801a3c2c1608677005f1d4c1c58168804f003400080310e49000600680011d1e00bc0138031856a003462e86e2804f00347888eb900023a3c3a083270eb6009a017c00d00021b547474001801a38740068755000205940c48027005e0cac77e83cd078e3b7c774838d04dd00be006800102ca34d40b38ccd005e3ae414887531ace02ec01381890eaa017c09a80310182022424b81c90d660afc12e825f1dd207346d5803f06a21ecc0c18175035100fe006844880631d1c3a5827b0f7203941ad4001801a1d54311865d0ea63174000816d0312009c02383b50ea2192c303866106e2125c0548097096612e4171855d0a6a1ac42b7803f05ba15548904001801a3c2c3aa87531ace3ae409a8161199a0a4410280fb04ea39bc18386071d42170c3a287b3000203041a880311b562e7c1f28ee884eb0a4402f803301161d143a3840f0f22156a07dc00d01f50816102800d05de0cac77e8755078e1d22102c00d1d72058466682910eaa1d4c6b3805f026a09d42ef83711dd20d143ae8dab039a00c410280888ebb00341cc93568eab003470e800d1e221d746668eb902ce1d52224c44906563bf23aec00d1d721d4c6b381990f421d2c14981351c3a1d7469a818926b6) (ReplayFast.packedGroup 6 0x1ccc31c82ad0de215bc1218c54809700c42f2801f002e14c402584251f7a16dc0ba80310bca007c00b865700961b04212841d085e0d7c0a385d90bc2001c02086e900b20cec14185af082a16e4337817100ee10d43b1845714761b845858451176101660ba80310cae012c00f80170bca109420e86c106be06040a38007008245d40ab832f0e6205d42d0842f01b216bc20a86fb0ec61cf422b8a3b0dc22c2c2508bb0809700c40ba85e50bc2001c00b802300821ba40258591015a017c22380d5067a05642d791cf03221a5c1b4805880bf005c00f81c300d9012e29880310cae19640259147088d012e0ba80070dd20cf40ac81570b79010600380310cae1ba42f281750096010400f80230a6205f40bf86c1015a017c7de40ad8bca45d40b0833d096a111a02fc5e5006217640ba804100be007c025865702fe1b040bd8531000e1964374842700da111c06a8339067a4b8c0ac8aef03221bbc24a406d823e08ec2bb405f8a86473a020c0410dd205d402585e5000e09e419d80310cb217842ec85d123d20b848d9807300e209fc02f82e50dde191c7b7857f0355017e92984ed0b2e2192020c1750096001c37485e50952111c37485e5000e09e40ba8031047647a4392853f02e20ba429080fb0e661a22003c0310cae17842ec817507362aa4003814706de01ac020804b0c0606ac65e8239276101060ba803100b20b4418084d900821be414180af0e61016699687a50dbd01061fa82d0800f05d4554839b006247a4374800706720cf4064917522ee04cc036929501da031428c80310bb20a0c02c82e507ea010202cc031236a0634020c6570bc2049c06a8254800f05d4554839b006217842ec80c50dd2001c8ba833b050610d4020836b03f208fc0f1837f00bd0106374800702ea1764554803122ea0cec14191b1228a031432b8041047e02b407685190b7616e479b8c61058e314a020c3710dd2001c0ba85d9155200c48ba833b050610d48d8827700ee10bc1cd85e1018a195c2e8866704320d4c1b783fd00d6473c09f93cd220a086c00880410f762fdc2288a5680830b4c34581531bce38dc7168d491b8a17cc020805885a700441098a5d10ba2fd210dc21b05a6084c5078ad315c20f9420242d382a608841a78a7a84371eec1ec879283df145c2888ada827f05d40188657228a031437480ad01da14640f7839d23fe04fa0f7c0c5006205d407685190cae1ba4169813f9e6e16dc6fa861f1c65001e0038219006205d40fc81751552176416a813f07ea1bec1418730827f05d4018865700d60e6c2f291e9018a086c17a8603035607bc2a985b7027d0b561c886f505c90866018817503f22aa432b85e5088e1b0402582d10dee0c020fcc39b0bc2031432b836b00be0e6c1b987990432151418f405f83f21b82003c1751552176411f80070e620b941fc8282800f111c0ba80310cae01ac8e7839b23d21964374864907fa017c10c804b1e6632f41b885b91e6e158c003881505aa1eac5ba85bb09a901ae2d7831e80bf17940ba85e100622aa41cd86570dd2017c00a80c90d820cec1b591b50dea0bd202fc42f0b7608fc01886e902ea2aa437181ed21b603e48ea85e1073647a432c80d9097e13f403589e70016017c1b5818d8dea086a02fc0c5031a0b4422b805f06ae04f46b546e3a36a0cec099929507f21cca30fc69d1c5d135606288db01da279c00584d5010a17f2301c04b0bca032413c8f3285cb0b3407d82ad8c3e0ab430182e519411a661fb81ee8d2f1bd437d842c8323064430743f187e20002316cec109463b12219c43306e9130626080ec8c3747a4242c4f100010f1e0a183c6881b04d488f43f18c5a1d54351874c87770cac39d84a30ed10ec617184850cc10e9e1d383ba826f32cc69081371ab10d5e2068bb086431cdc3048358862f1bf436c83b106b10a360b78321018905a60b4828c85430fc4192828d86ae03120eec61b051a0772007c00f0e710a7620f8009054e0c5a14dc29b0d4a1a5c3aa429b883e1a643ad41cd839a0a6c17182a108910a6e153829b0e2507360e686e3053a08123e0c2ab054e1cec37d80e4871f0e3c3b2853b0c951efe52a867114b51e267bc928e8e7b1bec0f7448589461dba017c02f090a1e22392c0f302c6010c2aa82d68d2b1c9414f873a8c5b1a6434a86608aef11842bb451d9ef249aa131c02b04c60ea21acc737249a05d217dc48d01d90bce06a81a8818b0bec00880c506b2267c28e873d05e514760628359002218b44cf42f38b6a0bca062c011018a1b9c4cf40c58022267c062801108723074380899c818b00444cf83e507ba147422b80c713c226742d280c48f7b09ac01847bb963e004454047af9412004452a479395ce00445fd46cd8d9a16a42c28aca885312349b784288f1b2b445f9829714b51cd60f49313034200aa398c835059203ea36bc3610d811b363808f2b215d1ae61b082708d0f0b7433642e18056109429f82e101ad186605480ec8c2f1a1c307c4c501d9172e56080111795171605680ec8b1718bc0c7900f05e1108689b84510f0a127c7ae842083fb07f428587928b132aac6f8454d89021b5a29cd0f101d9023e1a9808e8a471b3483b44e78b76002a26ec66d02ea183433c437d8ce20002076c37d01da004456c44d7869e0d6a1bec0ed00221864642887b1376)))) (q (q (q (ReplayFast.packedGroup 6 0xa0e0df811f045909e605381f084ef0bec10c4275832e0862133c6350431091e17d8502848703742de423f85f603b211ec0ed11b2083a11dc2fb09fd04d609a8cf6846f04d434041af826a06ba0b9c135047d03160b980c482df05bc062417182e20312050c0a1018902ae05580c4812f025c06242298c320312113c51f0189057e0af80c482cb0594062415782ae03120aec15d0189059e0b380c482c7058c062409f813e0312091c1230189047e08f80c4844b08ec0624095812a03120aac1550189046e08d80c482430484062411382260312079c0f3018903d607a80c482c3058406240938126031204ec09d0189045608a80c482b7056c0624221849a1cba0e6c29d0399003e00786368437125c23c40ed898603b210cc4bd01d9083e25f80ec841311d407640a1814203b2100c4b101d907e625780ec815702ac07641ef88e603b20ebc63d01d9075625980ec838712ec0764097812e03b2052c0a501d9068e24880ec832f123c07641919792004455f418d948e0044502418594ae0044505417d97ea0044570416d8c2a29720b5c20f17a1056649780111189054e18e8930829f24cc00888c8829715d40eb41478e0e10f20a1c65d07bd04fe17a93db04b904f616d827482771164014413786be163a099c01120d62fea093c0110dd62f243d7818f0a45042e00888e908de2f3207cc6bd06aa03ea06fc64501d9037607685210189029e05380c481b704dc06d813d028633aa06dcc6d027231fa05bc44f000102c609d80af82da031204dc2e712220bd203ac4c501da01d404d862d196d026e24e84a5196901d6262807501d901c6112807080eb3b1465c849f1d8501c611382290a1901ae2708bee806f144428b81ef00222fba014c029015e01ac28d807101363d342c68683006e08049b28074815f01ac28d80710136099c01b801117e603140708517079a10a49f480f881371a3c2468123065a4dbc26e407180d6146c246803700222fcc81a8f5121e2048c2c680c526de479c11f84f701f60d348ae40298052037a035c0ed006e00440388a5b0aea00a406f806b09f2037428f82010246036c2b386830b0101c601b80110052037c03584f9074200a406f806b0a3e08f42de858d01da00dc008814b17fa15c429384f901ba08042d98123212613fc34184810dce06ec2be406b840201c406e85b5006e00445e7807101ba03b40628519040216145f980e100d6026c054c0c70079026e0fa8011128a3f7c1f6880324d901ae062803700222fcc070807101da296c11f878d01061cfc5fe82db00d6319c2538337016d01ae01b801101da03143c68bfd00e203740fa8201081601aa038c037002203b406285190052037c0988071179e40546da844514b61e34851808317fa15b404d84e680e30804346803703f603140088340805300dc1008029018a00442888071179e1c840fd903f10fe204c34580110b0a2fcc836855702f101c601b82010052031400884f501ba13ac1038445042e01c416d85e30dfe214c43f881300ce040c2048bf280e308040148347006e031400885110d1601c4429887f10a2480c5f94071806e0314008857901622fca014c2010d1600dc014823b00e900a61008037002201c452d8bf3015206fc08f802905ae10bc290918701d902a601b801117e6080437380dd07424da48fd90cb01da040c240852101521e240b5407184021a2c01b807124ce01d606d80dc80e300445e7872103f640fc0e7887b01da4ab45f982f117f900de03a80c5006e037c100807115a210e42778881110618c43f0900501f6042c06e936b02062b7c9b480ae821708045688439006e037c27788830fc2401407d8075018a01c408f9267158a04140cb86e1046e28340e780af81da14849774075840200dc06f807115a215942ce80dd1b0a2ddc50683e307ba03ec0f586e0806f00dc06280710a3e3de42de8adf0b1a406407682090a26091c713403795a20d3c100807115a2159403a80dd1b6a2b140828037032e01e407d86e10622283203acad1087201c47ef89170d5a1f6450680fb08a60fe427b83dd0dc2031c10486431be501ce28d80ec80e30804568843900e201cc03a80fb200a1f646568fdf09de037440c80de815b08f4062407584021b9c56884390b6601c4039823d0472031406e8221069e06ec5c28fdf01be1e7c3ec807509ee114c07683dd0a321b84063818515d2149c2b88801090216ec05691190b1102b62b284d100562b7c08583b680e7080403892cd04720372038c071158a28340dc8ad104021b9c0828ff900f2037411d834f018901c650681b915a20f9403880dd088a01cc2f185a30dfe0d4c100844d0f8a0c12039c07101ba28345688207047603141a1820100f211040d1407195a2053c506406d81aa388a02fc2df000d01666888ce303323412025c57303aa40ca020c4e90a4a1b5a00dc7a10035001e00380310dd217940ba804b008249648f4853e80830164374804100be0bb4372879a80bf010407d800700b2012c01886570cb21ba42f281750a7e046c8d9833b02e20b942dc80f700e21bc4261856f01da165c12186390b3d010602c804b0082001c37485e50bb217440ba864700be14fc07a91b30922236c37a86b680bf47a40184059800e1ba40ba81590676058c018804b0bca47a429f807300e209fc07d852101da) (ReplayFast.packedGroup 6 0x8840a9414f801e0a147be80b4807f003c142803f008e181c0e1828d04a205440bd814e82a3003c3a88089008e0a1401f81c3051a09440a8818102a71bd417e4151801e181c0a7c00f050a0efa09fc19b0ca1022637d800e809b003c8d8808906b5003e1ad8695029e0a14026815102a6134c306813f001e0c942fc8168827f0c2409f415382a201342ee8331064e04120a8c15106b501361ad814f050a0e340a98159008e09b4927804c82a70e340b5934e809b053c1c68285009a19b416d8366809b0a140a7838d06b6013413985cf02a605ac0acc15905560f820b5c5d30b9e10020accdd3052232420a9c35b050a46bc0a8c37905261cea0a7c35b01ca0aa439d413f820a0d6c09f808986560a9c15580e501120eb439d413fa3621cec198869d0e8104161ff827100950246300802c811f0bec0d8820e80f3075c13a406d830e1af429d813e809705ac036804b011e00441a78078811f00a455e8215009705ac014804b075e16bc0a885bd044a0e0c18d804b075e05ac048802902a216bc2de822507060564036814f080e12dc36d8f2910d606dc21d821f02c2056c0c88101230607dc1d3826b07860c5c2e584cf0ad213fa025c16b012200a4082806d0a4e15cc0c581e1014202ac04b80fb0096054c1a583ef0d8a0e0c11285bd0b1a023c0c841538052062c0b5870102a605e4112811f0aee06442b581c50432172c31a845882f301b455e818f0ae604140b585b3070603f40db81d105061db2047c671020a05ac03683ef06961b141c18703190a120443f811f09fe214489985ca809702440f080a102f200a42d28533020a05ac036846524d62d042e986d907560f6c0dc804b030e063c180808f157907860c880910a2600a4233818b0a6606ec0f08225088e035478e41e188ce062c96d41bb8092086a0c5c16b01ba089c0c885e70b9505e60b581bb00d902460b5806d02f202440dd83ae820b05ac036807703160ebc0828091037712dc1578028820b01b404080fb0106062c1d780770c36037c08280290832132c25b410582d62af41a78abd00da01e60828078831b03747bc418b832201dc0b5806d005207dc2e581790106020403982fb01f6037c0764179805205ac0a7815900da02440a884b71ef21a141128abd080e0e0a083d1e90001015e8ad81a710f245cc104805680db05ac0f4819105aa078403985cb00da0b1c55e406d831a06440f482d503c201cc2e581bb070608e40df815321f601b421782310026029439a803c80db06340c885ab00da03840f482d503c201cc2e581bb070608e40df84c90dce053c0ac90cb23f621142ab848b0912040c0838777100608b47aa84e503e611942fb866b02f23fc43848187031647541d741bb831a01b40dd821d0b3a2af216ac18d0a2e01b20f0c1e1088e035433b41e183c206320f4c18d00da0b5417082391ef20ebc0c884670a2a389c0f4821a85c30b540c6806d088e035428c867685ab141c0c6806d03220b5455e82e105d203ec1a6822a85d306340a9831100790b860c68abd00da1fac1c142d5831a01b41a78507045507a6024805303d10b1e0c6806d069e4e9401441e18472050208cd26b079e2d0208bc2fb0362140a048c19101220464561816b005207dc2e5811901222b0c0b58abd02a600a40a88f79044a0e0c30881050db63ca443581a7033e01b40c681e10e1603ec34183ef022d054611385cb03ee064208cc16b012200445e6886b0db6069c7948721058e141c06e82270322172c036818d0aea11940f080fb02a2021c08c42c782a602440088bcd10d60b1c01485ad030e01b40c68f79015e089406c838301aa11a2163c115023614a215dc225023e05a20f0c61b07ea42e41c940918c3601b40a9853301222af40f080fb02d60fd412e82cb00be00a483585350706026c156c225023e03d40b441e182d62af4036818d031e07841c180fd055a0aec06e845503210aee55e806d031a063c2d385730a4e02bc39080d910720644232846702f2083c17d85ca855b01b40c68abd0b66040c84787850e420a0e23e819083c301b40c68225023e05c428380dd08260642048c06d02d600440c680910706089408f8171020a037411381cf0b9502460b5818d00c200a2036c091015a06440f080fb00da037411385cb07f205ac8689369070501b60f080fb032202b404885bd0b224f6415682830e2a144c03641e183c20ab605680dd0b7a00a42d08591032205ac141882f070507860c880ad012218e40b580290dce0ab42de858d0b220a0c289867103c2035422385c70b963c8434186fb084613f2048c0a7045203ec04881910c720ab611385cb03c304ec0b541a9967a00a2048c091096e029c07d8229013a064405686391ef2086c01481a9007a2af20d4c01115861b1c23387750dea1d920d2c1610281028e38c8028812302b40d48229055a028c2b581e103b6116c04885bd1ef214742c68bcd09fe06440f38bca8123028c0f08229014e03ec31c81a9044e2f2c0c881a50121028e0d48229014e03ec31c80770146089c0b18bcb032202442d78c5b074e0402048c077179a0aec84a8091030e1af43d840a39ef22f340c880a321290ab61148077020605740918f7917962f3416281908353024c04e8153015a06a40df811f0aed06a605383f7070603ec1f18437088e06a214ec1130aed)) (q (ReplayFast.packedGroup 6 0x21e436d886b02023ca40cf83a704d6460c385868f078501461138051009621ac0d3819f0b5e01f609182db00fa175c12b868f0d22154203ed2e10f79014601485ad10d6061c00c83fd01aa0c2a016c0110209007e008810500320044113812300fa0a1400f861b015e036407a807f010e002c2898b1d11d2064c17b401f8246089c040816105fe007c0508097048e0bec30d868f0d2213fc2cc84d1005600b410c926b239a1cda016c6f5277a050c1b186ba803f02040b082ff00ee0a140918227015a006431c861b012202d400f812f04ae16642cd865f0d061a4406980850186199c39b826b005a0142069c2ff08d604f41b084e881870044025808501a61aa40db884d10aa47942e080c28123186c31c857500ee00640088269097205d416d804b010a034c0db80910a06120425587f10ff647943a180c382ee2ffa048c2850d220c9c04886ce80fb020407d807d00ee058400c861b0bd2012c06980d50185034e0088b25045e2c742d981470051030e008845117fe0fd416c8028810b00442898b1d11d210cc210407d8246089c00c8011015e186c07a807f00fa030c005407f85f608f203ec019002201f403f80850187144c58e88e917ea110c210408581f6186c12e8123044e00641b88011010a0d4472a8d5b0bfa1e3c3ac811101863a6416d80d5088e3afa042c7b70f662dd43ac82531a9e04440618e4d05b603542238e72810300a4040801117ea00640da40818102089c00c80110226020406e8227010a034c23385710ce216b428384c91f96120c82c85830f4e05b40c3863907ee09e407d40d380222fdc7e58bfe810b021401f409b8022295c7e58a5c810b16bc30d825d00be0f141be40818102021430d80f301ea05c408d861b0bae00fc015825d07ea1a5c1664085810200a47bc801900ee010c0b580850bae19c4000924b007e47a418983f500be14d404d40818c36031404080d1815600fa042c011163a1ebc06888e88103031403b816f020601347bc8019010205ac7bc8011010a23a45fb850902810216008808501a610ac84740d3802229540f38184810b2c7c1628b1c810306ec10d80f50189006600c8081010a186c08f865d00ad021604080190c3602140798686810b0064040861b044a0374113865d010a047c8f9804b08c2004401580d317de2fd438681cf02d22952069c08106fa00a2042c0f509720aea040c019010208942c28029044e004409985070cce186c08f91f3010a012c93e81fb0e3a034c4348527195a088c81f8bf4810b16bc9708085021e035e02f8678810b037423d83a30559020600c861b023e175c02bc22502de0b5c07980f50aa9008611285bd0b1a048427f856b05ad006600c84f123d2103407f4019805204b40be812711d21c0400c8303009500660428127025a23a42d7805700321ebc0be80111292081c22285e305b6062c0c8859906be03ec08e80210ab20d34040803717de035c42980d914c621fa096c127010a0384014846f009604b443585e30e221c3c222818b0f42494c1ce8f2903de0f0c0eb8524825b19c42d5801117fe178c37387010b32247408e8bf6824f006409387af031e06e4008808502fa00a438085fb0096178c2cc811d17de04fc84e8852824f21dc014411d80e60e22042c0850d7a047400c8011032a149c093812d0f5e05f40dc8083029605dc241876b020a32b4098903f0096178c37f859921910656296801111d229645ff85750302061c1dc80fb0bea20340ca4181837214643b3876b0eda1dc4656862f100a1d8481f8ff1032a012c2c380fb05b60d72093c011030e063c1dc8a55021203ea08ec0850d7a16bc7d58f290217069c2d7818108f5021600c8085009604740148127021504762d780290b0a1c1c08e80010e3e0f24439877f0db6117208ec58503f600443df81b90aea020c27981b2810b081c08e85af0792164c0424191840e0f242c9411d840e006422285e3031616fc2ca835f010a17a42c992df023a3efa042c519003203ec0d7808500160d1411b4045808a04d20c5c4450b4500660df823921f6006411c81eb007d060697086130c3600c439b817b85ba466a012c025003300648cd82fe82f30b6c025416b814e00fa0b4c1c101261a620acc3f7276e00ac0d0809d03e1054e2c9804a82a341ac014414f81be0b92082cbf9020a2c7c099887717dd04fe22282db0d72081c10b83db07ce03ec2f4825d07a245d4033413397f6089408f91f317f2012c2ff8bee822704cc58f410597f641ac5fc4089809e0f52032c35b078e0caa031c56b04310136091816e808f068c35f80ec807f03ec007c35b0f8200fc00782850656011c018866d0c0e01340b18653069a019461583be809b018c0448047009a37546fc828f1c21018e044804d06b61a946e8828f1c19011e142804709a6053a023c35b001e0cac01f8175008e0bfc300804d050a0d34044813f02a619a43118655051a00b42ae806303aa08a42b7811302a20412089c1810056044c0e34153809a0d340a98159051e375c34f8dd082b34bc47094153865600fc026815d067504fe09f8c2682a319a419a828c807f00fc195804d06f20a441ad403f807e053e02687b8819b03348cd403f809a022401f8c27185604fe1478c2c807f003c14280470ea20224303803f029e04fc1da802d0bb6189431386bf03b6) (ReplayFast.packedGroup 6 0x1d3200dc01b0c260154016891b08f602aa00dc02d1236015485c861300aa006c23d823e8037006c07981150161006e3098055003611ec076401b8a3a16e4112802d0c26015436f80b3049215a400d807d01620cd403784ad24a2038422384251f7a15040cb850f0049006e28e8225005a246c3098055002602cc00d807d0161006e2b4806f01de0b2c00d80c305e503be12482b101de035412a86b10d4e1dea077c20b0c56173203ec313016d004e016891b07f200b448d8055217200b448d861300aa11ec2e2801301de1bf403e85690b7603b2009c5c503e207b42dd801280fb171406f83f90bda1bf407781f0805b49ac063825d01f6184c02a847b24d621ac0c38101031a0894082802d00f21ebc0be8375069603f2016c61300aa49ac23d825d01f616bc1d38101020a0634112886b030e01f41a583490a1600b40c287bb0f2603f621d8264805b49ac12e85af01f60404124861300aa11ec014810500fa0d2c0c6822501ba21ac0cf80fd02da084c05c802c81fb1c0421c836d072d01f6935861300aa11ec0c6822501ba16bc435819f0052014c01e870103ee02341f6807d01f90406935825d0b5e0e9c07d834d02020d2407d810587c60f9c03341018052145c03c87af0cea05f200ec01d05390046008825a81ff004431d40f980221cb2074c0110a8d039e008857a81c3004437940d380221e72061c011033902d6008861c8153004433240a5802203a204fc0110861026e0088840813300443f140958022232a048c01101cd000e0088002811b0044566407f80222b8a03dc01115d501e60088aca80ef004456740678022281a029c01115a500f60088a7a804b00340a4869d0eb5007e0a280ae803319b4256832d0161004601e861b0021004e2b581df01d9004603380fb001e0044283801301f60d34095401180ce03ec007801f011a01e400980190022009405281e300ee0bec0548119005208640298517070d01de03380fb00260d3401b841e80a7004c03380fb069a314c007801f004a01e40ea807a804b004c03380fb011a01dc0338053003e004c012807905f603b4107860500fe13a402f80a924d501fe03c82fb01da0234009806701f60d34314829480a7023400f8079037a004c01285d30bb61784361809105f601fc107826900a615441d44091802603ec0468077806e0732033c079011a097400f85c5029d007e0468079003e004c00c801102e6286452a8067001e295c07d849b029a09740c3807700be0bd416886b507a1023603c801f0026006400883f702e6286452a8067048a295a03dc6ef046901e603c807b125100d601a813480f701e4009810b10d601e600c801f002201e450c8b2111da01ec07d825d07e6017c5928029011a190429b863f0aa21b4c02581d305cd023647683f3010206840cd818704ba0b3404c802b05ba0cdc01880d90cce19f458e408184ba017c1dc86d307d214dc8d1407b8026004400c8079164215c403d88550ff20f2c2338b1c80f700640088013069a18e428c85ef0d5d01e603c815102f901e60a8801303ea007c0088a5d17fe31140c380290dd6042407c401f80260064008801f00f20a5c03d822f02a22ffa03dc011003201ec009801f00f216ac4358b25030e060203dc0790026007c07085ab03ea06dc43581871eae1d9a03cc013003e03842d58019039205cc0088067020a132401482d31f461c041d9880280cf01cc28b8140803f006400884871639004e00c8011003e004c58e808d17e9014614d80008027004c00f805103ee00a2028c019042600a40fa861b003e142c02884c90b56004c2d7867110d61b6c0c38f2908ca137c401880b13d21e0489b881b042210bc02580d90b460e6408040518032020405680111432007c0468a5c802700a400f80190022004c592895f1639004e00c8081015a007c00980dd0052014403d80790c3616c4275801103ea28840be8bff26aa162c0a3842f0f0a012c95482db020602bc033833d06261ba203dc52d09d6004450c8a5514b205b428281f500f501e600c8079012101ee26485270e0201ea048c0110bde000203cc02903ea28841be817c80a3186c00980dd003e13ac040801902b6058402887370cda49ac03c82df05b61a4c223890f0959014600c8081015a007c014825902c2004c04b80a102b6186c06e801100f2010402580fd03fa0142020c2ff05b611ac020817505664712009c61b002501460088b1d0f5e23a421984708027004c00f84eb010202b401480510fce1fec3a181ca810b172402540518022026c52a401381f60974040801302c2025404f82ff0e6e05d416e805104ba05d416787370cce17a405a40518b5e4b84294847b23a9004e07d825d010a02442d792e1002603cc07a805108f608343d4401384ba0bfc0ba82dd00a2004c190854a8123199c12e809102ea17a416780b58052004400c80fd009614b4383871d10d21f3406a84028123097402f808102ca473c9de8616810b03ec12e8081015a164c39b865d009603640b280f301ea014410d8029010a185c34b81aa810b104435e83b880a3014423d91d5041a2e0429440518b5e1b741cf8ef50a95007e04080ad0022007c0b680190e0900b603e804a803f0064008801f0b5e00b4113861b00a223b458e808501e61b6c1e080291e5204bc928837c810b048c11380af0b5e))) (q (q (ReplayFast.packedGroup 6 0xb414f85f323d20c34143803901fe001419381dd071500ce8f4801f0032016c016829f0d3a0c3402c807500660174251844b0f1e103c19388331aa9017600f805904bd00ce8f4830d00b61a74016829f003e006402c80750be60c9c0198c6518f200e407f800503b900ce2f9844b00661e5c3a580fd0116017467240758c6a320c6b68d7319e21b240544059a3d2016c016829f061a19ec31a8108803f016431a801f0019016601280750eb900b632d810100b61a748f4830d0cf6009402c8e7b1a1e39d41938e45005a026c6a7402d804a0164016807582b6050202cc02d00b61a7433d81671b8a00b40b3865b020219ec6de8327005a059c02d91e9061a19ec02c8db1013633d202cc67b005a059c0ae8d40805b016c34e91e90cf6016403a8019005a198a03ac05b0d3a19ec012807480b3016c34e867b004a016403ac01f1cf5016602d869d23d20c3433d8635003201d40528327194a016463b8c9d18d2325404dc03b01d6026a02cc635117201646718d4b0532353202cc0c10e8a1d1c207827b01360162052c69d1cee328c6a88d1500760aac060928b013501d633d815f0e620ccc6e2405b8cf611248f4830d00ea0094692805b18d6059c67c405ba3d201d418680251a4a006469184a3054a46ec02d8ce702be33e203ad1e90c6a02940828075003e008a082c0a50be619ec8f4863500320412084c15f01f60a8416441058d120b8c1d8876f0d9203fa052c5f323d2029405d801101fe0dc41428639054608a41fd8204814b00940c4815d083d00963538025014a196c080876e803f47a400f402d8c6a00b2052c6a10001009635386a10a0e18d4232849d0c1e041401283bd065a357c05282eb1a51009601281050d421a9c2f8849d000634a41838e590a0e0ef431a84650c1e02ac07d83270e5104168f4830d0d4e17c424e82ef0007009426d803b08da1fa400141018c1619e207ec64f01fd03c676485bb1bf503be3059251231614e206fc25d085a4b7c06140c7869e00941154081a76e19440bf83770dbd009630d8024806f47a40c140258a2e05f401b87af00f20d3c01240378a32145c03c834f006e0bec1ca80ef0a0e08e41ba817d00524f7c06d86ad0dbe015407d8153018e037c040911d043103be28b84d700f103b60c383b881c31c0401440dba66205f200fc30d003d035607b91af0981007e196801e8097350c3c940418082012a069c137009503461fe8262819f0ff406940cd8bc6012a065cdb50095032610b804a813f0ff404f40c38bd2012a059cfb9009502268f9804a80fb081c0254071883a012a037c445009501461fe8446809305a40ac404782c20342018c549008d009633a80288047006401284ad0046009e00480d6804b009400c800900620124044802680630064011847b0032002402f8023004a0a14028855d03f2075c274852f248e2d041ac80311ef21b4416e86b70abe4dfc2b0833f00fa0cea028c24f049a0c6403786fb06290096004802500a20ce419f85cd01f6032417c80490586094437a842d08361b7a028c051004a03ec03880b3009e002485c873080e30064011800900be0124061852b00e211ec17f817504020b742ae855e8193006400640c3809200640118b4080a3009400c802300a236940048731249202ce00c80090e6e03240ba4051804a03ec00480b30032030c0648050818705d419d804f018503261868329003d02ce004807102ea01f616d844680e3012400c802308f645d4055817b067500960048019011201f403880fb00320024044832300be0a0413f80190046002403781750496009406580cf0b5e150422340258046092c274802b088e0d940124089809e01240ba8325003d01f603e824b0032008c004805f01f60a0413f80b301920b7416d830d095a0ae40448b41070214a436f40c980de0cf4061c0c92336055c7bc40b38012017c125828104fe006439b817505ba0b6c192801f056e02248d280b307021b7a059c289239902260238477021a0b4436f407180fa0064011800900be03ec03883230cf200c2038c019001202cc038804f00920222038c27f001201c2044c175064a036c0574071849608c403880888167049416e833c8113092c078811f064a466c0ba407d84960064011807d01f60a0404f85250bc501f603e828101f501f6217824b0032008c004805f09d203ec13f80d505b609c42928365011205d2011c60b0c0a12b200cc07d0032008c06e407d80320374004807c816301e404693a500a501f63058359009e473c8cd80cb0b5e0f22037c031239e05d202ac3f70dbd011e1e982f50dbd008e00487370062013c066401b87ea03ea00cc0290012006403c86710036000200cc00900460064004860b0c0a00d639b803107e2058c016c3270e61008e014834f00460004338934d02f9008e004801b8c16006623d804f06b10026309805508f60024283807301ba49ac0148013069e08aa009c05300f207dc04640098c260154009802d123602cc28e85b9003605cc935800922da008c101803501be466c7df80c30032118c757401981be006201ac0550c2611ea004d26b0036147400980550dea1bdc37680470a3201bc0418035001101be033834f0255011e28e8013003605cc2dc861300aa00b40598249008e01c47df80c31d5d009621284ec801b009400686a70d3e) (ReplayFast.packedGroup 6 0x1cac43d88050052006c26485a9274a04e47d1401d803a047c044402181ba050200fc2270041007600d801d01b2038c03e806f02f2032426e401d80361b9c07080cb0052023433885a91239006e0148079003a0dd400f801b08fe1eba00dc079018e02b400d401f80f200dc063801d06ea000c00d843702fa036c7ef86df0fb2401407d80c302a609740b0805f277a0b3200ec079018e089400dc0790006006c0e480370f46008c00f801d001e1b7c07d805104ba000c042805f0cf200b43058f2901bd008e03c8395018e006c01b80230e0e047c0be805701ba089c0e7806a804701e4001806f0f45007e00d807906ea007436f886b02fa0184474401d87d6000c072401b80361eba00ac0c70006005200dc39500f2031c001801b06ea00561878015013a024c05380810055006e03c817d08760e54063803701b63f7c2da86df0fb2012480280f3018603ea00ac015037e0072001c6fb0006006c2428019016d006e00180290066006c0638003006a02da00dc02900061bdc0008671003600a401b801f04d61b7c13080fb06961bdc36385de803f007c2998023074a1884934402380061bdc00087b50d460e3a00fc00300521bdc000867100373ca4474400380521bdc33391e900b6000c30680090036007c01183a524d20fe479481ac804700242a78046803f002436386df04ba0e9407d834b0f69006e00f80030c1a47a400486fb00b600a437b8025003601dc93480230f69009600191e900121bdc7944023801214cc00d80fb24d20d3406e8639071d007e001860d23161bec006400380061bec02d9247003e1e1c1fa86df0f2a0dec92986d4803f03ec37d924b005e46bc344401b80ee0fd436386de8007006c36f80030d061bec8f483f5004603ec31c869d249600a406a801f018e01fc058401f8d36001403a81748037016c001869d248e11241c2837b0ce6494c35940118c16009a001c6fb00b6492c8f4866700521bdc01c830d06b217ac305801f0dbe00440128005009e000c00d8ec480071b7c1ed80590006143c035805507ea1ebc07d817d00420d2c04386c506e9000e30780ab01f60d2c69380031d850166289860f015603ec1a58d2709b63b0a027c07901160522012c0250a2e013c1fa80fb0c72035436740118dee00a402d86fb007247a418683590bd6182c00f86df0cce141c008804f018e0fd407d834d0c7201cc058404f818e014c37385c68023141c00f86df23d20c3433380050d5221543fc8011003601541fa806701ba089c07d87e70119006e1a5801a8023349c7678e57065a00446ae401fa3d20c343638059000a013c3c586610f0e1d341a5832d003e0a2a02cc0c7009f3ca403b403982ea00e4014805b0d8e47a437b805900ee004c794804f003224ac07740598052016c363837123d2199c37b80c701ea011c79485af0d6e00642de83c903ca42a2023c0bd1b6601ea01cc1750df61b7c031803900b2011c0328617018e0692032c0c702ca058c37d83ba808f01640ba86df00c6031c37d80dd008d00e60ba91e90dbe018c37d80290dee00e428380c7008e144c287806b1e5223a402a87af02fa00840308374808f031c023860e80c71bec92591e9005201e4031918b0c1601a403285070117144c13b80e880cb01e42d4807902ea0fd41fb80fb00ce01d48d7845f01ee130403280870c7202340058c1f0de213ea03ac73102c61b3a034c0632316182c03c817501b2199c37b851700d2022c4028074811701e428b80290b521bec8f485d50992023403fc2fb00e60862031c02900f216a40ba80d923d2199c37b80630a2e01a403f88050baa131c264808d00e614e203fc0790a2e01d642786ab069a006a034c0790a2e01a4402884f0d5218e400d406980f2145c3ab84e300ee119479440638bae00a437b806323d201e42d48065011a05d407a80f302460cf42178069100632b4993805280d301e4289892b02ea03648f486670eae175403b84c70252067c2a740658a261324873883f0ba9018e01480790b521bec92591e900c6023407484c90046175440181d92286040c1fa80d50675018e03182fb0362494410c4063836214e202dc05b00c603ec0328601057e0d62032c6f700ea009428b892700ea016c03281750dee01a403f832d058204e43c1407f804a145c76585bb1bf90196012851700c603ec02d86f7057a1de42dd806480eb016c37b864b000a137432a80698bbe1a743a940638df6018c02d86f70c960d34142924b23d21a7431c8293000a05d426e80090caa035474a40638dee177a02dcd8323d21bdc031802500b6022c2ef855b0c961dd4353867f0efa058c2e1406380ea203c37b80630a2601a406c86670a2614f48f480191e5201dc063822700fe3d6c03d40698dee1df2031c08b005216a46c191e9061a036492586670dee017c33c860b00c6141c06e8073018e023426489f90e02014a031c05f0c1e018c10c91750ac60bec034809b0d2649bc19d409b850a02ac15b85171d2639f47518d710c9a3c9a045cd8323d2017203ac9bb0cce028a02ec05f2779016e6c18059a3d200e630580d680670df403c402d8c1219e2012c0c700f100168f4802d0be6016c14f8005003e1a7418680250e920f3400c877304821e3c2078199064e1e4200fc0bb01fd001602d869d003e00cc0ae81671a92007c019815d00b6)) (q (ReplayFast.packedGroup 5 0x3bc08b82770c02462a003c01b0016001428b8513001a02ac07d834b00061eb436f815b012e02849258007015a142c00a8037030a1eec05c8040801b006c00380050a2e144c2858507002a00dc0578103001a0024047804b0f75003600183590c020b92003c01b000a145c001803702c200646c1830d000d001600c800b0022003c01b8005002e107c006834f069618049de83590cb603ec15a801c802f00dc6c1805d001900160078011006e462c32a860d0c12180479481490c2e005c00284dd00860584079803f00061c6c0184011806e0042007c023003e16ec00580030f46003c00a8050801f002c11b8021004e1b7c01280fb069603c4007800b0696000c0568eab07de039a013c00b00060f741a44025806e000c0bc833704ba058c003c007277a0b9200fc01f0015008e00580c701b90086005924b232e007e0638226803b1d6c137875f079a105c05f803b04fa1d3c0484015803619c4000800b018e000c11280e50016031c112801f2496465c2eb80150e820f94073401986fa006a00bc0c70015004e0d8808f02aa08ea005c0530016442c009801a801700a400d8017001602cc431803c8017002c03340178036002c033809910c600a2009c6330051002e00d801d001602d404680130ad21204836880f1376006c0148003027619c42d48701161e1c5a009c01b0016023426480b5003a00642dd8029027619c42d48701002618d41d980771006133426f84650431002e00c85bb0042007404a80190392008c0b9813122c2140c280824700de124c2688083019e002c0d78045026a0fd400b80d08047008400c8225024600f4281854d022d008600d8683003a00640108029000619c42d4870100460894091803d03fe00942ba81a910f621fc40289bb10a21c5c35486bd0c6a1bf42b484ff0ace131c24c402580361c042d4867105f608ec26385990b360094393842f00e200dc0bc4025803621ec43f880510a2137c354846504cd008e00d80290b5219c400c81c902e604c4011823b098e166442c80cd0dce40fc2e3887b0c6a201493f82768047006c0e480290e0219c42ba8083001606bc0dc86e70e461b3443e887f0d7a3f3c428909b03a2229407686de804316ec00c401d803600a42d486710032145c11288170079006600d801901f208cc0144019803602540e4801d0042007c28b8131013e1b9c01486710b52422c0018107019e21ec43e88051eba26ec3fa8f390d7a008c2ba8083004a00647948077222a119c03683cb01f5009600d8131003e145c16b800b07ae0712011c0730b7a163411d40218036023407480b5003a10fc8c38021003610fc37391fb0e1a) (q (ReplayFast.packedGroup 2 0xdc33880010006002430591cf06b1000e00d800b000a145c2898003000e1e8c2eb82430a16141c00a800d02de0314026811502360ca4050822901561eec01586cb030a02e4069400d8036001400385170a2619c4000924b048616342838013232e005a003c01b06fa006c00285130a2e141c006815b000e) (ReplayFast.packedGroup 0 0x290036001428380071ef2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30437 : (runProg 6 (evenMask 217) (s30437,get4 s30437 0) p30437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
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
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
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
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h27 h30 h56 h64 h78 h87 h88 h91 h102 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u112 Z3296 112) 124) 128)
  have u126 := (R u128 (R u124 (R u112 Z3302 112) 124) 128)
  have u96 := (R u128 (R u124 (R u112 Z3309 112) 124) 128)
  have good : Claims4 f s30437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3670,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u45 Z634 45),(R Z4906 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),(R (R (R Z5788 u96 96) u126 126) u127 127),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u113 Z2549 113),(R (R Z7344 u16 16) u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z158,Z3885,Z158,Z158⟩,⟨(R u87 Z969 87),(R Z5066 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1784,Z6742,Z1784,Z1784⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R Z7503 u30 30) u88 88),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),(R Z4252 u127 127),(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R Z1119 u30 30),Z5213,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R Z2046 u111 111),(R Z6926 u16 16),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R u45 Z3108 45),(R Z7776 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4741 u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,(R (R Z5465 u96 96) u102 102),Z1322,Z1322⟩,⟨(R u45 Z2307 45),(R Z7182 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z4937,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1518,Z6050,Z1518,Z1518⟩,⟨(R u49 Z2591 49),(R (R Z7368 u16 16) u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z180,(R Z4052 u78 78),Z180,Z180⟩,⟨Z1003,(R (R Z5092 u78 78) u96 96),Z1003,Z1003⟩,⟨Z1852,Z6788,Z1852,Z1852⟩,⟨(R u56 Z2852 56),(R Z7601 u30 30),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z335,(R Z4366 u127 127),Z335,Z335⟩,⟨(R Z1147 u88 88),(R Z5271 u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u112 Z2093 112),(R Z6974 u88 88),(R u112 Z2093 112),(R u112 Z2093 112)⟩,⟨(R (R Z3184 u30 30) u64 64),Z7803,(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z499,Z4768,Z499,Z499⟩,⟨Z1345,(R Z5498 u127 127),Z1345,Z1345⟩,⟨Z2329,Z7255,Z2329,Z2329⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4985,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1588,Z6410,Z1588,Z1588⟩,⟨(R u124 Z2669 124),Z7401,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4132 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1031,(R Z5141 u78 78),Z1031,Z1031⟩,⟨(R Z1887 u108 108),Z6842,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2953,(R Z7667 u88 88),Z2953,Z2953⟩⟩,⟨⟨Z363,(R Z4552 u127 127),Z363,Z363⟩,⟨(R u56 Z1214 56),Z5321,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2178,(R Z7053 u16 16),Z2178,Z2178⟩,Z3337⟩,⟨⟨(R u107 Z547 107),Z4804,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1362 27),(R Z5636 u126 126),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u49 Z2491 49),(R Z7302 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z922,(R Z5028 u127 127),Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6654,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2720 113),(R Z7444 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,(R (R Z4183 u78 78) u126 126),Z262,Z262⟩,⟨Z1076,(R (R (R Z5171 u78 78) u102 102) u127 127),Z1076,Z1076⟩,⟨Z1965,(R Z6885 u16 16),Z1965,Z1965⟩,⟨Z2999,(R Z7703 u30 30),Z2999,Z2999⟩⟩,⟨⟨Z390,(R (R Z4646 u102 102) u127 127),Z390,Z390⟩,⟨Z1287,(R Z5389 u127 127),Z1287,Z1287⟩,⟨(R u43 Z2225 43),Z7132,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3395⟩,⟨⟨Z599,(R Z4862 u96 96),Z599,Z599⟩,⟨(R u27 Z1416 27),(R Z5742 u127 127),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u113 Z2515 113),(R Z7325 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3677,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u109 Z663 109),(R (R Z4913 u78 78) u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1494,(R (R Z5821 u102 102) u126 126),Z1494,Z1494⟩,⟨(R u113 Z2553 113),(R (R Z7353 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z162,Z3976,Z162,Z162⟩,⟨Z991,(R Z5073 u78 78),Z991,Z991⟩,⟨(R u43 Z1801 43),(R Z6766 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u56 Z2793 56),Z7526,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z305,(R Z4305 u126 126),Z305,Z305⟩,⟨Z1128,(R Z5221 u127 127),Z1128,Z1128⟩,⟨Z2050,(R Z6934 u88 88),Z2050,Z2050⟩,⟨(R u45 Z3117 45),(R Z7782 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z463,(R Z4750 u127 127),Z463,Z463⟩,⟨(R Z1333 u30 30),(R (R Z5472 u96 96) u127 127),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2311 45),Z7191,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,(R Z4944 u102 102),Z753,Z753⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z6242 u16 16),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2605 113),(R Z7378 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z185,(R Z4092 u102 102),Z185,Z185⟩,⟨Z1007,(R Z5096 u78 78),Z1007,Z1007⟩,⟨Z1859,Z6800,Z1859,Z1859⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7644 u88 88),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u87 Z342 87),Z4444,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1188 87),(R Z5284 u127 127),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6978 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z3236 u64 64),Z7833,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4774 u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1349,(R Z5607 u127 127),Z1349,Z1349⟩,⟨(R u45 Z2337 45),(R Z7260 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3800,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z5004 u102 102),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1630,Z6426,Z1630,Z1630⟩,⟨Z2681,(R Z7411 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),(R Z4147 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),(R (R Z5148 u78 78) u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u45 Z1892 45),(R Z6850 u30 30),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2968 u60 60),(R Z7675 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z372,(R (R Z4558 u96 96) u102 102),Z372,Z372⟩,⟨Z1218,Z5346,Z1218,Z1218⟩,⟨(R Z2202 u108 108),(R Z7065 u16 16),(R Z2202 u108 108),(R Z2202 u108 108)⟩,Z3355⟩,⟨⟨Z565,(R Z4812 u127 127),Z565,Z565⟩,⟨(R u27 Z1366 27),(R (R Z5709 u96 96) u102 102),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u49 Z2499 49),(R Z7307 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3873,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z926,(R Z5040 u126 126),Z926,Z926⟩,⟨Z1743,Z6716,Z1743,Z1743⟩,⟨(R u56 Z2736 56),(R Z7453 u30 30),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z269,Z4204,Z269,Z269⟩,⟨Z1093,(R (R Z5181 u78 78) u126 126),Z1093,Z1093⟩,⟨Z1969,(R Z6892 u30 30),Z1969,Z1969⟩,⟨(R u124 (R u107 Z3028 107) 124),(R Z7737 u30 30),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4672 u127 127),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1302 u91 91),(R Z5401 u126 126),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u107 Z2238 107),(R Z7143 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3420⟩,⟨⟨(R Z613 u108 108),Z4869,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1424,(R Z5755 u96 96),Z1424,Z1424⟩,⟨(R u113 Z2521 113),(R Z7330 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z693 u16 16),Z4921,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1499,(R (R (R Z5837 u102 102) u126 126) u127 127),Z1499,Z1499⟩,⟨(R u113 Z2557 113),(R Z7358 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z167,(R Z4010 u96 96),Z167,Z167⟩,⟨Z995,(R Z5079 u78 78),Z995,Z995⟩,⟨(R u107 Z1819 107),(R Z6774 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u87 Z2832 87),Z7552,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4312 u127 127),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1139,(R Z5245 u126 126),Z1139,Z1139⟩,⟨(R u56 Z2059 56),Z6941,(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u109 Z3151 109),(R Z7787 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z474,(R Z4755 u78 78),Z474,Z474⟩,⟨Z1337,(R Z5479 u126 126),Z1337,Z1337⟩,⟨(R u109 Z2317 109),(R (R Z7229 u30 30) u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z774 u111 111),(R Z4956 u96 96),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u27 Z1573 27),(R (R Z6258 u16 16) u30 30),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2617 113),(R Z7384 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z189,(R Z4116 u126 126),Z189,Z189⟩,⟨Z1017,(R (R Z5117 u78 78) u96 96),Z1017,Z1017⟩,⟨Z1867,(R (R Z6820 u30 30) u88 88),Z1867,Z1867⟩,⟨Z2893,(R (R Z7652 u30 30) u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u87 Z346 87),(R Z4514 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1192 87),(R Z5296 u126 126),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7003 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3319,Z7843,Z3319,Z3319⟩⟩,⟨⟨(R Z510 u78 78),Z4786,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1353,(R Z5611 u96 96),Z1353,Z1353⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7293 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3829,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R Z5011 u127 127),Z883,Z883⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z6442,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2694 49),(R Z7424 u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4158 u78 78) u102 102),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1062,(R (R (R Z5155 u78 78) u96 96) u126 126),Z1062,Z1062⟩,⟨(R u109 Z1931 109),Z6856,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2975 124),(R Z7682 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4564 u96 96),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1222 u23 23),(R Z5371 u126 126),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u43 Z2212 43),Z7079,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3373⟩,⟨⟨(R Z587 u16 16),(R Z4837 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u27 Z1381 27),(R (R Z5716 u96 96) u127 127),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u113 Z2507 113),(R Z7314 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3877,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z932,(R (R Z5056 u126 126) u127 127),Z932,Z932⟩,⟨Z1756,Z6725,Z1756,Z1756⟩,⟨(R u56 Z2748 56),(R Z7459 u30 30),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z273,Z4228,Z273,Z273⟩,⟨Z1099,Z5197,Z1099,Z1099⟩,⟨Z2017,Z6898,Z2017,Z2017⟩,⟨(R u128 (R u124 Z3085 124) 128),Z7754,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4730 u126 126) u127 127),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1307,Z5432,Z1307,Z1307⟩,⟨(R u43 Z2244 43),Z7161,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3436⟩,⟨⟨(R Z617 u108 108),(R (R Z4881 u102 102) u126 126),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1439 u60 60),(R (R Z5762 u96 96) u102 102),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u49 Z2525 49),(R (R Z7335 u16 16) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R Z4927 u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1514,Z5970,Z1514,Z1514⟩,⟨(R u49 Z2578 49),(R (R Z7364 u16 16) u30 30),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z175,(R Z4045 u127 127),Z175,Z175⟩,⟨Z999,(R (R Z5086 u78 78) u126 126),Z999,Z999⟩,⟨Z1840,Z6783,Z1840,Z1840⟩,⟨(R u56 Z2844 56),(R Z7572 u88 88),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z331,Z4336,Z331,Z331⟩,⟨(R Z1143 u88 88),(R Z5267 u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u56 Z2068 56),(R Z6959 u88 88),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7792 u30 30),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z483,(R (R Z4760 u78 78) u102 102),Z483,Z483⟩,⟨Z1341,(R (R Z5487 u102 102) u127 127),Z1341,Z1341⟩,⟨(R u109 Z2325 109),(R Z7248 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u112 Z810 112),(R Z4965 u127 127),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨(R u27 Z1579 27),Z6330,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u56 Z2647 56),(R Z7390 u16 16),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z193,(R Z4120 u127 127),Z193,Z193⟩,⟨Z1024,(R (R Z5125 u78 78) u126 126),Z1024,Z1024⟩,⟨Z1879,(R Z6824 u88 88),Z1879,Z1879⟩,⟨(R u113 Z2937 113),(R (R Z7656 u30 30) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z356,(R Z4545 u126 126),Z356,Z356⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5312 u126 126) u127 127),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2172,(R Z7007 u30 30),Z2172,Z2172⟩,Z3324⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4798 u127 127),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1357,(R Z5625 u102 102),Z1357,Z1357⟩,⟨(R u128 (R u112 Z2477 112) 128),(R Z7297 u16 16),(R u128 (R u112 Z2477 112) 128),(R u128 (R u112 Z2477 112) 128)⟩,Z3550⟩⟩,⟨⟨⟨Z88,Z3842,Z88,Z88⟩,⟨Z907,(R Z5015 u96 96),Z907,Z907⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6577 u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2713 113),(R Z7430 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z247,(R Z4166 u78 78),Z247,Z247⟩,⟨Z1067,(R (R Z5164 u78 78) u127 127),Z1067,Z1067⟩,⟨Z1955,Z6869,Z1955,Z1955⟩,⟨(R u124 Z2987 124),(R Z7697 u30 30),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z383,(R (R Z4584 u96 96) u126 126),Z383,Z383⟩,⟨(R u27 Z1266 27),(R Z5375 u96 96),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R u43 Z2217 43),(R Z7110 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3382⟩,⟨⟨(R Z591 u16 16),(R Z4858 u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u27 Z1386 27),(R (R Z5731 u102 102) u127 127),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u113 Z2511 113),(R (R Z7320 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3614⟩⟩,⟨⟨⟨Z147,Z3881,Z147,Z147⟩,⟨(R u27 Z945 27),(R Z5062 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1779 u102 102),Z6734,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),Z7474,(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4248 u126 126),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1107,(R Z5206 u126 126),Z1107,Z1107⟩,⟨Z2022,(R (R Z6920 u16 16) u88 88),Z2022,Z2022⟩,⟨(R u124 Z3093 124),(R Z7770 u30 30),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z429,Z4735,Z429,Z429⟩,⟨Z1315,Z5455,Z1315,Z1315⟩,⟨(R u45 Z2300 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3452⟩,⟨⟨(R u45 Z627 45),(R Z4893 u127 127),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u124 Z1459 124),(R (R Z5772 u96 96) u126 126),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2529 49),(R (R Z7339 u16 16) u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3671,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u109 Z657 109),(R Z4908 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1490 u30 30),(R Z5789 u102 102),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u113 Z2550 113),(R Z7349 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z159,Z3886,Z159,Z159⟩,⟨(R Z986 u91 91),(R Z5067 u78 78),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u43 Z1789 43),Z6745,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2787,(R Z7506 u88 88),Z2787,Z2787⟩⟩,⟨⟨Z300,Z4270,Z300,Z300⟩,⟨(R Z1121 u30 30),(R Z5214 u102 102),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R Z2047 u111 111),(R Z6928 u16 16),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R u45 Z3111 45),(R Z7777 u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4743 u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,(R Z5466 u96 96),Z1323,Z1323⟩,⟨(R u45 Z2308 45),(R Z7184 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z749 u16 16),Z4939,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1550,Z6118,Z1550,Z1550⟩,⟨(R u113 Z2602 113),(R Z7371 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z181,Z4056,Z181,Z181⟩,⟨Z1004,(R Z5093 u78 78),Z1004,Z1004⟩,⟨Z1853,Z6790,Z1853,Z1853⟩,⟨(R u56 Z2853 56),Z7621,(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4368 u127 127),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1185 87),(R (R Z5275 u96 96) u126 126),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z2098 u102 102) u120 120),(R Z6975 u88 88),(R (R Z2098 u102 102) u120 120),(R (R Z2098 u102 102) u120 120)⟩,⟨(R Z3232 u64 64),Z7805,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z500,Z4769,Z500,Z500⟩,⟨Z1346,(R (R Z5508 u126 126) u127 127),Z1346,Z1346⟩,⟨(R u45 Z2334 45),(R Z7257 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4989 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u27 Z1591 27),(R Z6414 u30 30),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2670,(R Z7402 u30 30),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z206 1),(R Z4138 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1035,(R Z5142 u78 78),Z1035,Z1035⟩,⟨(R Z1888 u108 108),Z6843,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨Z2963,(R Z7668 u88 88),Z2963,Z2963⟩⟩,⟨⟨Z365,(R Z4554 u96 96),Z365,Z365⟩,⟨Z1215,(R Z5325 u126 126),Z1215,Z1215⟩,⟨Z2199,(R Z7055 u16 16),Z2199,Z2199⟩,Z3339⟩,⟨⟨(R u107 Z551 107),(R Z4805 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1363 27),(R Z5641 u126 126),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u49 Z2495 49),(R Z7303 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3861,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z923,(R Z5030 u102 102),Z923,Z923⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6662,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2726 113),Z7448,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z263,(R (R Z4184 u78 78) u126 126),Z263,Z263⟩,⟨Z1077,(R Z5172 u78 78),Z1077,Z1077⟩,⟨Z1966,Z6886,Z1966,Z1966⟩,⟨(R u43 Z3011 43),(R Z7733 u30 30),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z392,(R (R Z4648 u102 102) u127 127),Z392,Z392⟩,⟨Z1290,(R Z5391 u102 102),Z1290,Z1290⟩,⟨(R u107 Z2232 107),(R Z7139 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3401⟩,⟨⟨Z602,(R (R Z4866 u96 96) u126 126),Z602,Z602⟩,⟨(R u27 Z1418 27),(R (R Z5752 u126 126) u127 127),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u113 Z2516 113),(R Z7327 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u109 Z664 109),(R Z4914 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1495,(R (R Z5822 u102 102) u127 127),Z1495,Z1495⟩,⟨(R u113 Z2554 113),(R Z7354 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z164,(R Z3980 u78 78),Z164,Z164⟩,⟨Z992,(R Z5075 u78 78),Z992,Z992⟩,⟨(R u43 Z1802 43),(R (R Z6767 u16 16) u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u56 Z2795 56),(R Z7533 u30 30),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z307,(R Z4306 u126 126),Z307,Z307⟩,⟨Z1130,(R Z5237 u96 96),Z1130,Z1130⟩,⟨(R u56 Z2052 56),(R Z6937 u30 30),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u45 Z3119 45),(R Z7783 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z466,(R Z4751 u78 78),Z466,Z466⟩,⟨Z1334,(R Z5473 u102 102),Z1334,Z1334⟩,⟨(R u45 Z2312 45),Z7192,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z758,Z4946,Z758,Z758⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R Z6246 u16 16) u88 88),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2613 113),(R Z7379 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z186,Z4096,Z186,Z186⟩,⟨Z1008,(R (R Z5100 u78 78) u126 126),Z1008,Z1008⟩,⟨Z1862,Z6801,Z1862,Z1862⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7646 u88 88),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4464 u126 126),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1189 87),(R Z5286 u102 102),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6988,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3237,Z7834,Z3237,Z3237⟩⟩,⟨⟨(R Z507 u78 78),Z4778,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1350,(R Z5608 u96 96),Z1350,Z1350⟩,⟨(R u45 Z2338 45),(R Z7261 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3823,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5005,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1646 u16 16) u30 30),Z6430,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2682 49),(R Z7414 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4150 u78 78) u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z5149 u78 78) u96 96) u102 102),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u45 Z1904 45),(R Z6851 u30 30),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R Z2970 u60 60),(R Z7676 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4559 u96 96) u102 102),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u56 Z1219 56),(R Z5350 u126 126),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2203 u108 108),Z7068,(R Z2203 u108 108),(R Z2203 u108 108)⟩,Z3357⟩,⟨⟨Z573,Z4827,Z573,Z573⟩,⟨(R u27 Z1367 27),(R Z5710 u96 96),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u49 Z2500 49),(R (R Z7308 u16 16) u88 88),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3874,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z927,(R Z5041 u127 127),Z927,Z927⟩,⟨Z1748,(R Z6719 u88 88),Z1748,Z1748⟩,⟨(R u56 Z2737 56),(R Z7455 u30 30),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z270,Z4210,Z270,Z270⟩,⟨Z1095,(R (R Z5182 u78 78) u127 127),Z1095,Z1095⟩,⟨Z1996,Z6893,Z1996,Z1996⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7739 u30 30),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z401,(R Z4686 u126 126),Z401,Z401⟩,⟨(R Z1304 u91 91),(R Z5402 u127 127),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u107 Z2239 107),Z7152,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3432⟩,⟨⟨(R Z614 u108 108),(R Z4874 u126 126),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1425,(R (R Z5759 u96 96) u126 126),Z1425,Z1425⟩,⟨Z2522,(R (R Z7332 u16 16) u88 88),Z2522,Z2522⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z4922,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1501,(R (R Z5852 u126 126) u127 127),Z1501,Z1501⟩,⟨(R u113 Z2558 113),(R Z7359 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,(R Z4012 u96 96),Z172,Z172⟩,⟨Z996,(R (R Z5080 u78 78) u102 102),Z996,Z996⟩,⟨(R u107 Z1828 107),(R Z6775 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R (R Z2834 u120 120) u127 127),Z7555,(R (R Z2834 u120 120) u127 127),(R (R Z2834 u120 120) u127 127)⟩⟩,⟨⟨Z328,(R Z4330 u96 96),Z328,Z328⟩,⟨Z1140,(R Z5246 u127 127),Z1140,Z1140⟩,⟨(R u56 Z2061 56),Z6942,(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7788 u30 30),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨Z475,(R Z4757 u78 78),Z475,Z475⟩,⟨Z1338,(R Z5480 u127 127),Z1338,Z1338⟩,⟨(R u109 Z2322 109),Z7238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z775 u111 111),Z4957,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1575,(R Z6281 u16 16),Z1575,Z1575⟩,⟨Z2626,(R Z7385 u16 16),Z2626,Z2626⟩⟩,⟨⟨Z190,(R Z4117 u127 127),Z190,Z190⟩,⟨Z1018,(R Z5118 u78 78),Z1018,Z1018⟩,⟨Z1873,(R Z6821 u88 88),Z1873,Z1873⟩,⟨(R u49 Z2902 49),(R (R Z7653 u30 30) u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z348,(R Z4515 u96 96),Z348,Z348⟩,⟨(R u87 Z1193 87),(R Z5297 u127 127),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2155,(R Z7004 u30 30),Z2155,Z2155⟩,Z3320⟩,⟨⟨(R Z511 u78 78),Z4788,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1354,(R (R Z5615 u96 96) u126 126),Z1354,Z1354⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7294 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z904,(R Z5012 u96 96),Z904,Z904⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z6470 u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2700 49),(R (R Z7425 u30 30) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4159 u78 78) u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1063 u23 23),(R (R (R Z5156 u78 78) u96 96) u127 127),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨(R Z1939 u102 102),Z6857,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u124 Z2976 124),(R Z7688 u30 30),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4566 u96 96),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1254,(R Z5372 u127 127),Z1254,Z1254⟩,⟨(R u43 Z2213 43),(R Z7086 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3375⟩,⟨⟨(R Z588 u16 16),(R Z4849 u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u27 Z1382 27),(R Z5723 u126 126),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u113 Z2508 113),(R Z7315 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z933,(R Z5057 u78 78),Z933,Z933⟩,⟨Z1771,Z6727,Z1771,Z1771⟩,⟨(R u56 Z2749 56),Z7462,(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨Z276,Z4230,Z276,Z276⟩,⟨Z1101,(R Z5198 u96 96),Z1101,Z1101⟩,⟨Z2018,Z6913,Z2018,Z2018⟩,⟨(R u124 Z3087 124),Z7755,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4732 u126 126) u127 127),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1309,(R Z5433 u96 96),Z1309,Z1309⟩,⟨(R u43 Z2246 43),Z7164,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3437⟩,⟨⟨Z618,(R (R Z4882 u102 102) u127 127),Z618,Z618⟩,⟨Z1453,(R (R (R Z5766 u96 96) u102 102) u126 126),Z1453,Z1453⟩,⟨(R u49 Z2526 49),(R (R Z7336 u16 16) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,Z4931,Z724,Z724⟩,⟨Z1515,Z5978,Z1515,Z1515⟩,⟨(R u49 Z2579 49),(R (R Z7365 u16 16) u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z176,(R Z4046 u127 127),Z176,Z176⟩,⟨Z1000,(R (R Z5087 u78 78) u127 127),Z1000,Z1000⟩,⟨Z1841,(R Z6784 u30 30),Z1841,Z1841⟩,⟨(R u56 Z2846 56),(R Z7574 u88 88),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4337 u102 102),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R Z1144 u88 88),(R Z5268 u96 96),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u112 Z2080 112),(R Z6962 u30 30),(R u112 Z2080 112),(R u112 Z2080 112)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7794 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z488,(R Z4762 u78 78),Z488,Z488⟩,⟨Z1342,(R Z5492 u126 126),Z1342,Z1342⟩,⟨(R u109 Z2326 109),Z7251,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u112 Z812 112),(R Z4981 u96 96),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1582,Z6350,Z1582,Z1582⟩,⟨(R Z2652 u60 60),(R Z7392 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4124 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1025,(R (R Z5126 u78 78) u127 127),Z1025,Z1025⟩,⟨Z1882,(R Z6830 u30 30),Z1882,Z1882⟩,⟨Z2942,(R (R Z7657 u30 30) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z357,(R Z4547 u126 126),Z357,Z357⟩,⟨(R (R u87 Z1197 87) u88 88),Z5316,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2175,Z7012,Z2175,Z2175⟩,Z3325⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4800,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1358,(R Z5626 u102 102),Z1358,Z1358⟩,⟨(R u128 (R u112 Z2481 112) 128),(R (R Z7298 u16 16) u30 30),(R u128 (R u112 Z2481 112) 128),(R u128 (R u112 Z2481 112) 128)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3847,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z908,(R (R Z5019 u96 96) u126 126),Z908,Z908⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6585 u30 30),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2714 113),Z7434,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z249,(R Z4168 u78 78),Z249,Z249⟩,⟨(R u87 Z1070 87),(R (R Z5165 u78 78) u102 102),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,Z6870,Z1956,Z1956⟩,⟨(R u124 Z2988 124),(R Z7699 u30 30),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z384,(R (R Z4586 u96 96) u127 127),Z384,Z384⟩,⟨(R u27 Z1267 27),(R (R Z5380 u96 96) u126 126),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2222 43),(R Z7112 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3392⟩,⟨⟨Z593,(R Z4859 u96 96),Z593,Z593⟩,⟨Z1413,(R Z5736 u126 126),Z1413,Z1413⟩,⟨(R u113 Z2512 113),(R Z7321 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3615⟩⟩,⟨⟨⟨Z149,Z3882,Z149,Z149⟩,⟨(R u27 Z956 27),(R (R Z5063 u78 78) u96 96),(R u27 Z956 27),(R u27 Z956 27)⟩,⟨(R Z1780 u102 102),(R Z6736 u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7476,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4249 u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1108,(R Z5207 u127 127),Z1108,Z1108⟩,⟨Z2028,(R Z6922 u16 16),Z2028,Z2028⟩,⟨(R u128 (R u124 Z3096 124) 128),(R Z7771 u30 30),(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4736,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,(R Z5462 u126 126),Z1316,Z1316⟩,⟨(R u45 Z2301 45),(R Z7177 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3454⟩,⟨⟨(R u45 Z628 45),(R (R Z4903 u126 126) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R Z5773 u96 96) u127 127),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,⟨(R u49 Z2530 49),(R (R Z7340 u16 16) u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3672,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u109 Z659 109),(R Z4910 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1492,(R (R Z5795 u102 102) u127 127),Z1492,Z1492⟩,⟨(R u113 Z2551 113),(R Z7350 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z160,(R Z3902 u78 78),Z160,Z160⟩,⟨Z989,(R (R Z5071 u78 78) u126 126),Z989,Z989⟩,⟨(R u43 Z1792 43),Z6758,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u56 Z2789 56),(R Z7507 u88 88),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z302,(R Z4274 u96 96),Z302,Z302⟩,⟨Z1126,Z5215,Z1126,Z1126⟩,⟨(R Z2048 u111 111),Z6932,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u45 Z3113 45),(R Z7778 u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z455,Z4745,Z455,Z455⟩,⟨Z1327,(R Z5467 u96 96),Z1327,Z1327⟩,⟨(R u45 Z2309 45),(R Z7185 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3716,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z751,(R Z4942 u96 96),Z751,Z751⟩,⟨(R (R Z1566 u78 78) u96 96),Z6182,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u113 Z2603 113),(R Z7374 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z182,Z4080,Z182,Z182⟩,⟨Z1005,(R (R Z5094 u78 78) u102 102),Z1005,Z1005⟩,⟨Z1856,(R Z6794 u88 88),Z1856,Z1856⟩,⟨(R u56 Z2856 56),(R (R Z7634 u30 30) u88 88),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4430 u96 96),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1186 87),(R (R Z5276 u96 96) u127 127),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2102,(R Z6976 u88 88),Z2102,Z2102⟩,⟨(R Z3234 u64 64),Z7819,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z501,Z4771,Z501,Z501⟩,⟨Z1347,(R Z5598 u96 96),Z1347,Z1347⟩,⟨(R u45 Z2335 45),(R Z7258 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4990 u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1612 87),Z6418,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u124 Z2674 124),Z7405,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4145 u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1036 u88 88),(R (R Z5146 u78 78) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1889 u108 108),Z6844,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2964,(R Z7673 u88 88),Z2964,Z2964⟩⟩,⟨⟨Z366,(R Z4556 u96 96),Z366,Z366⟩,⟨(R u56 Z1216 56),(R Z5326 u127 127),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2200,(R (R Z7056 u16 16) u88 88),Z2200,Z2200⟩,Z3351⟩,⟨⟨(R u107 Z556 107),Z4806,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u27 Z1364 27),(R (R Z5652 u126 126) u127 127),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u49 Z2496 49),(R Z7304 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z924,(R (R Z5034 u102 102) u126 126),Z924,Z924⟩,⟨Z1731,Z6713,Z1731,Z1731⟩,⟨Z2731,Z7449,Z2731,Z2731⟩⟩,⟨⟨Z267,(R (R Z4186 u78 78) u127 127),Z267,Z267⟩,⟨(R u87 Z1082 87),(R (R Z5176 u78 78) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1967,Z6887,Z1967,Z1967⟩,⟨(R u43 Z3016 43),(R Z7735 u30 30),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z394,Z4652,Z394,Z394⟩,⟨Z1299,(R (R Z5395 u102 102) u126 126),Z1299,Z1299⟩,⟨(R u107 Z2233 107),(R Z7140 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3417⟩,⟨⟨Z603,(R (R Z4867 u96 96) u127 127),Z603,Z603⟩,⟨(R u27 Z1419 27),(R (R Z5753 u96 96) u102 102),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2517 113),(R Z7328 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3680,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z665 u78 78),(R (R Z4919 u78 78) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1496,(R (R Z5826 u102 102) u126 126),Z1496,Z1496⟩,⟨(R u113 Z2555 113),(R Z7356 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z165,Z4006,Z165,Z165⟩,⟨Z993,(R Z5077 u78 78),Z993,Z993⟩,⟨(R u107 Z1815 107),(R (R Z6770 u16 16) u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2804,(R Z7534 u30 30),Z2804,Z2804⟩⟩,⟨⟨Z309,(R Z4307 u126 126),Z309,Z309⟩,⟨Z1131,(R Z5239 u102 102),Z1131,Z1131⟩,⟨Z2053,Z6939,Z2053,Z2053⟩,⟨(R u45 Z3121 45),(R Z7784 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z471,(R Z4752 u78 78),Z471,Z471⟩,⟨Z1335,Z5474,Z1335,Z1335⟩,⟨(R u109 Z2315 109),(R Z7193 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩⟩,⟨⟨⟨Z35,Z3724,Z35,Z35⟩,⟨(R Z772 u111 111),(R Z4950 u126 126),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R Z6254 u16 16),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u113 Z2614 113),(R Z7380 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z187,Z4100,Z187,Z187⟩,⟨Z1009,(R (R Z5101 u78 78) u127 127),Z1009,Z1009⟩,⟨Z1863,Z6812,Z1863,Z1863⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z7647 u88 88),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z344,(R Z4468 u127 127),Z344,Z344⟩,⟨(R u87 Z1190 87),(R (R Z5290 u102 102) u126 126),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6997,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3317,Z7835,Z3317,Z3317⟩⟩,⟨⟨(R Z508 u78 78),(R Z4782 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1351,(R (R Z5609 u96 96) u102 102),Z1351,Z1351⟩,⟨(R u45 Z2339 45),(R Z7263 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3826,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5006,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6434,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2687 49),Z7417,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4152 u78 78) u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),(R (R Z5150 u78 78) u96 96),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1913,(R Z6852 u30 30),Z1913,Z1913⟩,⟨Z2971,(R Z7678 u88 88),Z2971,Z2971⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4560 u96 96) u102 102),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u56 Z1220 56),(R Z5351 u127 127),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R Z2204 u108 108),Z7075,(R Z2204 u108 108),(R Z2204 u108 108)⟩,Z3359⟩,⟨⟨Z579,(R Z4828 u96 96),Z579,Z579⟩,⟨(R u27 Z1371 27),(R Z5711 u96 96),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u49 Z2505 49),(R Z7310 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3875,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z930,(R Z5045 u126 126),Z930,Z930⟩,⟨Z1754,Z6723,Z1754,Z1754⟩,⟨(R u56 Z2745 56),(R Z7456 u30 30),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z271,(R Z4214 u96 96),Z271,Z271⟩,⟨Z1096,(R (R (R Z5192 u78 78) u126 126) u127 127),Z1096,Z1096⟩,⟨Z2009,Z6895,Z2009,Z2009⟩,⟨(R u128 (R u124 Z3079 124) 128),Z7748,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4688 u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1305,(R Z5407 u127 127),Z1305,Z1305⟩,⟨(R u107 Z2240 107),Z7155,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3433⟩,⟨⟨(R Z615 u108 108),(R Z4875 u127 127),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1427,(R (R Z5760 u96 96) u127 127),Z1427,Z1427⟩,⟨(R u49 Z2523 49),(R (R Z7333 u16 16) u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z4924,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1503,(R (R Z5862 u126 126) u127 127),Z1503,Z1503⟩,⟨(R u49 Z2576 49),(R (R Z7362 u16 16) u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z173,(R Z4042 u126 126),Z173,Z173⟩,⟨Z997,(R Z5081 u78 78),Z997,Z997⟩,⟨Z1833,Z6779,Z1833,Z1833⟩,⟨(R u56 Z2841 56),Z7564,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u87 Z329 87),(R Z4332 u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1141,(R Z5258 u96 96),Z1141,Z1141⟩,⟨Z2062,Z6943,Z2062,Z2062⟩,⟨Z3163,(R Z7789 u30 30),Z3163,Z3163⟩⟩,⟨⟨Z477,(R (R Z4758 u78 78) u96 96),Z477,Z477⟩,⟨Z1339,(R Z5481 u102 102),Z1339,Z1339⟩,⟨(R u109 Z2323 109),(R Z7239 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z776 u111 111),(R Z4958 u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1576,Z6298,Z1576,Z1576⟩,⟨Z2628,(R Z7388 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z191,(R Z4118 u127 127),Z191,Z191⟩,⟨Z1019,(R (R Z5119 u78 78) u102 102),Z1019,Z1019⟩,⟨Z1875,(R Z6822 u88 88),Z1875,Z1875⟩,⟨(R u113 Z2928 113),(R (R Z7654 u30 30) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z353,(R Z4516 u96 96),Z353,Z353⟩,⟨(R u87 Z1194 87),(R Z5301 u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2169,(R Z7005 u30 30),Z2169,Z2169⟩,Z3321⟩,⟨⟨Z512,(R Z4789 u96 96),Z512,Z512⟩,⟨Z1355,(R (R Z5616 u96 96) u127 127),Z1355,Z1355⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7295 u16 16) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3831,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,(R (R Z5013 u96 96) u102 102),Z905,Z905⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z6474 u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2708 113),(R Z7428 u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4160 u78 78) u102 102),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1064 u23 23),(R (R Z5157 u78 78) u102 102),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1947,Z6858,Z1947,Z1947⟩,⟨Z2982,Z7692,Z2982,Z2982⟩⟩,⟨⟨Z380,(R Z4568 u96 96),Z380,Z380⟩,⟨(R u27 Z1255 27),(R Z5373 u96 96),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u43 Z2214 43),Z7088,(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3378⟩,⟨⟨Z589,Z4853,Z589,Z589⟩,⟨(R u27 Z1383 27),(R Z5724 u127 127),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u113 Z2509 113),(R Z7316 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3596⟩⟩,⟨⟨⟨Z139,Z3879,Z139,Z139⟩,⟨Z934,(R Z5058 u78 78),Z934,Z934⟩,⟨Z1772,(R Z6732 u16 16),Z1772,Z1772⟩,⟨(R u56 Z2750 56),Z7468,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z285,Z4232,Z285,Z285⟩,⟨Z1102,(R Z5200 u102 102),Z1102,Z1102⟩,⟨Z2020,(R Z6917 u16 16),Z2020,Z2020⟩,⟨(R u128 (R u124 Z3089 124) 128),Z7759,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z406,(R Z4733 u78 78),Z406,Z406⟩,⟨Z1310,(R Z5435 u102 102),Z1310,Z1310⟩,⟨(R u43 Z2251 43),(R Z7173 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3439⟩,⟨⟨(R u45 Z622 45),(R Z4887 u126 126),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u124 Z1454 124),(R (R (R Z5767 u96 96) u102 102) u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u49 Z2527 49),(R (R Z7337 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z746 u16 16),(R Z4935 u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1516,Z6006,Z1516,Z1516⟩,⟨(R u49 Z2587 49),(R (R Z7366 u16 16) u30 30),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,(R Z4047 u127 127),Z178,Z178⟩,⟨Z1001,(R Z5089 u78 78),Z1001,Z1001⟩,⟨Z1849,Z6786,Z1849,Z1849⟩,⟨(R u56 Z2847 56),(R Z7599 u30 30),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z333,(R Z4338 u102 102),Z333,Z333⟩,⟨(R Z1145 u88 88),(R (R Z5269 u96 96) u102 102),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2082,Z6967,Z2082,Z2082⟩,⟨(R (R Z3182 u30 30) u64 64),Z7797,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z489,(R (R Z4766 u78 78) u126 126),Z489,Z489⟩,⟨Z1343,(R Z5493 u127 127),Z1343,Z1343⟩,⟨(R u109 Z2327 109),Z7252,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3769,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u112 Z821 112),Z4982,(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u27 Z1584 27),(R Z6402 u88 88),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u124 Z2662 124),(R Z7395 u16 16),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4126 u78 78),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1029,(R (R Z5138 u78 78) u96 96),Z1029,Z1029⟩,⟨(R Z1884 u108 108),Z6833,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨Z2946,(R (R Z7658 u30 30) u88 88),Z2946,Z2946⟩⟩,⟨⟨Z359,(R Z4548 u126 126),Z359,Z359⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5317 u96 96),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2176,Z7023,Z2176,Z2176⟩,Z3326⟩,⟨⟨(R u107 Z542 107),Z4802,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1359,(R (R Z5630 u102 102) u126 126),Z1359,Z1359⟩,⟨(R u112 (R (R Z2483 u108 108) u111 111) 112),(R Z7300 u16 16),(R u112 (R (R Z2483 u108 108) u111 111) 112),(R u112 (R (R Z2483 u108 108) u111 111) 112)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3848,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z920,(R (R Z5020 u96 96) u127 127),Z920,Z920⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z6586 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2718 113),(R Z7435 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z258,(R (R Z4181 u78 78) u126 126),Z258,Z258⟩,⟨(R u87 Z1071 87),(R (R Z5166 u78 78) u102 102),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1962,Z6871,Z1962,Z1962⟩,⟨Z2992,(R Z7700 u30 30),Z2992,Z2992⟩⟩,⟨⟨Z386,(R (R Z4588 u96 96) u127 127),Z386,Z386⟩,⟨Z1279,(R (R Z5381 u96 96) u127 127),Z1279,Z1279⟩,⟨(R u43 Z2223 43),(R Z7113 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3393⟩,⟨⟨Z594,(R (R Z4860 u96 96) u102 102),Z594,Z594⟩,⟨(R u27 Z1414 27),(R Z5737 u127 127),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u113 Z2513 113),(R Z7322 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3616⟩⟩,⟨⟨⟨Z150,Z3883,Z150,Z150⟩,⟨(R Z959 u23 23),(R Z5064 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1781,(R Z6739 u30 30),Z1781,Z1781⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7477,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4250 u127 127),(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨(R Z2043 u111 111),(R (R Z6923 u16 16) u30 30),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R u124 (R Z3102 u108 108) 124),(R Z7772 u30 30),(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u65 Z437 65),Z4738,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R Z5463 u127 127),Z1317,Z1317⟩,⟨(R u45 Z2304 45),(R Z7178 u16 16),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3455⟩,⟨⟨(R u45 Z631 45),(R Z4904 u78 78),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1466,(R (R Z5777 u96 96) u126 126),Z1466,Z1466⟩,⟨(R u49 Z2531 49),(R (R Z7341 u16 16) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3675,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u109 Z660 109),(R (R Z4911 u78 78) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1493,(R (R Z5816 u126 126) u127 127),Z1493,Z1493⟩,⟨(R u113 Z2552 113),(R Z7351 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z161,Z3974,Z161,Z161⟩,⟨Z990,(R (R Z5072 u78 78) u127 127),Z990,Z990⟩,⟨(R u43 Z1793 43),(R Z6765 u16 16),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u56 Z2792 56),(R Z7508 u88 88),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z304,(R Z4284 u102 102),Z304,Z304⟩,⟨Z1127,(R Z5220 u126 126),Z1127,Z1127⟩,⟨Z2049,Z6933,Z2049,Z2049⟩,⟨(R u45 Z3115 45),(R Z7780 u30 30),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z459,(R Z4749 u126 126),Z459,Z459⟩,⟨(R Z1330 u30 30),(R (R Z5471 u96 96) u126 126),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 Z2310 45),(R Z7186 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z752,Z4943,Z752,Z752⟩,⟨(R (R Z1567 u96 96) u126 126),(R Z6238 u16 16),(R (R Z1567 u96 96) u126 126),(R (R Z1567 u96 96) u126 126)⟩,⟨(R u113 Z2604 113),(R Z7377 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z184,(R Z4084 u96 96),Z184,Z184⟩,⟨Z1006,(R Z5095 u78 78),Z1006,Z1006⟩,⟨Z1858,(R Z6797 u30 30),Z1858,Z1858⟩,⟨(R u56 Z2859 56),(R (R Z7643 u30 30) u88 88),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z341,(R Z4432 u96 96),Z341,Z341⟩,⟨(R u87 Z1187 87),(R Z5283 u126 126),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6977 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z3235 u64 64),Z7821,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z505,Z4773,Z505,Z505⟩,⟨Z1348,(R Z5606 u126 126),Z1348,Z1348⟩,⟨(R u45 Z2336 45),(R Z7259 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3799,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5002 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1621 u91 91) u96 96) u127 127),Z6422,(R (R (R Z1621 u91 91) u96 96) u127 127),(R (R (R Z1621 u91 91) u96 96) u127 127)⟩,⟨(R Z2677 u120 120),Z7406,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4146 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1037 u88 88),(R (R Z5147 u78 78) u127 127),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1890,(R Z6849 u30 30),Z1890,Z1890⟩,⟨Z2965,(R Z7674 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z369,(R (R Z4557 u96 96) u102 102),Z369,Z369⟩,⟨(R u56 Z1217 56),(R Z5344 u102 102),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2201,(R Z7062 u16 16),Z2201,Z2201⟩,Z3352⟩,⟨⟨(R Z559 u91 91),(R Z4811 u126 126),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1365 27),(R Z5708 u96 96),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u49 Z2497 49),(R Z7305 u16 16),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z925,(R (R Z5035 u102 102) u127 127),Z925,Z925⟩,⟨Z1742,(R Z6715 u16 16),Z1742,Z1742⟩,⟨Z2734,Z7451,Z2734,Z2734⟩⟩,⟨⟨Z268,(R (R Z4188 u78 78) u127 127),Z268,Z268⟩,⟨(R u87 Z1083 87),(R (R Z5177 u78 78) u127 127),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1968,(R Z6889 u88 88),Z1968,Z1968⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7736 u30 30),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z397,(R Z4668 u126 126),Z397,Z397⟩,⟨(R Z1301 u91 91),(R (R Z5396 u102 102) u127 127),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u107 Z2234 107),(R Z7141 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3418⟩,⟨⟨Z605,(R Z4868 u102 102),Z605,Z605⟩,⟨(R u27 Z1421 27),(R Z5754 u96 96),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u113 Z2518 113),(R Z7329 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4920 u78 78) u127 127),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1497,(R (R Z5827 u102 102) u127 127),Z1497,Z1497⟩,⟨(R u113 Z2556 113),(R Z7357 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z166,Z4008,Z166,Z166⟩,⟨Z994,(R (R Z5078 u78 78) u96 96),Z994,Z994⟩,⟨(R u107 Z1818 107),(R Z6773 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u87 Z2829 87),(R Z7535 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z318,(R Z4308 u126 126),Z318,Z318⟩,⟨Z1138,Z5241,Z1138,Z1138⟩,⟨(R u56 Z2055 56),Z6940,(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u109 Z3150 109),(R Z7785 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z472,(R Z4753 u78 78),Z472,Z472⟩,⟨Z1336,Z5475,Z1336,Z1336⟩,⟨(R u109 Z2316 109),Z7200,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3733,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z773 u111 111),(R Z4951 u127 127),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1572,(R (R Z6257 u16 16) u30 30),Z1572,Z1572⟩,⟨(R u113 Z2616 113),(R Z7383 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z188,(R Z4114 u126 126),Z188,Z188⟩,⟨Z1010,(R Z5116 u78 78),Z1010,Z1010⟩,⟨Z1866,(R Z6819 u88 88),Z1866,Z1866⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7648 u88 88),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u87 Z345 87),(R Z4513 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1191 87),(R (R Z5291 u102 102) u127 127),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7002 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3318,Z7837,Z3318,Z3318⟩⟩,⟨⟨Z509,(R Z4783 u127 127),Z509,Z509⟩,⟨Z1352,(R Z5610 u96 96),Z1352,Z1352⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7280,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3827,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z5010 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6438,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2688 49),Z7419,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4157 u78 78) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,(R (R Z5151 u78 78) u96 96),Z1042,Z1042⟩,⟨(R u109 Z1930 109),(R Z6854 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2972 u60 60),(R Z7679 u88 88),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4562 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R Z5363 u96 96),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R Z2205 u108 108),Z7076,(R Z2205 u108 108),(R Z2205 u108 108)⟩,Z3372⟩,⟨⟨(R Z586 u16 16),(R Z4836 u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u27 Z1374 27),(R (R Z5715 u96 96) u126 126),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u113 Z2506 113),(R (R Z7311 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3876,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z931,(R Z5046 u127 127),Z931,Z931⟩,⟨Z1755,Z6724,Z1755,Z1755⟩,⟨(R u56 Z2746 56),(R Z7457 u30 30),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z272,(R Z4224 u102 102),Z272,Z272⟩,⟨Z1098,Z5193,Z1098,Z1098⟩,⟨Z2015,Z6897,Z2015,Z2015⟩,⟨(R u128 (R u124 Z3083 124) 128),Z7750,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R Z403 u88 88),(R Z4692 u127 127),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1306 u91 91),(R (R Z5417 u126 126) u127 127),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z7160,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,Z3434⟩,⟨⟨(R Z616 u108 108),(R Z4876 u102 102),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1430,(R (R Z5761 u96 96) u102 102),Z1430,Z1430⟩,⟨(R u49 Z2524 49),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z696 u30 30),Z4926,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1513,Z5903,Z1513,Z1513⟩,⟨(R u49 Z2577 49),(R (R Z7363 u16 16) u30 30),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z174,(R Z4044 u126 126),Z174,Z174⟩,⟨Z998,(R Z5082 u78 78),Z998,Z998⟩,⟨Z1837,(R Z6781 u88 88),Z1837,Z1837⟩,⟨(R u56 Z2843 56),(R (R Z7569 u30 30) u88 88),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z330,Z4334,Z330,Z330⟩,⟨(R Z1142 u88 88),(R Z5266 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2065 56),(R Z6950 u30 30),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R Z3179 u64 64),(R Z7791 u30 30),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z478,(R Z4759 u78 78),Z478,Z478⟩,⟨Z1340,(R (R Z5486 u102 102) u126 126),Z1340,Z1340⟩,⟨(R u109 Z2324 109),Z7246,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z808,(R Z4964 u126 126),Z808,Z808⟩,⟨(R u27 Z1578 27),Z6326,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u56 Z2634 56),(R Z7389 u16 16),(R u56 Z2634 56),(R u56 Z2634 56)⟩⟩,⟨⟨Z192,(R Z4119 u127 127),Z192,Z192⟩,⟨Z1023,(R Z5120 u78 78),Z1023,Z1023⟩,⟨Z1876,(R Z6823 u88 88),Z1876,Z1876⟩,⟨(R u113 Z2934 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,Z4528,Z354,Z354⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5302 u127 127),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2171,(R Z7006 u30 30),Z2171,Z2171⟩,Z3322⟩,⟨⟨(R u43 Z519 43),(R Z4797 u126 126),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1356,(R Z5623 u126 126),Z1356,Z1356⟩,⟨(R u128 (R u112 Z2475 112) 128),(R Z7296 u16 16),(R u128 (R u112 Z2475 112) 128),(R u128 (R u112 Z2475 112) 128)⟩,Z3547⟩⟩,⟨⟨⟨Z87,Z3832,Z87,Z87⟩,⟨Z906,(R Z5014 u96 96),Z906,Z906⟩,⟨Z1678,Z6551,Z1678,Z1678⟩,⟨(R u113 Z2712 113),(R Z7429 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z244,(R Z4164 u78 78),Z244,Z244⟩,⟨(R Z1065 u23 23),(R (R Z5163 u78 78) u126 126),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1950,Z6863,Z1950,Z1950⟩,⟨(R u124 Z2986 124),Z7695,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z381,(R (R Z4582 u96 96) u126 126),Z381,Z381⟩,⟨(R u27 Z1258 27),(R (R Z5374 u96 96) u102 102),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u43 Z2216 43),(R (R Z7109 u30 30) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3380⟩,⟨⟨(R Z590 u16 16),(R Z4857 u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u27 Z1385 27),(R (R Z5730 u102 102) u126 126),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u113 Z2510 113),(R Z7317 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3880,Z141,Z141⟩,⟨Z936,(R Z5060 u78 78),Z936,Z936⟩,⟨(R Z1778 u102 102),Z6733,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2754,Z7471,Z2754,Z2754⟩⟩,⟨⟨(R Z294 u78 78),(R Z4246 u126 126),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,Z5202,Z1105,Z1105⟩,⟨Z2021,(R Z6919 u16 16),Z2021,Z2021⟩,⟨(R u128 (R u124 Z3091 124) 128),Z7761,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4734,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1311,(R Z5441 u126 126),Z1311,Z1311⟩,⟨(R u45 Z2299 45),(R Z7175 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3451⟩,⟨⟨(R u45 Z625 45),(R Z4892 u126 126),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u124 Z1455 124),(R Z5768 u96 96),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2528 49),(R (R Z7338 u16 16) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z747 u16 16),(R Z4936 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1517,Z6010,Z1517,Z1517⟩,⟨(R u49 Z2588 49),(R (R Z7367 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,(R Z4048 u127 127),Z179,Z179⟩,⟨Z1002,(R Z5091 u78 78),Z1002,Z1002⟩,⟨Z1850,Z6787,Z1850,Z1850⟩,⟨(R u56 Z2850 56),(R Z7600 u30 30),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4339 u102 102),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1146,(R Z5270 u96 96),Z1146,Z1146⟩,⟨(R u112 Z2084 112),(R (R Z6973 u30 30) u88 88),(R u112 Z2084 112),(R u112 Z2084 112)⟩,⟨(R Z3183 u30 30),Z7798,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z495,(R (R Z4767 u78 78) u127 127),Z495,Z495⟩,⟨Z1344,(R Z5497 u126 126),Z1344,Z1344⟩,⟨(R (R u109 Z2328 109) u111 111),Z7253,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4983 u102 102),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨(R u27 Z1585 27),Z6406,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u124 Z2663 124),(R Z7399 u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4130 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1030,(R (R Z5140 u78 78) u102 102),Z1030,Z1030⟩,⟨(R Z1885 u108 108),(R Z6839 u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2952,(R Z7661 u88 88),Z2952,Z2952⟩⟩,⟨⟨Z360,(R Z4550 u127 127),Z360,Z360⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5319 u102 102),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2177,Z7025,Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u107 Z545 107),(R Z4803 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u27 Z1361 27),(R (R Z5631 u102 102) u127 127),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u49 Z2490 49),(R Z7301 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3849,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z921,(R Z5027 u126 126),Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6587 u30 30),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2719 113),Z7442,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z261,(R (R Z4182 u78 78) u126 126),Z261,Z261⟩,⟨(R u87 Z1072 87),(R (R (R Z5170 u78 78) u102 102) u126 126),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1964,Z6872,Z1964,Z1964⟩,⟨(R Z2997 u126 126),(R Z7701 u30 30),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨Z388,(R (R Z4644 u102 102) u126 126),Z388,Z388⟩,⟨Z1286,Z5384,Z1286,Z1286⟩,⟨(R u43 Z2224 43),(R Z7114 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3394⟩,⟨⟨Z596,(R Z4861 u96 96),Z596,Z596⟩,⟨(R u27 Z1415 27),(R Z5741 u126 126),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u113 Z2514 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3617⟩⟩,⟨⟨⟨Z156,Z3884,Z156,Z156⟩,⟨(R u87 Z968 87),(R (R Z5065 u78 78) u102 102),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1782 u102 102),Z6740,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7502 u88 88),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4251 u127 127),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1114,(R Z5212 u96 96),Z1114,Z1114⟩,⟨(R Z2044 u111 111),(R Z6925 u16 16),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z3105,(R Z7774 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z440 65),Z4740,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R Z5464 u96 96),Z1321,Z1321⟩,⟨(R u45 Z2306 45),(R (R Z7179 u16 16) u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3456⟩,⟨⟨(R u45 Z633 45),(R Z4905 u78 78),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1477,(R (R Z5778 u96 96) u127 127),Z1477,Z1477⟩,⟨(R u49 Z2532 49),(R Z7343 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3668⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30437 ok30437)
