import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s35178 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 32298555) (lf 7331291494119466) (lf 3589)) (node (lf 3899402765) (lf 50415168) (lf 3899402765) (lf 3899402765)) (node (lf 7664848407) (lf 44069928) (lf 7664848407) (lf 7664848407)) (node (lf 45591) (lf 15347303863334) (lf 45591) (lf 45591))) (node (node (lf 5509489161) (lf 220441) (lf 5509489161) (lf 5509489161)) (node (lf 6319001095) (lf 25807585296) (lf 6319001095) (lf 6319001095)) (node (lf 49637548) (lf 6767930561817652) (lf 49637548) (lf 49637548)) (node (lf 25475669) (lf 16385215355964) (lf 25475669) (lf 25475669))) (node (node (lf 14041896524426) (lf 205117) (lf 14041896524426) (lf 14041896524426)) (node (lf 14642600485) (lf 14588952212504) (lf 14642600485) (lf 14642600485)) (node (lf 52792969) (lf 28504533056) (lf 52792969) (lf 52792969)) (node (lf 64342693) (lf 8314800625960972) (lf 64342693) (lf 64342693))) (node (node (lf 40709779) (lf 202101) (lf 40709779) (lf 40709779)) (node (lf 5478632320136138768) (lf 13769684058140) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 8389164252632262) (lf 14523737072652) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288291535) (lf 14313536385044) (lf 34288291535) (lf 34288291535)))) (node (node (node (lf 83595) (lf 62017) (lf 8601228238968880) (lf 83595)) (node (lf 41758351) (lf 10464695169040) (lf 41758351) (lf 41758351)) (node (lf 7664855577) (lf 34135407656) (lf 7664855577) (lf 7664855577)) (node (lf 126687) (lf 14523744937002) (lf 126687) (lf 126687))) (node (node (lf 22722978441) (lf 204069) (lf 22722978441) (lf 22722978441)) (node (lf 7661178405) (lf 12527360030744) (lf 7661178405) (lf 7661178405)) (node (lf 17068593) (lf 30112006196) (lf 17068593) (lf 17068593)) (node (lf 130783) (lf 6624300948789256) (lf 130783) (lf 130783))) (node (node (lf 10877042234502) (lf 213321) (lf 10877042234502) (lf 10877042234502)) (node (lf 31855040141) (lf 30104666136) (lf 31855040141) (lf 31855040141)) (node (lf 54367883) (lf 34144844876) (lf 54367883) (lf 54367883)) (node (lf 60658345) (lf 12938067865612) (lf 60658345) (lf 60658345))) (node (node (lf 4974933053049678340) (lf 99875) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420680164066322) (lf 7048440515153950) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 10891858449) (lf 14522663851022) (lf 10891858449) (lf 10891858449)) (node (lf 41521) (lf 7330466055086116) (lf 41521) (lf 41521)))) (node (node (node (lf 37032581) (lf 222127) (lf 8387374836385852) (lf 37032581)) (node (lf 30106267792) (lf 11564211523600) (lf 30106267792) (lf 30106267792)) (node (lf 16255308313) (lf 7473128763594796) (lf 16255308313) (lf 16255308313)) (node (lf 31765017) (lf 14526162438192) (lf 31765017) (lf 31765017))) (node (node (lf 19682827) (lf 211245) (lf 19682827) (lf 19682827)) (node (lf 44387977) (lf 6766964731039768) (lf 44387977) (lf 44387977)) (node (lf 5840188786643076100) (lf 27696602166) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 6381115388755739682) (lf 6626362533106696) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 10884489737) (lf 212309) (lf 10884489737) (lf 10884489737)) (node (lf 8316454742345868) (lf 14041341775900) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 31864494795) (lf 14518904167432) (lf 31864494795) (lf 31864494795)) (node (lf 65919723) (lf 6626363338413070) (lf 65919723) (lf 65919723))) (node (node (lf 14433815) (lf 42810398) (lf 14433815) (lf 14433815)) (node (lf 7126927893) (lf 24469072926) (lf 7126927893) (lf 7126927893)) (node (lf 30253882001) (lf 14521860114452) (lf 30253882001) (lf 30253882001)) (node (lf 13096848483985460) (lf 8316453114640420) (lf 13096848483985460) (lf 13096848483985460)))) (node (node (node (lf 18619911) (lf 213265) (lf 18619911) (lf 18619911)) (node (lf 5263726380768838660) (lf 6415944567515152) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 8740173365) (lf 29742) (lf 8740173365) (lf 8740173365)) (node (lf 38427) (lf 16795918985266) (lf 38427) (lf 38427))) (node (node (lf 10346576397) (lf 219445) (lf 10346576397) (lf 10346576397)) (node (lf 16103487915146) (lf 6415945641256984) (lf 16103487915146) (lf 16103487915146)) (node (lf 54366919) (lf 17072526508090) (lf 54366919) (lf 54366919)) (node (lf 8530729332999330) (lf 8599298724896776) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 23794621065) (lf 217441) (lf 23794621065) (lf 23794621065)) (node (lf 6589012521) (lf 33317477404) (lf 6589012521) (lf 6589012521)) (node (lf 8318657665534092) (lf 14527762571272) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 31871060172) (lf 6625951826855956) (lf 31871060172) (lf 31871060172))) (node (node (lf 9857679021583380) (lf 47220276) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 32932981427) (lf 13216704912424) (lf 32932981427) (lf 32932981427)) (node (lf 11967695381) (lf 14522669618212) (lf 11967695381) (lf 11967695381)) (node (lf 65400563) (lf 6909078489036838) (lf 65400563) (lf 65400563))))) (node (node (node (node (lf 9739) (lf 130687) (lf 12255703884848) (lf 9739)) (node (lf 9998687764228108) (lf 53560908) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 10915271776429078) (lf 7894516061208616) (lf 10915271776429078) (lf 10915271776429078)) (node (lf 36375) (lf 28363485222) (lf 36375) (lf 36375))) (node (node (lf 4757210232804084740) (lf 217373) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 5299825134215644166) (lf 7262018771392528) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 66945695) (lf 13768073442356) (lf 66945695) (lf 66945695)) (node (lf 24422941) (lf 16383606840388) (lf 24422941) (lf 24422941))) (node (node (lf 6312697351) (lf 213313) (lf 6312697351) (lf 6312697351)) (node (lf 8199096845) (lf 7190826466705432) (lf 8199096845) (lf 8199096845)) (node (lf 52791945) (lf 34141699136) (lf 52791945) (lf 52791945)) (node (lf 31247911) (lf 6204150601765900) (lf 31247911) (lf 31247911))) (node (node (lf 76309) (lf 215971) (lf 76309) (lf 76309)) (node (lf 25950507665) (lf 15418957791260) (lf 25950507665) (lf 25950507665)) (node (lf 107089) (lf 14526153000972) (lf 107089) (lf 107089)) (node (lf 34154075342) (lf 8386819711858708) (lf 34154075342) (lf 34154075342)))) (node (node (node (lf 6836920372497540) (lf 197891) (lf 16791473516594) (lf 6836920372497540)) (node (lf 41758351) (lf 7188076613873680) (lf 41758351) (lf 41758351)) (node (lf 16257413687) (lf 14041878649900) (lf 16257413687) (lf 16257413687)) (node (lf 126615) (lf 14526160865322) (lf 126615) (lf 126615))) (node (node (lf 5921439234722948) (lf 200999) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 7661178377) (lf 14588952197144) (lf 7661178377) (lf 7661178377)) (node (lf 98993) (lf 34138553396) (lf 98993) (lf 98993)) (node (lf 59095761) (lf 6624438387743752) (lf 59095761) (lf 59095761))) (node (node (lf 14177456430726) (lf 200011) (lf 14177456430726) (lf 14177456430726)) (node (lf 25413638797) (lf 12528165338140) (lf 25413638797) (lf 25413638797)) (node (lf 10354461197) (lf 34145369166) (lf 10354461197) (lf 10354461197)) (node (lf 65376937) (lf 8316449893414924) (lf 65376937) (lf 65376937))) (node (node (lf 28628560517) (lf 42803216) (lf 28628560517) (lf 28628560517)) (node (lf 16654588274338) (lf 8948396622106654) (lf 16654588274338) (lf 16654588274338)) (node (lf 25469513) (lf 14523737596942) (lf 25469513) (lf 25469513)) (node (lf 65923827) (lf 6626916047021092) (lf 65923827) (lf 65923827)))) (node (node (node (lf 39131781) (lf 201993) (lf 8601229849581628) (lf 39131781)) (node (lf 18979) (lf 7892863572529168) (lf 18979) (lf 18979)) (node (lf 5624718865319612440) (lf 8740315924047916) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 56994457) (lf 16247773255728) (lf 56994457) (lf 56994457))) (node (node (lf 53287563) (lf 198961) (lf 53287563) (lf 53287563)) (node (lf 46486153) (lf 22588444696) (lf 46486153) (lf 46486153)) (node (lf 27567426181) (lf 34139077686) (lf 27567426181) (lf 27567426181)) (node (lf 117443) (lf 7330462296989704) (lf 117443) (lf 117443))) (node (node (lf 9575653213214728) (lf 221525) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 6589009423) (lf 23097530396) (lf 6589009423) (lf 6589009423)) (node (lf 31864494789) (lf 15346490689544) (lf 31864494789) (lf 31864494789)) (node (lf 62772939) (lf 8315625528123406) (lf 62772939) (lf 62772939))) (node (node (lf 48050839) (lf 51204136) (lf 48050839) (lf 48050839)) (node (lf 8202250773) (lf 7261196016713758) (lf 8202250773) (lf 8202250773)) (node (lf 15421268400272) (lf 15348104454164) (lf 15421268400272) (lf 15421268400272)) (node (lf 33484556981) (lf 8601226628356132) (lf 33484556981) (lf 33484556981)))) (node (node (node (lf 52236935) (lf 212243) (lf 52236935) (lf 52236935)) (node (lf 30781297317) (lf 6767925729979408) (lf 30781297317) (lf 30781297317)) (node (lf 8202775069) (lf 50364462) (lf 8202775069) (lf 8202775069)) (node (lf 113355) (lf 28374507576) (lf 113355) (lf 113355))) (node (node (lf 4830535840238408708) (lf 219447) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 6588487205) (lf 8738114216421400) (lf 6588487205) (lf 6588487205)) (node (lf 54365831) (lf 7191381591232576) (lf 54365831) (lf 54365831)) (node (lf 28625445) (lf 9776970865676) (lf 28625445) (lf 28625445))) (node (node (lf 28097979021) (lf 200035) (lf 28097979021) (lf 28097979021)) (node (lf 6589010449) (lf 13218315528220) (lf 6589010449) (lf 6589010449)) (node (lf 14919441935) (lf 16247762769928) (lf 14919441935) (lf 14919441935)) (node (lf 16317982808236) (lf 6626089265810452) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 40185493) (lf 17480967322678) (lf 40185493) (lf 40185493)) (node (lf 25414683285) (lf 17477328722984) (lf 25414683285) (lf 25414683285)) (node (lf 15725791765) (lf 14523743364132) (lf 15725791765) (lf 15725791765)) (node (lf 66973427) (lf 8597928361883686) (lf 66973427) (lf 66973427))))) (node (node (node (node (lf 75397) (lf 66975471) (lf 14317294481456) (lf 75397)) (node (lf 81439) (lf 55674452) (lf 81439) (lf 81439)) (node (lf 48064151) (lf 7473128226723880) (lf 48064151) (lf 48064151)) (node (lf 114393) (lf 14526159816742) (lf 114393) (lf 114393))) (node (node (lf 4758337233298133510) (lf 213279) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31052354215) (lf 30102568976) (lf 31052354215) (lf 31052354215)) (node (lf 34141727902) (lf 7472305203609652) (lf 34141727902) (lf 34141727902)) (node (lf 58043085) (lf 16385220598864) (lf 58043085) (lf 58043085))) (node (node (lf 10611334663) (lf 220481) (lf 10611334663) (lf 10611334663)) (node (lf 5408123594653062156) (lf 8738938850148376) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 7614145052117128) (lf 28506630216) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 118471) (lf 8596687921632268) (lf 118471) (lf 118471))) (node (node (lf 7121154581) (lf 210303) (lf 7121154581) (lf 7121154581)) (node (lf 25816291472) (lf 53516316) (lf 25816291472) (lf 25816291472)) (node (lf 10892384785) (lf 16385202773004) (lf 10892384785) (lf 10892384785)) (node (lf 29153873) (lf 11429459545124) (lf 29153873) (lf 29153873)))) (node (node (node (lf 9703941) (lf 201987) (lf 8597929972496434) (lf 9703941)) (node (lf 50675345) (lf 12526286288912) (lf 50675345) (lf 50675345)) (node (lf 8739121705) (lf 24204306476) (lf 8739121705) (lf 8739121705)) (node (lf 23374409) (lf 16385210637354) (lf 23374409) (lf 23374409))) (node (node (lf 7048439728771718) (lf 214313) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 7663276553) (lf 10878093638680) (lf 7663276553) (lf 7663276553)) (node (lf 38467) (lf 14592978744374) (lf 38467) (lf 38467)) (node (lf 58981) (lf 7328538151626760) (lf 58981) (lf 58981))) (node (node (lf 6581132813) (lf 216397) (lf 6581132813) (lf 6581132813)) (node (lf 31859235493) (lf 17063668104220) (lf 31859235493) (lf 31859235493)) (node (lf 14651005453) (lf 33344778336) (lf 14651005453) (lf 14651005453)) (node (lf 33346392232) (lf 8601223407130636) (lf 33346392232) (lf 33346392232))) (node (node (lf 14588969297028) (lf 42807320) (lf 14588969297028) (lf 14588969297028)) (node (lf 92725) (lf 23126890526) (lf 92725) (lf 92725)) (node (lf 28105874121) (lf 15349713500174) (lf 28105874121) (lf 28105874121)) (node (lf 8813030826419378) (lf 12941289091108) (lf 8813030826419378) (lf 8813030826419378)))) (node (node (node (lf 51718789) (lf 199949) (lf 51718789) (lf 51718789)) (node (lf 84643) (lf 11839092578320) (lf 84643) (lf 84643)) (node (lf 7932237339) (lf 34136456236) (lf 7932237339) (lf 7932237339)) (node (lf 65385161) (lf 16797529073712) (lf 65385161) (lf 65385161))) (node (node (lf 53302923) (lf 207153) (lf 53302923) (lf 53302923)) (node (lf 7931188747) (lf 7189452077160472) (lf 7931188747) (lf 7931188747)) (node (lf 28642216581) (lf 14594320924730) (lf 28642216581) (lf 28642216581)) (node (lf 118467) (lf 6909074462504968) (lf 118467) (lf 118467))) (node (node (lf 28089589389) (lf 221527) (lf 28089589389) (lf 28089589389)) (node (lf 14910510631) (lf 14041878648860) (lf 14910510631) (lf 14910510631)) (node (lf 31864494733) (lf 15348101308424) (lf 31864494733) (lf 31864494733)) (node (lf 8812479994762410) (lf 7331287736023054) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 6414433838244998) (lf 25812566062) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 15718443541) (lf 27421874206) (lf 15718443541) (lf 15718443541)) (node (lf 43603) (lf 14526155098132) (lf 43603) (lf 43603)) (node (lf 17075377129652) (lf 12116922753062) (lf 17075377129652) (lf 17075377129652)))) (node (node (node (lf 43855495) (lf 202005) (lf 43855495) (lf 43855495)) (node (lf 30783396517) (lf 14038120559632) (lf 30783396517) (lf 30783396517)) (node (lf 8201198109) (lf 17070110579758) (lf 8201198109) (lf 8201198109)) (node (lf 108235) (lf 31999188024) (lf 108235) (lf 108235))) (node (node (lf 27560057483) (lf 205113) (lf 27560057483) (lf 27560057483)) (node (lf 8199099941) (lf 7049401782529048) (lf 8199099941) (lf 8199099941)) (node (lf 10890807817) (lf 26893914176) (lf 10890807817) (lf 10890807817)) (node (lf 121573) (lf 5991532539160588) (lf 121573) (lf 121573))) (node (node (lf 54878865) (lf 199021) (lf 54878865) (lf 54878865)) (node (lf 12869137) (lf 13768341875740) (lf 12869137) (lf 12869137)) (node (lf 6020685853485730830) (lf 14519710525452) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 29152815) (lf 12114506833940) (lf 29152815) (lf 29152815))) (node (node (lf 56963721) (lf 99898) (lf 56963721) (lf 56963721)) (node (lf 12943601780884) (lf 24203257896) (lf 12943601780884) (lf 12943601780884)) (node (lf 32939281045) (lf 15349719267364) (lf 32939281045) (lf 32939281045)) (node (lf 127609) (lf 6626779413372970) (lf 127609) (lf 127609))))) (node (node (node (node (lf 75399) (lf 33354337) (lf 8386823469955120) (lf 75399)) (node (lf 19666394950670) (lf 58820192) (lf 19666394950670) (lf 19666394950670)) (node (lf 64843431) (lf 8951009304419368) (lf 64843431) (lf 64843431)) (node (lf 108231) (lf 16385209588774) (lf 108231) (lf 108231))) (node (node (lf 27017941639) (lf 220447) (lf 27017941639) (lf 27017941639)) (node (lf 8104935117636742) (lf 11565283686424) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 98881) (lf 27427641396) (lf 98881) (lf 98881)) (node (lf 65119) (lf 16799283079276) (lf 65119) (lf 65119))) (node (node (lf 4866635141830415366) (lf 204101) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 25412589221) (lf 7473126079240216) (lf 25412589221) (lf 25412589221)) (node (lf 54368971) (lf 27702369356) (lf 54368971) (lf 54368971)) (node (lf 64868007) (lf 7330462833860620) (lf 64868007) (lf 64868007))) (node (node (lf 11422415381) (lf 217471) (lf 11422415381) (lf 11422415381)) (node (lf 7933291059) (lf 58769436) (lf 7933291059) (lf 7933291059)) (node (lf 13040393745) (lf 14521858541582) (lf 13040393745) (lf 13040393745)) (node (lf 29139505) (lf 6626366291203108) (lf 29139505) (lf 29139505)))) (node (node (node (lf 18094597) (lf 206083) (lf 16380497262648) (lf 18094597)) (node (lf 59060881) (lf 17061789054992) (lf 59060881) (lf 59060881)) (node (lf 16255314457) (lf 45118508) (lf 16255314457) (lf 16255314457)) (node (lf 31769177) (lf 28366106672) (lf 31769177) (lf 31769177))) (node (node (lf 7084555) (lf 203051) (lf 7084555) (lf 7084555)) (node (lf 22726658697) (lf 21246262296) (lf 22726658697) (lf 22726658697)) (node (lf 100933) (lf 8738942876680246) (lf 100933) (lf 100933)) (node (lf 58983) (lf 6625950216243208) (lf 58983) (lf 58983))) (node (node (lf 10884489743) (lf 215375) (lf 10884489743) (lf 10884489743)) (node (lf 8316454742348964) (lf 12529507520540) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 5984022775292528652) (lf 28366126640) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 28628523) (lf 6203875992292366) (lf 28628523) (lf 28628523))) (node (node (lf 77335) (lf 24445217820) (lf 77335) (lf 77335)) (node (lf 15718443571) (lf 7893690085304350) (lf 15718443571) (lf 15718443571)) (node (lf 28105872017) (lf 16383592684558) (lf 28105872017) (lf 28105872017)) (node (lf 16271059509) (lf 16377276035108) (lf 16271059509) (lf 16271059509)))) (node (node (node (lf 3936775) (lf 208141) (lf 3936775) (lf 3936775)) (node (lf 84517) (lf 15412515331088) (lf 84517) (lf 84517)) (node (lf 11056284680610842) (lf 13218583964718) (lf 11056284680610842) (lf 11056284680610842)) (node (lf 63069) (lf 14527773581362) (lf 63069) (lf 63069))) (node (node (lf 3896777221) (lf 205107) (lf 3896777221) (lf 3896777221)) (node (lf 5372023466279846922) (lf 12389920562200) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8036632797480068) (lf 52465722) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 120483) (lf 7331836686534664) (lf 120483) (lf 120483))) (node (node (lf 46473871) (lf 207763) (lf 46473871) (lf 46473871)) (node (lf 10633245968061478) (lf 26862443548) (lf 10633245968061478) (lf 10633245968061478)) (node (lf 8318658068976836) (lf 14525078206472) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28613165) (lf 8388193296097294) (lf 28613165) (lf 28613165))) (node (node (lf 7656974857) (lf 12531146714164) (lf 7656974857) (lf 7656974857)) (node (lf 15717386773) (lf 33327476766) (lf 15717386773) (lf 15717386773)) (node (lf 108227) (lf 16383594257428) (lf 108227) (lf 108227)) (node (lf 17075373451444) (lf 12254361707558) (lf 17075373451444) (lf 17075373451444)))) (node (node (node (lf 3359904263) (lf 213273) (lf 3359904263) (lf 3359904263)) (node (lf 8034428933981316) (lf 7190825392963600) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 11122667827517468) (lf 58769454) (lf 11122667827517468) (lf 11122667827517468)) (node (lf 104091) (lf 15352409923644) (lf 104091) (lf 104091))) (node (node (lf 27560057477) (lf 215355) (lf 27560057477) (lf 27560057477)) (node (lf 14645746219) (lf 24467500056) (lf 14645746219) (lf 14645746219)) (node (lf 11546532115680264) (lf 7473268886903872) (lf 11546532115680264) (lf 11546532115680264)) (node (lf 64346853) (lf 5992632050796556) (lf 64346853) (lf 64346853))) (node (node (lf 4938833749578622995) (lf 205711) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 8737018385) (lf 47737884) (lf 8737018385) (lf 8737018385)) (node (lf 32132931215) (lf 14522663326732) (lf 32132931215) (lf 32132931215)) (node (lf 33349167) (lf 6626913899537428) (lf 33349167) (lf 33349167))) (node (node (lf 15481371) (lf 14594751899712) (lf 15481371) (lf 15481371)) (node (lf 16792832788628) (lf 7471616398224424) (lf 16792832788628) (lf 16792832788628)) (node (lf 8599858840176788) (lf 16247770109988) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33484826840) (lf 8597104265027626) (lf 33484826840) (lf 33484826840)))))) (node (node (node (node (node (lf 5637) (lf 66975475) (lf 8316453919946794) (lf 5637)) (node (lf 8194897429) (lf 50366016) (lf 8194897429) (lf 8194897429)) (node (lf 15986880039) (lf 7190828614189096) (lf 15986880039) (lf 15986880039)) (node (lf 42567) (lf 14523475451942) (lf 42567) (lf 42567))) (node (node (lf 9804456457) (lf 211229) (lf 9804456457) (lf 9804456457)) (node (lf 13838868007) (lf 7191375148781584) (lf 13838868007) (lf 13838868007)) (node (lf 25819441324) (lf 8738255413472308) (lf 25819441324) (lf 25819441324)) (node (lf 25475661) (lf 16795921606716) (lf 25475661) (lf 25475661))) (node (node (lf 14041895736452) (lf 207165) (lf 14041895736452) (lf 14041895736452)) (node (lf 8200149517) (lf 17062862812184) (lf 8200149517) (lf 8200149517)) (node (lf 54891205) (lf 8741143242129472) (lf 54891205) (lf 54891205)) (node (lf 60132005) (lf 6203875723856908) (lf 60132005) (lf 60132005))) (node (node (lf 47001235) (lf 205173) (lf 47001235) (lf 47001235)) (node (lf 25950509737) (lf 14044563013660) (lf 25950509737) (lf 25950509737)) (node (lf 7825252091006094) (lf 28356669452) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17486886587598) (lf 16787446984724) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 99979) (lf 31769153) (lf 12943168139314) (lf 99979)) (node (lf 81559) (lf 6062176698642448) (lf 81559) (lf 81559)) (node (lf 16255315509) (lf 12530044394540) (lf 16255315509) (lf 16255315509)) (node (lf 114327) (lf 28364533802) (lf 114327) (lf 114327))) (node (node (lf 27017945737) (lf 207141) (lf 27017945737) (lf 27017945737)) (node (lf 5513169417) (lf 20416313368) (lf 5513169417) (lf 5513169417)) (node (lf 21998972465200) (lf 8952247865622580) (lf 21998972465200) (lf 21998972465200)) (node (lf 114335) (lf 7327988395808776) (lf 114335) (lf 114335))) (node (node (lf 7258857692533894) (lf 214345) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 25413638821) (lf 33325903896) (lf 25413638821) (lf 25413638821)) (node (lf 8247326714725514) (lf 28508203086) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 65391305) (lf 16236615331852) (lf 65391305) (lf 65391305))) (node (node (lf 28628560531) (lf 26210220048) (lf 28628560531) (lf 28628560531)) (node (lf 5516420955041973266) (lf 7259546749259806) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 25469517) (lf 15347297571854) (lf 25469517) (lf 25469517)) (node (lf 124531) (lf 8315628480913444) (lf 124531) (lf 124531)))) (node (node (node (lf 39129733) (lf 211867) (lf 8317830725410876) (lf 39129733)) (node (lf 30115183768) (lf 6766963657297936) (lf 30115183768) (lf 30115183768)) (node (lf 5622748059043647512) (lf 27425544236) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 59093717) (lf 15350796159024) (lf 59093717) (lf 59093717))) (node (node (lf 37558923) (lf 219437) (lf 37558923) (lf 37558923)) (node (lf 23800924809) (lf 7189177199251480) (lf 23800924809) (lf 23800924809)) (node (lf 5840189336398889988) (lf 28501911606) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118501) (lf 7330049980126216) (lf 118501) (lf 118501))) (node (node (lf 9575649051678728) (lf 214357) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 6589011495) (lf 14591099686940) (lf 6589011495) (lf 6589011495)) (node (lf 28105348749) (lf 15343537888264) (lf 28105348749) (lf 28105348749)) (node (lf 62248651) (lf 6274931931766798) (lf 62248651) (lf 62248651))) (node (node (lf 40185491) (lf 51199006) (lf 40185491) (lf 40185491)) (node (lf 15717393957) (lf 15414394385438) (lf 15717393957) (lf 15717393957)) (node (lf 30253879953) (lf 14522128550932) (lf 30253879953) (lf 30253879953)) (node (lf 33484564181) (lf 8386821859342372) (lf 33484564181) (lf 33484564181)))) (node (node (node (lf 37556871) (lf 215313) (lf 37556871) (lf 37556871)) (node (lf 5263726381305709572) (lf 6767788291024912) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 8740173357) (lf 14594320924718) (lf 8740173357) (lf 8740173357)) (node (lf 63003) (lf 28369254456) (lf 63003) (lf 63003))) (node (node (lf 4829408839209325572) (lf 210231) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 16103487915146) (lf 12389922138136) (lf 16103487915146) (lf 16103487915146)) (node (lf 60658375) (lf 58769466) (lf 60658375) (lf 60658375)) (node (lf 117349) (lf 5850382732893196) (lf 117349) (lf 117349))) (node (node (lf 28089588361) (lf 220075) (lf 28089588361) (lf 28089588361)) (node (lf 6589012497) (lf 23580) (lf 6589012497) (lf 6589012497)) (node (lf 8318658068973708) (lf 14311929716744) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 31871060140) (lf 7329639273875476) (lf 31871060140) (lf 31871060140))) (node (node (lf 5047131659050690568) (lf 51210292) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 24340417173) (lf 14178781256744) (lf 24340417173) (lf 24340417173)) (node (lf 15727897157) (lf 15347303339044) (lf 15727897157) (lf 15727897157)) (node (lf 66974455) (lf 7331290957248550) (lf 66974455) (lf 66974455))))) (node (node (node (node (lf 4650039322884967428) (lf 33355383) (lf 6626917657633840) (lf 4650039322884967428)) (node (lf 9998691925767188) (lf 53577292) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 10915271776422934) (lf 8738940997632040) (lf 10915271776422934) (lf 10915271776422934)) (node (lf 60951) (lf 29974097958) (lf 60951) (lf 60951))) (node (node (lf 4758336132710927364) (lf 218397) (lf 4758336132710927364) (lf 4758336132710927364)) (node (lf 5299825683971458054) (lf 27418204176) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 66940575) (lf 47215668) (lf 66940575) (lf 66940575)) (node (lf 24418845) (lf 16795923703876) (lf 24418845) (lf 24418845))) (node (node (lf 6316368399) (lf 215361) (lf 6316368399) (lf 6316368399)) (node (lf 14645746213) (lf 7261195211407384) (lf 14645746213) (lf 14645746213)) (node (lf 56992457) (lf 7262026287585352) (lf 56992457) (lf 56992457)) (node (lf 27037223) (lf 6626363069977612) (lf 27037223) (lf 27037223))) (node (node (lf 3898878483) (lf 199555) (lf 3898878483) (lf 3898878483)) (node (lf 13217941246096) (lf 50364444) (lf 13217941246096) (lf 13217941246096)) (node (lf 10892384841) (lf 14527763619852) (lf 10892384841) (lf 10892384841)) (node (lf 34154073294) (lf 8597925945964564) (lf 34154073294) (lf 34154073294)))) (node (node (node (lf 68101) (lf 199555) (lf 7331292567861298) (lf 68101)) (node (lf 41759377) (lf 20438855696) (lf 41759377) (lf 41759377)) (node (lf 7664849433) (lf 14591636560940) (lf 7664849433) (lf 7664849433)) (node (lf 8670640303869078) (lf 14527771484202) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 7047339141565572) (lf 202023) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 7663276581) (lf 17062862796824) (lf 7663276581) (lf 7663276581)) (node (lf 50690737) (lf 13218583966774) (lf 50690737) (lf 50690737)) (node (lf 15491736383696) (lf 7328125834763272) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 14177456166022) (lf 203083) (lf 14177456166022) (lf 14177456166022)) (node (lf 31859237549) (lf 13215362726940) (lf 31859237549) (lf 31859237549)) (node (lf 14649955853) (lf 30120394836) (lf 14649955853) (lf 14649955853)) (node (lf 33346406600) (lf 8386818638116876) (lf 33346406600) (lf 33346406600))) (node (node (lf 28635902613) (lf 51191824) (lf 28635902613) (lf 28635902613)) (node (lf 8527149196461202) (lf 11840968480798) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 13040390673) (lf 28357193742) (lf 13040390673) (lf 13040390673)) (node (lf 64349875) (lf 7330603494040612) (lf 64349875) (lf 64349875)))) (node (node (node (lf 43326085) (lf 206089) (lf 8601367288536124) (lf 43326085)) (node (lf 20003) (lf 22586347536) (lf 20003) (lf 20003)) (node (lf 8202774059) (lf 28499290156) (lf 8202774059) (lf 8202774059)) (node (lf 59093705) (lf 16383601597488) (lf 59093705) (lf 59093705))) (node (node (lf 40705675) (lf 201009) (lf 40705675) (lf 40705675)) (node (lf 12117354301576) (lf 11840163174424) (lf 12117354301576) (lf 12117354301576)) (node (lf 28641168005) (lf 13769684058170) (lf 28641168005) (lf 28641168005)) (node (lf 117411) (lf 7330599735944200) (lf 117411) (lf 117411))) (node (node (lf 19499129481) (lf 210263) (lf 19499129481) (lf 19499129481)) (node (lf 14911036967) (lf 12392604915740) (lf 14911036967) (lf 14911036967)) (node (lf 28105345677) (lf 14522125405192) (lf 28105345677) (lf 28105345677)) (node (lf 62772907) (lf 8385994272825358) (lf 62772907) (lf 62772907))) (node (node (lf 48049811) (lf 14041901471788) (lf 48049811) (lf 48049811)) (node (lf 15719494197) (lf 7894514719031326) (lf 15719494197) (lf 15719494197)) (node (lf 15421268398224) (lf 14523739169812) (lf 15421268398224) (lf 15421268398224)) (node (lf 33484548789) (lf 6204154091426854) (lf 33484548789) (lf 33484548789)))) (node (node (node (lf 39657095) (lf 214291) (lf 39657095) (lf 39657095)) (node (lf 24337795717) (lf 8738250581634064) (lf 24337795717) (lf 24337795717)) (node (lf 8202770973) (lf 15420031537198) (lf 8202770973) (lf 8202770973)) (node (lf 128733) (lf 29985120312) (lf 128733) (lf 128733))) (node (node (lf 4830535840239196676) (lf 198969) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 8200149547) (lf 24199063576) (lf 8200149547) (lf 8200149547)) (node (lf 8106588688450694) (lf 7261750335934528) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30722629) (lf 6624438924614668) (lf 30722629) (lf 30722629))) (node (node (lf 46473865) (lf 202083) (lf 46473865) (lf 46473865)) (node (lf 12869161) (lf 14592710305820) (lf 12869161) (lf 12869161)) (node (lf 6020685853485732934) (lf 16383591111688) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 31869474988) (lf 6204151675507732) (lf 31869474988) (lf 31869474988))) (node (node (lf 20574972553) (lf 30107549754) (lf 20574972553) (lf 20574972553)) (node (lf 32932981413) (lf 12392069621800) (lf 32932981413) (lf 32932981413)) (node (lf 6128983214411523140) (lf 28362960932) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874167) (lf 8387371883595814) (lf 64874167) (lf 64874167))))) (node (node (node (node (lf 83589) (lf 66973423) (lf 6909079831214128) (lf 83589)) (node (lf 10069194215795726) (lf 58769443) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 64843443) (lf 27424495656) (lf 64843443) (lf 64843443)) (node (lf 111303) (lf 14527770435622) (lf 111303) (lf 111303))) (node (node (lf 4758337233298133508) (lf 215327) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 12529537205382) (lf 33323806736) (lf 12529537205382) (lf 12529537205382)) (node (lf 66683038) (lf 8738942608244788) (lf 66683038) (lf 66683038)) (node (lf 30122813644) (lf 16795926849616) (lf 30122813644) (lf 30122813644))) (node (node (lf 10615537167) (lf 222127) (lf 10615537167) (lf 10615537167)) (node (lf 23801976485) (lf 25809682456) (lf 23801976485) (lf 23801976485)) (node (lf 20748875) (lf 30117249096) (lf 20748875) (lf 20748875)) (node (lf 118439) (lf 12113433092108) (lf 118439) (lf 118439))) (node (node (lf 11416121877) (lf 211867) (lf 11416121877) (lf 11416121877)) (node (lf 25816289424) (lf 54041628) (lf 25816289424) (lf 25816289424)) (node (lf 21274185) (lf 16795909023756) (lf 21274185) (lf 21274185)) (node (lf 29153841) (lf 6626091413294116) (lf 29153841) (lf 29153841)))) (node (node (node (lf 18092549) (lf 203659) (lf 8317829383233586) (lf 18092549)) (node (lf 59063953) (lf 19342571536) (lf 59063953) (lf 59063953)) (node (lf 8739121689) (lf 12530045447212) (lf 8739121689) (lf 8739121689)) (node (lf 31765077) (lf 16795916888106) (lf 31765077) (lf 31765077))) (node (node (lf 7048439728771716) (lf 216361) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 10418428882209828) (lf 6766277536267288) (lf 10418428882209828) (lf 10418428882209828)) (node (lf 101059) (lf 47739958) (lf 101059) (lf 101059)) (node (lf 51779) (lf 8313700577454088) (lf 51779) (lf 51779))) (node (node (lf 10876100109) (lf 218445) (lf 10876100109) (lf 10876100109)) (node (lf 31855037069) (lf 41434140) (lf 31855037069) (lf 31855037069)) (node (lf 14649952781) (lf 34150087776) (lf 14649952781) (lf 14649952781)) (node (lf 33345867944) (lf 6624851509913614) (lf 33345867944) (lf 33345867944))) (node (node (lf 14592728181394) (lf 39880216) (lf 14592728181394) (lf 14592728181394)) (node (lf 8202250803) (lf 41442334) (lf 8202250803) (lf 8202250803)) (node (lf 30253883085) (lf 14526153525262) (lf 30253883085) (lf 30253883085)) (node (lf 125557) (lf 13491047002148) (lf 125557) (lf 125557)))) (node (node (node (lf 51726981) (lf 203021) (lf 51726981) (lf 51726981)) (node (lf 85667) (lf 23123220496) (lf 85667) (lf 85667)) (node (lf 16524273195) (lf 14592710305838) (lf 16524273195) (lf 16524273195)) (node (lf 56988313) (lf 28366630962) (lf 56988313) (lf 56988313))) (node (node (lf 7118946179815563) (lf 197939) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 14376787499) (lf 7470927055968280) (lf 14376787499) (lf 14376787499)) (node (lf 8036632798268098) (lf 15418957791290) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 118435) (lf 7331286930716680) (lf 118435) (lf 118435))) (node (node (lf 38084233) (lf 210267) (lf 38084233) (lf 38084233)) (node (lf 14910510607) (lf 45111324) (lf 14910510607) (lf 14910510607)) (node (lf 31867640517) (lf 14523736024072) (lf 31867640517) (lf 31867640517)) (node (lf 121453) (lf 8316450161850382) (lf 121453) (lf 121453))) (node (node (lf 78361) (lf 25787400238) (lf 78361) (lf 78361)) (node (lf 8201194005) (lf 27690310686) (lf 8201194005) (lf 8201194005)) (node (lf 58963) (lf 14527765717012) (lf 58963) (lf 58963)) (node (lf 17075377121460) (lf 6626778876502054) (lf 17075377121460) (lf 17075377121460)))) (node (node (node (lf 52252295) (lf 205077) (lf 52252295) (lf 52252295)) (node (lf 6345029317903492) (lf 15412515337232) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 5694805928496355356) (lf 54041646) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 128723) (lf 32804497464) (lf 128723) (lf 128723))) (node (node (lf 23257750149) (lf 208185) (lf 23257750149) (lf 23257750149)) (node (lf 6051088909) (lf 7190139271932952) (lf 6051088909) (lf 6051088909)) (node (lf 11964549641) (lf 7473131447949376) (lf 11964549641) (lf 11964549641)) (node (lf 125669) (lf 6202638773266444) (lf 125669) (lf 125669))) (node (node (lf 7330463521249416) (lf 203117) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 8737020433) (lf 14043220831260) (lf 8737020433) (lf 8737020433)) (node (lf 6020685853350202382) (lf 14521858017292) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 29150799) (lf 6626776460582932) (lf 29150799) (lf 29150799))) (node (node (lf 14863981684872) (lf 13770118172736) (lf 14863981684872) (lf 14863981684872)) (node (lf 16792832795812) (lf 12529508576296) (lf 16792832795812) (lf 16792832795812)) (node (lf 8600134121530564) (lf 14526159292452) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31779385) (lf 6908254392180778) (lf 31779385) (lf 31779385))))) (node (node (node (node (lf 83591) (lf 65121) (lf 8597929704060976) (lf 83591)) (node (lf 41760407) (lf 17484863044704) (lf 41760407) (lf 41760407)) (node (lf 16929599868054) (lf 28498241576) (lf 16929599868054) (lf 16929599868054)) (node (lf 126675) (lf 16795915839526) (lf 126675) (lf 126675))) (node (node (lf 22720877189) (lf 198949) (lf 22720877189) (lf 22720877189)) (node (lf 15829951136902) (lf 11840162641944) (lf 15829951136902) (lf 15829951136902)) (node (lf 8740172337) (lf 27696077876) (lf 8740172337) (lf 8740172337)) (node (lf 48671) (lf 16799551514734) (lf 48671) (lf 48671))) (node (node (lf 27821153931) (lf 206149) (lf 27821153931) (lf 27821153931)) (node (lf 23264578189) (lf 27420301336) (lf 23264578189) (lf 23264578189)) (node (lf 61709003) (lf 28507678796) (lf 61709003) (lf 61709003)) (node (lf 60657319) (lf 8315625259687948) (lf 60657319) (lf 60657319))) (node (node (lf 4973805503337735172) (lf 219519) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 7933290003) (lf 65073180) (lf 7933290003) (lf 7933290003)) (node (lf 21274129) (lf 15346492262414) (lf 21274129) (lf 21274129)) (node (lf 55889) (lf 8315216164049956) (lf 55889) (lf 55889)))) (node (node (node (lf 9710085) (lf 208131) (lf 16792815695928) (lf 9710085)) (node (lf 59081369) (lf 37763088) (lf 59081369) (lf 59081369)) (node (lf 8739115545) (lf 25814925356) (lf 8739115545) (lf 8739115545)) (node (lf 25473561) (lf 29976719408) (lf 25473561) (lf 25473561))) (node (node (lf 11278859) (lf 204075) (lf 11278859) (lf 11278859)) (node (lf 44388005) (lf 6344752262828056) (lf 44388005) (lf 44388005)) (node (lf 11428729413) (lf 25817546806) (lf 11428729413) (lf 11428729413)) (node (lf 58987) (lf 11425701448712) (lf 58987) (lf 58987))) (node (node (lf 6581131785) (lf 216399) (lf 6581131785) (lf 6581131785)) (node (lf 8315629705185420) (lf 22563803164) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 5984585725245949964) (lf 31999188063) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 29152811) (lf 6626088460504078) (lf 29152811) (lf 29152811))) (node (node (lf 8139287) (lf 26222821404) (lf 8139287) (lf 8139287)) (node (lf 8201201189) (lf 8738115021727774) (lf 8201201189) (lf 8201201189)) (node (lf 30253883025) (lf 16385203297294) (lf 30253883025) (lf 30253883025)) (node (lf 13096848487663668) (lf 16789594468388) (lf 13096848487663668) (lf 13096848487663668)))) (node (node (node (lf 10228231) (lf 197903) (lf 10228231) (lf 10228231)) (node (lf 5262036981152760836) (lf 17061789064208) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 11056284680606746) (lf 47737902) (lf 11056284680606746) (lf 11056284680606746)) (node (lf 47643) (lf 16246163167282) (lf 47643) (lf 47643))) (node (node (lf 6047408653) (lf 207155) (lf 6047408653) (lf 6047408653)) (node (lf 5372024290913567754) (lf 20416322584) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 101959) (lf 53516346) (lf 101959) (lf 101959)) (node (lf 124611) (lf 8387367857063944) (lf 124611) (lf 124611))) (node (node (lf 54862479) (lf 211297) (lf 54862479) (lf 54862479)) (node (lf 10633245968061454) (lf 27400363036) (lf 10633245968061454) (lf 10633245968061454)) (node (lf 7754883078391948) (lf 15349711927304) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 12814616116631596) (lf 8390117441460238) (lf 12814616116631596) (lf 12814616116631596))) (node (node (lf 11960332821) (lf 13426114986036) (lf 11960332821) (lf 11960332821)) (node (lf 5552520258781471764) (lf 34132786206) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 124627) (lf 16795911120916) (lf 124627) (lf 124627)) (node (lf 126583) (lf 6626916315456550) (lf 126583) (lf 126583)))) (node (node (node (lf 9802355207) (lf 214297) (lf 9802355207) (lf 9802355207)) (node (lf 8034429470852228) (lf 7261194137665552) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 25953659565) (lf 65073198) (lf 25953659565) (lf 25953659565)) (node (lf 128667) (lf 16246165788732) (lf 128667) (lf 128667))) (node (node (lf 11839114384516) (lf 219451) (lf 11839114384516) (lf 11839114384516)) (node (lf 14641550861) (lf 13214557434904) (lf 14641550861) (lf 14641550861)) (node (lf 11546532115679240) (lf 7895481355115584) (lf 11546532115679240) (lf 11546532115679240)) (node (lf 62245573) (lf 6203738284902412) (lf 62245573) (lf 62245573))) (node (node (lf 39660179) (lf 218023) (lf 39660179) (lf 39660179)) (node (lf 17064489) (lf 25786610716) (lf 17064489) (lf 17064489)) (node (lf 32132404935) (lf 15347297047564) (lf 32132404935) (lf 32132404935)) (node (lf 29138479) (lf 7330601346556948) (lf 29138479) (lf 29138479))) (node (node (lf 15482395) (lf 15418975371328) (lf 15482395) (lf 15482395)) (node (lf 93751) (lf 8738253802859560) (lf 93751) (lf 93751)) (node (lf 8600133718083732) (lf 16383598451748) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 128635) (lf 6626916852327466) (lf 128635) (lf 128635)))))) (node (node (node (node (node (lf 5639) (lf 66975467) (lf 8386822664648746) (lf 5639)) (node (lf 8194894349) (lf 51216448) (lf 8194894349) (lf 8194894349)) (node (lf 10911011033336854) (lf 7261197358891048) (lf 10911011033336854) (lf 10911011033336854)) (node (lf 42519) (lf 15348109172774) (lf 42519) (lf 42519))) (node (node (lf 9808650761) (lf 212253) (lf 9808650761) (lf 9808650761)) (node (lf 5298136284355380230) (lf 7261743893483536) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 50687647) (lf 24474840116) (lf 50687647) (lf 50687647)) (node (lf 25475613) (lf 14527778299972) (lf 25475613) (lf 25475613))) (node (node (lf 14041896524420) (lf 209815) (lf 14041896524420) (lf 14041896524420)) (node (lf 14645748269) (lf 39875608) (lf 14645748269) (lf 14645748269)) (node (lf 28104297097) (lf 30115151936) (lf 28104297097) (lf 28104297097)) (node (lf 118375) (lf 6626088192068620) (lf 118375) (lf 118375))) (node (node (lf 47003283) (lf 209269) (lf 47003283) (lf 47003283)) (node (lf 23801975441) (lf 14182002491420) (lf 23801975441) (lf 23801975441)) (node (lf 8389164252632206) (lf 29967282188) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34154075366) (lf 7331288541329428) (lf 34154075366) (lf 34154075366)))) (node (node (node (lf 83603) (lf 49729) (lf 14317562916914) (lf 83603)) (node (lf 81551) (lf 10464699887632) (lf 81551) (lf 81551)) (node (lf 8739122729) (lf 23100677164) (lf 8739122729) (lf 8739122729)) (node (lf 126663) (lf 14525087119402) (lf 126663) (lf 126663))) (node (node (lf 27022140041) (lf 208165) (lf 27022140041) (lf 27022140041)) (node (lf 7663276583) (lf 13214557419544) (lf 7663276583) (lf 7663276583)) (node (lf 50690737) (lf 33333243956) (lf 50690737) (lf 50690737)) (node (lf 115297) (lf 8383519566338056) (lf 115297) (lf 115297))) (node (node (lf 14175577117830) (lf 216393) (lf 14175577117830) (lf 14175577117830)) (node (lf 23801973389) (lf 34131213336) (lf 23801973389) (lf 23801973389)) (node (lf 105037) (lf 30118821966) (lf 105037) (lf 105037)) (node (lf 65391273) (lf 6909074999375884) (lf 65391273) (lf 65391273))) (node (node (lf 28635900563) (lf 13216054804496) (lf 28635900563) (lf 28635900563)) (node (lf 32662973107) (lf 7892865451577374) (lf 32662973107) (lf 32662973107)) (node (lf 13040392721) (lf 14523469160462) (lf 13040392721) (lf 13040392721)) (node (lf 30729779) (lf 8597103459721252) (lf 30729779) (lf 30729779)))) (node (node (node (lf 43324037) (lf 198921) (lf 8388199470112828) (lf 43324037)) (node (lf 30115183760) (lf 7048438636105744) (lf 30115183760) (lf 30115183760)) (node (lf 5624718865320142888) (lf 27693980716) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 56994505) (lf 14527773057072) (lf 56994505) (lf 56994505))) (node (node (lf 40704651) (lf 216367) (lf 40704651) (lf 40704651)) (node (lf 46486181) (lf 7470652178059288) (lf 46486181) (lf 46486181)) (node (lf 5840189336935760900) (lf 30112530486) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120549) (lf 12112896221192) (lf 120549) (lf 120549))) (node (node (lf 9575653213215756) (lf 217429) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 6589011471) (lf 17065010286620) (lf 6589011471) (lf 6589011471)) (node (lf 31863445189) (lf 14519709476872) (lf 31863445189) (lf 31863445189)) (node (lf 62248619) (lf 6626775655276558) (lf 62248619) (lf 62248619))) (node (node (lf 41759383) (lf 13426111840296) (lf 41759383) (lf 41759383)) (node (lf 15717393941) (lf 41448478) (lf 15717393941) (lf 15717393941)) (node (lf 15421268400328) (lf 14522665423892) (lf 15421268400328) (lf 15421268400328)) (node (lf 33484564149) (lf 8597928093448228) (lf 33484564149) (lf 33484564149)))) (node (node (node (lf 39654023) (lf 216337) (lf 39654023) (lf 39654023)) (node (lf 24338846373) (lf 24196966416) (lf 24338846373) (lf 24338846373)) (node (lf 8740173341) (lf 15418957791278) (lf 8740173341) (lf 8740173341)) (node (lf 6237280849675981850) (lf 29979867192) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 4830534739116168196) (lf 213303) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 31451858058) (lf 6767789364766744) (lf 31451858058) (lf 31451858058)) (node (lf 52792967) (lf 65073210) (lf 52792967) (lf 52792967)) (node (lf 30726757) (lf 5991120222297100) (lf 30726757) (lf 30726757))) (node (node (lf 46473869) (lf 221537) (lf 46473869) (lf 46473869)) (node (lf 12869165) (lf 12531118139420) (lf 12869165) (lf 12869165)) (node (lf 106063) (lf 15352396292104) (lf 106063) (lf 106063)) (node (lf 16317982808236) (lf 8385170444404756) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 9857679021583368) (lf 47793718) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 32930883237) (lf 15415736556584) (lf 32930883237) (lf 32930883237)) (node (lf 12504566293) (lf 14523474927652) (lf 12504566293) (lf 12504566293)) (node (lf 65400551) (lf 8316453383075878) (lf 65400551) (lf 65400551))))) (node (node (node (node (lf 69253) (lf 13449173917031518) (lf 7330605104653360) (lf 69253)) (node (lf 9998691925767180) (lf 54101582) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 10915271640894486) (lf 25813876776) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 6165082517612825622) (lf 14525086070822) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 4758337232222555140) (lf 220445) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 5299825684776764422) (lf 27686640656) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 50424990) (lf 7050092735397940) (lf 50424990) (lf 50424990)) (node (lf 59095765) (lf 16246171031632) (lf 59095765) (lf 59095765))) (node (node (lf 10611335695) (lf 217409) (lf 10611335695) (lf 10611335695)) (node (lf 14641547789) (lf 7472301445513240) (lf 14641547789) (lf 14641547789)) (node (lf 54891145) (lf 27432884296) (lf 54891145) (lf 54891145)) (node (lf 122599) (lf 6907838048785420) (lf 122599) (lf 122599))) (node (node (lf 11416119827) (lf 201607) (lf 11416119827) (lf 11416119827)) (node (lf 25816291496) (lf 17480549957660) (lf 25816291496) (lf 25816291496)) (node (lf 13040393805) (lf 16246153205772) (lf 13040393805) (lf 13040393805)) (node (lf 17486886587598) (lf 7331838297147412) (lf 17486886587598) (lf 17486886587598)))) (node (node (node (lf 3412485) (lf 199939) (lf 8316454993688626) (lf 3412485)) (node (lf 50675353) (lf 10877012555792) (lf 50675353) (lf 50675353)) (node (lf 16255315497) (lf 45112364) (lf 16255315497) (lf 16255315497)) (node (lf 111193) (lf 16246161070122) (lf 111193) (lf 111193))) (node (node (lf 7048438653193348) (lf 204071) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 6587435529) (lf 39860248) (lf 6587435529) (lf 6587435529)) (node (lf 99907) (lf 13768341877814) (lf 99907) (lf 99907)) (node (lf 52837) (lf 6202638236395528) (lf 52837) (lf 52837))) (node (node (lf 74257) (lf 209227) (lf 74257) (lf 74257)) (node (lf 31856089741) (lf 13765120637980) (lf 31856089741) (lf 31856089741)) (node (lf 14651005509) (lf 33341632596) (lf 14651005509) (lf 14651005509)) (node (lf 33346406568) (lf 8597924872222732) (lf 33346406568) (lf 33346406568))) (node (node (lf 28635900549) (lf 11565290770456) (lf 28635900549) (lf 28635900549)) (node (lf 16654319568018) (lf 11840971626526) (lf 16654319568018) (lf 16654319568018)) (node (lf 21271057) (lf 29967806478) (lf 21271057) (lf 21271057)) (node (lf 64874163) (lf 8386134664569892) (lf 64874163) (lf 64874163)))) (node (node (node (lf 51714693) (lf 208137) (lf 8390126299830352) (lf 51714693)) (node (lf 22051) (lf 11839089432592) (lf 22051) (lf 22051)) (node (lf 8202769947) (lf 30109909036) (lf 8202769947) (lf 8202769947)) (node (lf 65389273) (lf 16385212210224) (lf 65389273) (lf 65389273))) (node (node (lf 44899979) (lf 203057) (lf 44899979) (lf 44899979)) (node (lf 87595) (lf 6345027140737048) (lf 87595) (lf 87595)) (node (lf 30788651653) (lf 14044563013690) (lf 30788651653) (lf 30788651653)) (node (lf 120551) (lf 12937530994696) (lf 120551) (lf 120551))) (node (node (lf 38084237) (lf 214359) (lf 38084237) (lf 38084237)) (node (lf 14911036943) (lf 12530044393500) (lf 14911036943) (lf 14911036943)) (node (lf 31867642573) (lf 14522662278152) (lf 31867642573) (lf 31867642573)) (node (lf 65918635) (lf 6626913094231054) (lf 65918635) (lf 65918635))) (node (node (lf 48053911) (lf 45172268) (lf 48053911) (lf 48053911)) (node (lf 7664323093) (lf 25811255326) (lf 7664323093) (lf 7664323093)) (node (lf 15421267873936) (lf 28358766612) (lf 15421267873936) (lf 15421267873936)) (node (lf 32943483573) (lf 6626366559638566) (lf 32943483573) (lf 32943483573)))) (node (node (node (lf 43851399) (lf 198933) (lf 43851399) (lf 43851399)) (node (lf 30783394469) (lf 24465402896) (lf 30783394469) (lf 30783394469)) (node (lf 8740170269) (lf 53516334) (lf 8740170269) (lf 8740170269)) (node (lf 113307) (lf 31730751544) (lf 113307) (lf 113307))) (node (node (lf 23257750155) (lf 201017) (lf 23257750155) (lf 23257750155)) (node (lf 6588487181) (lf 12527361092632) (lf 6588487181) (lf 6588487181)) (node (lf 102985) (lf 7472856570040384) (lf 102985) (lf 102985)) (node (lf 30722597) (lf 7328126371634188) (lf 30722597) (lf 30722597))) (node (node (lf 54862473) (lf 207203) (lf 54862473) (lf 54862473)) (node (lf 8737021457) (lf 47212572) (lf 8737021457) (lf 8737021457)) (node (lf 6020121941324106766) (lf 16385201724424) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 122479) (lf 6626364143719444) (lf 122479) (lf 122479))) (node (node (lf 40185481) (lf 30115938362) (lf 40185481) (lf 40185481)) (node (lf 32932981397) (lf 6767791512250408) (lf 32932981397) (lf 32932981397)) (node (lf 6128138514200037396) (lf 29973573668) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973415) (lf 8388196517322790) (lf 66973415) (lf 66973415))))) (node (node (node (node (lf 99973) (lf 17557085609182) (lf 7331292299425840) (lf 99973)) (node (lf 19666394952726) (lf 58803808) (lf 19666394952726) (lf 19666394952726)) (node (lf 33199842983) (lf 7895478133890088) (lf 33199842983) (lf 33199842983)) (node (lf 126681) (lf 16246160021542) (lf 126681) (lf 126681))) (node (node (lf 27015844487) (lf 217375) (lf 27015844487) (lf 27015844487)) (node (lf 15829951401634) (lf 34129116176) (lf 15829951401634) (lf 15829951401634)) (node (lf 34141727902) (lf 25817022516) (lf 34141727902) (lf 34141727902)) (node (lf 49759) (lf 16386966215788) (lf 49759) (lf 49759))) (node (node (lf 4865508142411944966) (lf 198981) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 23801976461) (lf 8950045084254232) (lf 23801976461) (lf 23801976461)) (node (lf 20747787) (lf 33338486856) (lf 20747787) (lf 20747787)) (node (lf 62770887) (lf 6626775386841100) (lf 62770887) (lf 62770887))) (node (node (lf 11422413333) (lf 213375) (lf 11422413333) (lf 11422413333)) (node (lf 13217941246096) (lf 55617564) (lf 13217941246096) (lf 13217941246096)) (node (lf 10892382737) (lf 14519711049742) (lf 10892382737) (lf 10892382737)) (node (lf 56913) (lf 7329778860313636) (lf 56913) (lf 56913)))) (node (node (node (lf 5511685) (lf 204035) (lf 14318905096248) (lf 5511685)) (node (lf 59081375) (lf 13213483677712) (lf 59081375) (lf 59081375)) (node (lf 16257413685) (lf 7190141956287532) (lf 16257413685) (lf 16257413685)) (node (lf 23374361) (lf 14523746509872) (lf 23374361) (lf 23374361))) (node (node (lf 71179) (lf 197931) (lf 71179) (lf 71179)) (node (lf 10418428882209800) (lf 7047752515075096) (lf 10418428882209800) (lf 10418428882209800)) (node (lf 102083) (lf 7190830493237302) (lf 102083) (lf 102083)) (node (lf 51747) (lf 8384069322156040) (lf 51747) (lf 51747))) (node (node (lf 6581132809) (lf 210255) (lf 6581132809) (lf 6581132809)) (node (lf 31859235469) (lf 22560657436) (lf 31859235469) (lf 31859235469)) (node (lf 14654151181) (lf 34156379256) (lf 14654151181) (lf 14654151181)) (node (lf 120427) (lf 8384070127462414) (lf 120427) (lf 120427))) (node (node (lf 14592727393412) (lf 51195928) (lf 14592727393412) (lf 14592727393412)) (node (lf 7664330277) (lf 17475986545694) (lf 7664330277) (lf 7664330277)) (node (lf 28105874065) (lf 15352397864974) (lf 28105874065) (lf 28105874065)) (node (lf 16271074901) (lf 14315683868708) (lf 16271074901) (lf 16271074901)))) (node (node (node (lf 6907426824589445) (lf 204045) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 87715) (lf 12526286298128) (lf 87715) (lf 87715)) (node (lf 11052023936472090) (lf 47212590) (lf 11052023936472090) (lf 11052023936472090)) (node (lf 65385113) (lf 14525089216562) (lf 65385113) (lf 65385113))) (node (node (lf 72205) (lf 199987) (lf 72205) (lf 72205)) (node (lf 5370334616419582986) (lf 7893139524179992) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8036082504795268) (lf 50364474) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124651) (lf 8316449356544008) (lf 124651) (lf 124651))) (node (node (lf 23794622089) (lf 212315) (lf 23794622089) (lf 23794622089)) (node (lf 14910508559) (lf 24172846108) (lf 14910508559) (lf 14910508559)) (node (lf 31863442061) (lf 28355620872) (lf 31863442061) (lf 31863442061)) (node (lf 28625485) (lf 8386818906552334) (lf 28625485) (lf 28625485))) (node (node (lf 7656975893) (lf 83502) (lf 7656975893) (lf 7656975893)) (node (lf 15719492133) (lf 28495620126) (lf 15719492133) (lf 15719492133)) (node (lf 42515) (lf 15352399437844) (lf 42515) (lf 42515)) (node (lf 8742593090398388) (lf 7330466323521574) (lf 8742593090398388) (lf 8742593090398388)))) (node (node (node (lf 6977933276680327) (lf 208149) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 8034429471640226) (lf 37778448) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 11122667829094444) (lf 17482429013038) (lf 11122667829094444) (lf 11122667829094444)) (node (lf 108187) (lf 14526165583932) (lf 108187) (lf 108187))) (node (node (lf 27552717445) (lf 210235) (lf 27552717445) (lf 27552717445)) (node (lf 14641550885) (lf 7471614250740760) (lf 14641550885) (lf 14641550885)) (node (lf 11546532115680324) (lf 8739768852584512) (lf 11546532115680324) (lf 11546532115680324)) (node (lf 117445) (lf 6624851241478156) (lf 117445) (lf 117445))) (node (node (lf 75283) (lf 207213) (lf 75283) (lf 75283)) (node (lf 17064493) (lf 14592978742300) (lf 17064493) (lf 17064493)) (node (lf 32132931275) (lf 15346491738124) (lf 32132931275) (lf 32132931275)) (node (lf 29150767) (lf 8315626333429780) (lf 29150767) (lf 29150767))) (node (node (lf 79387) (lf 14044996081728) (lf 79387) (lf 79387)) (node (lf 16792832795796) (lf 6767928951204904) (lf 16792832795796) (lf 16792832795796)) (node (lf 7755433910044820) (lf 15352403632164) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 65400565) (lf 7330466860392490) (lf 65400565) (lf 65400565))))) (node (node (node (node (lf 99975) (lf 65089) (lf 8317004481071152) (lf 99975)) (node (lf 41760399) (lf 65111672) (lf 41760399) (lf 41760399)) (node (lf 8739122741) (lf 30108860456) (lf 8739122741) (lf 8739122741)) (node (lf 108183) (lf 14523476500522) (lf 108183) (lf 108183))) (node (node (lf 27015844485) (lf 199973) (lf 27015844485) (lf 27015844485)) (node (lf 86569) (lf 20413167640) (lf 86569) (lf 86569)) (node (lf 17070649) (lf 28501387316) (lf 17070649) (lf 17070649)) (node (lf 115423) (lf 5005819820644360) (lf 115423) (lf 115423))) (node (node (lf 27821153927) (lf 209221) (lf 27821153927) (lf 27821153927)) (node (lf 31855040165) (lf 27688737816) (lf 31855040165) (lf 31855040165)) (node (lf 53843595) (lf 30118297676) (lf 53843595) (lf 53843595)) (node (lf 65392329) (lf 8385994004389900) (lf 65392329) (lf 65392329))) (node (node (lf 4974933052512019460) (lf 221567) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5514450355327091730) (lf 66649116) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 13040392777) (lf 14522126978062) (lf 13040392777) (lf 13040392777)) (node (lf 55857) (lf 12116654317604) (lf 55857) (lf 55857)))) (node (node (node (lf 18098693) (lf 209815) (lf 7331843665856572) (lf 18098693)) (node (lf 59081361) (lf 10877016751120) (lf 59081361) (lf 59081361)) (node (lf 16257413673) (lf 7472853885685804) (lf 16257413673) (lf 16257413673)) (node (lf 31765065) (lf 14525088692272) (lf 31765065) (lf 31765065))) (node (node (lf 19667467) (lf 207147) (lf 19667467) (lf 19667467)) (node (lf 23800925833) (lf 6415121007530008) (lf 23800925833) (lf 23800925833)) (node (lf 13576213061) (lf 26891292726) (lf 13576213061) (lf 13576213061)) (node (lf 54851) (lf 6626087655197704) (lf 54851) (lf 54851))) (node (node (lf 10876099081) (lf 221519) (lf 10876099081) (lf 10876099081)) (node (lf 8316454742348940) (lf 13216704909340) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 5984586550283113484) (lf 14518635730952) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 28087851) (lf 8314938333350926) (lf 28087851) (lf 28087851))) (node (node (lf 14430743) (lf 83484) (lf 14430743) (lf 14430743)) (node (lf 8201201173) (lf 24200636446) (lf 8201201173) (lf 8201201173)) (node (lf 30253882057) (lf 16795909548046) (lf 30253882057) (lf 30253882057)) (node (lf 6705586425683814452) (lf 6909078220601380) (lf 6705586425683814452) (lf 6705586425683814452)))) (node (node (node (lf 6036999) (lf 206095) (lf 6036999) (lf 6036999)) (node (lf 5263726381306497570) (lf 37772304) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 11056284544029722) (lf 25786610734) (lf 11056284544029722) (lf 11056284544029722)) (node (lf 42571) (lf 16383602121778) (lf 42571) (lf 42571))) (node (node (lf 10342375949) (lf 208179) (lf 10342375949) (lf 10342375949)) (node (lf 23130358922) (lf 13214557428760) (lf 23130358922) (lf 23130358922)) (node (lf 20746823) (lf 54041658) (lf 20746823) (lf 20746823)) (node (lf 124579) (lf 8317823746088968) (lf 124579) (lf 124579))) (node (node (lf 28097979023) (lf 213345) (lf 28097979023) (lf 28097979023)) (node (lf 10633245968059406) (lf 27669322780) (lf 10633245968059406) (lf 10633245968059406)) (node (lf 8317833031813260) (lf 14526151952392) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 31871310509) (lf 6274108103346196) (lf 31871310509) (lf 31871310509))) (node (node (lf 9855475836790792) (lf 47212579) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25414690469) (lf 23129511976) (lf 25414690469) (lf 25414690469)) (node (lf 108179) (lf 14522132745252) (lf 108179) (lf 108179)) (node (lf 31780407) (lf 12941557526566) (lf 31780407) (lf 31780407)))) (node (node (node (lf 5509485063) (lf 217369) (lf 5509485063) (lf 5509485063)) (node (lf 85543) (lf 7894512839983120) (lf 85543) (lf 85543)) (node (lf 50428596) (lf 66649134) (lf 50428596) (lf 50428596)) (node (lf 8811378329097370) (lf 16247776401468) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 14038137640068) (lf 198973) (lf 14038137640068) (lf 14038137640068)) (node (lf 8200149541) (lf 13764315345944) (lf 8200149541) (lf 8200149541)) (node (lf 52793029) (lf 27699223616) (lf 52793029) (lf 52793029)) (node (lf 62245541) (lf 11288799365132) (lf 62245541) (lf 62245541))) (node (node (lf 40708755) (lf 199029) (lf 40708755) (lf 40708755)) (node (lf 12866065) (lf 27400369180) (lf 12866065) (lf 12866065)) (node (lf 32132404879) (lf 14523468636172) (lf 32132404879) (lf 32132404879)) (node (lf 17074789935) (lf 8597238751192084) (lf 17074789935) (lf 17074789935))) (node (node (lf 15480339) (lf 15419385626688) (lf 15480339) (lf 15480339)) (node (lf 7664854567) (lf 24471694376) (lf 7664854567) (lf 7664854567)) (node (lf 45639) (lf 16385209064484) (lf 45639) (lf 45639)) (node (lf 33355323) (lf 12942094397482) (lf 33355323) (lf 33355323)))))) (node (node (node (node (node (lf 9735) (lf 34157225194) (lf 8597928898754602) (lf 9735)) (node (lf 9996488740972556) (lf 52528712) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 10915271776429094) (lf 7472303592996904) (lf 10915271776429094) (lf 10915271776429094)) (node (lf 60999) (lf 14523743888422) (lf 60999) (lf 60999))) (node (node (lf 9808654857) (lf 215325) (lf 9808654857) (lf 9808654857)) (node (lf 5299825684777029154) (lf 26881331216) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 66945719) (lf 13218315531316) (lf 66945719) (lf 66945719)) (node (lf 24422989) (lf 16246167885892) (lf 24422989) (lf 24422989))) (node (node (lf 73231) (lf 211265) (lf 73231) (lf 73231)) (node (lf 14642600461) (lf 7050088977301528) (lf 14642600461) (lf 14642600461)) (node (lf 56988357) (lf 33336389696) (lf 56988357) (lf 56988357)) (node (lf 29150759) (lf 8385306809617420) (lf 29150759) (lf 29150759))) (node (node (lf 7400970914441363) (lf 203659) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25950509713) (lf 14594320924700) (lf 25950509713) (lf 25950509713)) (node (lf 8389164117101710) (lf 14525079255052) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32139496654) (lf 8316450967156756) (lf 32139496654) (lf 32139496654)))) (node (node (node (lf 99987) (lf 26405222006848) (lf 16379155083314) (lf 99987)) (node (lf 41760399) (lf 6765864145661968) (lf 41760399) (lf 41760399)) (node (lf 8739122713) (lf 13217241783340) (lf 8739122713) (lf 8739122713)) (node (lf 102039) (lf 15349720840234) (lf 102039) (lf 102039))) (node (node (lf 27022144137) (lf 197927) (lf 27022144137) (lf 27022144137)) (node (lf 6587436553) (lf 14039194286104) (lf 6587436553) (lf 6587436553)) (node (lf 99005) (lf 8953897133076532) (lf 99005) (lf 99005)) (node (lf 12391577405141072) (lf 6202225919532040) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 14177456430730) (lf 221513) (lf 14177456430730) (lf 14177456430730)) (node (lf 31856089765) (lf 21218475036) (lf 31856089765) (lf 31856089765)) (node (lf 14649955909) (lf 33340059726) (lf 14649955909) (lf 14649955909)) (node (lf 60134057) (lf 7331287467587596) (lf 60134057) (lf 60134057))) (node (node (lf 24333593221) (lf 13426105548816) (lf 24333593221) (lf 24333593221)) (node (lf 12531150963858) (lf 22590017566) (lf 12531150963858) (lf 12531150963858)) (node (lf 21273105) (lf 15348102881294) (lf 21273105) (lf 21273105)) (node (lf 32302643) (lf 12254093272100) (lf 32302643) (lf 32302643)))) (node (node (node (lf 51712645) (lf 200969) (lf 8390123615475772) (lf 51712645)) (node (lf 30115180688) (lf 7259544870211600) (lf 30115180688) (lf 30115180688)) (node (lf 5624718383880622104) (lf 7895890987624492) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 65385173) (lf 16246162642992) (lf 65385173) (lf 65385173))) (node (node (lf 44898955) (lf 220463) (lf 44898955) (lf 44898955)) (node (lf 44386953) (lf 8737289582694424) (lf 44386953) (lf 44386953)) (node (lf 28642218693) (lf 33333768246) (lf 28642218693) (lf 28642218693)) (node (lf 124645) (lf 6626774849970184) (lf 124645) (lf 124645))) (node (node (lf 9575653213215752) (lf 218453) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 14911036971) (lf 44060700) (lf 14911036971) (lf 14911036971)) (node (lf 31863445133) (lf 14521856968712) (lf 31863445133) (lf 31863445133)) (node (lf 65920747) (lf 7330463102296078) (lf 65920747) (lf 65920747))) (node (node (lf 40185479) (lf 44123688) (lf 40185479) (lf 40185479)) (node (lf 8202250789) (lf 7050089782607902) (lf 8202250789) (lf 8202250789)) (node (lf 14390073069712) (lf 14523470733332) (lf 14390073069712) (lf 14390073069712)) (node (lf 33484557013) (lf 8388196248887332) (lf 33484557013) (lf 33484557013)))) (node (node (node (lf 43848327) (lf 220433) (lf 43848327) (lf 43848327)) (node (lf 23264053893) (lf 8949219376785424) (lf 23264053893) (lf 23264053893)) (node (lf 8202775085) (lf 17068231524398) (lf 8202775085) (lf 8202775085)) (node (lf 113363) (lf 28371355704) (lf 113363) (lf 113363))) (node (node (lf 4830535838627795972) (lf 214327) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 88621) (lf 7471476811786264) (lf 88621) (lf 88621)) (node (lf 60661447) (lf 66649146) (lf 60661447) (lf 60661447)) (node (lf 28625477) (lf 6202226456402956) (lf 28625477) (lf 28625477))) (node (node (lf 54862477) (lf 197987) (lf 54862477) (lf 54862477)) (node (lf 8737021481) (lf 24174422044) (lf 8737021481) (lf 8737021481)) (node (lf 10892383759) (lf 16246152157192) (lf 10892383759) (lf 10892383759)) (node (lf 31871047852) (lf 8596276678510612) (lf 31871047852) (lf 31871047852))) (node (node (lf 9857679021582344) (lf 51211318) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 32930883221) (lf 44063784) (lf 32930883221) (lf 32930883221)) (node (lf 15727897109) (lf 15348108648484) (lf 15727897109) (lf 15727897109)) (node (lf 65400503) (lf 8386822127777830) (lf 65400503) (lf 65400503))))) (node (node (node (node (lf 71301) (lf 66975479) (lf 12942899703856) (lf 71301)) (node (lf 9998691925764108) (lf 55658068) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 48064167) (lf 26887622696) (lf 48064167) (lf 48064167)) (node (lf 111315) (lf 15349719791654) (lf 111315) (lf 111315))) (node (node (lf 4758337233296296964) (lf 210207) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 24606232199) (lf 28491950096) (lf 24606232199) (lf 24606232199)) (node (lf 66683062) (lf 7190830224801844) (lf 66683062) (lf 66683062)) (node (lf 59095757) (lf 16383609986128) (lf 59095757) (lf 59095757))) (node (node (lf 10615529999) (lf 219457) (lf 10615529999) (lf 10615529999)) (node (lf 14645746189) (lf 7894513913724952) (lf 14645746189) (lf 14645746189)) (node (lf 56988297) (lf 27701320776) (lf 56988297) (lf 56988297)) (node (lf 126695) (lf 8315212942824460) (lf 126695) (lf 126695))) (node (node (lf 3898878469) (lf 213919) (lf 3898878469) (lf 3898878469)) (node (lf 23801712784) (lf 52465692) (lf 23801712784) (lf 23801712784)) (node (lf 21274189) (lf 16383592160268) (lf 21274189) (lf 21274189)) (node (lf 56941) (lf 5992772710976548) (lf 56941) (lf 56941)))) (node (node (node (lf 5509637) (lf 201607) (lf 8386823738390578) (lf 5509637)) (node (lf 59063961) (lf 19339425808) (lf 59063961) (lf 59063961)) (node (lf 16255315481) (lf 7190004517333036) (lf 16255315481) (lf 16255315481)) (node (lf 25473621) (lf 16383600024618) (lf 25473621) (lf 25473621))) (node (node (lf 7048439726935172) (lf 208167) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 7661177353) (lf 5921852599843864) (lf 7661177353) (lf 7661177353)) (node (lf 35395) (lf 14043220833334) (lf 35395) (lf 35395)) (node (lf 54885) (lf 6906325683415048) (lf 54885) (lf 54885))) (node (node (lf 2285640201) (lf 212301) (lf 2285640201) (lf 2285640201)) (node (lf 25412586125) (lf 14177439071260) (lf 25412586125) (lf 25412586125)) (node (lf 10891856397) (lf 34146942036) (lf 10891856397) (lf 10891856397)) (node (lf 30929948840) (lf 8316999649232908) (lf 30929948840) (lf 30929948840))) (node (node (lf 12389946041476) (lf 13426107645976) (lf 12389946041476) (lf 12389946041476)) (node (lf 16654588003474) (lf 7893140329486366) (lf 16654588003474) (lf 16654588003474)) (node (lf 25469457) (lf 14525079779342) (lf 25469457) (lf 25469457)) (node (lf 65922739) (lf 8597240898675748) (lf 65922739) (lf 65922739)))) (node (node (node (lf 43330181) (lf 198925) (lf 43330181) (lf 43330181)) (node (lf 26147) (lf 6415394811697168) (lf 26147) (lf 26147)) (node (lf 16524801579) (lf 33331146796) (lf 16524801579) (lf 16524801579)) (node (lf 59093657) (lf 16795918460976) (lf 59093657) (lf 59093657))) (node (node (lf 44906123) (lf 204081) (lf 44906123) (lf 44906123)) (node (lf 7931189803) (lf 6415395885439000) (lf 7931189803) (lf 7931189803)) (node (lf 30791801541) (lf 14182002491450) (lf 30791801541) (lf 30791801541)) (node (lf 124647) (lf 14311925772296) (lf 124647) (lf 124647))) (node (node (lf 23794622093) (lf 217431) (lf 23794622093) (lf 23794622093)) (node (lf 6319525391) (lf 23100676124) (lf 6319525391) (lf 6319525391)) (node (lf 29717011085) (lf 14523467587592) (lf 29717011085) (lf 29717011085)) (node (lf 61707947) (lf 12938336301070) (lf 61707947) (lf 61707947))) (node (node (lf 48049799) (lf 51206188) (lf 48049799) (lf 48049799)) (node (lf 15718443557) (lf 26885001246) (lf 15718443557) (lf 15718443557)) (node (lf 108115) (lf 14525081352212) (lf 108115) (lf 108115)) (node (lf 17075377129684) (lf 6274935152992294) (lf 17075377129684) (lf 17075377129684)))) (node (node (node (lf 52240007) (lf 199957) (lf 52240007) (lf 52240007)) (node (lf 24338844293) (lf 13213483693072) (lf 24338844293) (lf 24338844293)) (node (lf 8740166173) (lf 15420836846638) (lf 8740166173) (lf 8740166173)) (node (lf 114331) (lf 31733897272) (lf 114331) (lf 114331))) (node (node (lf 27552717451) (lf 202041) (lf 27552717451) (lf 27552717451)) (node (lf 14642600491) (lf 6767926803721240) (lf 14642600491) (lf 14642600491)) (node (lf 9816541705) (lf 7895069038252096) (lf 9816541705) (lf 9816541705)) (node (lf 26511909) (lf 8383657542163468) (lf 26511909) (lf 26511909))) (node (node (lf 28097979017) (lf 209251) (lf 28097979017) (lf 28097979017)) (node (lf 17064495) (lf 24442858524) (lf 17064495) (lf 17064495)) (node (lf 6020685853485732878) (lf 16795907975176) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29152847) (lf 6274932737073172) (lf 29152847) (lf 29152847))) (node (node (lf 40184457) (lf 83514) (lf 40184457) (lf 40184457)) (node (lf 32930876053) (lf 7471478959269928) (lf 32930876053) (lf 32930876053)) (node (lf 6128983214411523092) (lf 14525085546532) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 66973367) (lf 8390120662685734) (lf 66973367) (lf 66973367))))) (node (node (node (node (lf 71303) (lf 65145) (lf 8316454725253168) (lf 71303)) (node (lf 19666394952718) (lf 58769475) (lf 19666394952718) (lf 19666394952718)) (node (lf 48058007) (lf 27692932136) (lf 48058007) (lf 48058007)) (node (lf 111255) (lf 16383598976038) (lf 111255) (lf 111255))) (node (node (lf 22722974343) (lf 218399) (lf 22722974343) (lf 22722974343)) (node (lf 15828072088710) (lf 10878086297624) (lf 15828072088710) (lf 15828072088710)) (node (lf 66677918) (lf 26890768436) (lf 66677918) (lf 66677918)) (node (lf 48719) (lf 16386969361516) (lf 48719) (lf 48719))) (node (node (lf 4866634042318787590) (lf 202053) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 31856089771) (lf 26883428376) (lf 31856089771) (lf 31856089771)) (node (lf 5948486421909898250) (lf 34143796296) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62770855) (lf 6908250365648908) (lf 62770855) (lf 62770855))) (node (node (lf 11416119813) (lf 215423) (lf 11416119813) (lf 11416119813)) (node (lf 91699) (lf 17072526508060) (lf 91699) (lf 91699)) (node (lf 25469519) (lf 15344344770574) (lf 25469519) (lf 25469519)) (node (lf 56881) (lf 6204153822991396) (lf 56881) (lf 56881)))) (node (node (node (lf 9705989) (lf 205711) (lf 16243057784888) (lf 9705989)) (node (lf 50672273) (lf 15412515321872) (lf 50672273) (lf 50672273)) (node (lf 7664325145) (lf 24472742956) (lf 7664325145) (lf 7664325145)) (node (lf 25473609) (lf 15348380230704) (lf 25473609) (lf 25473609))) (node (node (lf 3938827) (lf 199979) (lf 3938827) (lf 3938827)) (node (lf 23800925861) (lf 8736602387921944) (lf 23800925861) (lf 23800925861)) (node (lf 104131) (lf 7894517940256822) (lf 104131) (lf 104131)) (node (lf 54887) (lf 11288262494216) (lf 54887) (lf 54887))) (node (node (lf 10876100105) (lf 213327) (lf 10876100105) (lf 10876100105)) (node (lf 6626779844921484) (lf 12392068042780) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 5984586550283113540) (lf 28364553770) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 29153899) (lf 6625951021549582) (lf 29153899) (lf 29153899))) (node (node (lf 14592728181380) (lf 26216517660) (lf 14592728181380) (lf 14592728181380)) (node (lf 7664330261) (lf 6767790170073118) (lf 7664330261) (lf 7664330261)) (node (lf 30253883081) (lf 16246153730062) (lf 30253883081) (lf 30253883081)) (node (lf 16271067733) (lf 16239836557348) (lf 16271067733) (lf 16271067733)))) (node (node (node (lf 69127) (lf 206093) (lf 69127) (lf 69127)) (node (lf 91811) (lf 13213483686928) (lf 91811) (lf 91811)) (node (lf 11056284680610858) (lf 24442858542) (lf 11056284680610858) (lf 11056284680610858)) (node (lf 47691) (lf 14526162962482) (lf 47691) (lf 47691))) (node (node (lf 3896777227) (lf 202035) (lf 3896777227) (lf 3896777227)) (node (lf 5372024291182269986) (lf 23125317656) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8036632260609156) (lf 15420031537210) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 120515) (lf 8386818101245960) (lf 120515) (lf 120515))) (node (node (lf 28089589385) (lf 215387) (lf 28089589385) (lf 28089589385)) (node (lf 10628985224973326) (lf 25786604572) (lf 10628985224973326) (lf 10628985224973326)) (node (lf 31867640461) (lf 29966233608) (lf 31867640461) (lf 31867640461)) (node (lf 28625453) (lf 8387368662370318) (lf 28625453) (lf 28625453))) (node (node (lf 7656975881) (lf 99886) (lf 7656975881) (lf 7656975881)) (node (lf 15719492117) (lf 30106239006) (lf 15719492117) (lf 15719492117)) (node (lf 109267) (lf 16246155302932) (lf 109267) (lf 109267)) (node (lf 16868812368052) (lf 8315628749348902) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 70153) (lf 211225) (lf 70153) (lf 70153)) (node (lf 8033879178167428) (lf 7050087903559696) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 11122461266434076) (lf 55617582) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 128715) (lf 14527776202812) (lf 128715) (lf 128715))) (node (node (lf 27560059533) (lf 212283) (lf 27560059533) (lf 27560059533)) (node (lf 8199099917) (lf 8738251655375896) (lf 8199099917) (lf 8199099917)) (node (lf 5911824443228325896) (lf 27430787136) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 117413) (lf 8313701114325004) (lf 117413) (lf 117413))) (node (node (lf 13380115) (lf 209261) (lf 13380115) (lf 13380115)) (node (lf 12868113) (lf 17066889341980) (lf 12868113) (lf 12868113)) (node (lf 32132931271) (lf 14522126453772) (lf 32132931271) (lf 32132931271)) (node (lf 33349199) (lf 12251945788436) (lf 33349199) (lf 33349199))) (node (node (lf 8141339) (lf 14594341644352) (lf 8141339) (lf 8141339)) (node (lf 16791892478100) (lf 7190141419416616) (lf 16791892478100) (lf 16791892478100)) (node (lf 8600134121530516) (lf 16246159497252) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65399513) (lf 8315629286219818) (lf 65399513) (lf 65399513))))) (node (node (node (node (lf 75403) (lf 62049) (lf 8390122004863024) (lf 75403)) (node (lf 81563) (lf 66684542) (lf 81563) (lf 81563)) (node (lf 7664855593) (lf 33330098216) (lf 7664855593) (lf 7664855593)) (node (lf 114375) (lf 15348110221354) (lf 114375) (lf 114375))) (node (node (lf 22722974341) (lf 202021) (lf 22722974341) (lf 22722974341)) (node (lf 6587436581) (lf 12389920552984) (lf 6587436581) (lf 6587436581)) (node (lf 17070641) (lf 8741141631516724) (lf 17070641) (lf 17070641)) (node (lf 114383) (lf 6202088480577544) (lf 114383) (lf 114383))) (node (node (lf 27824824975) (lf 211273) (lf 27824824975) (lf 27824824975)) (node (lf 31859235499) (lf 28494047256) (lf 31859235499) (lf 31859235499)) (node (lf 61710027) (lf 33339535436) (lf 61710027) (lf 61710027)) (node (lf 65392297) (lf 8597100238495756) (lf 65392297) (lf 65392297))) (node (node (lf 4974933053048890372) (lf 201089) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955310679586) (lf 11566090571806) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 21273161) (lf 15346760698894) (lf 21273161) (lf 21273161)) (node (lf 28615217) (lf 6626778608066596) (lf 28615217) (lf 28615217)))) (node (node (node (lf 18106885) (lf 213919) (lf 8317006091683900) (lf 18106885)) (node (lf 25811300496) (lf 21244165136) (lf 25811300496) (lf 25811300496)) (node (lf 16257413657) (lf 26888671276) (lf 16257413657) (lf 16257413657)) (node (lf 23368217) (lf 15349722413104) (lf 23368217) (lf 23368217))) (node (node (lf 11279883) (lf 208171) (lf 11279883) (lf 11279883)) (node (lf 46486183) (lf 11565288411160) (lf 46486183) (lf 46486183)) (node (lf 13578310213) (lf 27428165686) (lf 13578310213) (lf 13578310213)) (node (lf 58947) (lf 7329775102217224) (lf 58947) (lf 58947))) (node (node (lf 10884489741) (lf 211285) (lf 10884489741) (lf 10884489741)) (node (lf 8316454338906252) (lf 13766462820380) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5984586550283110412) (lf 15343269451784) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 62773995) (lf 6204150870201358) (lf 62773995) (lf 62773995))) (node (node (lf 14429715) (lf 99868) (lf 14429715) (lf 14429715)) (node (lf 15719492147) (lf 8738252460682270) (lf 15719492147) (lf 15719492147)) (node (lf 28105347729) (lf 16797520160782) (lf 28105347729) (lf 28105347729)) (node (lf 13096641922902068) (lf 7331290688813092) (lf 13096641922902068) (lf 13096641922902068)))) (node (node (node (lf 10231303) (lf 211217) (lf 10231303) (lf 10231303)) (node (lf 5263725831013024772) (lf 17474107497488) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 96829) (lf 30089966638) (lf 96829) (lf 96829)) (node (lf 63051) (lf 16385212734514) (lf 63051) (lf 63051))) (node (node (lf 10346570253) (lf 211253) (lf 10346570253) (lf 10346570253)) (node (lf 31452124834) (lf 39869464) (lf 31452124834) (lf 31452124834)) (node (lf 19172871) (lf 55617594) (lf 19172871) (lf 19172871)) (node (lf 100003) (lf 8388192490790920) (lf 100003) (lf 100003))) (node (node (lf 38083209) (lf 215393) (lf 38083209) (lf 38083209)) (node (lf 90673) (lf 28476202012) (lf 90673) (lf 90673)) (node (lf 8318658068976780) (lf 14311926571016) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 31869737645) (lf 11289873106964) (lf 31869737645) (lf 31869737645))) (node (node (lf 9857674860046344) (lf 47269428) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25414690453) (lf 22563806248) (lf 25414690453) (lf 25414690453)) (node (lf 109141) (lf 15346766466084) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 14315952304166) (lf 33353271) (lf 33353271)))) (node (node (node (lf 9808646663) (lf 218393) (lf 9808646663) (lf 9808646663)) (node (lf 7394316839) (lf 8738937776406544) (lf 7394316839) (lf 7394316839)) (node (lf 50428588) (lf 12531119189044) (lf 50428588) (lf 50428588)) (node (lf 113245) (lf 16383604743228) (lf 113245) (lf 113245))) (node (node (lf 7189451020506244) (lf 203069) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 6588484109) (lf 14039194301464) (lf 6588484109) (lf 6588484109)) (node (lf 54891207) (lf 7895893671979072) (lf 54891207) (lf 54891207)) (node (lf 64342725) (lf 6625950753114124) (lf 64342725) (lf 64342725))) (node (node (lf 47000211) (lf 200053) (lf 47000211) (lf 47000211)) (node (lf 17064465) (lf 29724) (lf 17064465) (lf 17064465)) (node (lf 32132402831) (lf 15348102357004) (lf 32132402831) (lf 32132402831)) (node (lf 34288293583) (lf 12939141607444) (lf 34288293583) (lf 34288293583))) (node (node (lf 21247108234) (lf 50364451) (lf 21247108234) (lf 21247108234)) (node (lf 15986880051) (lf 13216704918568) (lf 15986880051) (lf 15986880051)) (node (lf 61017) (lf 14522670142502) (lf 61017) (lf 61017)) (node (lf 32302651) (lf 6909079025907754) (lf 32302651) (lf 32302651)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x360907a4b761a71d884a21db87727589dc20278e0213d61a325a80de2bf8e2a275619f39c85ad866cec23a1ce823a18cf984fddba295a13d6b0c5ce2959ac276452eb4ba9d620bf8762128a15a7709d9e1e59da625388f9865c096751801e2959d92128860e85e9db94bad2ea8659d9d6b0dac216b9d4639c866676e619729587927698662850ddba84fcf3a76452eb76787a24ba9dc16b0c17617685a94bac762128a13d295c4a22959d9e6b09d624ba87628506173454a16f4c6916d4baca5612892ea15b8dee13b801a389852d2b1c56e128a16e13b8d863628ac585bc01a007852e36685c1854ce26396584f0bb873946cd06e46c5513102817617b88e616a939786091f94bae1727709d7e1259ac27588a56767951276e984e76992ea76185f24e5805602580a67519db22ae840a05d8dce299985e85b81d2765909e0bb87fa225905646987394e5e17277095126139da676e92ea76185f239c8e0275f84966b09d622959d9e12884f61f29d960bb87fa225873a46b906645ca15216d52eb85c9dc2544984e7698e0275f8a5612892ea76e84a2007809602985c27519db22ae8e96299861e4e59dbd613ddba3808a5612887d613d801e02580a67519db22ae8a6661785f616e9d85544e1727708e0229584a25449da61f5858a13a551385c9dc23808a5612895128599d8617b9d4602592e9544ca5622fa1727709512380984e864dd86859ce8a3b1584f2549d7e295a166755869e613618f860909d862c9660298e0626a618725980a638189ad85ece8a171617375f858a6b09d62295a15676c8bd201ea17276584a237b84ee13a80961ee9d46769840a85e61834c5916985edda6375895e76795123f98f824c09306419906e47f923223c898a18785ee2929dba761a1773a28ec985cc4966b09d622959d9e0bb8f4a1fe874246990564be858a8559db23758bd23f98f79859c2b21c851ab4c691a9857cdee13b4533127800e02b87421fd85316b0c09e6b0613b162a1556b0ca561288dee4bac58a13b4ac714b802e1704abb2b18cd22ae4a57128864e191864a1899dba7699d46761a15e84e9db23818a5616284f142bd2ea3ad4a5784e9db2381864e76e8646769864a7518626761a15e05d8e7217387628599d6285c9d961f29dc23729dc27679d6201a840a05d8e7212685ce6b19abe6b0a176415916a16d889e2268a563ad81d24ba8a6b4ac90ad295c40a2598a4a29a8a5626a89b23328c8a4a98bee4218d1a4ada17a51d870e85fc93a5c5617b5cc825a85e955a83e8952111848985ec3b6353617701a840a259909e43691fa4be81d223c8a4a26c8bbe0d0887e3e0617301a840a259817612688960bb85b645a905642790da074833e2928bbe26c61671d88e7212687c61f79d9e7659dc22258dca3d285b645a9172415906647e92fa46b88ea3dd88521cf613b1929d461899d8605d864e76e8e72126864676985ce3738a6684ea16e765889616da16645a616f01c895e1f187ca7589dc21028bd2074898a85ad0a648bd30e48b613b1929d4601c864e76e8a66373895e1919da61899d86857817639c849a17384a216284f23638e027708eb64b892e6415906645a922e16d898a2258bd2765a13a7586167415a1634b88eb5857c17639c849a17384a2008805602984de0279db2758895e3738a6610281d242790a6415906645a922e16d898a2258bd27659dc2856cf561d6615712880a638184ed854c176751864a05f9d560a789521c8614f2f495a54e5d8524e586a21aa9d86755819a16e513f4c3913d852cdd201d84c5851ce9e06885c5850c76e1e89d96770a13f3808f561d6802213d613b0bf87594b5d0664b58d8184dce961704ecf3b38d8a3b5613312680be1a78511685d0be542d326447425337a8e55093c24e00b8251541d50a2d68b3e541550b68595062c79509685cb4e2cd9a1555ec87a214887e55e612f21688825775513769893a76755075448b26541612b1658dee39561273d58de63e761230668e8a172611f38ba11b39f8f19492d2f64924e6775f9d921a19d85398ce663618e61845cd3a2eb8c863155f1f34e8b6628c8b05283c496124849a7c749fb28389fa31561133a58f0d721dc867208c55843cf5a12b88261d7610b83f8f05841c9361d98885840c9662f88dfe26c60ff3a48e8e33e4a3f28f8cfa3a38b0d83ecca60f960f74c7928183ccd122f6841283bd28683ad31244360e7442931e4ae60e32898a71837cc9634e8b6e8358cd235560db34f89c228c8b622c160d72708d3a2db8b05834cd1a5ea60cf34e8b7a3478d553d7cf5e1d64f173a585c93c4cf163668f11832c3ca831d11e4c990ed830cfde249533744b92c64cd60bf0fc88d222c60bb3798e5582dc6fe2d381ba0a2592734d83ee82c59071cc881157bc73223087b5574d5d264199722109925574d62257b883a5745907219884e64160b30e0842982bddbe76e8f2676460ab062819233e60a70bf8755828c49212f609f02481f9) (ReplayFast.packedGroup 6 0x112891986ccd1a2fb619706685c1864c95e2998989850e18244d613f006824148dd2b248d610386b913582bca8e2ab8cf95f6d7da5f588ca59b5dc3024835d76ece723ad5db32728051767c95e2f489854bac68a05f92e9765c4ae3668daa14d80321d75d7f00b803e14d8d9e1d7549b1248dda1ea84b94c2c16e09881c54bac49217485a9428cde6397507b028a101399d07a4c24a5739f8ec50a1dd960a145c74c690a10a1ca565268e66171828613292ea62a5d5745c915684c5d472438f096b0cdaa3c245c7295949a39985c661650534148015526d49a7659d7d526dac21718a567649d9e063819a75182e675582621a49499767dac286d5d9715d8285761c2621c05ac3295a141614c4961fe873d469d14e4c5916b4648701416d05a005506f37e8ec53b5c45209045c72959d923b58dfa76e85de7618d8a17384a21839d4606385c53b5c5ce3b59da62959d921829dba175a1913b5c5ce2959d924209d6241b805601a807a7519db23b59dba177916a7614ed72aa8ed545aca56128818e0818aaa45a506f1738a56764906e76e860e1779d464699d8547fce9a33e51a70638a56128916b1718e9682b506f173908275892ea128906e751809613d87d61ee9dc27659d9e45a8ed62928aaa76c8dd6874910145acbbe2f49db226cc9662aa89b1440c95e3758bd22625083128809e1f484f541bc5ce2959d92176a1912a2caa62a28cf9371c5ce257906d0a1ca5676484a20a185ce37184ee0259d46176a196761506f3b48dd62f4906d371c286173a15676c895e4ba8a567648dc637e8e0276e9dc218385de1829d467619da6025a1ca06387d21ee9d627659d9e0818bd201e906f292a1d226250674c591a5415c3ca35ad08244042870a19d9d24fccee2af489b46b930e45c42876149da624f9dc22959d9224d8286751a13e4198d5e35a8dd676ca156869863a761a1b205d85b245a905647e906e75887c6226506f7519da64ba840a23c506784f8dfa0a19d462959d926149da624d893e77092ea128889a6b0a15e13c863a1f19d8686c9d621268176102806a23c91fa47f9202415906641b916a4c090aa16c81d235d8a4a3df8bbe2f49db26b1c96626c5ac30a19d462959d926149da624d893e77092ea029809e76c9d621028bd223c91fe41993023f98f81226e13e37e985224f84a2765889a85784ea02787e9226c49e84f8a56764985276989364ba863a761a1b22265abf0398c554c1ce1a39752ff3f98f75421ce1a396507f48c905f4bc93050a1ca56764985276989364ba84a2025a15e18d9d8686c849a37b84f20a19d621f19d96226c8966b0939623a42876149da6025a15e199893e7709dba37b8dca18d9d8639c849a86c81aa6b19abe4178bbe2f48bce76c896626c8a4a07b8eb64b8905645a9ac216c889a227818205f8cca75592a64aa844a421907e42f91220a1842e51e505f2959d926149da624d8096857866637b8636761a1b2417854a75f8e2624f9dc276e8dca39c849a4ba84a23968fe23e092fa415916a16c817e8719d55417c93e7709dba3728e7212680964ba8a56764a0ae3868e5a3f88f824be92fe4c09056417906645a91964b985b21c08eb605a825a29281f9857c4a285758531289852025865e857585386e9d9e1ee9d961f49d6224f9dc24ba9d4601aa1ce8559db22578dd62f4a1d22628a4a6148a6676e8dfa85d5853751a1ce8559db224f9dc2375a1ba1f49d6201a895e2f492ea1ee9d96767a1d226282ee3d28a5676484a2761a1b26148dfa13b801a875905643691924be833a0cf8f7a06e888221f8701875c17686e87d275887ba76582ee24f9dc23d2849e76792ea128916a46985b21d08e761fe9dbe75f8e2e14b61d30bb8f4a127922a48c905641b91a643993068748741614ddb27519dba2ae8a6661461cf86e87d2758806a1ee9d960bb893e7708f4a1279d9e4ba8a5618c866213784e223d9d8686c9dba39c817637285b245a9172415906642790da4be91ae1d0a1ce2928a6676c896626c8bbe874cf7a2178339873dd9207386fe1be97c186ecdee86e61cb128809619784e586ec93e770a1a676c8dd625784a213a84f218c865e19880560279d8686c9d4676e9d62126817639c8a662f485b2262916a4c5922924fc93e295a1ba850c63a85061c7036852d870d31a46561bf149852a00b8d9a17261bb24f8e0212884ee007a1b712885b924fce024ba8a5676484a2761849a86c893e13a84ee1f787ca1f580967589d9e7659da67518936225951124fca568509d8638084a21989da624f889676587ca856802213c493f1999d461989da686c9d8612692ea2959d9224f87de7589d9e24d951186cdd862959d92399868a86c80da755493f1999d461989da6761849a38092ea2959d9212884f2006809e758a1b224f951186cdd862959d921288e661a3852e38b9dbd4bbd07a4bb61af4c5914d869c4a20298e0613c52eb4ba9d9676787668699da6198a13d455d06645561ab45f92df)) (q (ReplayFast.packedGroup 6 0x4c39091477d30e477529b4c6929d28bd31a28b505b4c69059437d31a437513b4c69139498d2f649850cb4bd90c9459d2f645952534c492510bcd3120bc51634c49161496d31e49650774c79075497d31e497520b4c9929947ad32647a50d348290d148ed20a48e50bb4ac90b9425d2b242551e34bc91e1439d2f24394d834c58d81414d31641450b74c590b5360d2ce36052a34b68d814a7d2d23604ccb4ab8cc94a6d2a6332525b4aa8cc9306d29e30652574a88c19494d29a3064a2f4948a2d435d25628b50d34968a2d0bcd0d60bc507743482f1005d076005506b41a8015418d0620054517125851510acd3610a63bf31d8d4f34a8d4d8eec03e1d64be73228d222f9623f350a23d440c07a44061df129a1dd45bc49a45b619712aa195871c4a68714e3712a8e35848c4aa84863b738ba1113d7c4ae3d74f1712a8f1513dc4a213d44f312884f1269c96626949af25989ad3d8cbb63d8430f2ee830d13ac4a213a44ef12884ed139c4a21394537129853516ec4aa16e4d5734e8d5514bc4a614b452b1298529149c4a61494bf72eb8bf52facbae2fa4bf32eb8bf1291c96e29149ab25989a92c1cd3e2c149d725a89d5172c4aa17245bf12a85bd170c4aa1704b0b34f8b092c0cd3e2c04b0f34f8b0d40acd4240a475b12b87591d7c4ae1d7475712b87551d3c4ae1d3475312b8751829c4ae82962a73f4a2a5453c4a6453614712aa1452b1c6262b160cf325a0cd271c9c631563b31098cc22b6621b0de8c7634a83ca8ada2198ebca322af63ab0b6816188fcfda88f63a734f89c231563a31e887b27d8639f8bb9121893c8560dea24d8e6cbd272752674b192658e5cdee39763930e483e58e3cf663fc638b49089e98e1e28a0ee638328ca37f3478b662ac637b2e0847d8ddcd360dd84298afcd120c9a28d896c4a28af52474c4924544bd12e8968945489e366251511b48991198c7c84a8c751af4c391ad894c8d21cca01547be25247b63733fea2d52f6cba22f6636f06e84198dac326893636744292118d8c9ba27c518b4bd918a1ae635f49a90bd8c1cd168c16243344a2418d6ccaa3fc63573888c558d4c332890634f3f18ff18d2c97627a63470cc84158cdc7e68cd87e9205d126473881541cc0164ac90718d0cde2370633f0dd83c161ac1020f2549f52781ba61a633b2e883122f7633702784ed82ccd3682c528f4b1928d433d226433526b4c9926985ec08207d43cf12aa1790eec3ce30083b98ccccc632c84158cbe2b2485632b3008bfe20563272e88c660cc8f723448bdd2f9cbae2f9632306e8b220a261372eba1358c7c6ce2514c2f30b8c523fc62db31aa2d98c6dfca2989e09463d226463631713f88158c4d2f6462630f0c984152fbcbae2fb60eb8a183c143dcd1606e90f683a84110d2c35a0d280518c2c3f22348322105630706e84118c0ca3233e62ff0cc8d123dca2418becaf209362f7204a2f322c91cb472a2ef4c791ed8bacba225d8bd5471d32647152974c9929630662e73f48fda37062e31cb8811488d22648853334cc92774bd92758b7c1060f262db0c983c1641cfba21199058b5c73282f4bef0d58bed8b4c23e83662cf3898e5d8b2e0aa01462c73f38ff18b0c1060ef62bf37b84e98aecc6e2d58d4d86ccbae86c51334899131473d31247362b74afa2b34c490f58abcfca3f08dc14c0d30e4c062630dea2ad897cd2a0fd8d4e4ad93260dda25d447e26244762af31d8d2a0fda27e10a62ab402900637062a72ed90063d862a31a9a0318a7cbae3488bed8a6cbae2fb4be72638be58a5cde23b162932eb8be58a3c3f223284158a2c4168a1d10a43c62830fb837688b842989fe0c60f041670dd9281058c162006816589ece1a89dcde239762733e28f92370626f0c9a2432e8a24189ac73244ba0be4b191f5899c84220462634c992b5897d11e10a624f31a8ba2893625b4b1921d4c8d3264c8625709784114a0cd360fd8429490d2824c792414a1d3124a162534c79329893cbde0f0a24b4a0931e43c62474a0931e44862432f792864c4910e105623f386902988ec21a0a362372eb8f8e83f8dc188cd2c644b510b4c7910988bc41688ad11e4c99105889cfc6888cf96887cc8e3fc621b31d8d4d12fc07e12f6137348898e2fa4e37063a13538cce3638c8c55885ce963c2430b36a8db20c28759884cdb236680ce14b50ff4b190fd883c18e07d620b4199135881cde239662033798e59859c62e85961ff1738ec587ecdf23b1429f0a781f5870e1c244e61df389a1dd82be0ae19b61f70678cf987cce8a16f5d7f06385b9082c4ae75f4203080801e08261ef3668ec587acca231561e732a83e5878cf5a3fc61df0368535876cde2389857e396615b12ba159875cdfe3e861cf39f867d45bce761a9817e16c514f389857e8714d5b02f869e124914e1448d5a35b84ba850a1b9453c49245391524c5931a44d916e12e8d5e86e52034bc9201872ce1a3c2615b0bf87ce85661bb05f869e16c61b7) (ReplayFast.packedGroup 6 0xde956d960ca1627f8c5595ece223878c55653c37689f59473438a7a8fb8bdd64fd93e95e9036653593f651902e64f657f37e866613d657b40f902e65165773518d4224b65730de83c195bc9762f6656b3dc94c9959c17e1a285a9958c6420f3655f1c186814a3d28e47051cb0de87323efa3724728811956e16e46565370c8a535914c37605991263f9a2b28b6642f447a5150dbca26089a42d0d9c36e0088365913cf6689363eb38985354a5d29662555ab831a45d4a5d5ae61d96a656a929611aa3ea5d8902e4a5847a529989e8958f668fccc9a8b162570dd83ee31a8326344a3ca2f7927e4a4950a446a25610963eb61d890e628584b0fb8c6a0c98d123268fce3fc8f662f7927e542a3755d6cc628fc54a310aa2462f7529756b8d122e8846a11e832631a975a52894a65d8986e34d83ee0dda4523ee90ee43c950a4a5910a10989b6104820e08681ba6229f1e621575b31a832634494a65d8986e0fb83763ef99264489126442a2b210483be06ea3ea621a0ce61f54a36278c9a6288c6a0c98d123f194a29138ff1528d27e54294a25d8a45e61b54a35d698665288376612650f9439105954c1ba06b898248e8015950c09607d55ab56aa54d5d7c6e20a355ab62595ae950987656aa552242975d955caf22e5655361d9036628a4eb244976156ae54256a96a66268326344987661b97620de84625298b5e94592ba4afa0f68ac8bde0ef8f66041a4ea328987d950e542953506f3a2906d953e4fe626654362596a656b9876950890e951654b0b88ab5951d8a240d9899950d86e6268376950a45e61c6543449950a8ac92b68b6a35221597ba2d48e5261f653f90a8ae194eccd2355653721083c161ac88261a653306385c194bd1c643b652b25b8cf9949ce023e765230898425947c10a0a3651b26e821e2b865173408d4d944c6e2085828d612e5069179849943d50a917650b3868de637065070858431940d50a82c64ff40f989d93ec3f610b64f702584f5393ce423938dc193cd50a05964ef37c8e7e37064eb626903e40d989e8d398a1916c21a9168add939c21a109588f48b898156ad5aa5698c7662355ab31a8c5e56a64e3040a1b9937d23a45264db3c08efe37064cf40a8eda9338ae1935c3ee10a64d32758c55933d27a44c842d932d106542926a918e46210964c78c88f2629e64c3542842d8facba234d838282c91228fa912592fcde682e8d9e3e864bb37f89a592dcf523e864b306181f592bc2e22c264ab388a0b9929c9c22c064a332f8a79927c3ee105412f04b838e879649b37f89ad8ecc9ba8ec649708e8051924c9ae37d8abd923c0da14d60f326ea0f1922d11e35364873f19029920c43e33e647f3098c4e0f9647b3928dc191dce066b16473053a0f9849c7e284987f14b0d2764b0646b91a8bdd91bcbda91ae0f6919d2ba35364633048ad9917c3f682c645b3308425915d10a10462b78ada351914c37a217a2d9913cf662f7640f0dd821a0efa2b2903644b26e821a911a40d8f2e3ca2f7644749189f1910c9720c48be990fccee2b0643b023815590dce5239289a983cc21a83c643305580320d7642f40a8eda10c8ade90ad27644a64272a881fd8cecf668ce64232ac809a26b4a733308a713d8c09207d474b3f5874a3d8641f306924a27c641b0218155905c03e0d764130208ab5490c9f62f5d2422f5640f449927283c640b30489ed901c9c22c14a3b28e8ab5900c37a21783c98ffc9ba2b643970e783958fecc9a35563f70dd83ee10963f325d8bda29ba3ef49892898e2cd0e25da38a2f663eb83d92522778bd98f9cdfe26a51e73dd888a39991e58f8ca322c04fb33bd8ae13e9cfb23638fa58f7ccc22b663db38b85358f5cbf686287f14a8d0724a863d33258d558f3cdea26a63cb89283bd8f1cd1a3218d558f0c0a638184f58ecca262b563a31f1857620d6353342a3bd8aec0a226a628328c8b0589bd052475625f0fba37588dca8233e621b3478d5587cceee2b561d337a89a586fd06242961bb215a219867c0860238be9864c39e852c0d2315612f267a2910e5c3960144dc71dc8dc5843cf8688d60f334ba3b175fcd128d4584f34da28157bcd1289b55131dca1d114cc4a614c532712695114c7cba283c531b3efa3154c5cc768974a3f34f8a3d4c4c03e843530f20e95ed4bdc7ae8e852f334aa2b912fcdde12f52db12aa1bd4b4c62a75f52cf12aa1f14b1c49686e52b3373a1914abc87a84b52ab127984d4a9c49a867529f124a14910bcd3610b450b12585091d0c49e1d0473f127873d1d1c49e1d1473b1278739144c496144451b1258519143c49614345b312685b116ac49a16a45b712685b516bc49a16b49832578981261c95e261498b257898912ec49212e44c712484c52b6cd2e2b64bdf2e88bdd2f5cba22f5442734d842510ccd3610c501b34c90192b9cd2e2b94ae334b8ae12b5cd2e2b54adf34b8add130c49213044b712484b5445d2c644550634c39061438d30e4385093))) (q (q (ReplayFast.packedGroup 6 0x3f9983d98cc40a5a361c36fe9b7699ca1c2761611f1fe9671840e1026d39a8609d8701840cd3a351848205b81aa34f8d3a09682e61c081ce6a88a4a02c811a2768b8972fe1026bf5c9340d9a11718cef260c5c0329a81c56d1c0b69ae5b230338e2e14b52eb4ba949b23d9bc5523d04a40e9a654bacd3e3509c929a08d3e3508f124ba548302d85154bac5ce5269c925238762520806212d913686b913a465a69a86092ea1908f3a74b52eb1af85ce19c866e6c89b464baa11a34f8d4234e8d4670c80b614287f624889321c0825a0a0a6314bacd3e351a6be3508d469a49d026dd826a4ba8702225893272f881e2485b478469c616c8cd3e3519b3e0a6824d523dc9252686be520a69a1d89b22523866d6cfcd3e350a6868479c026d186866cf5c031a286927006687718868a6dd548f63a9c626b682be173a6866dd8d5a70c8082523663398c9d21523c0ce160815a2869d2209c948d9a1cd3e35181869a1669339f8d3e350a6916c8dc929b286428469b219b2dc9252686be9a6a6ca1a066cf34f8d4603182559b2e6ca63a82be6b666cb34f8d3a63a9ada74b8f3e748a6c72868b959b0ce7616c66870a5a6859afc0da0618255724cf2e5265aff02f86aa9ae549b5269aeb2549bc5526d4829a685ce1d88d3e3519afe71f9aea19c9c3e526913686ba18263a9c9a45b9b4e061825603680ae70286a29ae5aeb6bf86426ba5bf303380516bac18e7248f163c79c99526c49230f8c423118c2212f84b65269c8601d9ca22aa907a6e454839a69aea6fc9481846ce1a34f8d4284654833508d4652089256f1cd423518925520dbc634f8d42351893223da6be1c387060938f126cd9bfa1a9973e52066bf6f185ce34f8d3a3519bce19c98ea6fe8e761a3a6be0939b3605fa55a09ca6326fa66bf1a38e761738d3e351825a076a55a1c0800a05f919a6cd915609580da6efa6bb383851163acd3e3508f115dacd3e3508d465da98ea08694bd9adce7695666b33ae8dc19a9c1860915bf39a69aea18a9bce190a6a66fc66af34f8d423a5a6919a9e6a63c6cd3e3508e963868f199aac2be16566a73c99bf99a8c19a3c5548f34f8d3a5238b2e524669f0ec95919a6c4ca9a5903634e9839994cf9699466973509841945cc5e945573f34f8d465cf821a5f1669338b8f199a3cfe2224668b1fe97f99a1c0c60915af79a19c3e1929af59a1c62618d9afd9a0cf126c8667f05fa67b1a2a55b956870199dce2e871667301b84b599bcd3e351819a0368255203c7921e69f89202c80e30588090f5c3d6966666b018a0a1999c0e60368b05956e55a16c604b05d868616c5eef8129eee1e99f4d812c77a1dd9ebd472c8424724c53314902a38b882e14d5f033d587557b1dec67c09f6a1e0a0497d5c0820a5a5f57bdcde63868e9682e8f863705ec77b19ef61e69f557b1c76a1db9ec5998ce7e3b04a132848dea02389ad994ccaa0d5a29e9948bf1997cbde83ba305996de2a7cf861a80b665716f85ca0638681614cf4a61466530e483e6993c08e37a8a1226a664b3a28dfa18e8ec9081c6360258205991c2be0b68ab584fe13e07e66431fc82fe1d7661b990a61a78585ea77f661b17da619990de527e085e6801663f98f85ee1849f3598fde1e1789e0198ec01e00f836198dc01a00c836110ec43a065824198ccaa22e4662f022a46b37e84ed5a6cc5e91a549f527969998ad0ce4b26627917a42f317a42d75fc8d275f662306e8291987cb6635544eb38084e9986c61a7cc66178398419919d10a91966133a585bd983c586139650f342a50e92760eb0de8c7683a660b00f8369981cc668bf660337e84e9923c0920da441f38ba48d103c40e32d841d97fcade32b8d4d97ec09a97dc18607e65f306381f997be4da64d65eb0278bf5979c09e0298be936ecd960098dba0d78fa28a665e33628f0d32eccba2b565df44a92764498d3608689ba4948cba2b664579159121976d12206e8d1691565d732083c1829cc86346a5d63d5a0a697665d33218d1a8a4a5d28a665db3e88dfe2fa65d78a6a2920bfa5d3028835d973c01a07e6137322a135972c0920268be995fc09695f65c706182498ade2b68b6423b274823a2c1639f8e788b1937e4de260655306ca5511ede3260cc88d21cc87b583ac322342a0ea8c265c32898add96de5b696ba45d87ccb3e28989ba87c627f0c98c6a0fba27d8bcc7328bca5b594fc9ba94f56530de837659465bf40b952996ec8d2659641f34b89ba907636b344837a8da6403320810690065b70e0990596cca4633e65af88c91d194fc226903e53e109627f0e0a27e82c528f26ea40d1edd28e1ed65ab44f90a5967e59e96ba5aa7f8861278465af17485fe17e9e1596ac5e21799e29967e59e7cf9df617b9f2d967e59e77c86067cc65a7174860217ea005968c5e217aa02d967c5da1759dfd966c2f60e85ff380d9e3e17b9ff1965c09e964ce0213d6503940927d963c37689fa375962c0a26b1640f041a40d961c382) (ReplayFast.packedGroup 6 0x25ba37d8cdcc86346a29189fc96625b8d1e2e08ab1882d00e33e61c3172866d850cf0a2c3610316184ed839e4f249f5f7312ca61a185a63d748e65619c54a334494a1732cfde7325c9b340a6169455c333709c1e70c904a40d9d227265f5b162a33574bc58a6cf5d2350e940a50f8fc688894227488caa328936a5038b5274b89124e15d2f34093164f85d233508fc62ec896a31589124e194224f88d42748846e73593564f38b5e9895d23013803a24383a173cc3f257b5c9b70c90364128dc27079c99737cc8e2fa5cd732a8bb225a8fce732c3923155c9b370940a726943d728c8d20fc8415726dc9a50e845a11b8d422ec896a3f18caa3158ff20e483d24f189664e193564df93e23eb93ce0fb8d0a2348bea9178d224489416442a36d726dc9a11893564f1936a4df8b5e34293e28d4a0e68c25c9b4e193e24f1936a4df88d20c88d0a6135c7790b8429528c3320fb94a171bc62e3b25c630c9984d713ccaa8d35c3f70f9c4e7dc877681c5c4f1da87667e15c3f7d6a04e1e3a05d70cd4323705c1f40f94314fad3ea25d93f1290c2362908b05705e6623b08e8240a5c0b26e8c7e0c9a3892f8cd1a2fa48af2f889ad22ac8ae33188a90bde59a0bd801a0d75c0338fa47957bcc6a57b5bfb0669beb3a585c16f6c22610b5bcf09aa69126cc09a37d89b16f1d036673429303b82916efc01a00782556eace2615b8dee13b801a14b5b9308797a54b4c4aa4b45b7f063a5616ddcea23705b6b88287456d8cd9a1705b5b025a4696d3c18e16e5b3f37b9b3702584ed6cbe14299c5b0b16597b96bdc2b20935adb38985296b4cf4a1d15acb42491716abcdee1639aa302284ed6a4c5825cf5a87451909604458df3668ec960acd4234e97cb7249a0940cd0325ce576b34f8d3a28682ae2e552032868159466c85689f514b39c85b123ccd4235188f223d892523cc8f245286d6466514b3508d3a3c6d8fa40d98f123cc8f26f14e6f6349a123be99f9308ce2e14a48f3466876234f8d4234e97ca23c9b6271f870e3c49d023089c4e1a99769308cd3e3508f127409cca173862618b862a6f88e6e1509c1d23cc9524529c9a466974a5f29b4e3c6893214e85ce1d88e2614a852e0339aa24809af605b805a0978c2223c52073fc8e5923cc8f20718c4329a9205308c9524529c9a71d919a5d28d3e3108d42308840a6e487de7288ff23f99a6a63d8efa693520345b917648088ea225881e71b514b25497ca6d38f1a466853a34f8d469ab8e2e70f852a2079c6e22599ba63082265e24eb73bb98e539bcd3e34e982a7379b0a39b8dd201b84c645292ee3ad8a4a2988b92735582b14e855e5268d3e34e9a7e6b4806e39b8dd2131914a4bb8eb62928a622e49ac93c6c9523c6576b5da8eee40d98dd3c6d7ca6d39c0a60a86aa1a79c9a3c69c3d60acd3e350982a3c49c9960ad7ca6d39c0a02f919a5d285ce383982a45b9af66a19b9210296c56a1dc0a71d8c4231187c671b88361fe98b560ad172455851a1fda5755f2d19a34f8d46083824e1c397ca7029c7615498295f2c53a5f297c66d3582b0a99aa15f2c53a5f28e2614b80ce6d685626a157cb14e97c7389a1c55d4c06a1029c015d2d7c65d49c76150855e5d257c714e9bce6f6854a1589bbe5269a915d4c53a14f85561569c165269aad5d2c53a702949a6a85747033852d5cfc0ce149549b03392eb389852d466d2ea526919a6ba974a5cf97465d48d3e3508d3a5f18f127268f3a40d9d2e5f2863a6cf57c734f8d425f1982a5f4573f4ba949a4669aea5d2973e52582b66cb92ea4669aea5d28c42308968e1029ada6e48f426ea5b2f5269aea71f8f4273c5adb1f78ff234ea69660f903260e573f34f8d46096973e09397476d897461f7a6326cb57476d68c423089b7e3fca6815cfd7465cf574b52692ea06a868219ba1225d2582b34f8d426b6574b4ba919a6f185ce1d88d3e3509b365d49b6a3c4893234f8d3a351a1c240d974a08998296dac5ce6cd97525f38d3e3be982d5d4cd3e3508d465d4983208997d15f1cef23bb97c56cdc9326cd9b4e99c913a4659b6a34f8d421c08f126dd9adb3bd9c61466dbc652692ea06a85ce1d884ca957870619ba11a6fa919a6b69b756dacd3e34e825a09d827e6a1a6c66da5adb3cb9b4d466d19a99c91464258a6a01b8d3e34e816e6fea10209886921a681ce70c8a4a3d09d221608b8a6b689da99bc0b2046610305b919a99c91464258a6a44da1ae01b81aa34f8d3a3519c9a6bf9c0a1609aa209780b204681ce04489da29283a61208b8a0b95bfb466a67244e9196451909629a913686b806e24ca1c27619afe70285827619aa209780b204483a6840519b6f39bfa6cd869a4665beb99b819a9b38595466dbfa6f3893234f8d3a05b9d86098919a4649196455909242d85c66bf9bbe1609a9201680b204681ce08c89da2928b162e29be9870e1c2726669b097a69302c81114cdd336406574734f8d4608782165d16687610903660e6683)) (q (ReplayFast.packedGroup 6 0x4629129a32c57e1c968c74129a01a30d04a67e4cb70898cb5a2fd03668b68bb219884265d68b784d9a297a3c60e77f5ddb77682767a368b32ee8bb61d568af40d99514c6c8564c668ab40d9649a29d03669a670328ca701a28cb2e0898ef697f8431a27d7c20899809675cb5267543cb04083c9938cb5e938629f323a29d86ec10e86e43cb21583c9a26c03a011896a0908b05a25d26a542821a8f7c43210b8c128f759030dd8431577d90257288465774ecb37e84ca3b24a432dc8a41925c09692568931b4828d94acbb294a688f91e867d949e5261f854ef2d48b5e53b66e712ba6e5a22c13283e487f21f95d9a21cbba2ed875da20c0ee0f9630334fa301268c9a22fa687f0899519916c21a9168c122b8687b085975da1dc3f69b852c328c8b6292946b710b86b68c4912932dd02a3b6a5fe10b8cb63308d4e4b08add918c21a91865ff44a950a49d92b697f59d72cb99d58b2cc3a0e3a2c9a1cc8d661d686f3bb9709a1ac3262f76867009804a0d74a532948a6d2fde29a2fd8c8a86259d32d48b466745ac737d9ac5a18c06237484c1a17c09e0da48af02888ada16c9765b956038e8859557fd60257f40ab329835202a68570fb832296368531539b45a13d50a4a063170e0a315a12cdf637ca291205c38282c84fe20568470248361a10d27a44c8425a0dcb2626e8226a0d683f132870a1a062832daa281a0ec38210968373bda40d3ecc9ba3ec60cb0dda0ca10968332df898e2ad682f0318051660cb0a660682b0dd838257c682701884c1a08d72a5c789765c867bb66ca7ba66d64939248ab5a07c6de1bf94b9a06ccae10668176f69639639d8e608694b99ede7b610b68131bd9685a03c74635884c554dd5361329531a02c1b610649eb26e89e9265e5ca07e40ab265a19e972a5e602a63b32c5a3b1512c6fe1b79449a01c98e3229db204a8a21a00c2262b7499f267a3359ffc8da5bf64c3930920d9fecaee31561d72faa1d68a667c325ca7c1932c21a289a4ca10667f72c79725570c85221a887e57067f321e886a5f867ef43392919fadcd271c82726d5649718da4959f9cdf626967e32708b722f5634b2cfa3499f7cc969e967db3a78a45838cb2283867d781e8a6679367d330d90299f3cd863c361b3321a1b19f2cc962708b6e2885db325a9db1640c87221799019f1d0be0a367c30c48be19efcc86972a3e5171c5c642367bb25d99bd9edda160a267b39369029301cd3630166d33f79029301ca260868b229b48426301a7af49691219eacb7608e67a72db8d559e8c14a9e7cde2395647b1fc8df291e679b2c7822697067972c78226109a42a9706793025a7099e3e0761e99f757bbdeee7d8a0461e09efd9e2cd9236d8fa19e1c5362738e2e2c36737361a735882cdb636b896e882678395e8e55850cda225a8dae25ba1419dfc1869dec0c60906477029a4759ddce8a172560325d9601332d25233267733628d9a396676f02784f19daca1a3986767126849e22e676313287f1990e6421f9675f06182419d6c2fe1d66757149852a0388e319d4e09281085fa7e463e7321a1b28f98be126aca0a86789a99d3c1a21724a7f12884aa19b4a7729d8cae29f674b807877a80467471658e2682e67339cc888221797f1957c4ca95763cf281a3cd9d0c2161b882899cfcdfa13c673b3a28ec19cdcd9a3b06733562885a57a672f3628daa3e8672b0868ad992dcf524038d8a92d672703181519c8cd8a36a8f9d9c7ce021929b359c6c81e1d74dff37f809a6b167079c3a7059c5c37693967131968ecd9bbcf569bb670f3638daa3b0649706381fd08dc236925670b38084f19c1cdf23e767032748b0d56ad5aa61a66ff14780519bed97a04194d99bdc4260838b0d9bcc21a9334a432708a419bbce023e866eb2c28b0e2708b998f5e29a322a3d59b9c4a21f866e3085842d9b7c59e22d66db1bd86fe52546eb1b786ea56565c33bda5c19b5c01a00782419b4ca26086842690a8ad9928ccb292866cf7d1a5a27fb66cb64a8f7268066c713285959afc5c236284f578fc96a2ec8c55079c1da0798051637e20637898dd779de3e2f49de59abc4ae12988359a5cc362ed875a20d4eab809a0362f49ee52f5ca2237a9ac529bcba23439259049cbd627a41230488002049497b2cf8eaa25e8a6d9a4c7f21f88f561d766834e0938601466332dca40595bcd0e95b62f30fda2f18dbcd168db65370dea53561acc8261a661f318a38971bce8a71b604b176a0495a6c772614480f34096991e8c7a220365a3174a5a1927c3829414bab342a49d0bccbaa0bc50772ea9075435c96243550d325890d128bc96228b646b350a46922bcdfe22b6617386a205983cd1e9874c530388c510f5c0ca0f542070638205966c08a9836597326a34d12fc49212f52b301c92b191bcc5e340a46d2f8cc862f865631f7a59593cce2a3c34af78458e2a2bd8f0d91ec7f21f88f563e7575f041975d91acbb225a8caa3f18c5590bd39e3ac94158dfc966) (ReplayFast.packedGroup 6 0x767c07a7676a07422811d8b7c2ee8b76a031739aada7fc15600b81f5a7ec7f61d769f715fa2cd6b4c2ee6b4429f061829da7ccbd201c95124ac6103022a101514cdaa3eb544351481be0709441514d45206d954da7bca662f49631a7ae9ea54581c251d69eb06d81be5c8681b1738201964c7d6964653b08683ee06d86e60a2a32342f90c28c8910aa06632f8cb89458f7cc962dba53a9294cc74ca9122941a6e23bc8c16331901949bd26e448a3dd97ac0a697a69e73448326232984d10ccb5a944821642f90c654292468398431a78cfce32a90a34288ff1a77c9ba2ca8ae1a76cce692169d74639279a74dc7271a87fa7014bdb0c98bd9a73cc8e8d369cb344a869651c35a8f34cc33309945997c32631aa65d9e9cd1a321a7a5a71cf968a7680700b81f9932cd1e2d98ab5838cd120c9841133ccca28d34bef34581ba838413f04f83e52c8cf962fb4a4703ba1e50d2c3ee06e8b2293242fb0caa58d07ace9229141df3288fc68d38f923e2a5fe9ec40ab07a8cf23368b7e84da83202a82faa3c81dea01834907accf23368b7e26481ea2ad69c328ca0da2708ab60a58a2197eca9697e69bf2bc8f11996ce0299669bb004800a1fe874235c851584ce1ae860a13235b92c530fcc3e3098c4e30ca57a1648a0239769b73788ec1a6ccd222638ab1a6bcfce32a8ff2379a8cda39c6d2a3969ab1b58ef61ae69a740f9a0da68c18a07e699f1b898d1a66e16a0745ccb3509cc9852c38e852699717d9f2d87bcd8687b69939c8a1f995ad52695a951d9b2e6ca6836827376a82593ccc5683fa4f1a63c3920e289198b2c3868b2698b3f3a221a61cc7e0c983be43e924a8d852574469255a60e8f69849029a5fce1e95e89fa26b8c8e39861eb3978e5a3f3a1e9968e97e969a5a27f8697f7cf9f821779f31a5ecc6a0dd83ee0cca4629638796528697715785527c9678f3868e7e70c5ebf7f185427df52f77af92f69e35f4f1ea9f4d1dfc77e7dd47871e187721e79f511e1df621e1a045a5cc58a896696f1628e5d490cb4225d9241a5ac9ba2caa40f086a40da59cde6713684f300a84e4416347344a345a58cafe0935af71129af5966c646966695f20fa315a56c15a0f969570da83e59b7c3f2235a6dda54c67a1f48675a53c0e614b43c30de885e0f0694b41c917944bc83a44ba0b1a1ccc3a30783e507ccd1a867a3e5078c1e207c8051755c8caa1c5b6b75592c5357cd5e35d9b6a1315b772ec8bb63388ce66dd4f833758f81a51cdea26b52a729689e2260507f86092a53e0cbd2767907e3e0680f45c913e46ba80d818ce7216d4e673998f797d7c3ee2055efb63d98f241198d172fdcbe13047b31bc98251dec63a6ab47771de87b281887aa1dd9ef91dee9461de9f8a1e29f511dec77a1eb9f5da51deba7b0877e7b360631ec9ef21e19f151ecc7b21e98782818694300b801e054663f2329871986e61a98f861e17c9df1a4fc2ee0ce69273d2874195ccdda1ec8076130423305f916e08c90ba45e63d300b852d8b7c7faa495f5715084c176ce5fa7d58a21329c84e95c4a3b2e1a3d10d1cc7e8b740ab0518ca6348898e84d8b7e02a8a220d19db20778a39a4ec65e6cf43370bb833507fc04600a81fda4dc2fa0ff693340f983da4bcd1668e692b06685c9919cc72342a4662ea662b98a8289a49e1ae419948235c87419cfe73e19e84e5a48c08aa47cdee13c691b40f9941a45c19a16e69132ee8bae0da683b3d587519dbc3f6a0e665b1f7a76d914c0b2016825e0465e8f9969e8d839cc0230489f12fbcc922fb607731a8d12914a0e6a1a60533a685c17dddf767d7a0621e3a0517dddf767e2876a81d5f771d987767dd690f20f84fe1cc9fb1a42cb5e20368e713f86b9274cb022c289d20904fa33eb9cde3e866bf1ee8632a39875a00fa6bda41c06a10281c5a40c16e07368ff0338572057665ba3fa65a17e85fe794665ba3f9e36184a659a3fc616186860278a5e8fa3f9e8e77d861e9965e8f1829e8da3fdf4678086067e068fb38ca4d1570c93257095d1a3dce9a16f64630c8984d8c8d26a542a4612b7ca262c8821e2b7a35e8c868f30be835da3bcbae2ed8fad5d7cb5a5d768eb3ee885a8c568433f785ca3a690294ccc43210b8c123058cc23318ae64cc9019931ca262c8821a34581ba0fb8426a10912244a925e432a4c5a39c02200786321708daa1d668e31d3875200c8d9e14d5eff09694ee2d699dd7afdefe7c187aa7af68df526883575fc3f275f68db0c9a58d949e5261fa66f70dc8c4e9bd68d70e48fce9ab674f20e894597fce4638ea2a9916d26a542a459970d12a97f92762fe8ae100dc036010824184bcf8e323a12d95bcb1e9705d97318a56d3a7ce9e9d3420b207820a76585c9371c072371665f344a65d36ec04a36e638b2c9a3897bdc4aa7bd65df2caa5dd83ccb2a83c524331892418f2cc6a8f25c0b2c79c09303cc0e40668d31f2a8cf3d58fad638c21a08598e1a10c21aa108add462c2161b484fe)))) (q (q (q (ReplayFast.packedGroup 6 0x1bfa53a3fda96a22d88b29ed828e3bd8ede1cd817606c80f67da6a5b11c83824dfa4c64d56a272e08d55a48cffa50f62bf0e6936a2c6903a50f5e3f00e804600a804e9a04b1b0e2a4690e6cdb636f8d9236b8da22c6839a70c54371cc9ef10e6c3a6a8d839a5088c9a98aa2bd0e6cd4a0dc837a78f8fc640e83994f4c96600a804e3238d22a96a2912c6c3a64e18b1aa8d937ea7994212c6c16654292b60dd941a50c8c762c694164df88caa798d0a88a94229188312a7193c52c6cb1aa89439b50d93d20e6a921a9eea5657b62bf4f3937e213a2bda95cf669656a37259802a0138be2a95a335a8cc3ee8a2a33da48cfce78f68d33238f962fc56a73e596a5957c8f695756a732496a578fcd3a3269e3d9e9c58ea48677b36d8d923eb9c4d98acfce351839a78f65db36da5cf36f8d9236b8da270c64ff0fba5da935644b98a8d4d903e5e6a4763eb1919f418f5c2ce08063073a1a295139c09e1f484e58b0ce02a3462670a9844a9de6193189a101774ce7281258a3244846a3c6589f234a2d60cca3315adc186973a5c55acd6b25ad89765af58971f5a709622c49638392dd621dd721539f2561fe3ea165586f864a19e054586300784f52fbc9722fb57630de873289956a70d58bf156bc356a7154a73e5a1b14e7c10631e8376912539b0c99d9548fd23e40b939e628523f529989e48f9dd211a9399529d89e5d89862621923e40e98765a983ee61b939a3268d1e833a60e355847a61f8b1252995ae62289ba3bba40d56bc37656b586f48fa2c24e658634e6986261b987611e94a561bd03a48f58635a9986e0dd83ee6189122935586306e8a4a442a36e8c1a0e222f83120c8939a62598623468f968f562c311d9dd340e987561bd23e40e987693f95ad616cc7e8b0539f404923e4e7aa3661d539f404923e627aa32529939a244976261b893261682164e7a0ce62196a608081ba77484764a5a7a6093539f2449762a8c94a6085986e61f8c7a93f95ae041a0ca0fb96a5109c376085939e1096a6330a902961bd86e404923e627586f4e6890e61b885e11d95ada91cb2a9126a3311e9399a8ae8f2007a935a76cd128c3663f327a60d61ce49e24e9c6148fd6a661c923e61d939a3269886347a60e3558b8298f88fe61d94a61bf988a1c8985a0879e8aa3ec44a09367ef6afa8f9789c4fe2129fa1049cc6225d8b1626e812561cd23e78998a24e6a59634594a69fba2266258f6661d939a61ca63e0fc95eea7667ef4e69876618aa2a245985a61b845e9fb6a2b61888da4e69762918a9db11c95ad9fbc83aa8a5e2748f8a4a09681ba61d86fe080a7ee24e872278967ef61d8a4a09682021bf81ba1c888fe78a654f7958f1e79465470c98106765a7ee988523f48fa4ff11d939993ac3ee085aa6190cc3ee57b523f90ca4ea62889324a58f963e18f8e4e6a3c63468bae11a8d3a93f923e527c026a19a3e548fd39a24c92963e58d3a11a8bae346a3c63e38f8693fa5462c4847a52995ae61f923e6168106080890e9368952921900a8aa9c0238997ba13a81621b49d6e74f88565276547013802a0d7a3e593fcfc69608a063e8890e0bd64eb4e689324a5a3c62c4846a11e8c9a833a60e56b94a661f923f041988a31fa36248fa8965d864334e6a59662862538f1a33637a8a06397622b0fb8baa88a8429808ca1a2e651ef3ef8ffa8dc91ee4065fbf85688357eac5825265f6ba5285b17d0c7d613a5f2b7caa0227ef853e7da5f2b7ea9f421529f297eac5421559fa94e6d39a9515d778a183bd4c6c37a4c65d6f7629d7614f9d6d83ac84283a5f5b7d687e5626c08690c539f685975d1edcf7221187b54e6d89a894aa4693aa54e93f98724e6939e2cb8b52622987e32881de394985a8d398625ee890ea76986d953d87294592b6542a45e243986d894ea3261d890ea8c987693a9896a9e989661baa7e5a998629538fc6887aa3261d846e253895261694a661ca83a1b8a251a9fd87262695ae5a98d0a625a45e448910a8c29862a9ee2269536a7734283ee922a0b1a9cc84ea9bc37a8afe2bea9ae2868b66a679e58b1e304a4cda98c6e206ea7b5a97c1421226a5b2faaa573e5835da94c03a01383a278f6a4f2159fa18d7c10626e821e2ca828e8d78ae1a92e32e0d16a47a8c9875a90e97675e69dba0e9fb31fd84fe20f87327e79fb1a36c4264ad8c02353676f2df8abd96bdfa67a2869e7f85f9f3508c22a76a7557e5df967e988967e7649f0fb8c6aa3643cb0de83c98c5e31696ba49d474d1d288ca76da8fe2329175f5f3ef9f5d94ac04601383fe94a524334392418e1c1028e164c39308945a8ec3f68325c633449c61a8dd042627434b3458349a61c106a616a334129899a8bc3ee96362f72ffa2f5a8ad86256b987661b86de5a983222368946483921247a910a8cca2d661c6a273418d4da88cefa2b76a1f1dca925274c9d20936a1b2a5a3cda85c3b2017811d045c3a60456a13126817e02c9051a83cc928a46a0b1739b3d) (ReplayFast.packedGroup 6 0x6c2da9a2789c56a7281aa01f84b22eb9c4a1849b0a0b880de5479b4225da9016c2c66e6c2575b7158bae07181d605b817a299975a6d0aa5b0ad951da89c67e48f60a345190968289af2a898baea968a126a66a5b01b85422eb8bba02da9caa2081126e283a60d869cb097a9c9a89c54202380a26a69b8a02d83b2a20a682a72c2766d080de70e60a345190961508bae0268a12a519a9a276806202d811e82883a6a60e8e26e25f57026aa19015c0561508bae3778dd27149c5a26c9af299c85ce3b3a62a2a49c5e3ca9c55015df56015806201d9a9aa489b89a5eca12714692f1d8876aa2c9c41a0bc0822ec8bba061a82da48cbae2eea8ff0f783614eccc3630e84ae129a6e69ab9c426ff87fa4ec45e318585e271668e32eb8bbaa1168db6e783b26ac689b6a583b26e168936e383b26a7688315180621e683b26a19f55780c5d67945df377c9e0278485f278a5e0318785f67f85df378d9fee17ba02d174c5d217f860e1769f35174ddf278085d27875df3177860277c687f17f860e6fb66d363b8c065ea5d0b2999d0993acdf2a3b62eb3618d8a3c2615b2989d0d830c03a01182417ddcc628ba5af740e9a69447d11ea1d52f7041aa393d7d8f6301cb4e93a47a34bd9ece1e89ec21e79f151e1d9e225d9a011dfc77e1e19f752becc0665240df25482b2112891a249848a0378c1ea1f40df11282b26bd89529b5914e1c985928568afa122a0c22468d3e11fa98e3278836315a3920bf80de1ef8f5e10e836a3468cf9301d04264a4afb1128952249891a6bd8cee2bea6d11dfc77e30161cf3c2a21687368373798fa97b3d2f61e8878e1e59ecd856c9520ac844a11f848a327872616285921c8914e6bd891a249a98e8e48fde20da15a965a836a1fccce339a6d2a1ae2fa35568373f78d3e732a3a695e80de9e78242061819a19f6833246a6d224945af1a885ad830e0c2246680b347a6616d1ce761a89b459f6ce761a881766d1db4685c85b19efc05a09e81199e2c57a6c8677f7959f86186a08d9c5c81ea38669b0bf836178bc6fe1b794b1779dde678b58e76398216a1f428b1bb8289092c1860a88af203682493e0c07a3e042331a982319a5cd12a5e638b26ea3897f7c07e7f76683016a6998bdc5d68bd43c332083c1049cd0e0494bdb31a8bd907ccc8607c666b3f7a9814a9cdce4a965232eea521262cdde2625eb71779eb541bc63a41b5ad31e29ad198ace7e8a565fb0a8a5f90a5c2969df661b31aa9c9767cdd67676577022a8fd954cd0aa4b64e725ba4e5850e1420e65d2f1929d2d6d6c6666d641a3068a7d984bcd2284b637f8df839994ec95e954638b318a389948cc3a9a5575b3439759939e89a0e664df348a831931cd1a9ef5abf027835d262c07e26251e795d85360389abd051cd0a05148df237a809372cdca3f991e5922de8e916c68248f60a30ec811d80fce7242bd23642b5fdf377a4de12f5faf374a0a17adc68a05f9149268cd222685453362945179ecdd299a5e3b78e9fde1a69e7978ec6961a49eb5771c60e77186961a49ddd771de0e1a69dc5781de0678e86aa7735e937eba03e1aa9e918c3c4ca39762f71a38e7622585ad8afc4ca61f4cb323487320fd8382210a462a8b8cb28bd627f63c9fb260e432f34481b20cb8411849c4ca849620b0e0925244999250a2c1b60a24beb8a487de2fa4bf3259802a013835e9e28bf17dccc6a344912283daa56a1a5c1f0fb842d4cdcfbe4cd99250e6c39a4f8594f0c4a8815d7c21e5d7543f0c98ca5506e5da259896e36b8d922e0a27e347a20a2ad540f0dd83ee9484b3334283ee2cc821a970a45aa36528f0e09c750e6c39a4a394394cacd0a8c3528f7dc941a70784764df89664ca8be28f183124da846a11e8b1232093864d58376931928e505a0ce503532b40b936a50f942232089120c9938611e9356895932a3f9994d882c1ee3b15f730e6940a41094397dacbe2958a3357d3c3f6a0d5e3f0418e524f9535f087a8914d0cf962f9495b0868ffa2cd89594cac3f69c553234c88c164064c0f48f9f729864c077dd8c067d38785301df761e58785051e48a935414305081463974a6f29b94310e6c39a9764a6f342937d0e6c39a5028476a8d9422301802a013804600ea682506839a5028c0e4df8c9a244a92298a8a2634b83f229b932a50f93ce3bb8fbe4064c0f0e6940a505846a7da4c070e6941a303940a4da847a34e8c061089341301c04601384220ff83f62eca9228828cfe30193554d0cc9a34e9e3d301c3763014c0f0fd84220e6941a4d0821a5059f6a4d783762cda4e644a9276432a0ce3035f6b3478c9a34e8bb201380460ffa20a78fcfc6243aa514d0d4163268d1e4d0aa264d3534311e9355303d3e626e81062b88f2e0a3495b44c933a44a92763bb8c0e2b8439b0e6936a256a5da34e9cd64f3495b506839a8af9e3e976936aa9683823268d3a0fd895a4d0937e50588ca6498472347a0ce886912244a935694a940e2c4a2ee432821a)) (q (ReplayFast.packedGroup 6 0xbb9b8901dc57a002dc3a155833e0159bfe2eb800a02480cea2080820af9b8a01d824a17386020809c5a29289b27148dde130914648d8172260424b0af80566ff808203385562eb824a1608a125ee815a714866a2869fde7168a5a715424b0159bfe03380820af8173276858205640930029c3a155833e6a680920188bae173860271689b20eb9c527158dde27884c2451923642589821958a4a6d0829a08040936a68062155833e0159bfe1298bb22ee84b6451923642581721959b42036818601480926e2824a0ec879d092cbb22ee84a6036818601480926e28e260eb9c5a374a5fa0929c526dd89863798bd2719465702c826a04641736a680620cf855612d914642580566ff8bae27681726e2a8e202483a6a519c522789c560eb9c5a3c99c5e0929bce6d041736a680620cf855612d914642580566ff83aa30e8c1e0c483b20f987ce71489e2715817209a9b420929c5e0eb8f2671643af19a8aa28f541732789c560b3944623d944a513400b70e85560ea833e0159bfe2eb9af201b85fe12d9136451906629a90961959a9a09d867627681727148deaa5189a60288a4a6e281ce0ec800a04441730159bfe389806e0cf84b6451909648d8a6a450905e439913641983aa37781720ec8112002800e07389760ce417327889da22f9a6e2e79b8a5d687da1ef9c667108f4a05c8f7a4ac8fe29e79c5905cc9de2798bc625d81ce002801205c8112a4984160eb87fe495467709da452048811a6d083b20039b8a1f687be7199c42a4987f687746573899c3a6bc85fe12c8bae1608a125ee9c5219d8de239789da2869fde2979c550eac33e0159bfe1959b8a1c59a9a0ea890670e85562524ddb19d923d252cbae16097de0c9966d0eac7166a686566e280760cf80566ff8bb62eb890670e85561608a126a497de71487f63778bd21309c664508de647883aa3ea49071c59a9a15ec0566ff857a52647171959b8a0cf80566ff84a62ed8bb22eb8c3a30780ee15783b20f995765738716719a5722f491467149096389857e37a9c3a1f38dc22419af209d85fe048959a2768eba874490770e84b2716860219d95991f3cbae026a946a8689da1e7dc560a081211c5c33e307865630e80ee0f99b8a0ec855e55d80760159bfe93a9c5aa18914648d90961c59af21e79b4202c811209a857e70e479f71684a63398ce22ec8bba0368186014809a71492a6715824a3a88bb62ec8bae700a8351c5c33e157a4ea716a86245190961959b8a0ec80566ff84b206a861a9a0923e1c59b41195c33e2eb8bba0ed9af201b836a0d9808602883a66a69c521578dde1309146425a6826d0879e93a8656719479f714833e6bc80566ff84b23388cce7168ac21868a6661787174538675195c33e2eb83660e98bba0da80866a6855e0289c5237783b66bc806e13091424788716451909629a8656241471724c8fe622446579a09b422eb85ce1959c3a09d8112048800a27881ce7158976a96433f1d8879e0cf9c650edc092a44433f379a8ed015c4fa0158762948a92d015c5422eb805645190960cf8dde3748dda7149c5a71989b22849af26a6806e02da9ca046811227683b222b9b890cfc33e1fe9c422ed87f62ee875d0cfc33e6bc80568289c5201f91464259136419a1ae15084fa12c83b671287166a680b6520850a3839c5e1f39b421a49c3a25286521c8825a0b48e151f3da9a71492fe4ec87ce70e53b31af85964ec844a8be53b36a69c5230c8c1e7158a22278828252252ff09682a2385c11a2789c551c5c71670e8e16143850a35c800e02f87426d09c4212ba82d385c6926d08e1311282951c5c94a19482c216487151f3c94a19487210edc8be0cf9af20159142478913686b854224e88860e9a8e26e293b20ec9a9a0afa82e6d080be142869270e895216487250cfc0568289c5201f914645091e24399136419a1ae15084924bf833e1f39c660ed87f624e8fe622243b74bf84921508056451913686b906645090e68289c5201f833e22f84b21f38bba2ed83b671087561fc80862eba8fd1f3c4b2150805644da1ae41991468289c5201f92fe1249142439833e0ed9c422ed8bbaa7e84b2150805644da1ae41991468289c5201f92fe124914243991e20cf86120ed9c4206a8bae1f39b8a1028e1224e88be12c888a2218fe20e9a88e4a54e1322f8bb6333969619f8df23e847cf2eb8bba02187ce0da43b713e8bae2ee8c3630e872e1fe88360ed9b0a6e2488f021a9110edc8be2ee8312102a6925b2433f0cf9c490eacfe2223433f03b895e48d9a6e2ed8b9e2ee894ea209b8aa6eaa821d79c661fd91022f4aa7e06e8a5e0d0833e0ea83b600385163858e12306924a27c9d9da6ec4fa30d8c3a20d9c42a6e82ee41c80be86d9b41aa0cbb62ee87c21d66a7f2eb91022f48a5e54782da71568832eb8bba6c2c086a3f52ff015a0a2714807e451909629a9142417854213e8bae6a680b6a72a882044811a6e283a66c283661f687be7199c423d292fd) (ReplayFast.packedGroup 6 0x1f39b8a71082ee71189320eb87622419bfe1fe888647591da86b906643787420cd8d720008515241c70200285766f047cf1c0800a6f083ae1329b8a7129c42711923e23587ce1fe85766ff47cf0029bc20eb84ca14e9c461d89c4a0cf9c3a4aa9066475a1060ec9aae6a647036e29c460cf9c3a30e8c1e19d9faa6a683e6158a69d19ddc42711833e70e8c3630e9bfe20d854a9a243ab0ea833e70e9c4619d854a7ea9bfd19dc3aa2eb8a127149c4619d9af20eb9c4a0029bc230d8c3a1f39b8a10296862f49c661f2870271047cf0029bc20ea808aa4847037ea9bfe20da11d19dc3aa002858e6f043ab0cf9c3a7129af218183ae0029bc20ea84c3132923d0eadaf26a6805a0cf9c3a09d83aa24c9c4a18183ae0029bc2130867a71189061f787c67199c420cf9c3a158800a6f084e21d884a21f38fe201d9c5e19d9bfe389800a6f084a201d9c5e0cf9c3a15887ce3f88f4a2ed8bb22eb8dc239a8eba397a4762769c522578dd61c0908a475811a222894b02b87f61494703127906614c8d8204690964688eea1c049076a6833e70e9c461589c4a6bc86060eb800a6f08c3a3079b8a0f9840a223c3b254d46770cf9c3a19da1ae092467702d833e70e85621d8800a6f0908a475811222283b21fe86766e247cf0cf9c3a985a1527179bfe092869646947bf092869615391a5130c33e70e97ba1589c450eac33e70e9c4a6bc86060eb800a6f083aa137987624d9c450eacbae2ee83aa0d884c11e7c54a1fe97e91c5c2a69c944c30ea833e70e9c4a6bc86060eb800a6f084a233a8ce22ec8bba6e2840a711893661d954a13283b259e9a9a1529bfe033805205482a606943ab7129af21c59b8a102833e70e86060eb800a6f084a2711893661d867a132967a1529bfe38983aa13047176bc83de0029bc20eb833e70e9c4a1819c4624d98761329a9a1589819178cbae2ee8c3a307a9550ebcbb62ee875a0eb87167119af27109c4a0cf800a6f08c3630e876620d85e26a6808a15ca73d1c5c00a6f08c3630e809620d8576a4743af2ed8bba1d69c4271283ae2ed8bba1d69c421c59af2711800a6f08096a47800a6f085766ff87fa64247172ed8bba1d69c42712833e0029bc206a87166a6808a9cf85726ff9c461fe8766712888e6e2840a5b247172ed8bba1d69c4271283ae178c0ee712800a6f08c3a3079c4615e9b8a0f9840a0ec953d15ecbae2eea85d0ebc766711433f0029bc2162800a6f0857a1939c5a1929af20eb9a9a3388cce0cfa9ca52582e27158abe29898250cfc00a6f0833e71183ae6a68c3630785526ff8e2637b92050cfdc460eb9a9a0029bc215e864a6bc805a1919c4a1738c3a307a65a6e283e61e4840a0ec953e54d87ca1549c426ff833645390e66d090aa097833d15ec3ae6a6800a6f08c3a30785e29589b8a1c59f429c79c4a6bc840a71183e60ec857a54c4717002858a6f045e30029bc271985e2162865119dc7c671046530029bc2027a15d178dc460eb9b8a0029bc230e8c1e0f9858a0eb9a9a0ec800a6f08bae8559c522f4958a15ec5526ea9bfd0ebc0de0029bc26ab800a6f0858615ea65a7199c4602284a233a8ce22ec8bae2ee8cce192864619381a671280521e580ce0eb9bfe7169af2711800a6f08ce230d8c3a3339c522b08a6664c87c620d9c421fe997d15edb42711800a6f0808a16184a233a8ce22ec8bae2ee8c3630e9b8a12485ce19286461939af20699c4a716816e01a840a01480ae0339bfe125857a9c287ca20d9c421fe82ee4dc906242981d22848a66714457b2eb9c665ca8bd2a5e44930029aae6f043af91da1862828abd0cfc16ea41424b1a5a85101dce1a0ea40572f48a66620400b71184b20159bfe129833e0029c4a01d9c3a24d85fa1558e26092914244e91e246584921c0857a6d0869a71783ae0eacbb62ec83a915ece267129c3a24d8bae877a1c61fd85822219a9a0e983b26e2a8e219b9295124dc3a12e9b420369c4a24d8491130cf2e71744bb096826209a82726bc9a9a715808203385824804493389852e14d85821fd9a9a22182760e983b2a609af1092c07670e85560029c4a17e833e12d84ba0928dd271643af19c923d092cbae01f806e71489b26bc409319b923d01dc0566ff84a62ed8bb201d9c5e38b83aa09289320159bfe01d9c5e9e29a9a15780620029c4a0cf84b217884b645091e2a89857e0249ad9092c00a712893a09243ab39fa341092c0566ff8076717a78a6a6855e15f981905cce7e3c340931fd88860e983b2a6040773b680566ff8ce230c80764538b0d01dc07602480566ff949a3b68ce630d902a6a6855e60c8ef65f44093015857e6ff4077254800a71280566ff893a01d8e2615f97466a6855e5f08efa60240773b68ce230c80de2c3400b002807619482ca255872101dc0766a6855e6bc806e00283aa0cf80566ff8bae389857e4539b4202c816e024a6820e983b26e2a63614b4093124908a423913a130a8263599c6641487c21f69c42))) (q (q (ReplayFast.packedGroup 4 0x7108f4a12787621288bb62ec8fe27008f7615d807639a92fa6ff9c5e3838d811f3dc4a0cf9c3a716860a48f4653194800112ec00a6f083ae00087c67109c4630d8c3a15da3a26ff84931fe9965033c7fa619400300083aa0eb9c4a0cf9c3a0029bc21249c5a1829c4624d9876132833e70e800a6f084a22ec8bba606854a1589bfe6a680cea0b81e66d084ba5404703292a475124c3aa0029bc26d680020eb9c4a0cf9c3a30d8c3a711893612487ca710870215c9bfe20d87fa65d47036e28002712833e70e9c4624d8c3a3079a9a0f983b25894493712833e70e9c4624d83aa2eb89b2714800a6f086660009b8a30e8c1e71987022f4961a12483e5000db8a0029bc20ea83ae2eb8c3a30780021f29c661c087ce7148bd2241866612483e658f49076e2800a6f083ae00087ca71987021f39c522f49c4a0cf9c3a2eb9c5a182963e48f846e132951e1be98351f3c00a6f083aa0cf9c3a2eba47626c8a967168f3e71547037118bae0ec9a9aa5e83aa0ec9a9a0af83a6719800a6f080960eb9c4a0cf9c3a2eb8bd21c09c5a182923e132815260d80ce1529bfd1c0c00a6f083aa0ec9a9a145c6666ab40036e287020009c460029bc20ec858e6a640031c0853a) (ReplayFast.packedGroup 2 0xeb87620ea80021f787c67199c427118f4a24d84ba19984ca1389c5a19d86526a685623899b7630887f637246530ea800a6f08002025a92112ec00a6f083ae00087de7199c463f987ce19484ba712923e23597351f3c6520029bc20eb80021f79c660ea8bae1f389b27148dd625787c6)) (ReplayFast.packedGroup 0 0x30cf9c3a0029bc21289c4a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,28369310762),(2,28364526629),(5,7316170302288301060),(13,21918982287),(21,1003026364864498020395533),(29,32140273314),(36,6626779440683052),(42,3844293517493483153),(51,3284676234118453287),(55,90767),(69,4761189365385006084),(72,9293627408785417),(73,7982888557129),(75,17133872687239),(79,7611458537465989),(80,15836121473673),(81,3418942152129046),(88,13766483845257),(89,38401752601),(92,32140283086),(104,27702433451),(119,4602446780528421538),(120,3699789372880132742),(121,3500891359399975558),(122,16451657373322),(124,7931148401453193),(127,14044990873741),(128,27425579149),(129,27425327757),(130,47011495),(140,2002345645007969798),(141,3735817411837107844),(142,14321487258247),(146,20218437193225),(147,27690344591),(148,33346392261),(161,14315832778760),(162,9575652813709838),(164,9579574526485004),(165,21243959945),(167,12186470390404),(188,14816060118673427),(189,6415946472304277),(190,1588261595874341913),(194,31588443803),(195,12252775786643),(203,9998206727889413),(205,4973807084423358980),(207,28366427178),(209,9856648229432337),(210,2784864855931409),(217,28501422229),(219,1206513730503195508882966),(229,6838365632402564),(230,105667),(237,28367202957),(238,19248976242696),(240,19257708261908),(242,9857678891561489),(243,31854777994),(245,12528190827145),(259,19524392069132),(263,32125832847),(265,2571693145469457),(266,38394410006),(267,38394409998),(268,5022838170120),(270,20841569926),(292,12514744362535),(301,10277415978813956),(303,20075359784997),(304,24337795628),(305,10280715588487684),(313,13011110677141),(314,16860476166309),(315,15691170269828),(316,15692244011652),(317,15692245060228),(322,10347922430381574),(323,10351222040580135),(324,10351220965264902),(325,31852927625),(326,10351222040579590),(329,24471752326),(330,30917873831),(331,30914203270),(332,2826501077400720270855),(333,30917873286),(350,28367211157),(362,10488934797694474),(363,5372203513188210215),(364,10492233332577802),(365,10492234943190538),(366,45176458),(367,61429931),(368,31452124810),(369,137993),(370,61429386),(372,8315216172442157),(376,14524008960132),(405,4758337853920645636),(429,1983275921363973134),(442,11840168157720),(448,28505885261),(453,11565310743172),(462,10770410850248210),(463,10774259678341171),(464,10774259140945426),(465,10774259677816338),(466,17212682104501),(467,24474904210),(468,32528492723),(469,16654588274322),(470,32527967890),(471,32528492178),(477,8597929985124405),(478,31854512777),(479,16792832002101),(481,7472856568203840),(487,1774171966985063916071),(488,16792828323893),(492,7189166995825169),(493,4263158111562269),(495,2001853407536357385),(514,21310568424486),(515,7984500744212),(517,2127673134846066202),(543,3283976877079294518),(547,856272929982598505048585),(550,157483),(554,21585984250922),(555,32935873173),(567,5119330611738457105),(572,58550957),(591,8847524773337740),(594,22592384519),(598,10106652781723153),(606,11688164568896585),(608,11406618723912196),(609,11406619797654020),(610,22276404709925),(613,3970782161124006538),(615,16798347274957),(616,14872049166469),(618,2106899606564699736713),(619,15696547383940),(620,31865277069),(625,4439684908055106198),(628,4294759097229713034),(629,15833181032070),(634,11546532117254724),(638,8670639496202902),(643,22860613667),(644,55675529),(651,13834752984389130),(654,30256763537),(655,4241138670512977038),(656,27835835019),(657,17131724417033),(660,3848347209169083053069),(661,32140282028),(666,207629),(667,58820189),(668,5984022775290934796),(669,11688643994617868),(671,12942929381004),(674,4511953607518947994),(686,16245767637132),(689,23801450149),(693,11759150178276422),(694,11757088458443790),(695,1984368699292531217),(696,11759150178274318),(697,11759150042745870),(701,4439967208874284694),(702,33336420404),(704,16383207118022),(705,14321487285390),(706,16383207117966),(707,16383071587470),(710,17556937981593),(712,17140733536921),(716,3876957330356753),(746,9999035523676692),(757,1996074744839839223940),(758,11969020128410137),(759,11970670340647444),(760,30254925972),(761,32805067465),(762,7755433906367141),(763,11694759893809681),(764,8740596324591768),(765,8600133716494996),(769,5297716083217),(771,8316454204688524),(774,7642263195390348310),(776,32125833383),(779,65398935),(783,30653899401),(784,162573),(788,34291142295),(809,9857680237408788),(812,1064788298824954388),(813,1206513731101948720733727),(814,11759150581194310),(816,548792224456107522533388),(817,28604360310289),(818,295536007888346133676176406),(828,34290919625),(851,24202299093072),(853,30256771280),(854,938299795181423119),(855,987947476154968187908),(858,221977),(864,7011619336587609122),(878,4475326264253695640),(881,574137977293266399830223373),(886,8315629300946988),(895,16864779537037),(900,37558921),(908,8142874722520726),(909,32123213453),(915,8530725431759522),(920,65114280),(921,7336090373515683892),(923,17482446331456),(929,8354875116201114),(935,104107),(938,2254040225876890908720),(941,27682201134),(946,8354803970560677),(947,62232748),(949,10396005897350),(964,66707150),(965,62740106),(966,66699310),(983,8733980958145041),(984,11839786261130),(992,4230174511228949),(1000,4422057950488651924),(1001,33350330548),(1004,11757088458169870),(1030,26267917806702),(1034,34291182830),(1036,34123072028),(1044,7009925527627107332),(1045,15240887951174664),(1046,7081983121665035268),(1048,7154040715702963204),(1049,199475),(1050,7172055114212445188),(1051,62215845),(1052,7298155903778819076),(1053,14675322630318099),(1054,32936921749),(1055,13694218962229291),(1056,15693453019797),(1057,33348765864),(1060,203529),(1061,207625),(1064,8777844568199336),(1067,11442425605167148),(1069,199439),(1070,207631),(1074,217873),(1075,221969),(1076,14327334193632778),(1077,13940306100655626),(1080,203541),(1081,204565),(1085,9892103855810577),(1087,219929),(1088,22280833894933),(1090,213789),(1093,219933),(1094,221981),(1095,24265906470417),(1099,1173050752139017754),(1100,221983),(1102,201509),(1103,203557),(1106,10492439491008010),(1107,46485135),(1109,203559),(1112,215849),(1113,217897),(1114,6991841794932625424),(1115,20493313791503),(1122,5174006439041318417),(1123,221999),(1126,2994456709839385),(1130,201523),(1131,203571),(1132,204595),(1137,211767),(1138,4472477100292633),(1139,215863),(1140,21379690544654),(1143,203577),(1144,204601),(1145,8671190059674791),(1146,211771),(1147,4475982331013661),(1151,4241209726855632538),(1153,8672154016133288),(1154,7444245549811274778),(1160,222017),(1161,19593790779440),(1163,203589),(1165,207685),(1166,208709),(1167,88108),(1168,4087238671737352),(1169,215881),(1170,217929),(1172,7588219999861902358),(1174,7516303143849202714),(1175,213837),(1176,217933),(1177,219981),(1178,211791),(1179,28598060465678),(1181,217935),(1184,38401752598),(1185,215893),(1187,3418735999991322),(1189,14591654395948),(1190,7083676930625537058),(1191,10281334063778325),(1192,276136600307031751799606276),(1194,10770410850248213),(1195,6767926818665001),(1196,22279762250253),(1200,31998188233),(1201,10492233063878159),(1203,62216363),(1204,46487181),(1205,7155734524663464994),(1206,24472539303),(1207,7335878509758284834),(1210,44125830),(1211,208749),(1212,24202299085329),(1213,812973870064823706126),(1216,203637),(1217,32137908392),(1218,4829585862192536068),(1219,5552520602782034452),(1220,64841355),(1221,3419217037377049),(1222,10915890115400217),(1223,1588262417285523468),(1224,28398221581335),(1225,591396732940963293709),(1226,5119507910001701913),(1228,10071472575626766),(1229,4476813809827357),(1232,17139791925941),(1239,4902736579503858184),(1253,162603),(1254,11968538019641881),(1255,2182562408059122193),(1268,17139791922840),(1274,3826243522003241536),(1283,10068165572442649),(1286,53839505),(1293,1737205717281556687380),(1295,5047133657292880409),(1296,7188076605747213),(1298,10464704881176),(1300,32945055924),(1315,66699329),(1318,44125833),(1319,4060747981552436888),(1320,2092772300120930838),(1321,17141404625556),(1339,7050087910122048),(1345,14183645126737),(1346,211743),(1348,2999707120820720249348),(1374,6415121025106489),(1386,1117092803933618056209),(1387,17139791915673),(1392,8738255421866553),(1396,4474338760936452153),(1399,3465180459479367737),(1403,4087236378506265),(1407,3826240551092778008),(1408,1163393298678892761524872),(1428,12528158519831),(1446,10774465837557287),(1449,17139789556377),(1452,7473132517743644),(1453,14183630446221),(1487,24471752329),(1489,30914203273),(1490,29976774697),(1492,7297980669517371914),(1495,9575587857052177),(1496,10915272179083801),(1498,29985414793),(1521,44125839),(1522,34150121536),(1526,6767791511463976),(1546,58556480),(1554,4493514299661892121),(1555,3241089569141268),(1556,5516526508829599271),(1558,9856644067895313),(1560,15692245060235),(1562,9859944751049745),(1563,305071053644831502460243746953),(1564,5849887816217),(1567,6415673073930374),(1569,1736990112672209195556),(1570,7335878853892539431),(1571,13975077886396932),(1573,16861683075716),(1574,7049264363806857),(1575,5666519342739384861),(1576,50675246),(1591,17074293397672),(1592,8739896604500495),(1593,27686616591),(1594,122591),(1600,38394409486),(1601,10915478337514006),(1609,38400704029),(1615,17488091899956),(1617,7508661057710741),(1619,14863981619721),(1632,4294759100450380854),(1652,7191381596742208),(1653,7261750340919872),(1669,147217),(1697,5279627789579062276),(1700,47795849),(1704,15691170269833),(1707,45173385),(1711,12391691659922),(1712,34155126502),(1713,16315023723140),(1714,153353),(1716,21043878585877),(1718,47796391),(1722,114353),(1725,34156376129),(1727,20218434833935),(1736,32122162825),(1739,10523706583435789),(1741,15691170269837),(1743,23129574029),(1745,2001149307240846345),(1747,45176461),(1750,31853726349),(1752,31049471626),(1754,1913118077396995599),(1757,4295746193206367394),(1759,62215821),(1764,7258844643729935),(1770,23801712293),(1775,27690344069),(1777,66634298),(1782,19664385883674),(1786,32123213450),(1788,3500680253165605508),(1790,32123213455),(1792,8777570221380258),(1794,2996110820129305),(1797,17556546373836),(1799,38394411534),(1804,8530729333014690),(1807,8386823752571957),(1811,34290919577),(1816,5849216727577),(1819,16317171196587),(1821,3418735993697302),(1825,2272847611142675662896),(1828,34141684288),(1830,1750392832666121228),(1832,9998691797842452),(1839,1025597568283200200196),(1842,8986886527348377),(1845,17140997254809),(1847,17140733544596),(1852,4087236386372121),(1858,3808369918563359245),(1864,8319617449679524),(1867,46484109),(1873,16455422280375),(1877,13217241003549),(1883,3176386031698072072),(1885,10033596720490504),(1887,4087445900257821),(1889,2805059747909703048717),(1893,23376050819604),(1895,22280832846357),(1900,1996002546301737705101),(1902,12814615305017387),(1904,12389946041485),(1905,2198157940740216610349),(1908,10492439893397005),(1910,1921636923615767436297),(1913,2254039801739206746124),(1916,4258024827672092717),(1920,2180107440857894114828),(1921,2198338929291841003020),(1929,3176379217596145193),(1931,15412515340849),(1934,4295741783590068783),(1935,2300139211907817284105),(1950,10281332988987913),(1955,8316454739974189),(1956,2199420146695682416687),(1965,20493046666767),(1967,1921853942472090087977),(1969,7330603511881781),(1971,8597928101837365),(1979,6626916070092853),(1981,8636623757608107),(1982,33344815150),(1983,7895069034315793),(1984,16860746704530),(1991,15489719176334),(1994,7330466345558057),(2003,2784589848002070),(2005,54889101),(2006,2254616686976842422434),(2007,2289802721431404061),(2010,15490522110117),(2012,5179121528474974745),(2013,11970670339856969),(2021,1737206710017479958566),(2023,8989155071185063),(2026,85641),(2027,10281332988987908),(2028,617730032718533352433671721),(2031,8672216411090069),(2039,2678969353654309),(2044,2253895688062967504941),(2056,15421267845257),(2063,11442424793552939),(2066,10492233734966797),(2068,33733826186),(2072,10492441101620746),(2077,4263158105258521),(2087,14038809516682),(2089,4475501975794968216),(2090,8811378329066123),(2091,310059090965809306228620871834),(2092,38400704026),(2093,9575449339634190),(2094,33350339784),(2095,11056284544820253),(2096,26213949583),(2097,147225),(2098,1587239527471389704),(2099,59087561),(2100,15491585845278),(2101,15489718391438),(2102,27836912270),(2103,30253355662),(2104,9998206727893516),(2105,22550744935944),(2106,3416945937627673),(2107,174877),(2108,6026877271229082641),(2109,213845),(2110,13833189533832),(2111,8425243860378778),(2112,15691842407049),(2114,2347050046295766572186),(2115,603204246493442935081223322),(2116,32138435755),(2117,16935246204054),(2118,62773983),(2120,62215823),(2121,4475042860834837140),(2122,4475677003494018184),(2123,33480354509),(2124,13689750181400079),(2125,28642218644),(2126,26487380133),(2127,7188488948357770),(2128,66684558),(2129,53303467),(2130,4439367835569164935),(2131,1958458704430852222997),(2133,26486067365),(2134,4258835430657787917),(2136,13659041046763564),(2137,31869461163),(2138,166669),(2139,201515),(2140,153383),(2141,16317171194027),(2142,11839114384521),(2143,25785823772),(2144,199467),(2145,28506688165),(2146,27432946341),(2147,153357),(2148,15691842144905),(2149,31452124815),(2150,4277449768890374298),(2151,15147331818117),(2152,32130567823),(2153,26488164517),(2154,5390323470734230562),(2155,199463),(2156,32808217236),(2157,50424975),(2158,1750639125022396953),(2159,4848197706489269252),(2160,4221996031062120586),(2161,30914203279),(2162,66707178),(2163,4584082117095671948),(2164,28507738309),(2165,4476100595728869524),(2166,33348215463),(2167,47795855),(2168,17143962644659),(2169,17131724417160),(2170,2125490676725077332118),(2171,62246572),(2172,22969371630153),(2173,4511425704497862283),(2174,32945591468),(2175,31871060013),(2176,33350339752),(2177,33348242600),(2178,1090054355677905436189),(2179,11842739051140),(2180,31585291913),(2181,34154073259),(2182,30255718605),(2183,33484826837),(2184,33484810933),(2185,34290903733),(2186,3417011429583892),(2187,10104245042033684),(2188,219935),(2189,2310120247737570400922),(2190,4902736579635454472),(2191,66974951),(2192,2092772301059929108),(2193,174879),(2194,174873),(2195,2092913037880341012),(2196,16798481492648),(2197,4087232486191633),(2198,24204365989),(2199,38394411545),(2200,1749476389053805076),(2201,37557385),(2202,10106306498947613),(2203,5640831240906476548),(2204,4494221511301360290),(2205,31869997224),(2206,32140267688),(2207,617730107190416130280549941),(2208,14252498297486),(2209,146201),(2210,9893138809500692),(2211,9998692604721684),(2212,16797136956100),(2213,62248108),(2214,16797136956052),(2215,17143954774676),(2216,2198555448270330287631),(2217,34289608370),(2218,8989294401258658),(2219,8777913827689634),(2220,215833),(2221,1750392832129249814),(2222,15695473642133),(2223,3285001017965744262),(2224,32939009701),(2225,33484288183),(2226,1182643179314186465122948),(2227,30654156967),(2228,14252499091089),(2229,11056284545346077),(2230,9857472864203286),(2231,3588920376148969138697),(2232,10919471986273814),(2233,8989020060222626),(2234,66707173),(2235,213819),(2236,2202018058281445919),(2237,10492578945065515),(2238,16452047937679),(2239,2182844293613632026),(2240,8811239547181722),(2241,8353981491927194),(2242,9998691797842457),(2243,8108100512209573),(2244,217903),(2245,2127673134846066193),(2246,2180108357854895044646),(2247,11263473901919785),(2248,1289945344837040302727692),(2249,23380884744733),(2250,21314997874214),(2251,19318912872496),(2252,19532855917076),(2253,32808217284),(2254,11979542804607061),(2255,9857679023157780),(2256,8530936028824738),(2257,9998210895723034),(2258,11546532787819078),(2259,34290919640),(2260,24202295917081),(2261,8671259586045078),(2262,33484826777),(2263,1984368424414622225),(2264,11546532117254664),(2265,164637),(2266,4087235848452633),(2267,9997661133616145),(2268,11056628142729757),(2269,38394410009),(2270,7930873655671960),(2271,31734471363),(2272,16248049867460),(2273,435012128997090793891857),(2274,5851778945556),(2275,33484812405),(2276,14868009003144),(2277,30922592421),(2278,4402949244878872597),(2279,10106306634212378),(2280,4437993234376240277),(2281,8670227180917398),(2282,14389258301577),(2283,8318658069502604),(2284,22967089928777),(2285,32132126375),(2286,32527967883),(2287,24202299088921),(2288,26488166565),(2289,59091664),(2290,2092913033848825864),(2291,28105083524),(2292,30914203275),(2294,32125832838),(2295,32002907849),(2296,16383207119558),(2297,7931148401453188),(2298,16861685436581),(2299,174925),(2300,33484292791),(2301,19657938711054),(2302,33479309520),(2303,11757088458445326),(2304,9859949053882897),(2305,14321487286926),(2306,5911824443227778568),(2307,7755433902166181),(2308,3970500136136675973),(2309,12389946037892),(2310,7047339814490758),(2311,1089946058044389731336),(2312,1116585389422719347036301),(2313,4276777819628180612),(2314,171807),(2315,27431622765),(2316,4087236379032089),(2317,17138581852804),(2318,7050432593597062),(2319,8847524772546700),(2320,15147331783189),(2321,14818678719941640),(2322,896327513966534466572),(2323,4416770445603516948),(2325,10104240880494604),(2326,8316454739974188),(2327,38401764895),(2328,3241092522457625),(2329,2183160609359280660),(2330,17556937978518),(2331,6677218756628),(2332,13835337804948),(2333,28507736741),(2334,4475924120346118292),(2335,26749511816),(2336,8811378329097375),(2337,34291184366),(2338,16243075664012),(2339,14592727393421),(2340,2032968233056112547972),(2341,14041767813261),(2342,16864778488452),(2343,5848679856665),(2344,11689678545656332),(2345,16383207118025),(2346,33350324423),(2347,8388132647281294),(2348,11839114910340),(2349,17488500878004),(2350,16864779538629),(2351,33350324404),(2352,1173050820182946830),(2353,7931148401453197),(2354,7930736219359372),(2355,1206513730503194565161998),(2356,1163827537165161588665478),(2357,38394411542),(2358,4602202692574348450),(2359,7508385912398476),(2360,3419213677212177),(2361,27968486544),(2363,4422058708693517474),(2364,1163910547654643625309334),(2365,15692245060237),(2366,38401752590),(2367,2711330852710417),(2368,45782679066),(2369,19660086717457),(2370,8636833414612130),(2371,1749511779584326164),(2372,9575653082669576),(2373,47270111824),(2374,6020684891277254161),(2375,4902736167321215502),(2376,28368005286),(2377,4476100042206569620),(2378,17209723291294),(2379,159513),(2380,31452124813),(2381,9857678894709273),(2382,472901975265379155712518),(2383,1016014860523017090070),(2384,11841933744778),(2385,785430489233037210129),(2386,3970394376051696268),(2387,8390123623315468),(2388,30118296093),(2389,8424486196027535),(2390,501162027321578617839626),(2391,8316799010820748),(2392,32928516757),(2393,10488935200347663),(2394,8740317004098064),(2395,22962928639502),(2397,13766353039497),(2398,15904052192406),(2399,31856872077),(2400,8670639498302102),(2401,8736602387934743),(2402,15696548432533),(2403,3100077202092564),(2404,16861684124292),(2405,34290919649),(2406,13012186778249),(2407,6626779440683053),(2408,4258024827678390317),(2409,8316453904472613),(2410,150285),(2411,1737170469836129591343),(2412,1182753896725525078029450),(2413,8322989976095),(2414,12515146230301),(2415,34129113616),(2416,10105486972067342),(2417,14175577119366),(2418,15147331820165),(2419,63553731),(2420,8600477307580562),(2421,9859946764315668),(2422,114883),(2423,2649236575264828042257),(2424,32138447566),(2425,15147331832453),(2426,16797136145029),(2427,1206439822641314767871028),(2428,14041762306692),(2429,14038138165892),(2431,8989296944317602),(2432,16310720352421),(2433,4263158245243418),(2434,14592727389828),(2435,30255718093),(2436,62740651),(2437,33348770472),(2438,23380213643801),(2439,2996179539627028),(2440,4902736442195976712),(2441,3418736001052191),(2442,62773932),(2443,16309645560457),(2444,14252096430734),(2445,28494080647),(2446,28494080651),(2447,30253357721),(2448,8601642183781028),(2449,7754676515709577),(2450,31863166629),(2451,53578377),(2452,17139786148505),(2453,8319617449678500),(2454,32927468181),(2455,2092666194026312209),(2456,32140282060),(2457,14321487269511),(2458,34273581227),(2459,4758337232224129540),(2460,10277415978813965),(2461,32122162831),(2462,501162027251140745240074),(2463,978832084474884268047),(2464,9291426235685385),(2465,34150109224),(2467,5629257649319071768),(2468,6627193233942674),(2469,5848277203481),(2470,14592593963652),(2472,62740111),(2473,7258857692535430),(2474,6204085402411661),(2475,33065617046),(2476,2236333553466789681826),(2477,524773859735926843908106),(2478,10351839440555526),(2479,16655527532197),(2480,10492576929961482),(2481,6380489240038536),(2482,8740318624148032),(2483,2180108711771348426797),(2484,7469955854645777),(2485,21244223109),(2486,22586360369),(2487,11056284543244829),(2488,19660086719505),(2489,25280464532),(2490,4295322396969738382),(2491,17075360851621),(2492,1206513730503194565162001),(2493,5160506106352254490),(2494,7049400704053769),(2495,1792636767733878953092),(2496,16383072345223),(2497,17075375810764),(2498,16860475116164),(2499,63822540),(2500,31863169677),(2501,47277735),(2502,32527699602),(2503,16860072462989),(2504,33350342356),(2506,6019629290723229201),(2507,33350342324),(2508,3825467605035296825),(2509,62246604),(2510,31869474987),(2512,9575653082669580),(2513,4476204769075349640),(2514,3392981840172441621),(2515,11263473901922864),(2516,2254760801819425822765),(2517,7825802244214951),(2518,32527967893),(2519,10877042236038),(2520,8597930390147732),(2521,21594305742362),(2522,33340870793),(2523,4259152724754768524),(2524,65132200),(2525,62215818),(2526,8989154537728153),(2527,2199420568770440624173),(2528,4475608151957803158),(2529,7297070828166278),(2530,32124522121),(2531,8531073869922466),(2532,16860475116173),(2533,2784863111099414),(2534,22962928639519),(2535,33348242632),(2536,8742041708470921),(2537,47270537),(2538,15489718362759),(2539,5174431337616544794),(2540,2356472141041641555106),(2541,1442842864416726028),(2542,14595961948730),(2543,4758656093816885766),(2544,30254860821),(2545,14501465305652232),(2546,15489718126728),(2547,32139496142),(2548,34291178707),(2549,1921998830070982023740),(2550,2001149307240847881),(2551,30256766665),(2552,1996074709655453241476),(2553,16315023724741),(2554,7438219821477905),(2555,2272956331818542517910),(2556,12392086143545),(2557,27670125084),(2558,2273262788112292355734),(2559,8740172853),(2560,6020684891277516319),(2561,14038137638532),(2562,16455824425693),(2563,2758834907231085143044),(2564,7470643046277660),(2565,5159376406038983704),(2566,27418237485),(2567,37782065),(2568,14595961948700),(2570,24467488279),(2571,14521590422153),(2572,33616920734),(2574,32931145907),(2575,4258025171679781516),(2576,17555458446986),(2577,14588969297037),(2578,16317309628629),(2579,38275413535),(2581,3100080156195353),(2582,3681346702626024476),(2584,10281334062729737),(2585,24201998485),(2586,4313372874803585167),(2587,7261191864614940),(2588,28360124552),(2589,19661701529105),(2590,4902736167184380433),(2591,8318033647131149),(2592,55388809),(2593,55405747),(2594,13833189533831),(2596,3807240723739467801),(2597,28391902035473),(2598,3806888880018574361),(2599,3717733045866872335),(2600,3418942022106646),(2601,34156376161),(2602,34131198488),(2603,34138538548),(2604,28367743155),(2605,8740389080068168),(2606,13218582129177),(2607,34143781448),(2608,27699233358),(2609,28504539732),(2610,25816288912),(2611,16866929109171),(2612,17139789556372),(2613,33468270233),(2614,3807662936205324825),(2615,8667955132968073),(2616,28359862925),(2617,5444222416683541006),(2618,10915477798539807),(2619,32943220404),(2620,12390349482628),(2621,65886379),(2622,54075535),(2624,4830535838628321796),(2625,4830008073718340106),(2626,7984500713489),(2627,3212407602299559465),(2628,28367202948),(2629,45176463),(2630,30112018996),(2631,24203315844),(2633,10774465299375634),(2634,61429391),(2636,33330086440),(2637,21247109770),(2638,25411275405),(2639,4974933056136686084),(2640,11565311006345),(2642,5388629661773728772),(2643,30922330279),(2644,4257778537478040204),(2646,1021878866519700667436164),(2647,5588619080542999071),(2648,16450705760399),(2649,34290911897),(2650,1984368422127414289),(2651,15836133810853),(2652,24205678757),(2653,3392558803611570697),(2655,2134714048761793948804),(2657,785430559599230200849),(2658,33476144821),(2659,50410135),(2660,17075375810732),(2661,1626381703966952278029),(2662,5857356555278881796),(2663,25786606097),(2664,14039614823044),(2665,33336377920),(2666,10631115528489998),(2667,8775501788309145),(2668,8318177032639689),(2669,62248140),(2671,34154062479),(2672,2033040290787992373393),(2673,17139791915668),(2675,34290919637),(2676,7436158243466800),(2677,171823),(2678,9998210889430041),(2679,11759150042456590),(2680,8776741021372569),(2681,2995146320525849),(2682,27418188301),(2683,1003026004576527825512973),(2684,1081101620936058874381),(2685,30654161575),(2686,32527688759),(2687,3608941878620525188),(2688,43323949),(2689,6992122648472062980),(2690,22591904301),(2691,16797136160921),(2692,7009926146103710212),(2693,4758338403678032390),(2695,10774465702553106),(2696,2290613473953724945),(2698,12390752923797),(2699,3100077202878996),(2700,850137609374258180628),(2701,17141404632728),(2702,1587346799245663240),(2703,57594899999),(2704,1736990112672211292710),(2705,1588051654917759496),(2706,674479209510580005905),(2707,3176378529460014105),(2708,4439367833563511960),(2709,34290909813),(2711,7894516211724937),(2712,34291178713),(2713,1206513730467869667111950),(2714,10033394724647446),(2715,1533514919471495705),(2716,2995146326817305),(2717,3418942158421533),(2718,2356453376959765034009)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35178,get4 s35178 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35178 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9d811a19ea9521ee88f60f9851215885ae6eb8bd20ec958916bc5da01c817629981ce601909e86086de452451306a8cce25c8ce22b0807205d9cda6e69ca6299800b2f48009046c1aa33389723388ac22eb84ee5ee809e1589b9a0159cd9045c00213280fb176923d033c0021768112375895e05d84a22eb8c3a307807603e853a15d84ca04580ce0c48bd20f995a60eca89a6b5868638389564a59172213915614340cf15d853a00085da05d80ce1f49bb26a29b466e140cf15d853a00085da05d80ce39d895645f811a6a29a961f1988a3d29aa5046c5da05d827604640cf13285760008c3630e9bb273f9c2e8e887c672e8896033411b6d1867624d9c19045daaa7389b4670440fb128807600085da0448dd601c895e05d876237b849a2eb8bba03e833e0469aaa6e69cc6738827602787c639d895672991722258f4a46b90924b58746382800e39789da0458361046c11200085da128807603e833e05d851216b827604687c66e79bb224d8675046c112128807600080fa176833e14485ae09d8dd601c895e05d87621c5893673f9caa2559b463d2917270691ae4248e2614ca27627681191c5cdee1288bb62ec8c3630e867673f9cba2258f4a1c58e6a3708e2620d9c2e1fe97e51c5c67612685b6956a67a45c86866dc92d670b8e0a87146771a3a6b516bc0026b59a8a6ac868e1f19aa622597bd144c4a201d85da37581761d88dee158854a6b59a8a6a589561f18e2645c9aa639693023d283af3f88f750cfc7d21989b9a6a285625ee40fb1768f6601c895e05d8bae30e8c1e0c48bd20f9833e1ee866256997ba03e88764a540fb1269aaa7299ce203e82eea5289550cfcc1e30e83120f985da05d8bae1fa833e102968655483ae6aa9ce209d8956863a9050ebcbae158854a2159a9620796e90cfcc1e30e83e62eb9cc66aca8da1589589044c00205d8762128808a6ab858e17381120cf864e01d83ae14485ae2928a5e0d087ce73b43432f4807200081762eb840a19d923a76789da1c5a906429909e438a1820d089560e9a3aa74747175a186d25af467705d90b243a917e4c283422559b720e9871516bc07205d910248a923a86090b225581d21029cfd144cf6601c9c7a1028512a669101144cc363078a5e16b9c890ebc4a20cf80766ab864e04485ce1638dd6257800205d849a0eb8a4a29785127259c7a6e39c8a39d87c62869c6a89d88963d28e0a86a85b5144daae173858e3d9800205d849a19d8e7625591721449b9e73b87c62869caa89d8f4a38292d5144daae173858e02285121f19ba61f3ca1a9cda275144c00205d949a2559172455917e39d868e12687ce35c8f4a7299c0e72c89361528a1a956851209680ae05647cf4b5988a3829c26286a27519dc4a201d858e30d8c1e74785af3fca7690ebc4a20cf80766ab864e04485ce163808a375807225c800205d81aa1d88ce233383ae24187c61f38ab6286a2763898676429909e46ba18216b89567389cba70b889661449571a3a6c116bdc9671a9c0639d889616b467719d81cd241c07205d9bb26e3868e39d85b245c917a48b8a6a26081ce276825a098815a0319b291f3c4a20cf80766ab864e173858e375807200081761f199b62259c6a72e868e39d85b245c917a48b8a6a26081ce276867709683de05843af128807619385ce375895e37b849a6e79c7a73f87c61a38e7672a85b23d2917248b92d62608e0a2768e5d0cfc1126ab858e00083ae0cf865329985ce3758f6601c8c36307a03e26089da3fc8e610cfc1aa33389723388ac20008bae30d8c3a73d9bae73687c60cf9cb620d9c2a22587fa658995e25d8a5e6568a1a74643af33381aa25c8ce22b08bae2f483ae73d840a5ca43af2f48bae0eaca6668d41131639aae25c81aa3388bae33386461f487ba19888f62b0833e0449ca672d9b967039c6a2998bd21529821044cc3630e833e20d81aa33389723388ac216381122f49b9a6e39bae2999b8615287fa5fb433f1639499044c1aa33389723388ac26ab85ce163807200081762eb811260899e600286f66e341131638bae30d8c3a2978a667239d1a7368a1a044883670a854a1fe97f1044c58e37ba2cd002cdd62eb982244099e648a95128609c7273686ce45240032eb800a6f080020449aae9e98a1219786621f587d21ee9c526bc9c5a7199c466e29c42375a9f1044dc466a6800a6f080020eb9b8a0ec8c1e30e83e60cf9c3a15884a23388bb62ec8bae3338dee0ea9af20448576389958a37086521f59c662f49c5291da1868558a063ae8abd194daf2000800a6f08ce2333a25a86986627148ac27168a6656143af2eb8bba02787d20da41136ff80b6016833e70e827615883b2044908a0eb84ba710876e8b744bb2ed8bba1d643af0cf9c3a15880020029bc21d887ba8b79c410eac00a6f08dee6a6833e70e85620008c3630e8c1e025865ea4e84f642085761d887ba6e283e66ff8836710805e0eca2de02d87fa42291d656781121b98885) (ReplayFast.packedGroup 6 0x279c53235ba049269c9061fe85da16686be06a876226987d619e9845269c7fa6ed9d320bb9dd245c91ae455874235c8531241c7fa128872e17687622ed8bb237e89062698e7e3708e0a14c915246aa16e8128d761d082ee6e787d66ed49a773f87d674d49071288f661fa866201d9aae6eca8726b583b25674717176811670687161668bae3cf9c260029c22281a185138c22a17681761a3895645c9156138890670686523c99c291c0c702708490715287fa383850d14cc54a1fe850d138c176176895645e8eda15d853213884de38984a205d859a1268bb62ec8bae3709b763ae86626b19b9e73a806a0bb895e41c80ae14b453315d85da16697ba85585626ab9ab26ae87d603f9add08ac5da05d849a1d8822a6f5890639d895645c917a6e69cc601a82ee1f59ce61308532733a156198894b3c99cd914ccf4a46b895e37590724b58e0a14c490724185da05d849a1d89b9a7319ce201a82ee1f58e2e73984c214b852a02b87f6a4991b646c907245d8d7a16c49071a3868a7389b56226c57699d47cf339a7d108adbd61cb85da05d8c3630e9cc620d9c121a1822a4528652736422b1a19cc605d917a42e894e08a8919144c4e248f422b108844a6d5826202f8229044c5da05d811214487ce6f59b9a7319c121f586867399ad222685a91f3c11217681761d8806e1f382ee6e6451304485da05d87621449b9a6f5806a0bb87cf357a80e16d45130449b9a12c81121cb85da05d806a0bb851246c917625587ce73845130bb806a176817612687626b487464aa8d7e35d85b645c906225284ca1359cc69649ce50cfc4de48f41131cb85da05d849a1d881120cf9136046851201a82ee1f39ad21d192aa35f8d761fd87fa16d917241880ae8f681151f3c49a46d91b245da06216d85aa39a8d7a1a1907202b85ae7069bba1c5dc2a194c66248f45af2ed8bb21298e2e14b8dc213687ee37c9bed144c7621768176044833e44d811a2ed8bb26e79b8212887d614491b245da06216d85aa6eb8e6a1a18dfa6e18e2e37045136ed8f4a1d885da05d833e44d811a6e0969a1cf9b861fd83af15d8c210cfe18241985b616aa56635d86861cf87461fd82ee6ca841e6e1411304485da05d87626ec9cfe0bb833e6fd811a44da18241985b635d87450cfc5da05d87d674d9ad246c917681885aa74a866225386de61d4113176817616681aa1d88ce22eb8cce1a3895645ca18244f91ae46489420449b9e0469b821f59bb6002969a6e89b8691da1862848a0615d833e2af411b01b855612d411346b913e1768176126876201a82ee6b492aa1d187f61fe8d6235f84c641880ae044853a14981177069c361f59bb9044dd860449b328779bb9044c11215d84ca1359c1a9649c35044d7ba14984de706989670d40ff37b800230d8c3a044800a03f858a15d84ca04590828e887c671e9c6aa7485ee2259865045dc722eb8c3630e8c1e0f985126e3a8921ee8bd2a74883657a40ff00281123d9800205d8dee1268c36307811617384ee02780fe0468e1a48140ff3078c3a0f98dd601c895e1d88bae6a79c721449b8e0ec87ba2f4958a71a82ee544a93e76790da03f9051046cc1e30e8dee17384ee02783e617b8dd601c8972257817606a87623388bae333811a2f483ae1ee9cc6a36955206d81c2547a54a58c43af3078c3a37b84ee02783e62eb8c366ea88360eb9c12a269c0e9cca93e3d28e6643a43af12683ae6aa9ce272980b639d8e0e3d282ee4a843af12683ae1549ad66a98e763838f4a0bb87fa4b791baa8743af2eb958a5fc83b21fe9aa5046cdee13b809e6a29b9a6ec9b9e39d87ba6e58f4a6ea9b8602d87fa154988a1a8915e142411700281123d989720008dee04683ae13b97ba02785ae1948bd26a281166e646533078c3a0f98bae30c95a61949aaa043810261e951e19dc2e228846533078c3a0f98bae5698c362208ff262445af3078c3a0f98bae71c9b8ea24a14d0ebc4a201d8dd625781761d88dee12686621939c7a7258e7614487c671a88963d285b645c93024b58e0a0eb8e59144dc7271e8bae30e8c1e0f99b8ea248bd21029551046c00a044800204685121949acd144c112002811a06a8cce25c8ce22b080022eb8c3a30785ae0f9851219d9c72723a892a7b46772f486461948bae73d9cda10283b255445af044800a046800205d876237b84a21f487c616b9cf67369cb622586763898e1a70a9d2a1549b4519dcf4a0008bb62ec8dc26dd8e6a16d917246b873e5a687f63089c2916bc65200045131949bad046cdee30e8c1e13b97ba02783e601580ce6e69b8e045c5526ea9b85033c1aa33389723388ac22eb8bd256998820ec8a66736405706a8cce25c8ce22b08bae6b380566a2400b044897206a8dee0008ce22eb8cce1af85da0338ac2045811a6b38a6600284ee620809e2f49a89002dace29981aa33389723388ac201c800205d867aa5487ba23d9a8a0029aa5046c1aa33389723388ac200085da1af8bae30e8c1e)) (q (ReplayFast.packedGroup 6 0x37da661044c59a1af8dd903fc5da16686be06a8a9237640fb100859a05d85da0039bd222f806a06a87623388bb62eb8cce72b8dde131913645091464788a6a48d909603e9cc2729855604495ee03f9fde07389da096827e0989cb26d48af22e38ac237c8f9e250a68d03fca4a29980fd044c98a4ac8a4a03fdcb637ca66103ec95e01a8bae2f4910206e8a5e5479cb20b682b66a99b52156aa120c5a681003c7d67299cc200380fe72b400f01a8bae91da18629289da00381ce429909203e9aa615883b204840fb2eb8a11003c27e09d9cb22829aa5002c0ae17681761d88bae044850e00287ba1f59cba6e59c0e7299cc21a38e76255806a383854a45c9b466da91564389aa66d4a6ba003894e0a9844a11f83a60ce8bd22849cad002c0ae0028f2e72e400b1438112176817616687622eb87ca03e84ca13785aa0029b9a7389c12739806a102895645c917a4558a6a092a9060749aaa09f8a4a0d0a476733400b044850e16a80fa132800a6ec9c2e10286861529669002c11214385aa1f285da05d859a2eb895645e8a6a1429b8670d806a102800a1c081d1142c5da1a3817625591724558bb62ee8e0e152850916ac7ca17681761668bae7069cfe7419cc61529b466ac800a2849ce914cdce62f49ccd143c11202b876214385da05d9cba7039bd2255853e6cb450f17681761d88bb62ee850e6fd9bd66ee868e255854a38391724558509143c5da01b850e44d811a14c84b5143c5da05d8bb62eea1ae86089567389c2e15586868128d6e142e9fa143411302b81120eb85da05d859a1d89cba72a895645c913e729811a6f487d673084a6389857637b800a6dd9cae198a155044ce2602b81122ed8bba142868e9c69cb9142c40a22f85da05d859a1af81aa0eb9cba255917a29aa90609d9aa65a4857219b43af2ed8bba9c6411302b8bb62eea71a6e540af02b889604483ae107cf2e6ec43af02b81aa22f859a1cba6e61fa85da1af8e1a138822b19e923d044c8be176817616686be06a8762102969e19b84ca59d81121b486cea418c422394113176817616a932645e86f25d440af02b811212c872e176817616686be06a87626e687ee046913686ba1822559bb208a9b86129850908ac68627940af044806e176817612687620bb822a0eb895645c917a44f91ae12d84c614e853e3588d661d090721fd80ae1499c110ebc22a04483ae1cb8c3630e841e7319b5620d8715107c41e14cc53e704441f17687623569c110ebc22a0bb81121d88ce273885321079cc60eb9b5514cce2e14e855a5d19aa9107c68a0838e2e01b85da05d849a99c9136860906616c8e6a35e8d7641487423c380ae1fda78508ac2ee044806e12c872e176817612687622ed8bb204687e21fb9136451a1ae860906629a895608a84a6107914a16c8e6a35e8d76414874202b87f68f69d2a37c8e26370441f1a2811201b84b21cb87e21fb8762176811a44da1ae860914629a817608a84a6255859a1af81aa1079b72142ce2e37684e32ed8bb293b441f04484b21cb87e22538ce6112a8320ebc44a2538c3a3338c1e0eb82a60ad83e635584850ebc44a3338c1ea1a848908ac72e30d8c3a20d822a1a1868a269422b1cb8c3630e883605d85da255914a16c8d6e14c9c2e70a8df208a8262269422b17681760738a4a99841131d8822a0449b820bb83ae6ee86861fe8bc646c874235d8d72812a17214c43af0449b8201a822a1cb87ee17681761d88bae0eb9bf6255917245e90924388a6a7ea9a8e09d85620ec8122073a93e2768a4a25da4ba6f943af12985da16686be06a8076376411308a872e176859a1af81aa2ed8bb230e8c1e12884e2142889a04487ea73f8e0238b8dc215c8e7e0f9a8da19e9595044c22a138850a226876230e8c1e1f581121078e2e15c83e60eb457315c97450ebc76222687d610783ae1fd8e2e17685ae194894e250923e13297c1194c7d605d849a1d8853a158887614b9ade6a2801a02b8f4a01a82ee37b84ee1d088f646d93a641c45af56588f625095b9107c26217681762eb9bb274d806a3d2841e16c917245e930229a81ce292a4767448dd62f48f7d107ce721949d29044c7d608a84e2142889a04488a222985da05d8b9e2eb85ae35f9a766ec9d360bb841e1fdaa1e46c917645285b274a8e7a11286625d5985693e8bce9eb45af1f5872e17681761269b2a6dc9b7a01a82ee38b8d5e1fdaa1e46c9176374914a16c851e39a85ad226c4a21768176166849a06a8cea3388bb22ee868a10787f622687d637281a66ca9b726de806a0bb8e2ea8791b237484d69bf4dd36ca8c3a307852e5d180ae0f99a8241a85620ec9359372cce635f894e112a83135fc5da130a675226dcfe2269b5d107cd5e73f841e6d74d5f1c59b721308c21142c72e30d8c3a20d850a1a1868a70689a71c59b39241d0e20cd4717253a1b5142c22a1cb8c3630e883613887621c5854a1fe89062698bc646ca92600382ee1429bae454a16e7744bc74569176) (ReplayFast.packedGroup 6 0x131849e107893223e8ff6143978a5d9974e0fc88621b38663408a0728078946037920e1c09e9d143c9323fd8ce635083ee198850e5f38862407891a1ee8946483921254291ea44281664a0a0be8d195be0dc872e63b88363248e32a539cc91eec3ee14386f65f3450f1b7850d1d0c68e1a69ffaa4a9e9d143c66244b8716218886614393924e397fa12d95911c5cff69308946408920e81c870347a86a622d466333b98c260086ce218a4c280786530838226085902266ea4ae53a463f1a786a67f346337e986aa80c44c724584c516bc66e16ae59e48f455719ca5a248f450f218a7f260f44c7127841e24c88fa4018ff61d49022143904a13198c263ca2d611791f256fa2b2473853394d8bfe5d844c720e84c6671845e119960a53a837a0c886da9d39212485910a8ac840e0d181ba66ca0ce66d44c71cc84c6817450f62d853214395f114cd9660fc88660c8904a662846653686da2519212485910a8aca3468db83ba661997e9be8b7a8f1450f117850b412998912cc6aa1a89e9aa4a9ff5127c41e24c88fa40196fe12787525bc8732408a05e12c96665b184c71cc844a7a6869a1a9a74e22a91ea48344b35bf87321078ff60fd88b2a8f91f5127d37a4df841e24c88fa33596c6410973624584b23268d5612d955a11f88660ad8b76127972512dd0064028ce6350839232aa5fe700a57aa7844b34129731127c91659982267a7441f230a7fd0eacb6628ca4228eb411b32aa2c503fc73281140af02b9d0a74640fb11282b612240570158f263cf9d1d015dd2a3cc9d19002c11a12786be06a83aa91683aa03e841e1d8800a00080fa015849e04680fe12c84b63a2914629aa122172816a1318262a418f2e73f44c703e8f2e6dc43ab127800a00083aa3ce80fa3cb9d2912cc11a03e8f2e6fd449f046800a00085ce4b3a87d0ebc60e73d41236eb9d322f49d0d046c05603e800a00081aa1d88ce22ed8c3a3338c1e046822a2b0812218ca6be1f59aae0f9849e18397ba15d83ae3c99bb10ebcc3630e883612c9aba72b9cce0eb9c2112ccbae29998825688bd214c83b26b7449f3078c3a0f981aa08a8bae6eb9ace7439cb674c9cda01a8bd20eca93e56290da15da2de70a412306a811a08a805603e849e18184b204880ae102850a743850e16384c5143dacea1c888e736450b2998f2674444b303e8056046849e18181aa3338ce208a8ac212c44c72eb968629989767468a1a59f44b312c840a6ec8f266eb44b35a084ca5a8449f73d84033c99cfd0ebc3b21fe959d046c00a045d06e00040570028002045811a0d080550eac63e48f4057015853e1529bd5046c05615280fa2529ce1045c056152860e73685ce015854e14f854a14e9bd698b9aa9015c05614e800a0008bb66e1811a12c83aa1738606183a156706811670a9c229af8e8a37e9c0e3719c110eac0560ea9c2a03e8f2670b43ab046800a000834318e923d046c0566ee8556704405714e80fa00280021d88bae046806a01597c63898112a1f8342155855a6aa8a12736929e3c991466dc9d1229a816e0988a66073434338981126fd8f266fb411312a8bb62ec8111033dbde1559cc5015ce2615c8342002800238981c614e83aa0339ab26b39ade18c860e85580566ae40cf0d083aa002800238981c6046853a30e8c1e1589cc618ca15673983e67369cce18380cd0eac7d66ac856273143430028002389811a14e80fa0d0840a12aa3d20ea9ad687196c61a69a810eacbb22ee808a6fc4343071853a1588342102860601a81aa1f29ca612782ee5f1822a6d59cce05b80b24c2895e86f434333381aa3388bae08a8ac27339cda14c83a908acce22eb8cce91da1862818abd071c4aa2ed8bb23a28dfa370411b3898762002800204685726a285626e6411b14e84aa2ed8bb22eb80fe6e085fe1569a8a5f18e262849b2a6e8816e0988dde131914629a81ce04881133a2a34103ec0fa046800a00084aa18186be06a88be01da45903ec0fa00280020449cc618f8f3a73640fb03e811b00280023a584aa2ed8bb23868dee37040fb002800212a8e9603e811a14e854a15885566ee9b226a3411b002800204485ce23d81c61fb822a2ed8bba1d787f69a88e9612a86be1d88ce22ec8c323c5802e00783429b18e1a393a1122c1894204688860e982da055411b47691e244e919e0469b326ee8692761434307183ae1fb422b2509819071c00a0008e9612a800d048dbae2999ba1044c00a984800103ec7f2003cbb62eca509002c00e176859a1af81aa03e87ba0028dd903fc06e01a9b8103ec5da16686be06a800a08a40af297a159002c00e12b8076002400f02b9b96002800e176859a1af81aa08aa6e601d400f01a85da05d859a0039bd2044914629a80fa4c281d20719b52292825a09f827672c9aa62bc8a1a2e340fb176806a16681760039bd2044914629a8bae03e80fe72c827e0738a4a2989cb66b1802601d41131d8811a72940ff03e859a05d85da00381aa03f8112))) (q (q (ReplayFast.packedGroup 6 0x83b9d9537cc7ca9c24ddb37380722604dd3374958255e958d374cdd25fa885e6054dd3213957a5fd4dcb193a139171c1ce171a7bd371cd228c0444f3238c55065ce1a39f8f0a40990228468dea11380d60658a8a998444f37a89fa3158e5632389ae9f9a6d61138a8935fcdeea5b4d7b31580d70358ed535ccdee1628e5935bd8f641098d1359cca22884d5f63c8d5b41298d131cce2e308852e039a1e9302cf9a8a64c0392c801a9714bc70c8886e8e14adb447831d2b3c1ee2af498b0fca22ea1d46539968651239c4468d548a30cc83225864863007a415211e9a6681470321080fd131c32a5c344b740f973112cc8720ca8f727c14317379a2c50bdc21e5b142230bd8ff60c596fe12c955a4089006088971624387525bc96c624496660fd8732210a37644891268bb91ce22e880a1a8a04d12cc2f64de937e5bf82225c58316401900a244966624387525bc96c696d973632a9c027ec968d0bdc4b6244831608899aa23488fa0bd84b60e29022401900a3fd8ce635089161d499761cca05e407a0be63484b247c9fb647388622028caa2119a0d12dc2f60c582224018cd6131870223984b6228a75a26244b7502940266a8ff612d850e65d498b13182220c582f61c088e66828cd611c950232799aa23483ee4018ff63398d4268388a28bc83d265d8fde20d98d2a1d9122442a36e67ba0ce983a7ed228d9aa23488a1239d0064028ff624384761d4898a66299c650c942a32a9c0289f47035e684765eb44c70bd831608890061c0979a24387525e0978a5d99006402903e5ec84c632a9fb25d3488737a8de68a447030bd90220c588e6401900a33b8ff63398cd6350890e2b3870232aa96622193ca4f38ada370997a95e8c6e2d4837205148873fd850e4f893de97f888666c4bab2d4aa751c0c70223488991c0c3ee2eaa3460c4870269699be8bc99852b3c3ee3429106442950a4ae9c1e935a0b20838c0262d8d4e0898b1266048e70fb8d0a34a82f64088316088900633b8ff633599aa500940a234850e65d84b66838c728bf9a021c083122eaa46688a91062c48c0a542920a7078ace0838b0a67e42f70c582222f18d5a0bd8d0a23999aa5e6897b234a461239c2f63568bc60c58c76342832224388e6a8b984e210a5b9239d78a1d0e0ea5e042f735683162f1832235782f623999c50bdcd5a0c58bc60c8890e11e82f6234978a65994ea210837625e42f7408890e35683162f183221d0895225382f6358df123cb9ee51d0c90e0c88d6232088724028952253aa2e81ca01e1d09765358c32267297b232c998d357cd5a0c58bc60889a0a66a979a0dd88d2335847e3579a0e3268a3a35599e291898d22e08b763459f4e68c4d5f0c88c8221caa2d356cbc60c5822224488fa66a88d224599aa401875265da8ba03f4c432448bcf24599752f1c31608896262f1891255c4bc75828ff6243850e57c4ba7259a46a0f49cdd2b6d3ca4f3a5fd29ad03e663498b67197ae698898a66249e740f9a59269d03e5ec498b234a2f1228c7026808332228497b93faa2e66d8c7e83399b1228cfa622848e723997ad252e4dea6c8be607ba1f9239ccb22439989229c87297548a323ea6ca7c5489b40f99c9223cb5e94543175b682220c59929221c38231b8b52051486b40f99490c5c9125de98aa243902264583f24ef93c60c594caa1d8c0654299324ad886a64ba5fe833a91a652486b10995d611d831e650449f04284310c7cd0a4bc431762a991611b990a0e095d611e99423428c764c5a8a22d48b4664d992e4b09931088c49e088904a6504223127886a5328466127886a53299165b68ff6335977a34d83f223293c24ee847228e95d664b9c62059993a448912a8f1910a8bb925e49d8b122e08b7622d993264d8d16289a3b226e8ee68a3841a4968ada25e8e760c5831e05b8ba608892a121ac49e24c8afa12796da64588ca62a904a65086da09683f24ef93c624c886a11f84b6246486b245845e64295d6213837a2519212485910a8aca36e0d19932833992d218ce32479435f379a5950bdcfc6401900a3398cd63508366a198c8e0d7a21e3e38dc295e84460bd47ef350a8d673584b51eecc86875471738a89d51c0cc92875435f013802a259835e737466328e847d194e1a63808fa1143e26a649449f143849e4eb93aa401900a4109c0263d449f408849d131d3824e19c025ec449f24c88fa107849e1318652250886a143900a198a92a037a0327f886a27e9a716805876a15d9f3d198c91a23e9006402866280c9e8a1a986aa7f89fa612aa84216f881e14880468058dc21da84d27cf466324688fa1c09eaa198a00a18f856e2079c3d1c0c91a23e900640287021ee9e761a89e82a1085be189a3ba1c547bb15b881e1c5de6e1da9e991c0c91a1a986aa1989f9a15b881e7cc876a7fd4663246900a12aa84216f80461c2847e12d97b20859525194d00a1948742408a071194ccee80786620fba4c21c58651198cff65e283f2198450f) (ReplayFast.packedGroup 6 0x9369a4a08793aa6898e524f353ab318a2424ea831229153cf1c98c227899839488c6fe1bd9491382d04a38248db24c88da48a518f32a8e5215f85769fb9c7271a876a6f24e0b200918e24c944e67199420cc845624697ae0468f66382518f2008caa3f18d4224c84563fc8f663e48c1a5eb99c6a638e0a0c483e6050a23e339a579382c3ee3448416a13a24134bc6de63c4ca70fc9575306c8ca67148e74029c01200ce0a5038932200847d201d57256f94563019635200cca624595be52295f258293ce20083325754803329891651295be57c936a51593625228c9a3f18d429658f923e2880240a8ce6239a2a9200d36a4d88ba23b6a4da58e8d2e0878ade58da0ce58b8c62a7789ba49e9276488918e25186ba200880630653cf344a28e443910a4a192128c795929658f663948bde318962d329d3ce245a81e32988ca24e9966a95a369329cca665995130fcaa79329c32631a884e8cb8ca5503d40e54455778d1a3669d3540f412940e61c97ad382ce0a119957555ec7da9655577382904a503964154dcdaa3c3540f4128916671aa72662423f08fa281382ce0a5038c9a52097a2326948261c9635503d40e54cd04a5eb540f50395134129641503d04a503548b2329609520cb82886544f2369941503e9e66714e0b4f395724f3904a590940e0fb86de513960a23283ee24c8bbe0d988fa57583328d18e0a7b9910658b82b2542a0dea05544f4d8936a3268fc6965835e3d98f8a513a486335a5fe355962e2dd812658e544f4d8936a408a4da58e9447089aa65503d5be4f3d3ce41297ae5e283f2232aa794f3d04a897a9e67dc99c54f2cb122c2530b087a9dd4acc8ca66f50ab1b890a9499c6ca680904269651879e6a42a503518332081068d850574ac810e415924d1b2c6ca5ca4eeb132a55e97c86711b2d30a1168ee9188c1c22358eb216786ca188918246191ea499a4a29b74eeb3ba93ca547a6d268d53cb11b930b4c297294e7c01aa01530b4c2846a4c297aa3ba9a3611e951e30198ed4e4cfc63789c152e4e6ea2e4530b5ca99be58f9a564e489124c2539369593923ba9a364e7950a4ad93b32d1a3513baca4a3ba93b211d9a554f0c21e4ea53bb8339a212cac21a26e8b2a93353b34ec847a547846a833972a58f97aa68892d663b53b32928eea69553ab2d689baa77a44649c53a70c89859216c85a205538fa3da4853bad72a279c9e6a31414f0538ee9279d38e66f9a36279930a24393a611b951e24497aa4e7950a4ad831e6888e5244aa312661941e50898ee60d84fe0778216a6a9a454e9d30a243a9662449c4e3f18caa35282223eba8ee921a23e36a91e63c3846e547939e54292b60c79a228368e522d8a6d63e8a91e4e989527ca53a72d7951d4e7d98691797a94e3e8c64e3939324393094e3d9bea3189e666198ee4c2963e83a993a0de8d0a4e389125ea538f508941e31d9316a288b5269181de688537324484813ecc2263ec535b2cba5c14c9cb0e0e6530b40d9a5d4c0ca961a052ff2ca939d4bed90694b88a54b7c21aa25a7c54b5cb5a085a87a685a3f519bc68219ba84a9ce48f723d9d2126ad2c23e689aa9d1483320b88329fb52c38628be9385cd1a321a4be2218e154accc7e043a3613adceb66948ef663e4eb73bc8eb54a9c1a233e529f4f7937a23294014a5cbe2495ca968f1522b2289929481c096a4748a35b688ca64544c722884c65525203802869a7a04b0325a896e2c0839947cd23e478e5a247891f2175860a7cd51f37d185f27cb51e3968a5a6185a6cd468d1a248f4d0f3439f75476d5fe57e404b009804a0d8a6e546ec3ee0ddaa6a83851b7986a2468974b3b2ce814546adff246a9e5a176a00d46ac6061759e21469d1aa4699ee146ae74a469d1a61e4876e80551a77b987667b751a377c91a246985da78051a7468a0061819e1d468c60a18385de785519f1a49f9932cc32232c4b3f7ea883529dcb3e25d8a75179d8a65aa832656c45d317485e5465c5be16e8d8a618519339fa1c9179c5e6464861aa65519377d85ea784517b3fe83f68e78165456cf668b1515700f802207d514b007a609450ce0293d513f25d8b3a91b513b1af828209a9dd9282e3c63468c862eb8d3a86781562dea7de28291162f8511f00c83029345117218a8f296c4e5b37b8e5943dea629d550eb0dd8c7605150df041974142ecfea96050af23a939681850ab3bd8add423cd9e6b04fa33e897e1420cb5ea9d5073a4c98390e3c38ea22506b33b90222c3505f088a23d3e8d68e600974e60e97fa91788d283a8382143912a5648cbe3fd8ffa88a9276610833260d93924e39c4e3798f8692197ce9368eda60b8f7f2cba8013d6c752a0e8f5a8d64f7b0c990f68b64f770068712135987d3bae1e60e284893b9cc9a98345e71749f467fb85e678d4a7306e91164998a728db4ed708782165e94ea337390ae3764e7b0d9a69a1f9487b59c887a5bb4e6730da0fe8ab4e178cda2ba86c4e0b23683328d18df7)) (q (ReplayFast.packedGroup 6 0xa6295725de976621983221b7a3c65e2847e2e0922634597a1279c93286ca336028a3c611f8b828f348cb40e97b5202c142326814e1fb8af620297aa0fb847254798ee9b4a6e268d912a833a60e49d9a223ec9a45202d2b25ea83ee3f38c9a24c963e507880a23299be059984e54289e6483a5960d78f8a50898ee1b7894621d98363948e3e688a2aa561902a9369a452bdc14e30449e758f832264e48cb33f8d16355a37a68d48ab378a809050c14e050893212246db2c5a3fd0d1cf960d1414341281410d4c352268414322a86da46f814e513948e54c8fc608883ee40a948e3f18d423238bae650943250a8d2e44b850a0e49cca0468e223e18f8e050a4da0f9a75a20d918e56948ab053893212146db46fa226523434730b9435053c14e11789e605386da22a8346a0795ea40e893222a88ca592a98a23e99520c888662519212485844a442a2b27a7840e09783b90d1c34657a45332eb986d0d1d03a23299ce59299920fc86fe213837a251920e4849216471910a8ac85328db83466549a424d09a2d22acd1a2eb8d463f1a226088902a10f844683f8af633e46db1fb89e6053951e58f98ee1b688aa66f83f24ac884e0de89464849216442a2b28db83464ee9a3522ad986245880b40e9a5d053d1be523904a05388090c2c30a83f480b2459989053cc1a3f18c8e2eb89e6351893259f838a315943623e959e67198f2650873220ea74e483921247191ea442880a8b588aa13fa3321a8869e60e8312053a0728689e9d59fd67e30689e678b99c659083f2213837a251920e4849216471910a8aca36e14c834668e99424d09a2559fc9e654851bf1fb91bd50dd5ae0d596a6993a1e5279c466279530f2eba84a86649e752389e61fba55246fa226245904a14299c64c38456590530f21398f265086de0c89225470d04a68e51bf24ca8c669550ff2c18399279c7ee119948e11989e688984564128932245850a23e967e59099c643fa29ea0e91be0c8994146fd43665050ff0c4a9ce3d999424c391be47091c643f853159fd04a30649e71198a4a27956733aea1c1456ce863b149e72799a551fbd03a45687ee69a566f2d0a545573d5ce1f9566ba97a391232c8ca6734df706e8df558cc25e790561b2d0810a9884df737d840d489c8ca4899ca157fca86080548b2ef9489567c45678b557713f943f71ca7567e8515b55d959e1fb915a40e95fe326952a50f845e5ed543f63ea87630193ab44a9a4249d93a9456c7ee586903a23283f2326964a54a943e57b915a664561b1fb95ff40e99cd0eacd1e0ea55eb40e9529573e33a1f855b32d9a3e1569cc5638cce32a5355a339e87f14ead8fa292a60e8339a523ad93aa9469a2d50fd43e43c910a0de8326326840e06e9a42983a0ce69493aaa619a2d567d59e11c9575567d03a55d87ee673964aa7984665ed558b3ef8d32882543f31a943d55dd48e1fbd576567958a24583921fb8d1211c95a652d99ca5ec95a20fc8c9e886a60e2c498e210b912244a910a432a28e653828d569d57656284721fb9525567c7ee565959d568cf5e68f559f1fb998e55d958a32787ee56795a254999ca5ec86fe0fc99260e0912244a950a442a2ee49d920e8db894668fa0ce886a60e68a8b126938c6226ea5de9ca87fe32f88b1568c45e55d559f562847255d559b2d98b7a6938fb268a559723299c9563cebe9ac4b4b2d281ba726558b1fb834f4129a6104fc34e04f54b71b786fe52d558708989ba2c9a4cd55dc7ee59187ee56189161fb95765914fb32c98fb155dc7ee55d55875eca9e66725577663884e55d557b213998d55dd98ea9b99c954dcd128b6a24a2f65493170801e13b548b0cc85e5512e0da3b053cf7a2a2a27f8463318c9e894a8e95248f51f319c920619e505f00c83869344ca719ca79219e4c7319c91f12b7d2ba4429ca125fc97e4a848033cda0291fbc8023298fc624c87ee088902a2ef845e32a8d4223688fa246a98e046a9ae0d78ade3eba8ee20d84729838efe9c3a8ca31c85762c7e6561554adf9658fae4179535237cd9e54d47ef1178caa3508932344a5960d78f8a11c8b1e1bf87ee3868ade0fb8ed60e4a8d67358dc29368e9639f98e610b912244a910a43288de82d923e4eaa7b60a381aa03ba1e655e87de19f53ab2c48b368869a313b5c45e304c9322464adf24c845e2c787ee3b686fe9658f8a3d9835e5d993825e293860fc88ca936a98e5e98ed64ea8ade5e7a0ce5e847ef92187ee2464b1f24c845e11ca5963e28fc632a835e51f83ee246940e4d4935640893ce9368c1254698e69338b122c7a21a545540f1fba4854f3ceda4d5935252ea4da546a796545a0ce886950e2c4a53d382e2aa9214ca74128ca50a4c31210282928794ca738289324f3848a245944e54899c6650998a1bf8ca54f3ce0a200893212289161428b1a0e28caa3f18d424f3a4863fc942a339900a8d5a2714f3d52278b8c1a2c6838a32a8fc624c8eda3fc98f2671942a3d98f923e283f2) (ReplayFast.packedGroup 6 0x3fbc26e7a243e30f883da3154dff12884aa15546df3a5a11229085c90afd696386984e60d97f62c78dee1b7983e4c191a23289b3e48181ee5b1a34e3e58dfe0b382bd1b7d69661397f61b78b1e1288e1a3f18d4260d85761638912243846e5b198164688e96844a6a298485ca0b984ca00b803e0118aee1d383a2700a2a62ed8fee31546df5b186de5c5584f5b1984e1b5968d613d696386a21615596c615d868aa6f97e9611cf3a81b583f37b930638684a23a5a112172801e01181dea475837608947560cc02e007815d60bcf86887542306894215fdd69660497e260497f65b18f3a5fa85760ad9fca1a49ea55fdd6c6527982e604969611a97f64688e36386857637b8e561a28c96833a2faa589db160bd46e608c6e25b1546f51c903e51b581738d829a1a257575f797550afce360af829a288868a272852d604d6962c7cb1e155580b3a5a1c955ed0426bd50475c597364119731287c08a128a91e55e8a1e89ca34d488d222356904a1b586e252157fb80086867f14b1f3a58b1d5fdce963ce8f428218e1a37b8e562db8f0d5fcc5ce16f57ef412a9a55facf3a3d0a0855f8cdee4214e3718d8e35467c02e170468b1a29e821a19e751a2c68a46757df0a08276793478379b9e9a1e09e655a8d6a27698272754564f0e58835578ca66298a026578a029523d64e523945d56cd5b2309a60d5f4d8a2112868d22be76e22b532783093255f2c00a6c356ab5aa9fce1a49ea940cd73640c97315efd7065c0970a0498c115eec19a03557637f49fc22f49ed15d7e4765d6ca068f15757750827e0a1574b5d29d420989d51468c67a468575309d81d55d2c26a09d9dd55d0c27676b570f056816232aa1495bac54a76656bf1589fb9480dd0673a8bd26e7468f480868e1a29ea95aec54a7d8455b621855a14f9d795aac6961a69e754c9c96a4c956a30a0826a7a8569f0ec83355a5d69680b969b3c7a0315a5cf3a3cba08d074c17617d81d15a4ce965a1c62a94c5597031959559fca1a55e561b3a59d2238d55e3281a18955aca1a55a4a3f28f8cfa41a8f09567cdfa193a101566c072a668981075c0721838a66311a16a07555970ab815955ece1a163a39555ac2de2e6555f65b98ca13f981154ccaf2844522348886fe1be9811488d22253e54b7a1b97191cac5ce1ca549f52796ae1bf945d527c6e21b79469437d0de55a810a55750df04090dd523c21608696b9513ce8a3a7942387d85c9507d46a08697094eed23e3ac972147fc3f69eb4bf73a791fd1f5c1b607095151f4c7d61f48bf54eace9a403534303f8d1667b51bf66581062d691bd463e33626389726788b5a0418c7e491a2b2463530b3ac9e514bcde427d8861a81b52b3020a9fd4a0c5ce0538c86346a3c652082ce0b8920d489c5ce240521f5d295a5483c5ce483521b0d299f1484d91e25d9919483de8e967a84a85d47ef2eb87ed37dd50237d99e1471c6fa58651bf8399859463e40a616515f763a02a278a02544bdd8e0979e8919cc7ca19c500340085a622d4efb57889765794ed73448d1668d4ddb83d89722f6487f214887d35bd88a45746db1b6912907cd89a07c48a33218d1a97281fa218a4c5107c41e2284d2f22f9ecd26ac76e26a4cff52397c9311ca663764c1b1f2a6ed2f6cd122f64c131b2970d0d4cc920d44afb361a97d2bdc19a89942fb31a82f929ccc468b249ff378a78d26ac5528b749a32dca9c1232cd1a321868219c818e26547ef82a89951b6d2761b640ff41080fd053e3c27da4143321948103fc0fe1fb814249940ff27f814e3b5814e03f8142565a3c62c48d1a32189fe23289aa68f86fe26849ab321a0ce983825a52d8932251921a4328d6e5919a4e5d79a2903fc142565814e8f18d1a32189fe24c99ca66395261198b822e182e296197b24a0912244280fe68f8d168a383122f8a1b226a8e6103fc8fa82995d203f8af9268c1ba3458a72251499f3e6899d221c886395435b0d689a129cd212487910a29ca44210349ff05087ee499814263d89fe0508af527fc9fe0538d1a32181425ec83ee3559482566952649e91329b849ff05098f605089fe2bdc9166bd49ff0538d1a32181425ec9a3e301952635584722dd96464619a4d279cefa4c248db4bca8b51b6ca261b648cb55e9645202c70a48f434f25a896e4c9430b81c9ffa1a99e9d053c34e050c142053880a2bd88da279903a0c288ca32689fe11c952927fd8fa0fb8c064eaa6e1279caf604688db05381422028af6279903a3e38f863e588ca3f38d1a24ca3c611f82ce2e082e22dd8c1227f9c1619488fa23685561a0a669304d8fa5929a424619a5127fcf96a8d8d1a34e822227fa3c61988e3ea0c847e2e0949e8f98b17a8aa10d27fc022009801e3e58d1a34e822238fa8320ffa10d279c80a050814e279451f0e7851e20d430b3e38f860c248cb2c5811a3e18f8e232830b3f383928458d3a735a8d69948d1a2eb8c9a088902a8f1a3569368f0e27fa7ee0c288352c5c932)))) (q (q (q (ReplayFast.packedGroup 6 0x3d8a0827c483b21e6a86245192362609102276a0962e58de62c38e2292aa47e382986d605c2ba1628f3620b82d25fac9525aac5ce1c85507541969276b4c030b48af2300569b09aa67d200d7ea200468b1a2a5ad481d6aa18c5073022a70903ec0fa7a242bb5a682ba03590725a598869a18b1e61c983e32891a206a9206889a34e1b28f66244974e0fb91b660e9c9a2d7959211b949541cd0725a6c2ba5a696bb7e98f3a7f2569b5a6854a611569b0ae98165aea02e200967e5a64803200a02d14fc53e7cf58170ae98165afdfa65af9d79629d7ae662919a590585785a81cd605c2ba5bad81615396e9605dd8e154a01d5aec2ba14f96ba7cf453f150853e807559715698167cf4e2b022967e2868b9605695969c04abb2c38b950aec9520ae4a637f28f367f144878518f128859bfa38a42bb629985633f97f629887262aea1561898d5e0ae8e063f1822a35097464c189faa63844612142bb2df82ba61c863d24fccd624f4abb1c98a625fd8cfe61598a62ae994e2df9872921594f335a43d298ca6264fc2e21c94a635fd988661598a64708a62869a476a628d5e14284fe8c69fc5641c4c657258571c998860b898550aac2aa5d758a70b298a5638c63e3c658a72548725625c0e287a4b936248a069608cce3388ac22e458932e5a7022e6450b1429975621d81a4129839620ce2e14b802e3c5587b8d38ca261ccdee4c1586fa2a9641619d866a299a61619d02e40f9a65618dcfa3c79d0143de8da7314a1724390f520ace264ba9ada285a20203895a620a877e1f9993d3a4ce92617c90e30858576148f367e09fca150a06d614debe81a4e933868f123c2a2ea3a4a4064c1584f549903e548583763d903e63c4e2b38a8b055fdd7ee698904268257e3500904a50a575f5d7aa427ee575f5d78546a5d9f615d7dd721509d995d1d7468228f1e82157473ca8f3682356b328ca665303dd823039dad17adf8617aa009586dda6750826675455e30009b5e1a79c19541dd7276a85ea76054935239f521db9ec1523c76a1e69ef120bc82e82153bb7959e0a1a89e152b4c0de18f4a63298a0862b49e51149c52614a802e6d852c7a3d9029186c61a7f2509f0af9fc9424d8e65d950477609dae1a99d51303c6a275e444f2eb844d2b4ca5e81f461b782861a7c9467f19f8c0d298e7d62988a5a79242334538e265d19ea676a80b22b4826e08c463f18f9fce7e686a679d463f411863e1a89ea9411e00a1aa9e8120be00217a9f7d0afdf2617a9f99035c0d64118d1e4248c9a9839482886a0ce8df98120af9c7a71f8dfe5a58e1a37b930615d882e38da2aa4688a8633e843e0939e8a96b948d424c0d6411a0ce0af9696386909d411c2be80b80d66048dfe5a590464b190920b388014b1d8120afa02e78a95e25c8509337b8e1a4ee85ce71e9c7e025820607e9fe200b804605a8186064849a39c9e8a424a2aa82a8d1a91da02625795065248e52965a2c2996a0167b9852e01e82ee7e980bea5292c5541e4768098dee83596b260d9305424c09607e81860818192a688e1a71e9c7e424a10a3548801524cb8e541a029424cdee835930615da5ae5b150476048dee5a58e1a0afa02e03593ba173903239597e2276975e14e857616384ce132a7ca8079fa6763822252490924115493386a112468504702d9c7a71f820607e9fe2061a0aa7a28d1a84c914a4229045427e0ba80d97363f9a01d424cb862004557586855540cd73640b973938dce9637cce1a3c34c5340e962526ad68e61396c5035c0d660490325a58e1a37b8e5e328882e3f182be71ea02e71f8dfe3cda02a59f8a069609d8e809806638d91a202592061d8a01e8d3a65a7b983b237c8f8a805833670c90da3a389aa3149fa538dce1a37b8e5e281a02637389da3a5a11238d949254c8b6278a85ce7a295e205b95991d3d732072d04a5c540d75b1903220b8fc60af9c7a71f9696394981215d81ca244874e468a5ae061829a86880d61208caa315474f5a5882e60481ca408890e40c82be1639d8e15d9fa68078e523868fc671e9c7e37f8e968448e363c58e9e16fa6a278a801e00f804606784ca7a2874e7008cfa097a0168a9982e34987fa9268aba2da9461072c2be604858e76385767e990323928e5214e96c620ba02e37f96963cda02a07291a296b97f695541cb3cda02a02d84968078e1a3f18e968448e3651b9e2a36d982e016a186809895e299985289c8f5680595327a2816e09781ca429909e424906226aa6820ba9ee60e99abd614cfc68d3a35a30984865c8823e123482f5a58f128ba82be71ea02e71f8e1a885985639789c26148c2220ba1e9615d696386a21615582be80b8576614d6c63cda5aea6fa029613c4fe5bc546f3bf9c31470d1c267b5047a859ee540cd8125a582be80b90324118dee3cda02a38697e2395967e15d9d8e24496c651b91a296b82ce8be546f54c8e361b79e8a78a825e51b583715da5ad605c546763512f44b9e295fdce360a8a5ad) (ReplayFast.packedGroup 6 0x33f45eb05b9cf673e806202c8ac61c7872618a8e2645392ea6b680e6038890e87a97463798b92624882a30aa2c505bc06202c988205b806202c92ea6b6802ea1085ea1c38cfd17ac06202c9ada4ba802ea1080e2453816e18a8ac63c798625d19cfe2e498923f3882908ccf1e76b416f01880b24ba802e16e40d73618d8a467852d02cc16e73d9cfa01880b219f856e3898d7235f8ca20358c224ba8fce03895a505bc06202c867e15b823238ba676308852e03980e217a85ce20b98ea35f8692276822a6d79b0e73a8c4605b825e0168a66615482f01880b219f856e08c8e2e14b80e20398c229e29ab66ac869337ba1e917ac06202c867e15b823238b852e00684ee1c6985e8ba43a358c9e9d08cc0b219f8062035c4a63898dee6dd856e4ba9ada03980e26baa1e902cc2ca018857e01880b20e8872502cc0b2823a00603585ce73d9cfa0188e264539ea61a992ea08c9ada03980e24e7a702821a1ea2e58e4660d40d7018857e1c740b301880b203583a315f914e30892ea3a482d24e7890e0aee2ea3c4a0da4c140d702c806215f914e035923e1c392ea6b680e224398663c798625d18fce73fa58262440d774b8f1e17a40b3018857e0b28725018c0625ae80620ae80d6922858e0188692298882e0ae80b20188692118846e03591a237f82e65a58e3e3a598ea844a2162da8aea2bb906a3f1890e3c5802e00f80460e89c021138bb6349819d20bc062035a48a0ae858e018869220b8a630ad880120bc06203582ba1a491a20b99696386a12a2dca1111a4c062035a48a46880b237f82ba20b96962008e1a3a5858e392953270c8f0a08b8fc260b890e2448f169848482007803e9578f5a0da8a623cea06e7a9a05a1a487fa52a4a63807a01646987fa530482f01880d692291a20ae96962008e1a163953208b984d1e6d8a251e422f5d2912d035c2ba035858e0189811035c0b201882ba08b80d603f8dfe14e859637b8e3e394879a29296962009f560b38a9e2e585e234f8af21a298a2120882e1738aca80b9fe27a2a02639ca132373a16120be54293d80460628e668d6a56289ca87283f479b02c82ba08b8062165809603580fe14e820690d88020b38a6108bc22e018879a0ae422f08b82ce20b422f02c806203580fe0ae853a08b8096178882e7d58a625a58e1a84a8b62619891260d824e1a24a6307e82022e6818617389da1a298a212083a62988acb3cea00676a9ea609aa13245a4a6376380b67f8a0267a2806684caa0520bc06220045e3063863695040fb31b8b3902cc0620ae85e2922858e17897f601891a203580fe37f82ba5a588023a58e1a39280b254c9c322ed8db660b8cfe60a8e368aa8aea0678d262da80fe540974a7639e2a09780f9067ccfa0678f15178c0620ae85e21e6d6961638b1d178c06217882ce200469f1a28d5d178d7f601882ba5a588023948b9634f8aee1658096123848a32a838a0f980b28d68c561f785e1186c6927a842bf3fba02908bc2ba018859502ccfc633f40630ae858a08b80621c2923e0b28619018c22e02c80620af869e42d8a610afc2ba08b80b2018858a7f282be48f869e3ac8a611a7c22e1a79fc902cc2ba08b858a1c1923e18692d242740630ae859208b9d7a79d80b27f2858a018879a48f862a351479b0ae822e0189fca162861a5a4869f3c79fcd018c59275e9e7602c858a7c980627069fca14e867e0af9f9a7eb9136451a182425916e7f38e1a20b8a6108bc2ba1e6859276a858a1a7867e7948f3648f87061c280de12a80b614e9ea60978c02386a1122b2825e05b848e12283a6108822e9a04c037a9834e82386aa7be8c0238f8e4a3824f370ae858a1a797ea173867e98482e25d14c0352c903652f469f0ae879a300923e1c1862a801869e0379ea51a7c69e3574c030b297e91e6c2ba164858a1e6923e1c1870a3cd8f1e300867e54180b60378d4542dce1a54c4d4719f8f1e0ae853a605848e12283a61088d467e19e6e77f8e1a844816e097a6822b2822f08b90b64224d47351838a0e984aa3c782ba14e806279e9236451909604789da2e5983e3868e968858aee40997f632aa35a0038c5560fe54e0979ea9605cf3614e8a3e7df92360e9848d541dab26ad9da676b8e1a885a1122bb848e122838a4098c5632a97f5300c2ba1e6923e1c28706164858a18a80de3004eb31c287062bc8b9639497f5300cf360ae853a30080b63ab8e1a3ac9f565419bde7de9e6e7cc806684c908a20b550702d806279e9136451909620b9b5e84c800148dc0626a19e79440d4ae03f945d3ace0027a89f7e84c913679e4eaf18f8d5d300dd727549d82769a1327d5913612f9da128fca3e793825e7a84a3f09e826e775482f63a848e12283a610f811e2768b962e68aea2bb8a9e28f479b0ae858a173879a19f8f1e984a77d1e6c5ce0ae858a3cd8f1e1e6a916173882e30085e91e6c2ba16285923c795063ab8eb2173853a60584aa5a4818e5d1834e7e1a0720b49f5657f8062)) (q (ReplayFast.packedGroup 6 0x2dca0da1658eca992a57e1a2822e52e4113018807e39f8de23868f0e2bc8112512a275044c5be01f806239f8e1a3c38aee2ba8af20988b123508e522e6906a2a88a9a0fa85ae044819d0fac262243806201f8e7e3868f0e3788fc635084a2163807608b944e8c0868a0fa93ae52a879a52ca4da0e09c7660b98ed16fc07e0188e7e3868f0e3788b6a3b044bf7b98f427c24263018919201f4203018807e058cde2998408f023863e17f415f25a896e43f408f12f9dd501fc06201fa12201f80623a2826208084aa0d392060238de28b9902a4019c0260d408f08092060d3807e0188e8a098808e16f863a1f38d4212a8de260da48697f900617297ce00b801e156815e11b8161023c07e018906e018807e8488262018807e3a284aa0d3808e5fda4861a5d006700408f0d3820209887ce350806201f8e8a12a98865fda9b61568fc69218de28a5a5fe3358cee8aa86423888b0e1a582da3888ab60f8808e2be80ca05746975c3808e2e58ab517fde8a099a02912fde2a09c9e4d098c07e018906e0188de201f8e8a12a85fe0809b7e1a58af60d384be6198e5238f9c0209882da2a7426301f8af60d380623a284aa619a2ae2a78a822e58b0e3098ff289c8f561a78a621a88262a2b99411a8de2a3cb9e551a7c3de626426346982621e0469717f86960b682022a74697018807e17f820212f8a9e2868a822e5a2763888af62c344bf0188de29ce807d058e2ae3708e2238e83e2058406f7cf86a27a2a02601b84be96aa90118fc27e0989ea117fc2021658202156a6850abdbde71e85fe6c342030188de2859807d056c15a080a02a5f79da5080c27a09f9d8d056de2a5f79d4101fc06201f82020ab815a9218cee3358fc637e858e9e99b5a8898a12705a64638a8ab50adce52055415b01f80620ab959e022858e2a380c60a9815a2868a9d0abc2020ad806201f8dfa1f38d429218cd633d915a0ab891218f86962c78fc6088846e8888a0e1b2968e5d39c6256446970ad820292190060188e8233b82ae244807e12886964c99c011a5c06201f82020ad8dfa1f38d429218cd633d915a19985ce18f8a0e1a797ce30393ba09d94950adcaca1a58a8e0ad8a9d2a3c68a3c646972c8853a2b2807e01886961738666298869e3cb8a8d1a5caca018923e2b486963c64ad32b48ecd2c8caca283a6852b2c9520ab4a6354a882f40d95211a7dfa67f8a032763a7da78a42af080806201f8dfa128882e2b2808a1a78cfe2988d421f38fc69219c163358cee33d915a199858e9e98b620ab8b022ada5fe2848b220574b63921808a128858e0568e2a2c0a5fd2cec666061a4252b2c06201f8dfa0808cfe9218e8220b8ac92c7c4ca0884acb33f90061288aca38f9c312b2ca0e62146a38098a5e80a463f1938dfa35087ce9218cd633d9159080c63e08086a260d82a61a246a318f983661386e21a846935f29c79080c63e0808aca60d868a0ad8691080c2022b298364ee8c0e09d984d2b2c63e1a89835080c07e18f8062199820260d86e261342032b282022a8a0292a3d7427954a3f77a9e4a2f49e59283d6ea5af476b5d59d8e78a827a80a46971a893ba176869518fc0de18f98351a4caca28f407f1a4876a16ba6aa01f46977e68696802407f1da85ae1a4853a0188a0e2a3891216582962c78aa22aa807d2a3ca0e2a3a48640180623a0876a16b86925f893922a88b027004a8f283876a16b80625fd8b3a2a38aa260d868a06189122744b3b1da8a0e5fd85ae60d868a061891284f4a0f1da85ae1a48cfe2838f192c7e64e808807f2b2807d2b4caa22a7ca9e2b2cf2a3d0a0312a7e02a28fcf2e8224a0f1a286a25f48296165476b037869220b87061da87ce350806218f98369218cd633da3051dac0de63842eb2d68b5e635407f2839fc67dfa0028229ea281ea06a3838e766bf80be05f895e01f8dde4549cbe4a6905a1d8876a3d182ea1d6a055200c43e12246932a7880216b869228f97cd2a7c8021a497ce2a786a12aecaa24e44a9f5f386e252548031a48ad25f346931a488023cb853d1a4c6920b5975d1a4c0625d7854220086923ca98511a4cde230f8692286976a1a3a27638783e1150dc1a6f785427314a63031869d14fc53e7e94a3f0a686891a8dfa67f886a280c455b565855a7e9482f0378ead1a4cde230f869120ac0fe1d348037f39f86150a0711a4d56a2868a822ae468f286a3a9149c29a14942bf37b82bb20a9ad902cc6366d340630ae80b2018969620082be15d98722dca3b60b391a10afc0b260442bb02c80620ae91a20afa489155c90e4b642bf5a5857662042bb01882ba15d82be02c855517ac68e4f342bb01882be17a8c2224380620af8e2e14b939e99d82b917ac0620af8c2233f89161224527036844a9d742bf02c9695033d21e0339c7905bd6a20af9d8d02cc06215f80b1035ca3e58640b301880b2620806202c816e73d9cfa17a86921c38526035882b38992ea03998951a4c06202c862b4ba9ada00ba842) (ReplayFast.packedGroup 6 0x1b858200bc06e018807e876807e023802e01b983661997f615585e901fc0ce023834e00b807e01b80621c7865a18b864e038a6863c68a62411816215783a1033c08e0d3802e01f806e01880ce038c15a92140cf3c680ce298408f00b8062985802e01b8e2e308806239f807e0239d461c9402f01b857e018802e6df80e617a983601880e60d3806e12980e2018802e6df80e617a8f19039c06200b807e39f808e613816e2a8a9b5023c06e018807e039808e3f18e2e39f84a63788912243a3da00e8dc22ed91e632a8481039c06e38b806239f8f09038e4863a0869500bc22e01f8202018806e08b807e298890e389857614d85ae00ba775033c22e6df85e9023c07e0188cfe080816e2ae822d01fc06201b807e044808e0b482c23898de24ba8e5e87680e63598aaa9c4408f018807e0449b5a01b9b7e02385ea5f398363898de24ba9ada39780e23f38ca2033415b1298e26378a5fe3974113023807e01b8062044815a06597f6921834e129a5fe378a9f5065c7ce350870e2438a1614a8cd633d8d86456415b0568cfd058df8679b86a67cc415b044870e023807e01b806237892ce0568f1a9a18ec60c28d9a884852e411801a03980e215784ee6f79be287a415b01f9ada01b4113023807e0448d5e17a862a01b4113044807e01b80623789faa056411302380629cd81123c68de29ce85e9056c2e62dfa2cd023c06e38b806201f817214b808e2da96b1023c162018407f01f857e01b407f023834e01f806e129806205697f638980d5056c06e01f808e3898113243834e01b84a601880d614d983600ba77617a40d73788e09023c06e0188e2e39f8de29988ec607b8f0e2da85820b9407f01b8062850807e33f8f1a17a8e8a41b820a118846e389986601b84a60188de28ab8dc260b8cfe1b2986661b808e89c8366358832a0c996d9023c77e1f9a8ae5b69c625dc407f1298e7e38ba2ea4238dc101bc15a044806e1c98062056806e044988601f9b5a488853d01fc07e018806e89e8e7e386811205682025fd97e2098808e3c38af2035408f0238a1a08b415b044806e621806201f8e7e386a9b689ea62a056864e05c82aa836415b01f806201ba27a39fa9b60448e1a6218f0e83682a628340d73f18e7e386a27a01d8f0e3288afe8e9819635997ba11485ae9398a1d01bc06201f8e7e01b80d6196a295035c06209881125fd806e0358aba080807e98a8e521908d5e08d882a7bf40d701b806201f8e7ea6d81ee98a406f01b80de01b8112018807e05682ea080859203542eb39f870a8a5415b01f826204497f601b806205693922a68d5e1c8862e5788a8235090222008cf9080d5024129521056ce7e1c2820101bc07e01b830201f806298a85ce39fa9b629281125fd8e5235782ea5f8853a41b858e05685c50c0e6a216b42eb01b806201f8e7e2bc8df101bc06201fa62a0c0808e09881125f8853a018807e39f85ce27f8e1aa6d8d5e3c3868a17f8a3218e806e2a982e90c0c06201f8e7e8a5806209881125fd93922a08a9a01f8e7e3af8d5e1a282ea37c97e23c0946d0bacbb60fa42375fea029044c95204442033b38ec62daa7cd044c07e0188112080823698582ea2aa8e7e386a27a3c3a0da2bf8e1235942eb0c085ae0ba82360448262350807e01890269a88f160239496156854289e8a020f8a9410c0c06208d9b5a0ba8112098807e39f891293983029858e1a2874303283876a52542eb0ba82360808112018807e39f846e0c081ee8a5430301f85ae9a88f160b9983238686dd0bac236018807e985846e098890e01f9026244806237e8236128811239f987a0ba8a0e02282a613c815e386a2710bacfa25a3974e888959271886c90a5d1560ff42370808112098807e01882ea60d8236613863e0c085962bd89120a585ad0c0c06239f8dfa3b18666163815908dc2361658e1a9e8423739f8dfa3b184ca133906e1a284a23509026408846e0a98e1a01da12a3c38a322528fa61b2836616f896627e8a8a0c082350bac53a08081120988d42018807e39f8fc63948de22448ec617384be93985e61658e1a3c38a321209c4e32a83de0f68686a3b8c560baa1a21a2863e6df83ea2a986191a1e6e689c42eb24394ba24484823d683de62a82ea7b145e70188de201f8e7e04482023b1906e19984a212f85ce394853a292858e1da85c652e44bf0188de201f8e7e09881120808ec6173890e3f1853a096846e07b8a7e179859616b8e1a01d81360a98e9e0fa8f163488aa600f83629a484be186c5fe01bc06e78a45ff3d0861a7f145e70188de201f8e7e09881120808ec6132906e07b8a7e09685ce3f18e5214e8a4a386858e12f85c70988fc601f806227f85fe60b9fa67f89d8e78aa02a861817601680b645785c512fc1ee29f846e4eb958e60b86ca0d985e612f463f1a29b7e02345ff3d097f9179c5e6522832a54e45bf3aa97621a19ffe7b68bd280343eb3509022067411301f80620448e7e386a2069e78f0e2868af2))) (ReplayFast.packedGroup 0 0x7f15d806d00bc06e00b949a)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(2,14524141822477),(3,16868411287202),(11,30114126908),(18,14593809532568),(21,16386966265905),(24,31734200380),(27,30114139196),(31,15418440108604),(43,8318039591262733),(44,44911245),(53,4602448915673482402),(62,3418185298360854),(63,33309),(69,31864998442),(70,33484271257),(72,4403831274281687125),(79,7612285319457925),(80,30254930577),(83,15490517915813),(87,54625934),(91,3753621665647458321),(103,4512023977606616235),(113,16317441463973),(114,50381340),(116,4831699125557795332),(117,1966107460551843853),(124,2079102966554844799113),(128,30115176464),(136,66975412),(138,16246168177292),(140,8386818100983816),(143,14252498304657),(164,658832929005493176006617617),(165,6062590518172298),(171,3807664864129742893),(173,4491541852467825796),(174,15697892167847),(175,15283953684133),(189,10610549263),(190,2994527039927321),(197,33480356023),(199,24202294082065),(207,24336730668),(208,31854512684),(209,33476143769),(212,28642194053),(214,14872049183365),(215,34290911969),(227,27017947271),(234,4259435575464794824),(235,4258834878076049933),(250,8988468420646059),(256,8388405628270641),(263,47219261),(275,8777843493670038),(289,17486879742123),(295,5022840798737),(300,8595173534886425),(301,58782236),(302,55404723),(305,7472301440264725),(312,8636626986706594),(322,30115195958),(323,4296555239849501),(324,30783392300),(327,16929599869575),(329,43851405),(332,595841901650059670799327369),(348,30913940105),(362,6626779710703756),(363,12942928595084),(372,8315629300946989),(376,22994559117),(378,4294053624691587119),(392,2820049098005021),(396,2198555455567214698543),(404,8636830850306213),(408,7931629033045144),(411,1040916718848719933753484),(412,2263984174201907010218),(413,3898195769647506056),(415,16243074091148),(417,2301041413786298313364),(419,28095623305),(420,3807665209339877436),(434,55673428),(438,19733113246222),(439,16454877795985),(448,3392973869116320281),(453,16451656322694),(458,13217940185133),(464,1681503402617730513433),(467,58818588),(494,4476100939863124116),(499,66968787),(500,7755226538142373),(501,14038112418317),(507,2309849961116707397773),(513,7188490022304280),(514,23800914476),(522,58818625),(523,30102584848),(524,4006810752267677351),(529,17072545394752),(534,2183897761444019738),(536,24199113355),(538,33333232180),(542,4473985939682913308),(543,6414017338045497),(545,8741559342312136),(547,47270111761),(550,65061434),(552,2079102966554844799117),(553,9859946361662484),(554,32140280541),(555,1159160474498136983020172),(562,1116557592922965950154896),(566,1664564242525120511653905),(567,63823566),(569,4602520040993542818),(573,4259644478505179812),(577,7153549304070679044),(591,17280318675596),(597,10492577332614666),(606,3241023802980889),(607,72387552880116230099417864604676),(610,849633170413145303057),(615,15767015103157),(616,3970781748956334225),(617,33327464990),(618,24471686684),(633,11760318273576465),(639,16662253650082),(642,1182753950520361154056838),(655,2254040223951671818252),(664,34150096912),(666,33333756470),(668,2309813013807095421572),(669,11688644665709068),(691,4259152931316128401),(694,1749969175347739153),(695,12426413471971860),(704,62496963),(709,80960703484301877644254527805272213),(714,2356472129819516875793),(718,4276777338592369284),(719,16929599859849),(722,1750392626507691025),(745,8989155616196249),(746,3418941218897437),(753,849632958894326690321),(755,17549278085174),(758,23376048437785),(765,8283612747749018),(770,8072368540183188),(772,28476211228),(774,33350313637),(784,34267234358),(785,22279759104525),(788,25809714712),(796,16243075667108),(809,2263984174132784092328),(812,2079664646142489),(831,66699456),(835,23380213668425),(843,16789602859573),(854,50381358),(855,58818606),(857,8775229331048584),(859,5318266220830557223),(862,2272956331817454083722),(863,30922597029),(881,8810758510844570),(882,31861334693),(884,4474338759325807144),(886,28682484988441),(893,946246781074362158037524),(898,4602448914733434018),(901,8741214802251956),(908,4006810751319756438),(909,62758059),(918,33346375845),(926,4402985264509692548),(936,1967304213336971277),(941,66690159),(949,28507683357),(953,33479302861),(954,571578133124500900079280260),(958,1885177189232777915416),(982,17135624611481),(989,3483194928996356229),(990,785375704139084082193),(991,6020686059508620831),(1000,4493479059356990504),(1004,22962927590943),(1024,11055253888458266),(1036,66711580),(1045,813100675713422602774),(1047,1163827537165161588667027),(1050,17557209582734),(1052,16860475116169),(1056,3418938796685841),(1060,14177456380943),(1066,5439185762833),(1067,1006502623761195357706),(1069,32132912783),(1070,4494220683987227286),(1079,3608801554493612553),(1082,6676534802969),(1085,7436841672275993),(1088,25807576080),(1093,310051837503216046058445548164),(1095,1163827537165161588668051),(1102,7328126363509257),(1103,6677217972756),(1104,16860476164749),(1106,28501420683),(1109,23124058253),(1110,4277449768890357914),(1118,4472546355854873),(1120,5912985528313328145),(1121,2784863111100953),(1123,1019069876640339132393203729),(1124,66707181),(1125,24204367525),(1128,16243075667084),(1129,6626917680704048),(1130,4402140015747983405),(1133,7982875949593),(1134,2994524086612492),(1135,1551522360191070142474257),(1136,30118346828),(1137,9575450416527889),(1142,3826243860230861848),(1144,8316454741559341),(1148,4258025103364019368),(1151,2649308844859670951455),(1152,4402950633113561660),(1155,1040916718848719931381805),(1156,1885177543000644157492),(1158,513559127415428070661437969),(1161,49637421),(1162,25817020980),(1173,15490524482189),(1177,65120340),(1184,7931146248725037),(1189,15490524457101),(1191,50415165),(1192,4257778537069877292),(1193,2309849960703451027098),(1196,7048714606680713),(1200,3970782161138707109),(1201,17556546607275),(1205,2571693146255889),(1207,2820185056354824),(1212,4258023998990872621),(1214,2181821884291886100),(1215,4262747667444241),(1216,2180488036345503111844),(1218,4258022341267708428),(1219,4277238524682803354),(1232,27430795805),(1238,19737279241742),(1244,17553582010512),(1251,17556949260459),(1252,34290916044),(1255,27418237575),(1257,5046603687848586257),(1258,34157225131),(1260,24202295130649),(1264,1984685499435721224),(1266,16383071558737),(1283,17556949266073),(1287,3717731396597069839),(1288,2310066204542041168043),(1293,17139785609878),(1295,2051486117932719693862),(1297,2356472129820057943578),(1307,2356327778738331819682),(1312,30255717009),(1315,3392979916565015077),(1316,3392981027888591413),(1319,25807577628),(1325,8951012521705500),(1348,2356453376959772899865),(1357,2995352075776534),(1367,4041993195083563047),(1373,537784776899354872369929769),(1374,66711617),(1377,2356472129819521072666),(1378,2290930479854796317),(1379,4367838968524921506),(1382,923708835994545429002),(1383,31856085641),(1384,4402985266794541188),(1388,32002907853),(1395,3139339580075857195093),(1402,34129084944),(1407,14389661999245),(1427,2272450765371596149892),(1434,2069933214331347481236),(1435,1533938092928676369),(1436,2189638751208869009546),(1439,32132909705),(1441,31453435533),(1446,978832084474884267529),(1447,2546679335982764134916),(1450,25816277037),(1475,1178142210354561658458756),(1492,1966107460551842313),(1494,30254928581),(1519,1959073029287767474204),(1528,58818723),(1531,65110113),(1532,61429293),(1533,65126592),(1538,66707115),(1544,12859409),(1547,33484826325),(1549,65126446),(1555,33344790544),(1561,66711776),(1563,34150101016),(1564,32130551973),(1568,32122949799),(1569,30115188776),(1577,2069319526373253206557),(1601,3825820273374933013),(1615,28101927592),(1619,17280317884556)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3de42d30b680f603f81b6038961267aa22668daa560b442db03d8fe20f092668f18b1234680e21f4838e03f84be11c8a3a2dd82e20b680e658999e2155981a320837622090550f0c3c211c84bf12f838e03d88be0fb80fe54081ba8db8b4e44490ca9d098d10f0c0f60e388be03f9c62589438f3f880f603f838e499979a06d8916119845e03d88be12f8d1a03f99aa589950265d83f28db910e444a2b2498a4020f099e20c4a7de2f88bee155438f03d80fe0e3855b11997990e3c0f603f979a11784be06d891603d80fe0e3962512fc4be03d438f03d80fe66a83f265d838e54042630e98bbe09843e35ea80fe18e438f0de885e3de40f725380f623e434f21e884a214968903dc38e11e84720f881b6889834e03d835e9658f663e2937a4df955a5bf972a5b183760fd81669e59122155a0f69368d0e8f7971d0f8c38e11e86690e3c94e0e3834e10880f606d847e327866a3f1a2268d68f6651d971e5bf972a0f88d0e0fda5025bc438f253834e10881b611f866a3f18e528d687da0e381b63f1a35a1f0834e10892ea246a98e20d434f0d3846611e85410d3c34e156894e595455b06d89125c5434f1569666117834d1a2c91606d434f06da22622f94765ca955a31a86fe24596f2213834e251971e4858e528ac83ca5a3455b599973606d8912156466b1568581196cb128f186c906dc94e06d46435c8997e64c91ca66d41b711480fe06d9a1118fcc06634463b486951d06dc8fa06d891d18ac0fe67b45b3394857f606885665d44bf03f80e267b42d39869292446832603f88be57b840e0fc82d209444b303f8df506dc1b63268fce3fc87c21f684b20e48b3e8e444b306d8c9a11488be314a98a03f84be680433b0ce953e20e954110bc05e5a743e304683920f887da291441b57a95010f8cfce3fc8f66490433b21388665b2428b2ef80fe0c99905098c3663e984b1039e74603941b7253832903dd722038c0e211c847603d83e203f950103dc0e20f880fe11d8c9e98399fa18a83e203f80e2327a60e0e68d1e3558b1211d83a622f82623f1828a0fb821aa25910615f8b2a088876218b852a4e8835e3fd8ce606d821a0fb8d3a8aaa57a49b842e0dca2ee44aa96a22c88b69d992763b7a3fe32b896228a841a10585b206c82ee45c90e2418833a03d8c62a91462f03f99a915fc3e203fa0ce038847667842630388476098857e0f8462b0388476186c45e24945ff3f3839220d45e7279a42a6f645c703f97990f8c0e2327a60e11d8472833828a0f897025c2941e5bd852a5ab43e3038847251d80e2327a60e5c98d1e0388c9e3558b120f8828a1bf8476983839a09885823f192de83388fa9658f8a4de971e5bf810a0fd968e2398b290f8c28a34780e23278d562c4a60e11d847283383e25c0970a507971a52d89ba2b8927a44c93310a2c0e21178476150426309880fe038847611c95020a2826203f80e2327a60e11da0ce67e80fe08699e266a852a634428b09880fe038845e11d979906dc21a0fb81b68c88289098d04203884765c540e3038826211e85bf556858f03f9625038c2625208c9a11e80e2160d73615fc0fe68340e3098847a119948232688be2e0a3c64998542038a432156d0425c540e349990423f980e25c545575c980fe67e45435e680fe599453764b92fe64d43db0f6964514acfb290aa4f9098c94e09844f3210aa2d098c26211f84f214a962622f88fa8898536547946a544825114dc8fa8898c9a983a0ce22f853615099fa041853e62e83f2155837a09f98c5155c91662c453f1b8853d150d70a52796ae14fcef68d7453723e8c9a22f970266583f28d3a2263d995ee676452b03f955a14a852f03f947514ac4f211f891683388be1bf85260d380fe5bc452703f971d13cc8fa13c955a03f8523314962913cc26211480fe3478c9a3558b12983a0ce54099fa68499e23bb89ba31f810613c9a02a718f96a62831288899764638fb60de927232ea41d13cc0fe54099e204188be12f99760de807e09f44bf03f8fce3fc99aa3d99cf1114d7160f8d03a5ce43db40b9649098c94e09843a340b97b50d3c84e0deaa49098cd1e83388be0d383a22d98a328f1926623f826225c971658983262f6928a4a4924a35a911aa7683f246f94dd0e8c47e0d396260d39a0e0ca834e833950267e99e22d691824938d6a9008bcd0d3c0fe41097350cad57a684957a40b9a0d0c2e43a90440d30349f1d0c0e6ae6fc964d032cc8686780ca05542eb95d8835032c0ca034a1150b4c1ba66642ab31a83260ef427f31aa9da0c99d7509ecb3688e42632ac866a2ad425353780fe51942375e380fe596422f64aa8ba589420b57795d1065c3a64ab885665c4163157a89d056cb8254040e358980e25e64113165852222140e78cd85962818e2609440e30dd83ee34483268a2a2d9033c27209f9d39023c27a773407f0fc99a901bd2ae37440633138e3100bc06e00b914e018806e5f1802d018c02e01b8062149807e84885ad) (ReplayFast.packedGroup 6 0xc78caa502825a0058d4a724a5fe8d38e52245a48688f8f8a89c8d5a1c99f9e621850a27f8e961b884fe19c9f950c7c0fe2119a0215f831e4b290ce2d580f232a8d4a005802e211838a03f9c928d38f66356880e1b88291115c84603c80fe1159501214c3563e596a656ba18a1e0484f12b84a21da484711680f120ecfca27147db2d7a3bd0b6c7da0b640f72eb8dc503cc0f224480f503cc0f2352870b03f873600b922a08fc8d266a40f703f9c92242a8aa03ca8ae40d999283a99cd03cc0f635297f603d823e21189163f18d4a03f8d0a58999aa21e820231d83f20de93fe2d7a3524ae92be888910a83da2b2a318bda0c98bde838807e61683be37580f294e423f08f80f65fb45b303f9a0115fc0fe678423f219885220e80f63f1823e888a8c508fc0fe24599760de832608f99ee2d1913e8ad85b2678423f03f823e2d48b2e678a2d2a30423f07b832603f8d4a24599760de801650297e2203a2b63d9857e8d384ca1c2884e38f8c2616b80d608fa11121ec0fe65d486703d8845214c0f6163484f005a83d01fc31a01f43e307b83e1211c0fe724483b03f80f661d8016352802e200c0fe23599a91fcc72e1e640f72448d4a03d42bf15d82bd0a5c18a0a547eb318a34918eccde18e47e7005a6410fec0169a4407f0fe807d0cec0fe0ce419721d8195082d5c208247e30a88b391e3c78e52347db00592251f4c0364a047c3005a761012c01601247bb3f0982d1e6c0161fa478300587f11dac0161f9474f00587e11d2c016240473700588f91c8c01696646a7a4491151a8c0163ba469f005a1251a5c0167d6468b00595cd19acbba417463b2ee911d156cfca8d5452b17da03d12fc01694944b3005a479112ca663a8441734687b90d3c0fe0d343e356386810bcc0160c483261fc8f961b240f70bc8d0a48f846261b986629890362d7a3be4ae92be83da2b224299920dea4e261084ca03d80161fc8e520c4985a68b42f3005802e2359bc50b6c8d600b428f40d9991084c22614a41b73178c7655441b368480fe5ce41af599832655c40f73d98f9603d413704d8f7504be2221b2407f1cd82f1005c01600d894e33f401700580fe24c80361d340172538036682a9a601f812e0e48fde00581ae8d687da1f0a8de87941af3f7803612c8caa59a413f7baa03a2f4a04104bc91a005c91666a807e0f88caa0e2803600598ca115812e1c9955e63294fa1b88fc63509ada701a57a1129e7208799f68e990a104bc07e0e280362c6845653e94360b6807e3f18e4a00d93f638f8e526778c628d68e0a3e287da3b6946e87999f603b93c1005c07e0f8838a3f194360b68d023178caa35088be005981a65d9716634845613f83f21b587265408b5e94592ba4af92ca442924643384160c4a1e603b973e4d79c0667e8c568e989b627c99e1005c07e0f8838a50d82da3408d2a2e888fe1738caa0e981b622f876214e84ca1158e4a04f94064ff99765c598d254083f22d786e22d2a51672699ee4ad92ba4b281ae06c91ea44290ce40084160c4831a879a47204b80ee11299e226b828e084821e414801667e913647590d228ca78699c88924829f227d98ffe141897d12cc7da8d642db00d82d3a3199fd01fc94e00d82da01f81b6681961e0b497965c4803622f9c62a6299fd0b6c07e22f82d2a6996265c58542a629c6268042d3245807f00d807e682427f984938d01fd6260f8827e22f857e65d97160dea226680807e0b4427f09f890e0b643e306d803621142db09f81b600d82da68193f64fe961e6698e3e3948e4a382a2aa67789160f898ca5e5946e0dd9f4e67d42db09fa9a6394a98a66aa8c6245962600d88be1d382da441910a54292ba059a3522d4978d0f8cf8a1d243c32d4931509fc94e09f8036682427f253827e66a438f2d49c7509fe9a60e39626889803622f8e5265da8c61d3837a0b683f209f9106443910a54292864aea45e2f6a516278978d0e3e9a6589a22600d838e3d9874e22f83f257ba8c50e3e22600d88be8d38e52a31874e30982da44292ba94594ee675823e674434b55195fa5588baa57642db0fc932908dc23668241b73f881b50b4e2da8a1932908dc0fe5cc41b725380365fd40f798686c900dc94e00d40e303f95665ea9792702823500dc8fa0b484720b48c9e0b680f603f81b60388d3a22f838e10883ee0f08fc6889a5960d78f8a18a80360d2951e0f893f24fba36e93691061f3a486382950a33ba6f68d5434b9658f660fb80fe54080fe8db910e4a18d0e6784037965842238e834a8f7a0de3bfa0c200da2710d2cfc60fb80fe0e6834a4d294f697f944652b434b0d285550f0c3ee03f99ea53f81ba2d3a36e44490ca9d098cd0e3c2d203d80fe11797990b4c38e03d82d20b680fe06d88be0f09626a95a4310f0c0fe71896210b4c2d203d80fe15642d30b4842211f42d30b4838f0b680f603f81b6160a22668042d30b482da03d80fe22f85421609626540868a0c999aa65d84b20fc837a394857e)) (q (ReplayFast.packedGroup 6 0xe240fb03e8136012a226088890e92180aa3528146a5987ba08e83ee08886729218fc64f1862e51198a908eceda64c997e5049416636850e917a4da32f912a68c92763df414703e804a04da22624380aa342a82a9359122442823a0df8b463428136012a22624380faa0aa4d6448910a08e950a4ad912647380aa03c8d4a43a8d4e05195be5758bfe394a95e3e8437f64c8cb258d40fb0fb804a04da22624380aa66d991663099660e0a0b203e912666c91ce39498022d1883e13fa32aa9d41376f1804a02a8136159837e0d183f2a2b828e234a45e143846e4488ffa54a910a8db9a410dfc56604d837ea2b828e32ca8a90dfc56604d804a3528f9688882da1ee8fb648f87e6132a82a352828ea2aa6869178856449a26247383121fc881104dd03602a9a42352856604d846e54a8c063c64137012a98a22440ab02a84f222640ab13c837e04d80aa0128d2203ca12e21a8d42088a48694a8eda2cc93de66e8b5e93690ea3e19c4e582486b13c9bc51eac3764e944f31ea837e04d80aa0128d0a13c886a24388d229aa5b69178382542a22a4ad831223647ab012a12e0df813602a8d2203c8d4a1ee84f23508222921a52a3b68b3218b8673234829113cc136a2b88d2012837e02a8d0a35284f20df80aa352a8be2b68f1918bd3be97b44f384d83122628f190dfc0f25e2813603c977a2348d4a0a4c94e00b413700580aa0128d4a00b81361ea88d648f80f618b835684d98362b6903e68a40f7a62888d02ac0aa03d804a34880f2352984e298a12e350822224387ba94aa4863b6947e4d494da0fba4da82c951a639935902ac46e02a40f701280aa35295ae11b984d02ac2920df8d0a02a94ea515897a53240ab02a960a6458c760c89036673890e13c996502ac04a34880f22248d42088a52a24386722248222243a82a0fb804a342a12e3f1a486935912244280aa8c29ca24d895be0c4a1361ee962e936958658e40ab57593be62a8c7643aa8a22d4993664b80aa03d4893342a8ae25ea8a90a4c37e0128d4a1ea8292613a22629847ab226a2266f142930128d4a0b6923e1ea888e40f8d2259190ea2cb8b52693829268a488f23c8bae323a12e3e58be61ee8c2e95ea30e1f947aba62874324398650dfc0f25e2813606b890e0d2413701280f204da2260d24293322898e268407f0df807d012c88e0a4876201286ca22487aa3dc889aa29890e1d047ab1b2804a0a488923d98c5e1ea8caa8d3a2c620348930cca909223c6ca0a4833201280f23428b5e9458ade5e2431b0c69075203c0f22038349219c6fa94742930a480f25de804a1b28c5ea2b890e2d7aa76642480f420828d0a4c8660a4804a1b28c5e2039082659480f21982920fb804a1b2880e62d8b5e4a34867243829201286ca3528f1a6f1880fa1d950a4ad888d0a4c7aa352801600b80f20d297660a489a51b4c6d255d429303c93824e1804a1b28c5e3429c4ea598fc63d98f8a2d786e2945880e4b2840a433a44a0a4820e0878c4e5e9906a9ec47ab012862f35280f20968481115da522909a2d0d2d0365ed414758b80fa58d404b051889a051862e01286ca219890e317834a7138f6664594a20e099650d2c3ee31780f222483329a595da0d295b60e0a0b2394aa7688a94a2449957e3d087961ea9162115489331798fe571aa764668b525f58e52644486705180f25e2414718b804a24386ca05181361d0c86a29a8332234a50d051c14618b804a1b29c4e3d98c5e75f846e532414718b804a051890e19cd03e19c886a29a8cb2591467303c977655ba0ea5df4147012862e1b2890e31780f23428d4a06ba82a93581464488b52442a2ee08e989e575992e4668e523e8423b57ca30a64241af03c977a1d09571012c62e1b28c5e012889a03c978a24393de659aa764f88b2e2d499ba07799b1012cd4a18b86ca317804a11b984e03c890e4d4947e4d594daa9d8b2e2d4951a077950d012cd4a0b6923e18b86ca012890e04d8d4a6138a6a1c3a45e449a2b2317a82a0518b1229a903e2cb8b465919a4e68f832646683be28c823a06ba93104dc0f2269404b35282da48f862e1b28c5e03c8d0a012890e04da82a0518b2e2d48672546950e4d581dd19cc70e317a82a0518b1203c8fc63508b2e2d18b5219c8ca28d3aa523d981de46d963919ce82a93591268ac997a58b9a1e686919a0c983be28c823a60781af03ba2bd04dc6ca55c978206b947e04d979e3288e528d3a44e5d3413700586ca2d4a1ba203974e3d984ca04d95a1159d036159462f35290361599866352862e11b8a6118bc6ca3178d4a18b8ca261b832689790ea0dd91b644891262c48f6683da2b23fc8bda0ef8c4a25c80ee359462f40da8aa43a8b5268b456703c97b5115c4fe15940f303c884618b431f89b889103cc0f22118d4a1c280164a7802d03ccd4a211870a0c78d4a21180f20d197f50c7cd4a211831e1c2438b8068f3a819431f0c78fe221197ed0c7c4562118d4a005802e75580f203f8582) (ReplayFast.packedGroup 6 0x32181ae0e2989a044453304b870611d84ca9c888f612ca70698da0ce906a745021c7821da8e7a2098822207808658043d704b870611aa3c63218bae132803634e81ae833899e159a33613287069e083d69d1450f2eb84ca1d383fa84d83069e045031c1987e394a41913cc02200c87060ad987d0f2c12e132870611d869e98d987e906808683383c9127cd3647f81650f2c12e13287061a8a70e9c187e5051c12e1c18476a8d8d1a38f846a34e8222965a4863949ef60518be2a198b15051e3c600d9f5605183c910cc752a0ea1e10f2e3c63218f0e9838b6e86281ad0dfcd1a3218bae00d8d3a105a1b236a8f529c394221fb867906bcd1a321803606b801e0df438b2eb803634ea1362f988629cba4b6a4d85ca82b9d2106bcd1a00d8d3a23281ae19b431b09aa569093c0220fe412f04b968e525824e11d846a564974e5f392d6301981e8339825093c0aa60e412f09380360c6846a11d8d3a04b890e0d2838a0e8947e5d997b6326a3f23f381023bc8f665e28ffa0f186ca834a98a14c977a21b88d276643c73448326986a3ca4c8927d0e2c12e093847611a831a243834a34e838a326a3f23f383163d983c6040a2561b28bae346a98a14ca40e0ae895275b886e19698a90f1e3f23d9837654a94ba3bca4d6448912a44ca0f649d933a98686ca346a98a8f194ca2c4886ea158bfa2ff8c7e406950e32fa7de2b595190e2c9c6188810240b89f90d2c3da515957256f8c9a0fb8c0658da0ce98383890c6c24e04b834a0f2846a0c683c50f2c46a11d83da515960a57c9572592a45e2568ffa4cd912a58e8eda4328ee68f79636471962d0d2c24e11a847634e812e0d283c6326a5967e78f6625483ca04084321b28d120c991b6893978110ccc9a346a2268f1a40e1a39d6e21b885664243cb53694ba1b588bd0f1c3c604083ca5e097665ec86fa0de885613f986a23685690f2c3c604083ee23f89f90f1d52627994ea51f94da52e8fba0fc88150d2c24e11a847604b957251595be201a0ce127962d0c6c31a11d846a0d28c9a34e88560f186ca27c84320f2976625486d10f2c10221583ee89791268ac83ca0ee8bfe0c8850d10cd47e54a9f5e52e434b57c9572515964a10c95bd0c6d78253698b60408659093c24e120890a04b824e1208846590998a548810221586fa25498a276284fe5269fa10a3c962120424f093812e0a380aa6198a621168f1a21a894e00b889299486ca2e88d126719a665eb942650b83f23fe8ef23318c0634ca6e225682161ad910a496912a44c85a616888960cba3124ce90d61ae901a1408c160c690610a3c24e298845a04b828e0d297ad0a3cf1a619828e699998a10ccef2262428f012828e20383462ffa8ae20fa315093d012116812e24c84323f8894e24380aa00b9ada21a888e548998a88986ca2e88d1209383f25eba0b234d904e63c912244a8c064cf84fe085a312a3986aea6a8ee222785a228b9259093c86a62f97864f593da26984fe649912a25490ca8c49e72a39824e3ca81de21999ad10cc45a04b890e13c983610c992644991cea3a894510cc0aa5eb412f04b846a11d955a51d96665b181020dda50644a8432432971e944a0ce2d3972104bc9a2243885a04b84762548c9a7e787f255696f226aaa4d23ecee64e448bf215957504bc90e4dc885a32a9f9e1168fc61fc947625496fe59997325bc89aa0fd83827e88b5e20f9c7604b96d9216d03224384b611a8476350895221688fa04096fe1fc88be5bb96c2598885613f821650f8c5aa8e48fb5519556550953a23e952d27ec65a63d462304098fa5ed862269a49f33e5a2223f2a251196c376085a3f6449912a8ac90ca0aa865a94449e72208856535485b519945a518945e51c83f621649e30dd91268ac82a9271e5be54946230fb8216220862126bc4fe95ba9d6a6a49a762f94e60859785268c97e5cc4997243897d262d18a649497f40d973925ec90e40c49632449865252d83a02a968d251c0aa698485b3ee8859249d7ae0129665240da62671a5b666248ff0dd986a831842923ee8ea08591d1137cd0613748e732c97ad18bd92e68b91ca65e44df2d193150f1cc6a0c9862e92783c50d6c4de00780363218d1a0d6837d236d16643e48bf51d955a5bc96660e095a922cd9c6699998a65091ca590489300b888f67188d2650486b1b586fa52c47f31b586fa51746738cfa0c68fd43c751f97825d981020de931a94b83c518bd99246697b5188cc8283245672a49301143c81662a44f329a998912dc4b65cd43a30e897b10e2d64a56f945658b85e658e437f265866d08ee0c285041afa68930d051ce7e19e40ab03e80f2269903e05180fa02a9a3e11b8f5e549414706b814603e80aa29aa45e54292b640f9a3e4ec964506bd03e03e90362439a69051c89a03ec0aa0128bae03c8d4a323813688982223f1a48624380fa5e893824e197825e2977a5d981ae1cca9663d687ba88fa4da4e491e62d18622a43923e5d387063948b8a))) (q (q (ReplayFast.packedGroup 6 0x4d804a01f81ee11e846e021870e3f1822240a8e3e394821603e86ca5cc8d025bf955a24983c25c7421729f93d21eea21e5639ef619e404b021804a01f846e4f4821611e8135085cd22323807e1c381ee29f82228d387ba194a23e0f8413704d89a1012c07e11e808601280fb03e8891012c07e11e831601f847a11b80861c3894a0128fc6088902a30896c65bc86d613faa4e556404b1b2807e11e846e268804a0d6838a24941af59c868104dc1362244183278a25d021c07e060846e11e986612d890e02a998a60d9a6267197ae5908fba0e0885e91783f2320aa2e20591260c48086252418301f847a00b84ce12d41477bb878e1e487667ae412f330a65d044cc92869a5e69c2aa0d039e5e69728681021c4ca098407f04b811208e808601f80e611d890a8fca98a3948f6624386ca0d291b651f978a5ed97665e78ffa3bc81060f140e701f808608e812e04484ca1c180aa671952205183f2005a652242890e39489266999a262d698f208586e23bca7b61ad81aa16685ad01fc0e604b808611a811201f892e132a22613c83fa98d8501039c23a02a807e021812e04484ca671998a54896420de82f24dc9a663fe8fbe12098a23bc901a4cba2b26168e52689407f0218fe208e812e04484ca1d8853a24c83a639488521b2804a2e88d1211d998a6899522509942e31899c60fc8e4a38f845a2498d360e0a0b24489126442a2ee83d91ce01f832e1a2872e0399a663fe8fbe562925a22e881226f81820c740e750c942a3f19c4e8aa8b2a382a2723bf9a49021c12e06b811200582920a384ca1c180e614c808506bc1120a383ca0a3812e04484ca23c87063218d1a0f581ae302850d0a4c4760a3c7420a3823a04b811213288f211680aa6719a6266297ae0e0a45e448912683d91ce0a48bae32483561f083fa3e6838691ca7810a4cfba13287061b28d12319868a1cb881a13ea6c60f7869d08ec12e51d96fe08e829211d846a0be95590a4c2920c5c90e26842935cc823a51d811204b96f20a48482244897d0a4d6fe39488525c786ca2d5845a989966508ec97a12d97365bf812e04484ca5bc8fba08e955a320885e0de846a59983f6059a58e4498312098d1ce8b8874d08ec47612d41472428481044c12e0a48262044847611a814657594ca645977a0fc8e5264b842662a41470a4812e1c1811211a847609880360518e52243834a0c8823a51f978a5e7976623481061b89d8e6269ee508ec2620a4812e1c1811211d846a0518036243834a0c8823a32683168fca8ee3948fce38f8d3a0fb83769a5a25e15986ca448912634687ba442a2ee8ac837e234a30a3fe917a22d840e345872e16681aa1478a7e19e8dc2563a19a39f98da10e85e90dfd4ea1ea99b1051c292044846a11d8c9a098803610c814655c97825e288d21c041470a4811211d82620fba82a0df842a44891268ac839e0c8a6961eaa4fe1b281461598642833862e66c439f8bb910a0a4811211d826257c960a627a3721b281465924113098829204b87060e78416242856a575994a645977a243a076044456b04b87060a48416242839e09885a25ec978a0fc8569168c12e1c18292105890a0e78262168890e9a5811304486c9168c2620fb812e1c18292105890a0e79646582856b234a6061b2890e04444170e782620a48416575990a65294ca645856a11a977915ac3f2320885e917a49e449a58e1b2a2b20c4a4022f8975a64b4417105846a55c97825ec978a0c8837a4be4417a0a837e93591268ac856a0c887aa93f88a6105456b57c964696d96090dfd4565368cb253a42630a4812e51d96fe11d955a098846a0bed6660fd8e525c784265b142635bf812e1c1829251d8476098890a59983f65b6955a5cd887232080365b186e20bea58e80786ca0c487a60df9f39098d6da556973621c96fe5bc82621cc86ca8299822804456793591268ac952a59283221eaa4fe68ba0ce69044d30c88c8221c8671105da3e8339a290e7c4760a4c39e10582925cc441702a897d0e7c90e105839e13480aa26844d322c97310e7c41604b839e2448e5213480aa650998a67188e659044d351d96f25cc96da5bf955a5b196665c78c7621082164bd441710584d202a994266299c6699a37247b91f688c99265eb8ef262844d3268841704b8706088839e244a4863d6841602a82932238291105d4765bc97325b696fe59996c62d7873208586e27a1a2fa806439f10589120e744cf02a888d0e7c39e24097ad0e7c0aa0e744175b680aa650439f5bc97365b6966696d96fd0e2d7329a596410d6d6da0129941039e3c6a6284ca3218bae34e835a06ba0ce26780e60e2a7820e7a4190e2cbae1e0a1369d181560e7a781044cc862fc8d1a36ea3c62eb803634e811213484ce0df8862a3c83960e28d3a833a7810dfc4ce8f18c862eb841686c8d9e36a8fd63d48c1a1478a0a0df8d3a833a60e20ca129044c03606b81121598be10e2e09e4c3867a2fd85c90dfc37e2dba3e5044cd1a) (ReplayFast.packedGroup 6 0x999d3d09bc26e1c6408f776828202347530d28cf91d2cd3e9fe47432a6a2351cdc1be1cd801664a473703f80165b6473316395491cbd6ce03f990d1c7c8ee03f88e91c6d13a776825e78c470f37b860e17091a11c1cdfa87f46eb00b86bb20086b91b8cdfa1ad46d73739db91aec6ba5c546d323599c51aec8c65bf45cf1549fa50b0c5ce0b043cb17383c90adc5ce0ad46b71738a55098c5ce09846a32b3923d039c0e648f404b173804900ac02a48f403f00f923d09fc5ce09f469f17392b11a5c5ce87b448717384851a3c5ce4b1468b1739aa11a1c5ce6cd429717382951a0c5ce57f467b1738f61053c5ce05343a70e9923d19cc5ce456466f47c923d199cca648f465f1739f69196c5ce450464f173a541192c5ce46546471739155190e1ce48f43cf17383cd139c5ce1394637173a2590a7c5ce0a7462f173a101189c5ce8f046231738695183c5cea5c44eb17384e9174c5cea6445c3173a4f516ec5ce99a45ab173a051169c5cea3d45a3173a91515ac5ce1ba41e7079923d159c5ce9844533173a4b1143c5ce9804503173a56113ec5ce86544f7173a15513cc5ce85144ef3ae923d137c66648f44cf193923d132c5ce13d44b7191923d127c65e48f446f18d923d118c64a48f445b189923d110c5ce13b443b173871910cc5ce1c7442b17385b9109c5ce17044173af923d076c1da48f440f8338c9a00d8d3a2dba7de8f7a0de2708cce1109db28ba883a9988e52885872646843e3483866e48f41ef07b923d0b0c2c285e413f04f80aa5cd43d73898e590f2ce6283398dd04fd9c2235972d03dc3ca03d86061829e5e7988bd277b408746a80863aa8a3e1769eda2f49ffd03dc13e1879de5021c08603d9de50f2ceaa28f860e7c3a07e2f4a091078ce960cb402b00a81e10c0c02a0c040d700a80d50f1c02a1a143c300a964d0eec02a38243a700a958d0e7c02a8ab439b00a8a710e5c02a97f41e700a81e50e2c02a0e5437f00a8e4d0d6c02a936435700aa2710d2c02a8aa432f00a8dc1014c02a014431f9fd9721090c03e48f802e12d88d609042db12d82da090431700fa5310bedf8a7e4860a7d2405b00f805a48f42f3185861e77e42b76fa867d0a4c1be1cd428f720a39a6e3426300aa1ee3b18db239f8e09090c89a671423b00f8ecd085cfc63f3891d00ec03a07fd40203f937907dc1fa19f41470519491077c4aa1288a7e16a403b00e81bf00f874900ed3be00e803e48f802e238937900ec95200f923e12a84a2009804200ea59d057cd86978415300a9c01013d92a011c0fe5b6402b011802a0e68da29768c868f18d1a2db8885011c216502803e013a5da36b8d92011404f0549356013940a00f923e36d802a3648f9e36b8ed250581fe06fa42e7984153502847a976404f502a5da11e9356502803e48f802a50ea5da36b8d923b1a37e90b941607f81be3f99e45011cec68df403b11e81f500ac02a506a5da00a839a36b8d9200d8b760578b023b0829a0aca6a2468402b077936a011803a00a937e0c4896603f83260c893f2a3493b500ed34603f934d00ac046077839a259802a3688d9200e823a054804e4dd936e21d81020eea2b24af82429f28e5d090d43229b87d9013c03a00a81de08e81520118dae36d8dbe3688d9203f938a040804d08ec1de00a803a0ad804636b8db636f8da2364937e03f9e3e013dc3201181de0e6896600a804ea8da7ca0d893e67578b5a4fa8b667584047011803e16e802a07d8dae3648ec6090874a08e858a1c7424300f923e00a8d9246885d200584f5085c0fe4df41df08581de11da5d9077c1de122423b36b8046170867d077c1de32a839a25b8dae25a80463688d9200e803608e82429398b0e8358d523c28fc62e990a29de8ec20988d7e13285c2468426325b8bb20fa867d08ec39a259896e93241df32a839a00a804607d81fa00f81de085cdb6117a5cd077e60e12241cf2a8a21906dd9a2665897666641838f19946529417b5f6818203f817906bcb2e32d418359e88c259d417b23497fd03dc5d67788bd2786408718185ee7b58bd27f9407f02a8995016de8e6d391e1012de8e88391e100fc94e01f8462021807e11b847a00f804a016802e5eb9a3a5908d360fba25e448888e67180f66998ffa04d86caa62892d04de0f6442a0e22948bd903ec3ee915a25d03dd43250a98f205991862439122692998a83d8cb2650a22607786ca4e69a25016c0aa012c07e11e973200f807e11b96fe599955a137972100fc07e11e846e0218fe209685ce24c8a4a012876203e813600f97ae6719a6659083ee0598ffa448910a83d80f61b28ba23448c6a9278182838a61a2f6849e016817a37581ce42991de48b898204389de562888900fc07e07b870e88986ca243803e13298a660e403f06b803e98e83f904dc0aa03ec07e11e973201f847a268804a01f870e07b8a7e11e846e021a2261b281b62438d025bf955a59489264df96c6a2893165c98b52077971d012c07e11e8086)) (q (ReplayFast.packedGroup 6 0x15883b224d958109ac14a0369d1605e82060009c9e045801674185d61379d323739bb601e89da128a82e6de9eb645c922e2608a5a2869d25052dd2e05e40db05e8206045801600189da036828e6e39c82767807a48e909a09a834ea069b5a096825e14e814a0a89a9e99b9b4909ac03e6e387622eb9a024108f81036c17a0818002045801612880da73a85d600f84c20b781e79b683b61be9819036c17a0458016036920207982ce097c4a22ee8c323078a22a808129079cbae5478206045801600181e60d386e61b1823a63141e70458bae00f84c209740db05e8206000809604584a2175803e13784c207981222f482de036a82e6ca9eb645f92ee1b58a5a2869ba5036cbba6a283b609a9b2a0369b86153a6da60643b752586f654042df2ee8c32307812a0b38a21081c00608141e704584c20b7412b04a81e50b7c03e2eb85b2127425f1be86fe603417b05e8bae1b285b25ca417b37b811600189da12383b627680060458c1e30c817a37b8a220b7828e005920213181be048845a0008e720b8844a6e89aba102947609780de6d9448f0b7828e00592026c984c606f848e04844c771b84ce17b80010b7c6be15e417b04582de567817a131828e15ec57a0029b2505ec1160b7959e001823a0058bae05e857a16c46370029b061529a926bb45e3005869115ec28e00283b50b7c11600580062eb81be00f857a03f817a68099ee0ed8bae03f9a02002828e06e80ae0b79501176db1a73d840a6eb457b2eb972a045801606f89da048848e0ed80065c8850f28680ad123dd166c98c463738a66002852a0a3845a00041bf06f84c64808122123861e6c944c72eb972906fcbae05e848e1b281bd123d202048861e0eddae22f49b1106fcbae16c41179e9811505edbb66c9840a74141170a4811600f8179045cdee15e81be04580062ed8bae18d802a39480023eaa64a03d926505ecdeea3b857a30ea0fa0a484c605e96da082c20a6ed8792739420b1e587ae6e6417b04581be15e82921238c1e2768bae30d80fe05e83b63fca6c905ec0fe15e8c3a83e84c62eb8342000817a15d8e52948820a9b29ce5131cbae48090f658f417b03f8bb62eb8bba1d6817a13187da648872e0c988966e544c703f8bae23484c657d886e6e6449fa048c11123cbae6e39c7a6be828e72787ae10296d50eddbb66b79d166c99d32741840a5d4431b6b89b261e29b0106fcc32307a7a6288860e162803e64f41170ed9d2e95f809600184a230c8c1e9e98a22a478dee15d8e52170849e04582a207680e9045e5f62eb8bb63ea81163ce8bae74c9b6e0c69acd045cbae6e39c7a0a39c9e1eb9939001c006123811637b85c1045c48e00187e22de8ce23338ac2143860e394811606f97f5123c0061f88b7a2df8ce2333848e1768ac200584a23398bae30d8c3aa808076045858a1ca906e00b86ca40a800217b87066b8a772268a1e60c9986d045c02a04545db00580061f88b7e2a8aa0a16285d9100dcf61009c79176c5e20d3448f00580061f8848e1768aa274b834d176c48e00087c600185020058ce23338ac200a8dfa188448f00187e22df8ce233385e22b087a6019ce42071402b00a9b0e1759af900ac5ee1769c79001cce233380062b084a22ed83a600f87e22de8e3a5fd400729289da1288bba30e802a123813283e803e11b800212784621378bae2ee8c3230d8c3a307a48e1f184c21f980067219cea6ae8066733400737380051f9dc8e7369ace73d80671588289001ce721b592e24b9a18248b8982001806616d9ab22259aa5123c03e1f88b7a2df848d1f8cce230c8cce3078ab22ad851628847db01195c917ec2ae6be85fa6b947c316b803e97a80a602780861b2426f09b98e651f47ab1f1a75916ac5aa33e40eb30e8c322ee80e91e9cdfa02784410bcc2f24bc478f34e8bae34685a51e0e81a6c390f651042f30bc9e461849f6d169c4f2169a1f610a477f3a2873114dd5d6532977a14d99491dbdd968fb8a75146cd6e14640cb34680c91c6d00a1c6476b9958c7110bc76e10b44a7a82803d036c4a6036415712a81551cec0961f84733109803d12bc4ae3d5832d188c84e18843c700583c51b6c0fe24c972255697260a196c608986da64045df34680362f8a4c68f9a18a7a380e5087d8ba087999d0bdc2f6155434f000830b0c285d617c9c8d0c2dc7a1779cf50bfc9360a2873222085810a2c9366064197468864e31c406f374834e01b819658840c728c8d1e031428715f971d09bc25a42498e66e440eb03a8051099c0361e8877e0d982fe97441870619bca6fb860a6f7418706185fa1859c8d061dcf61809c79033c3665b494c6648991e64692120a28b427c6408f02382860338266753408f09b808d004e182419873a1cf801235d85b5036c1860368051033c0ce44e828507adcb61db9bad078da7a69f8cf9033d13a033415738681e1034caea07a40c7031830a05540c703180d109ec27a42f950a49aa0f11c6cd4283fa485099c272) (ReplayFast.packedGroup 6 0x1668c3630e883633a8ce22ee8076389a1c6069830209c427702784a224d828a72d84de1668c3630e883633a8ce22ee80763899cba8718e76069830209d428b24d803e0a8424b05e8116030803e02287c6005828a000824a1379cf67239cda72d89360a8c89666a428b05e811603084c200f808a1f180160d09cf67239cda72d89366b6879e70a424b1288006045808a1f787c603084c205e9ada09242776a99b52158969909cdcea6c39ab273f9b5e01c817615889566b28655092c59a4a8803e01d8242286824a6c19c727339ce67299c1273881762578dd63d28e76622917e255424b005824a0a2827209d9aed0a2dc6aa74889621e96dd09dc93609c9c0e7089c262258a5e66642731528289092dc7a73f8f3273b4243005825e0909c7a6c39c1a6ac824a73f425f6c19c727049aaa738824b05d854e6d1424300f824a0909b01092c89609280fe24da9d25b7424b5ff9956a7487fa1589a95090dc6a6a99c0e72e827624d87bd05ec1160308512130803e02287c6005800627684a230d8c3a118845a1338002090883605e9cf67369cb66c69c2a22587fa65797e602b85522869acd090cc323078e266dda78a19d872505ec03e30d8c3a20d817a73a9cc672a9b0e7068dce05d8a661fe959a05fc0fe65a417b30d8c3a20d817a081826a6c0817e6bb420772b9c2205fc896124417b6c1826a73340c3045808a1f187de030813337b862104ac0da6c39b1a1829af9036c0da0eb9c79036c6061879c8d030c11600580c200a8002022809e2ed8bae2ee8dee05584423948362036847609040db33997f6117a831030c08a0278116005800612880c274b834e925818e09782a20b180ea15daa09030c08a1e9858a02287a604587c61f780161288bb60309cea7419c7a72a895e3758f4aa8080760df85766ac9cfe39a9c1a35b8249030c08a1e981161f180061288c3230d8c3a307aa028e8807615d8a22992873a00085d671a9c96701a9d26d288961aa98ad022c116005800630d8c3a0368e021f2812a022a0fa030813205e820674b8686000834e71c9c6a15d8e5208ea8922258836581887e57d417b04c80c204a8116005800605e9afa00a861e000a64a723417b3078c320228a2216280c20b8843105ac5f217b9b1904cc0c20458c3a022a0fa3078c32288812a005800671e82e21e040c3045812a00589da0309cea71e846211684ce6c3800273d8e7211240c304584c200f80da30e808a83e812a1f2876203082069c7800271c9b8e71a9a9ea24889657d957e03f884a09c842d030cc3a022a0fa04a8006030845a0d09c726e39c827239afaa248a66102954d030ccce33a8116130803e0368c3a022a0fa04a87ca1d889da3398ce200080c213382de6c09b066b881e2225805e0ec858e0a340c371c9b8e71a9afaa2488961029545022c12a04580da1f280161d8808a5679c726e39c8271e9c6a01eaa02130834213780026be80bb225840a0a3408b04a80da3808116005808a18b9c7a723834e18782066be408b04a811603687ca005876200189da00f84c205e808a000845a0819c726e39c8271a9c8e6be840a01a8a6631196825c1923221d90e60cd408b276811600580da04a84c205e808a1f28f661d880061288b9e12681329c7a82e71c9b8e69c9c8271a9c8e6d282ee01e895e2258dce05fa06245c91ae48b90624aa8746261898203080ba1ff8f4e2f28bc22938cca101828d04cc016166803e1d889da46882de6c09b066b89b126c6889601e828e03f840666681320b5825104ccbae00f80fe6688bba99795f604c805205a90ad0a3c03e0a342df00f876205d82de6e89d0e7339cae102806a39c889616d96f659d917221d89050b7c01600f876201c826a1769bae7369cb6225828f5bd967621d884a0cd827300490d909acdce299852a311417b00f9c7a0b5872504ac116036801627684a22ee86be05e826a000828ea0b85160c2812a28682726e79cea6d79cf673b807a3739eb6296988e45c4273045801600086be0c2803e1f280060b7889672b9cb66d49cb27298a5a09c893653c42df045801600086be0c284c200f80060b789367339cd29fa9cda29694e10b7d7fe1be94dd0a3c11603687ca005826a000817a00286be0018bae30d8c3a6c09b061789ae2468802a225893608e84c266896f65ff832618d95f620d81324ba426b05e811600280da380820609a877a6c6426b2ed81563c99b1d05ec11600286be0018cea3398ce230e8cce83e817a0819b061789ae2078856224d83b29929b1a182803e130958105ec11630ea0fa3078c32288800a1af801600184a205e9b0e43d826a0d3823a01d873a17a856a56e426b0059ab2731856243d8c3a83e803e1308942560417b3398cea04580da1f2800230ea0fa0028ce233385d6130817a6c09b066b881e222585620ec957d05ec116005800217584de13085d600f86be052cf3a1f940db05280da05e82060009c9e045801674185d6130803e6ed8c3a09a9ade83e9ce6)))) (q (q (q (ReplayFast.packedGroup 6 0x8619d2e2b0806a116800201780736c49b0e6c088969ee405f116800230d8c3a20d8ce23338bae001a1862b0805e73a8206733405f01c8a66017406f162987101acc3630e88363388cce2eb80068619d2e2b0806e02d80c21fe806a1879cea299997d01acbae001a1866c4997e25d9979017c03e18a81d242c92ee1b540573388cce2eb80068619d2e2b080da1c885860158e0241c868a8648762000805e6c49cea6e89cae733806a02e405f00f8c3630e883601e8a660179cc672a9c1a04387fa05f405f30d8c3a20d81166e69ca6102805d045c10e03f840a65a9b861fe9b95043d6825c1884a5b9407b00f8bae6c19b0e6b89b0201e889606d80fe0a340db3388cce2eb80068619d2e2b08cea339a872036845a12d80020439b126c19b0e6b89b0207888960ec91d9043dd2e3388cce2eb80068618ac203684b60158f66116800230d8c3a20d81160439ba26ae83b2733410f116800200f8a6609a858a2eb811e5a097065b9810e2129aa9047c0fe3b5832665aa24e6014117333803ea1c8ce22eb80068618ac204587da130811e299954e03f9611047dcea72b9aba7089cce225855255f41173808762a3b40db036801618340dba1c8c3630e883633a8ce63388cce01b80b603087fa03690f61879ae20ec81e1036cbae001a18655095e63be81c26c440c36c1861e73140b772a861e6c0406f706861e6bb40670a780e9015ccce2eb80068618ce22b081be00f845a0158001017c8965be40572eb8006861805e03f99ee68099aa1e18055017cbae001a1865caa8225bf8057480889672b402b05a9cf617d9b0d004db261879d31001c292001400ba07a99e54040072eb800691d8e061288bb630e800a2848a0600a803e0048fae3e787de1308e3a87983a6052805500ac0063818bb613d8066162802a0558402017817a723405f18280c1004cbae91d8ce23338dca1188abd002c00a0048bae001a4761288bb62ee8c1e28487aa1d6a39201b8dca26c8076178806600f84c201783a601580023898e3a0bf825d019c006372806613d406f001822a02c800608a9d2e3338c1e2ee80122ed800a1d68bae28487aa8e48a0691d8ce20d3803e13086a2079805771ca89216f400b0048bae0018c3aa2c87c6284a0fa015803e130800a04580d9002cbae001a476130803e30e8a1283e84a22ed800a02d89b20e99b0638e806d02dc0062eba4761308a0602d40db71ca89256495f2212962502dccce33886a200f81e5017c46e0d08229015c012a2c87c630e80062eb8a1283e8a062ed8e0627684a213d853a39485760df8e421628e6a036805e00a81c6015402b2eb80020d389b200a405f2eb9b8e7279c066a7a89212580b6017811e59195f24d9963e4228f6e3da8d8214195bd036dc727318bae182813226c9cd9022d9762179625004c0121af80da02281d60d080022eb800691d84a22ed83a613b89b228480760df8e26090a1a5075cbae001a476036808a1288bb60e98c3630e8e2620d408b07580da00f9cc6729824a11b808a00080fe0a8424b08a8005075c00608a8bae001a476036803e00480a62ee8a9611b81ee00081d624d95025c599aa234889648a9cb21e682820d883de6a941d72eb800691d8a96004824a73d40db00486be0018bae91d81d603680c21829b0e2a5824b3cf9ced075c00613d80121af80672eb806504cdcc61819b05030c0061af8bae91d8e062ed834e0369b1a2a580570558055004c0060308012189813200180c200484f62eb9c8e019c9b200a8066000401300f81167279c7271e9c6a72387960d08002225991666a871e13091fa600884a00441173728115030c0063a980c271c8116001813218940c300180c2189813205ec0063a98bae91d8e062ed834e0369afa2a59c8a0558f2272540c33a980c200f800605e9c7a71a822a11b82a2000417b0458005030cea600180c2045c46208a40c324e9c79022c46e00088965bf400727680060458762005808a1f180c200f84c205e824a09d81d67209c7a71a82722999afa11b800222599aa600871e212801247e427367b80fe5c841d727680060458762005808a1f180c2130817a092827600f81d611b800209c981a03f968d09cc03e158828a67b82c609c9cae6a98a5a2869cb10b1dcea6ac8a5a2869ced0a2c936a209ab1075c9da0a280fe24d9cea6c38a661ec81d50a2cea667b981a158828a6c4850e6ae428b2968a666c58a1a69e427700f9cc671c9cce7298272000846e6c18a6667b982603f86f2075427300f889666a98021c786ce41f91f9092c0c209c80020d081160228c3630e87c60928836130988274a83d605e80c209c80020d09c8e045808a736801673d89361f1824a30d8c3a20d84c200f8e3a5f185726db9ace1a685625f04273045808a1f1824a1fd817a03087de0058762128827609c9cc67399cda7298f4a225873e01d91b273891768bd427771e9c6a225801247e871d09cc11602287c6005824a03084c202789da128827673d84de) (ReplayFast.packedGroup 6 0x18c9a355804201480263f18036350800e38f8e520ee834a01391a2025a0aa0198b8e2a18cfa10f863a0ff406798381f9013ce362ba83e9003c00e9658e020098c9a35580423f1803619484ea19b8d9e0ee90a238d90b6837400f96580263808f8a00d8c9a014806e0108d5600187de003832e386804e350a57aa63847d003cd9a402871a0ee843e59f8156468809611f839a0f94007010a59600980362ed87ce379800e055a8ee019834e130800661c404323e8072326804101cc03601c80ba02480b232680b6355806e014802635080be2e38a820faa486035a57a111822211f940e0e183d20fe40bf0098d428338396068819e92140bb02c8c9a02d80723f18de201b8052965802600d8d4202e9006402834a0e58152389a57a194a65a0dc84460cf970e11fa39202f981a54086fa03080da595970a5c0810a09e40db15f810a756840a74f40c376385ce80740bf03fa6da14b968e03f80be21296f102fdd8a042828502ee23e05ca48502dccd622aa48502ce59600987ce38684e102bc5fa0ab86061849bc901bc03e01b8073378826101bc03e009827e24480529658036350805a468834e0658e02129a81a0a5819238f8d1e1d4405301b847a014406f32694824e4806e96580363508d1a8f18f9628e847201c8b7608887d217791a292180e63a586a5014c466014407b019876901ccc9a01ac2ce355405332694824e4806e96580263f1803601a84722dd8d563348cd6336a7aa9218f023bf83560d9891a1daa2c201c91a2025865a07680520e2830d01cc76a1b780b29a882e62c18c4e0ba406b11c8c9a520a5963d98026350807203f807a3358ce640282221988356156837201a80ae9359f7216c40af03897a101ec07203f979a03f8c9a520a5963d9807a68d91b6584407b0fb80fe3f1807a897912a7dc9276631a79a67c407b56e944658540735568c9a52080723558cd65998fc60dd972215596c60c7836d01ccb8632694829658f665ef86da59797a259681265ea406f32694824e4a5960098fc6326803635082e28f18d5611e82b20b284663338cd23358cda921806e98c88de0578fae39482ba055843a069867e8b0833e0f0891901bc2e23268d56335a4860b2847a11ca59600980360d78e1a4c18d7e202867e16e82f23a583560ce822d01ad63e584960e0499615019ce9639f8c71017d6da01198aa64794c6301976d015c44611f404f35084461daa57a37b83b900ad0de7598f1e75a401700582525ff98ba6669956667821e26b40170029f9600a816e0058b4e7fa8896806402b534948613f9101009c03612884aa00aa0ce4e4867e31c82ca009402b12a84a2326803600a81de31c8043073939100acc9a00d802a07f402712a84a200980424e481f500ac03a36c84aa12880423698d963f1803e8d3826242883c619f871219e401718a9705004c0124048419004d012004801627140130049455005c82e11a882e0058c9a51d94ca51f802a8f1a98a3e58b12536a3366498972060898e449a60e54392465468c7e27a402b51d8c9a5478ba231a802a983a0ce546950e26e958a61294d900ad4765478326344803ea7a80f9005c01620b846a51f4017108801200f848200d8c9a005947698388e21f5823aa068029005c422004848200d803e51d951a2388016543a0ce08ea81aa7a802b4c29515005ceee51d83ee0dd8b2694f94b9004c47620b40032eb80021b29d2e2eb800686180020048cce3388ac268d801600a82e22e3402b00a8bae001a18600080121628ce23338ac268d80162dd872500acbae001a18600080123388cce2b09a360058c322e68b8a0ac806e2c3401702b9b126c68a5a6c5401313380061a58d7d000c012000801618384cd004c00213389520048cce3078d561ba4013254800213382e25aa40032eb8bba004802a0048bae001a1863388cce01a804e1f292020008ac206f803e0159b126e89cce102a17d015c286a08897618a400301a8bae001a186004804e1f2920201584a2025846217c80022b1818e017862e019405f0638ac611880961288d8a13e82c203a404f01a80562eb8006861804e118805e170920236285f25a18001013cbae001a18601a804e8b08011013c1be480803e082804d01ac01200584b9015c0122eb800686180568b08121017c65a11840572eb8bba00ac09e1f18369004c0567369cb6004873612d81ea1dc850274c40130159cb67368bae001a1867438ce23339d2e2b08c3630e9cf600a80022b1883670a87fa00485daa1696e1004cac670a9cda1168bae001a186743895e14080123758f4a1fe85661689d2a6db8e0e1aa80be1468e6a5fc402b73d9cb67368bae001a1867438ce23338ac200a889600f893a06d40573388cce2eb80068619d2e2b0805615b8ac6000805e00a806a05d807239c9cea72b9cce225876616d93961c7407300f8a6609c406b2eb80068618071017c73612d84e68fa85f60c640572eb8bba015809e01780160da405f3388cce2eb8006)) (q (ReplayFast.packedGroup 6 0x15897291da58a54d9e6a7b2816275a40570dd80fe015a89e017805a54d9fd61549db5017d1ba7838552752405b2998a5e8269fda76f84ce1519f8d015deb27ab8a5e77740530dd83ee34d8c6a2768ba208382a66efa3f62f59122449912a26d89ca04d925249d825632f90162b98455013c0368f7a0de0a682b2464980a468404703f832a3268032540948267b800e68080366788c6225d804611c8b76119852235585c60c98bda33483ee0dd927e4a4931e5428d6a06a81c28fd82aa08380ee2c182e62c289ce35f8641011c0fe0039a020ca8c9a00c950252099ee06c855687c89ba49c92461fa403303f800e680832a3268032148832601399e201199ee983855614f98d1013c1b203f800e68080321488326096832a83399ee2d38056155804e3d980523ceaa22634404f1558a2634480fe013805a0aa837a8fc9975016c1ba2d390f243e925e4328a7a3cea621013c0fe040804d015c32a103847d00cc1b211780fe00c405306e8c6a04b404706e966e3ce876d003cd1a0ca8c9a003a2928f180360118a3a52082e20b3a18a0f840470ca8c9a346800e8a6a292028a3c6011a60e8f3404703f832a0038046171845e14895023468c9a8a4a29a0c4a3c625c8b1232685560148a060a1405303f8c7e04189ba27b8ff24938fce35a99760de9859011c42211f811a24a4033150803200ec63e67b40330fb832a32680fe833a60e678855617998d1003c0fe66a80fe0ca8f9664a8d1a326803600c9502234800e9f7a60e678861a14888a207c810675081ba67b400f03f832a3e5992a00c803a3e18f8e8f18d1a2eb8c9a00d8d3a0118052054832e0448e3a95e8b8e0e483d20d4800d014cd9a011845e0ca8f963e18f8e8f18bae3268d3a3fa805242e844e397866a275875a1478921014c45e0e48921011c32a00c847e011832a3e180523e5803a3e3a3c62eb8c9a34e80563b0832e1d0843695e40573468bae34e843e3a140533a0900d011c0fe0ca85223e5992a234803254083f2011a0ce4d08bc6013ce526064047011832a3e1900e3a380fe3e5992a1488032234950200d99e2041804e08580c9013c23276a404703f832a1488f9664a88d200c950200e8f863e3a3c600d804601399e22e3810628d839e0cb80ca76a8f1e3869dad013cf863e58d1a326803634ea0ce1fb81a219f8e5219440470ca803211f8d1a2eb8d3a9204043770929500ccf863e5a3c63468bae326803634e847228e94822dd82e20b383e2862a5e6737a8f24c391a24ea92a5009ccee33588ae653400f1e8800ea339f0284d80320c1a959001c0020018fda009823a833a79d009c02600d895201640270018026347847a30d803e00d8d42169895240791a282a8195009c00600f847aa068fd2000803611d8952468842a192878e4c48025001c47a254804200d80063628046363803e0008d4231c91a20d3890e11d8e021938e06191875ea06a3360098d1e088a0a9011d7f200f40433788005005ddce77585d6772400700f80363508006254847a243847601680161599022468834e065a81a347a0a9005c00200d902a1a38cd640182224688196a0686461d78016009e63a12f4017321a3c62a58be9001e1fe1ad900a40a400300189523268fc600180521c9858a0098002005a4863bfa5963c083569838036350835e0d684aea3b8e521eea1d2013804231589b6011800e0c48366117805603f852614b972203f8b429879729015c05602c9469015c00e0c480b25c097063048b4e987404701180ce117805d013cfc6326802601480061c9801692180020d7a60e9658efe3c08356a3b84ae16280361d2804311180560f4805e003c1467bb4003326802601480061c9801692188de05796aa9658fc600d8d42010845e00084460038cce3478d1a02d8c563868fae1c5a112130939e19f40431c98592246847e8e48392a329fbd005d0064028151000cc9a001891696580263f18036350a486111843e05788de93c8002a21a8ee05580761d3a8e219f400f01480063948725001c052965802600d8d4201b80420018cce3358d1e346a4860038f8a3e4835a01ea2c20198e360af91a2025a81a5ad81fa130804e1178916a50807203f8d52005407346896b652782f626a9e71019c52e540400f0018cd692180429658036003806613aa70a199801e3c540673268fc6003a7a60018042335a4863868cce01b805200d8d4201991a2844809201c80fe540808f354808d02cc0fe15098d267b8c0654040730108006335a48634680360198052003806e965949e01c40932bf819a35e40735b691a28b08f1645291a5019c00e15d8e520018d1a3478052003809607e914a965a2c200d806e013845e00291a601196da1f6991a531991e59b9921013c91a17f847d003c0420018cd6921803601e40070108c9a00d8d56001800e9228c72063804e01980d20fa4067013804200d800e31ca48a0018c9a3558a860fa404f01080360038c72922818e921900a172400f9658e02) (ReplayFast.packedGroup 6 0x5f8805608d90220d2940e38e801a2d4857d007c01e001820200b8051007c00600b801233f801607b801e0098f9600f8b122df80560069022653940e926a186093403f001801607b893e0154027001804e00d401f001801607b8026015401700191c2005802e2d19a09005c02e005801d00bc00620a402b0018785008c07e202401f004801b001858e0118235005c00633f8016001801a0b491c25fd8cfe503850a08d8b46010a62666a401b00197f600d834601340174088055004d716001c02e11e802e0048006005895201940170048016001803ea06895201c401734e80120018d1e254803e02485a5004c00608e801200b8d3a347895200f80a2017806d004c02e08e80062a88aae00f802a11da3fa8f184b2191a845001c952004803e37b8442007802e11a801a13daa0200587323668e5e9f282461df8006008aa0a02d401700b8062016801200f8dfa0988442007801a1b8823a129846a56c82462548015018c012129895201d405b00f8012a82802e00f801213d865e1b2805a25484f601d87a61748085016c01200f84f600b865e11d906e25486ca00f84f6016803e380a722110801e1cc8075016c08201d809e98e84423628731004c02e016803e34e802a136864ea06818a347801202c81cd004c00600f805a162a81a00a84da02580ae833853211a83aa3c480123ad826e1bb9e95016c58a001803e018802e00a805a83384d602a846aa3e801741b80121bb826e0054007001802d018c23a00b805b00f807613c806234e85a6354846a121aa0215d80ba023805a52e40bb06689d102dc07613c8d3a0ff80b6023801102dc3ce01885a902ccc1e19c40af495865d02acd1e9838b6628c8c86924405b0a48059005c29200540a30a480ad024c29206140870a48085020c29203d407f0a482b501ec2920f840770a491a101cc292922406f0a485ad019c29231c40630a4812900bc29200b806201996fd018c29201b802e00f88d623396da5cc968e01f96f201c891259996c626aa45e16786c2449912a54291ce8c492b6a3a86ae1ac806208382263b6a2265c9a4865ca8cee4f2a51501cc29200b803e23589a101bc29200b803e23588ce5cc807e5bc96da0b689a2244a226599972a39483f60e0838e5c7406700f80aa1b4406304f803d013d22a107804d015ccfe5f897f608d8fc692181ca010870a0128f963e28f92a31835a317855606b8d5d012c236072804233f97f63f1804a43aa35a163404b08d97f633f8b5233c8285010c1ca03c85c500dc29200b403300c8451004c01254a402b00f8056053802a00d8042012806225485ad012c056346803e0538c8611e80362548049010c05611d847a00f8646010a819012c04a972a489015c4760d98056019806e00a803e132801e514873101bc02a00f84ca00785c218986ca00d860e00f877e03d406700a803e01584ca17080360198d1e18387c246894521c1406700f823a1c34057254802a00f8036019806e019823a83380560738c9a92f4067015847a00f80360128c720079452109405711d836611a847a00f8036019804a92280560068082026a81a347a382833a6a601ca3fa95a853634b816d01cc03e11e8036922a81a347804a008801e31c818611a8d3a1a080723a683fe33e407300da48a0c58c71019c02a00f803608e80662a8806f01885ad019c23a8338d1e11d847a00f80368fe806616b869e0f28e563898595019c03e018ce8a87f402b37b8de23638d8a361800611e803e00d8dea379a3361b2846a11d836601881aa191a81a833a3821a78f06019a3f239287561dd96da575832601c806e00a407300494cd01bcd120c980f9019c6ca001847a0e883da271903289591ba3f98266652406300d8952922405f169803d016c05a77186321879e05016de3a7a440170059e7e17b9e89015e7520be8616180a035014da0a096971603c8489011c0f243a854100ec002160803a8f18046680403b000858200e80462d98b6e3859a0100ed92a155803a680800216097168c9927e0cc8b120148542015a89654040572e08b8667ba38a678405366a87b62f3403b0008582014845e000858266a992a150a5b665d80521508472540805600e8555015cbae321805273289b63f7854211c95025c583ee2c482229bc403b5c58b6600e40530148fe264a9716589832232088720158916150aa3201693422d98555016c8723208322a8c84d24d0821a056405764a962600d9976829870266a405364a804f08f9715011cc6664a8f725c59d7e66a403333f800f00380fe00c95020ca8c9a5208046013847214884661718376680832628e8cce2e199ee34e8f1239b805201780ee01981aa07082e6202805625ca4762f6953649f950a8fd805a41ea89e1579ec9016cc9a2e1806606a81c20b9880a520a3f23919ada0164057359806201540670fb8c6a0c9a0e24c7910e25c9286359a61a312a38d017c3760fb8c6a0c980fe0ef90ee15598d25429bd9016c3760c980fe0b9843a))) (q (q (ReplayFast.packedGroup 4 0x180fe0128c060074037004805a00180fe01280264b5804200f8c06084804e98f805d007e0ce013401300180fe310845e00180fe010837a1fd800200d801e002803e0fca0ce0138f7a4998d1a9f7805e42a8049001c01600490420018035008ca3a2e1a0ce3258021001c002001403314b8061006cd1a28e8019001c00600c403b0018039018c006540405f0018555016c00615040570019a09014c006680404f00199ed012c0066344023008a0dd011cb763478a328868c262c1820e0a6a3f62ad8dda448402300882a69f8402332589c204e8a22029809a264899a2908cd29299086998802201c40370018581002c00600d97160018036009801611995022d680026838c7a01183f200298d2117962614f8106155804a9838b6630980c676480de7c7404b00181064d099ee06e966e9889a0243090c64429246104a7c227d40374108035011c03e03f96fd010c006589403f00199a900dc0fe00b973603f80025cc402f3528015009c52600199e1006c0063218d1a11f81424b08019007c006022400f001800d006cc86346a3c601a82e201e401700197f600180161ae8035005c00601280160078416006800600b801208d80f2246401b001802e0048cfe) (ReplayFast.packedGroup 2 0x88472010402303f80522f6927e542816600f401f000800a016800603f801200c84720108376009803a006805200f80460179f4e0124003004803232594820048032119801200c847200180fe013805a01080020179186012400300180fe0048032000803a0068021004c036004805a)) (q (ReplayFast.packedGroup 1 0x603f802e015800e0058002002801200c800603f803a0078472006401f00180fe000801e013800a016801200c802a) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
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
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z460:=zu 9 0 [8,11,13] (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z568:=zu 11 0 [10,9,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z581:=zu 11 0 [9,27,43] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z753:=zu 14 1 [15,12,30] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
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
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1483:=zu 28 0 [24,20,12] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1773:=zu 33 1 [35,49,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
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
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2170:=zu 41 0 [43,33,9] (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2173:=zu 41 0 [45,33,9] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2746:=zu 53 0 [55,49,37] (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2793:=zu 54 0 [55,50,38] (by decide)
  have Z2794:=zu 54 0 [55,50,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  intro h16 h56 h62 h64 h78 h80 h87 h92 h93 h95 h116 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u31 := (R u95 (m.sepC 30 (by decide)) 95)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u52 := (R u116 (m.sepC 51 (by decide)) 116)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35178 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,bk45.2.2.1.2.2.1,(zp false [20,29,39] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z676,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1368,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1368,Z1368⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,20] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z158,(zb 11 5 (by decide)),Z158,Z158⟩,⟨Z942,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z942,Z942⟩,⟨(R (R (R Z1570 u78 78) u93 93) u126 126),(zp true [25,26,31] [] 0 0 (by decide)),(R (R (R Z1570 u78 78) u93 93) u126 126),(R (R (R Z1570 u78 78) u93 93) u126 126)⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 29 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1108,(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),Z1108,Z1108⟩,⟨(R u116 Z1873 116),(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1873 116),(R u116 Z1873 116)⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zb 57 2 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1222,(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),Z1222,Z1222⟩,⟨Z2043,(zp false [5,24] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨Z2830,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (R u56 (zu 63 0 [59,55,31] (by decide)) 56) 64),(zp false [23,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u80 Z755 80),(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1416,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨bk107.2.1.1.2.1.1,(zp false [20,24] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z184,(zb 17 3 (by decide)),Z184,Z184⟩,⟨Z991,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z991,Z991⟩,⟨(R u64 Z1643 64),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,5,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨(R Z347 u87 87),(zb 35 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1131,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1131,Z1131⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u116 Z2664 116),(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z485,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),Z485,Z485⟩,⟨Z1278,(zp true [14,19,35] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z2062,(zp false [6,20] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u64 (R u56 Z2860 56) 64),(zp false [17,23,39] [] 0 0 (by decide)),(R u64 (R u56 Z2860 56) 64),(R u64 (R u56 Z2860 56) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 11 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u80 (R Z825 u78 78) 80),(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1433,(zp true [21,37,41] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.2.1.1.1,(zp false [23,33] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 21 0 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨(R u116 Z1025 116),(zp true [11,19,31] [] 0 0 (by decide)),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1754,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨(R u49 Z2505 49),(zp false [3,20,29] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z372,(zb 41 1 (by decide)),Z372,Z372⟩,⟨Z1147,(R (zp true [13,19,37] [] 0 0 (by decide)) u78 78),Z1147,Z1147⟩,⟨Z1972,(zp false [3,6] [40] 1 0 (by decide)),Z1972,Z1972⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1315,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1315,Z1315⟩,⟨Z2090,(zp false [9,17] [40] 1 0 (by decide)),Z2090,Z2090⟩,⟨(R Z2972 u62 62),(zp false [17,29,53] [] 0 0 (by decide)),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 7 1 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z907,(zp true [7,25,26] [] 0 0 (by decide)),Z907,Z907⟩,⟨Z1520,(R (R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87) u93 93) u126 126),Z1520,Z1520⟩,⟨bk45.1.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z267,(zb 25 4 (by decide)),Z267,Z267⟩,⟨(R Z1091 u87 87),(zp true [11,25,26] [] 0 0 (by decide)),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u93 93),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u113 Z2521 113),(zp false [3,39,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z391,(zb 47 3 (by decide)),Z391,Z391⟩,⟨Z1202,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),Z1202,Z1202⟩,⟨Z1994,(zp false [3,39] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [9,17,29] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [25,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1340,(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),Z1340,Z1340⟩,⟨Z2170,(zp false [17,20] [40] 1 0 (by decide)),Z2170,Z2170⟩,⟨bk107.2.2.2.2.1.1,(zp false [18,29,33] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(m.sepC 62 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),bk1.1.1.2.2.2.1⟩,⟨(R Z693 u16 16),(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1383 u31 31),(zp true [19,31,47] [] 0 0 (by decide)),(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z162,(zb 13 3 (by decide)),Z162,Z162⟩,⟨Z959,(zp true [7,37,38] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u95 Z1608 95),(R (zp true [25,28,35] [] 0 0 (by decide)) u93 93),(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨bk45.2.1.2.1.2.2,(zp false [33,54] [40] 1 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z306,(zb 31 1 (by decide)),Z306,Z306⟩,⟨Z1112,(zp true [11,31,37] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨(R u116 Z1879 116),(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1879 116),(R u116 Z1879 116)⟩,⟨bk49.2.1.1.2.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z459,(m.conC 8 (by decide)),Z459,Z459⟩,⟨Z1244,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1244,Z1244⟩,⟨Z2049,(zp false [5,33] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [9,29,54] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 0 0 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u65 Z34 65)⟩,⟨(R u95 Z767 95),(zp true [7,11,37] [] 0 0 (by decide)),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1420,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1420,Z1420⟩,⟨bk107.2.1.1.2.1.2,(zp false [20,33] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z188,(zb 18 1 (by decide)),Z188,Z188⟩,⟨Z997,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z997,Z997⟩,⟨(R u95 (R u80 Z1659 80) 95),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R u80 Z1659 80) 95),(R u95 (R u80 Z1659 80) 95)⟩,⟨(R u80 Z2476 80),(zp false [3,6,29] [] 0 0 (by decide)),(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R Z351 u87 87),(zb 36 1 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1135,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1135,Z1135⟩,⟨Z1950,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1950,Z1950⟩,⟨(R u116 Z2674 116),(zp false [5,29,53] [] 0 0 (by decide)),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z500,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z500,Z500⟩,⟨(R Z1302 u93 93),(zp true [14,19,62] [] 0 0 (by decide)),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u56 Z2066 56),(zp false [6,24] [40] 1 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 3 2 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1439,(zp true [21,41,59] [] 0 0 (by decide)),Z1439,Z1439⟩,⟨bk107.2.1.2.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 23 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R u116 Z1034 116),(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1770,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1770,Z1770⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 41 5 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1154,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u78 78) u87 87),Z1154,Z1154⟩,⟨Z1981,(zp false [3,17] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,23,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1319,(zp true [14,31,38] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨(R Z2099 u120 120),(zp false [9,23] [46] 0 1 (by decide)),(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨Z2987,(zp false [17,53,57] [] 0 0 (by decide)),Z2987,Z2987⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 8 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z922,(zp true [7,26,31] [] 0 0 (by decide)),Z922,Z922⟩,⟨Z1525,(R (R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1525,Z1525⟩,⟨bk109.1.2.2.2.1,(R (zp false [27,39] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z272,(zb 26 4 (by decide)),Z272,Z272⟩,⟨Z1096,(zp true [11,25,59] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨bk107.1.1.2.2.2.1,(zp true [31,35,37] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z395,(zb 48 1 (by decide)),Z395,Z395⟩,⟨Z1207,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1207,Z1207⟩,⟨Z2006,(zp false [3,53] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R Z2785 u126 126),(zp false [9,18,29] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u80 Z592 80),(zp true [26,62] [32] 0 1 (by decide)),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1350,(R (zp true [19,22,62] [] 0 0 (by decide)) u87 87),Z1350,Z1350⟩,⟨Z2175,(zp false [17,24] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u95 (zu 62 1 [60,54,30] (by decide)) 95),(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z724,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z724,Z724⟩,⟨(R u95 Z1398 95),(zp true [19,37,41] [] 0 0 (by decide)),(R u95 Z1398 95),(R u95 Z1398 95)⟩,⟨bk107.1.2.2.2.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z166,(zb 14 1 (by decide)),Z166,Z166⟩,⟨Z971,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨(R u95 (R Z1621 u93 93) 95),(zp true [25,31,41] [] 0 0 (by decide)),(R u95 (R Z1621 u93 93) 95),(R u95 (R Z1621 u93 93) 95)⟩,⟨bk109.2.1.2.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z318,(zb 31 5 (by decide)),Z318,Z318⟩,⟨Z1119,(zp true [11,31,59] [] 0 0 (by decide)),Z1119,Z1119⟩,⟨Z1885,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1885,Z1885⟩,⟨(R u116 bk113.2.1.2.1.2.1 116),(zp false [5,20,57] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.1 116),(R u116 bk113.2.1.2.1.2.1 116)⟩⟩,⟨⟨Z471,(zb 62 0 (by decide)),Z471,Z471⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2053,(zp false [5,54] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u56 Z2843 56),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 0 2 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u80 Z811 80),(R (zp true [7,13,26] [] 0 0 (by decide)) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1424,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1424,Z1424⟩,⟨bk43.2.1.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z192,(zb 19 2 (by decide)),Z192,Z192⟩,⟨Z1006,(R (zp true [11,14,28] [] 0 0 (by decide)) u93 93),Z1006,Z1006⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (zp true [26,28,41] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z356,(zb 37 3 (by decide)),Z356,Z356⟩,⟨Z1139,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1139,Z1139⟩,⟨Z1959,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1959,Z1959⟩,⟨(R (R u116 Z2679 116) u120 120),(zp false [5,53,57] [] 0 0 (by decide)),(R (R u116 Z2679 116) u120 120),(R (R u116 Z2679 116) u120 120)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1307,(R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1307,Z1307⟩,⟨Z2076,(zp false [6,29] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2942,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 5 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,21,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1483,(R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1483,Z1483⟩,⟨bk107.2.1.1.2.2.2,(zp false [23,57] [46] 0 1 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 23 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1056,(zp true [11,21,37] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1775,(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),Z1775,Z1775⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z383,(zb 42 5 (by decide)),Z383,Z383⟩,⟨Z1161,(R (zp true [13,21,37] [] 0 0 (by decide)) u78 78),Z1161,Z1161⟩,⟨Z1985,(zp false [3,23] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2731,(zp false [6,29,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z559,(R (zp true [22,31] [16] 1 0 (by decide)) u87 87),Z559,Z559⟩,⟨Z1323,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1323,Z1323⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2994 u126 126),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R Z2994 u126 126),(R Z2994 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 9 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z927,(R (zp true [7,28,37] [] 0 0 (by decide)) u93 93),Z927,Z927⟩,⟨Z1536,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1536,Z1536⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [27,54] [40] 1 0 (by decide)) u92 92),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z283,(zb 27 3 (by decide)),Z283,Z283⟩,⟨Z1100,(zp true [11,26,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1850,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1850,Z1850⟩,⟨(R u116 bk113.1.2.2.1.1 116),(zp false [5,9,20] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.1 116),(R u116 bk113.1.2.2.1.1 116)⟩⟩,⟨⟨(R u80 Z399 80),(zb 53 0 (by decide)),(R u80 Z399 80),(R u80 Z399 80)⟩,⟨(R u56 Z1211 56),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z2021,(zp false [5,9] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R u56 Z2791 56),(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨(R u80 Z609 80),(R (R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u93 93) u126 126),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1354 u92 92),(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2201,(zp false [17,29] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨Z3052,(zp false [20,23,29] [] 0 0 (by decide)),Z3052,Z3052⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (zu 63 0 [62,59,47] (by decide)) 64),(zp false [23,29,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R (R Z749 u16 16) u31 31),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u95 Z1404 95),(zp true [19,38,62] [] 0 0 (by decide)),(R u95 Z1404 95),(R u95 Z1404 95)⟩,⟨bk107.1.2.2.1.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z176,(zb 14 5 (by decide)),Z176,Z176⟩,⟨Z986,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z986,Z986⟩,⟨Z1625,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [53,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z323,(zb 33 3 (by decide)),Z323,Z323⟩,⟨Z1126,(zp true [11,37,41] [] 0 0 (by decide)),Z1126,Z1126⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,23,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z478,(zb 62 3 (by decide)),Z478,Z478⟩,⟨Z1255,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1255,Z1255⟩,⟨Z2058,(zp false [6,17] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨(R u56 Z2850 56),(zp false [17,20,29] [] 0 0 (by decide)),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 0 4 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨(R u80 Z821 80),(R (zp true [7,13,59] [] 0 0 (by decide)) u78 78),(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1429,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1429,Z1429⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.1,(zb 20 2 (by decide)),bk1.2.2.1.1.2.1,bk1.2.2.1.1.2.1⟩,⟨Z1018,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1018,Z1018⟩,⟨Z1731,(zp true [26,31,59] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z363,(zb 38 2 (by decide)),Z363,Z363⟩,⟨Z1143,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1143,Z1143⟩,⟨Z1965,(zp false [23] [40,46] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,18,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z512,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),Z512,Z512⟩,⟨Z1311,(zp true [14,25,47] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2082,(zp false [6,54] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2962,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 5 5 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z883,(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨(R Z1489 u31 31),(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨bk45.2.1.1.1.1,(zp false [24,39] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨Z258,(zb 24 3 (by decide)),Z258,Z258⟩,⟨Z1065,(R (zp true [11,22,25] [] 0 0 (by decide)) u87 87),Z1065,Z1065⟩,⟨Z1782,(R (R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1782,Z1782⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R u80 Z387 80),(m.conC 4 (by decide)),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1170 u31 31),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),(R Z1170 u31 31),(R Z1170 u31 31)⟩,⟨Z1990,(zp false [3,29] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨(R u56 Z2750 56),(zp false [6,39,54] [] 0 0 (by decide)),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z579,(zp true [25,26] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1327,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,54] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R Z2998 u126 126),(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),(R Z2998 u126 126),(R Z2998 u126 126)⟩⟩⟩,⟨⟨⟨Z146,(zb 11 1 (by decide)),Z146,Z146⟩,⟨Z933,(zp true [7,31,37] [] 0 0 (by decide)),Z933,Z933⟩,⟨(R Z1545 u62 62),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨bk109.1.2.1.1.2,(zp false [29,39] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z292,(zb 28 2 (by decide)),Z292,Z292⟩,⟨Z1104,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1104,Z1104⟩,⟨(R Z1862 u52 52),(zp true [31,38,41] [] 0 0 (by decide)),(R Z1862 u52 52),(R Z1862 u52 52)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z429,(m.conC 3 (by decide)),Z429,Z429⟩,⟨Z1218,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z2032,(zp false [5,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R u56 Z2796 56),(zp false [9,24,29] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zp true [31,41] [32] 0 1 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R Z1359 u92 92),(zp true [19,26,41] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2205,(zp false [17,53] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [20,23,57] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,bk109.2.2.2.2.2.2,(zp false [20,29,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z677,(R (R (zp true [31,61] [32] 0 0 (by decide)) u62 62) u126 126),Z677,Z677⟩,⟨Z1369,(zp true [19,31,37] [] 0 0 (by decide)),Z1369,Z1369⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,23] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z159,(zb 13 0 (by decide)),Z159,Z159⟩,⟨Z954,(zp true [7,35,37] [] 0 0 (by decide)),Z954,Z954⟩,⟨(R (R Z1571 u78 78) u126 126),(zp true [25,26,59] [] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk45.2.2.1.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 29 4 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1109,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1109,Z1109⟩,⟨(R u116 Z1875 116),(zp true [31,47,59] [] 0 0 (by decide)),(R u116 Z1875 116),(R u116 Z1875 116)⟩,⟨bk113.1.2.1.2.1,(zp false [5,18,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 57 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1238,(R (zp true [13,31,37] [] 0 0 (by decide)) u78 78),Z1238,Z1238⟩,⟨Z2044,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z2044,Z2044⟩,⟨(R Z2834 u120 120),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 63 0 [59,47,31] (by decide)) 64),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.1.2⟩,⟨(R u95 (R u80 Z756 80) 95),(zp true [7,11,21] [] 0 0 (by decide)),(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z756 80) 95)⟩,⟨Z1417,(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),Z1417,Z1417⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z185,(zb 17 4 (by decide)),Z185,Z185⟩,⟨Z992,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z992,Z992⟩,⟨(R (R Z1646 u16 16) u31 31),(zp true [25,47,62] [] 0 0 (by decide)),(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,5,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z348,(zb 35 2 (by decide)),Z348,Z348⟩,⟨Z1132,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1132,Z1132⟩,⟨Z1939,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1939,Z1939⟩,⟨(R u116 Z2668 116),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z489,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z489,Z489⟩,⟨Z1279,(zp true [14,19,38] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨(R u56 Z2063 56),(zp false [6,20] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2893,(zp false [17,23,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 6 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u80 (R Z826 u78 78) 80),(zp true [7,19,31] [] 0 0 (by decide)),(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1434,(R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1434,Z1434⟩,⟨bk107.2.1.2.1.2.2,(zp false [23,33] [46] 0 1 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 21 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1027,(zp true [11,19,37] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1755,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1755,Z1755⟩,⟨bk113.1.1.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 41 2 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1149,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z1973,(zp false [3,6] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,23,24] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1316,(R (zp true [14,28,47] [] 0 0 (by decide)) u93 93),Z1316,Z1316⟩,⟨Z2093,(zp false [9,18] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2975,(zp false [17,29,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 7 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z908,(zp true [7,25,31] [] 0 0 (by decide)),Z908,Z908⟩,⟨Z1521,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z268,(zb 26 0 (by decide)),Z268,Z268⟩,⟨(R Z1093 u93 93),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2522,(zp false [5,6,18] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨Z392,(m.conC 10 (by decide)),Z392,Z392⟩,⟨Z1204,(R (R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u87 87) u126 126),Z1204,Z1204⟩,⟨Z1995,(zp false [3,39] [46] 0 0 (by decide)),Z1995,Z1995⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [9,17,39] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z589,(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),Z589,Z589⟩,⟨Z1341,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1341,Z1341⟩,⟨Z2172,(zp false [17,20] [46] 0 1 (by decide)),Z2172,Z2172⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (zu 62 0 [63,60,58] (by decide)) 64),(zp false [23,24,29] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z694 u16 16),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R Z1385 u31 31),(zp true [19,31,59] [] 0 0 (by decide)),(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z163,(zb 13 4 (by decide)),Z163,Z163⟩,⟨Z960,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z960,Z960⟩,⟨(R u95 Z1617 95),(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨bk45.2.1.2.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨Z308,(zb 31 2 (by decide)),Z308,Z308⟩,⟨Z1113,(zp true [11,31,38] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨(R u116 Z1880 116),(zp true [35,37,38] [] 0 0 (by decide)),(R u116 Z1880 116),(R u116 Z1880 116)⟩,⟨bk49.2.1.1.1.1,(zp false [5,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨Z460,(m.conC 0 (by decide)),Z460,Z460⟩,⟨(R Z1248 u87 87),(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2050,(zp false [5,39] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [9,29,57] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨Z35,(m.conC 0 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),Z35⟩,⟨(R u80 Z808 80),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1421,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1421,Z1421⟩,⟨(R u107 Z2241 107),(zp false [20,39] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z189,(zb 18 2 (by decide)),Z189,Z189⟩,⟨Z1000,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R u80 Z1665 80),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R u80 Z1665 80),(R u80 Z1665 80)⟩,⟨(R Z2482 u128 128),(zp false [3,6,39] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R Z352 u87 87),(zb 36 2 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1136,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1136,Z1136⟩,⟨Z1953,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1953,Z1953⟩,⟨(R (R u116 Z2675 116) u120 120),(zp false [5,29,54] [] 0 0 (by decide)),(R (R u116 Z2675 116) u120 120),(R (R u116 Z2675 116) u120 120)⟩⟩,⟨⟨Z501,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z501,Z501⟩,⟨Z1304,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1304,Z1304⟩,⟨Z2067,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2067,Z2067⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 3 4 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1471,(R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1471,Z1471⟩,⟨bk107.2.1.2.2.2.1,(zp false [23,54] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 23 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1036 u92 92),(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1772,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1772,Z1772⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨Z380,(zb 42 0 (by decide)),Z380,Z380⟩,⟨Z1155,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z1982,(zp false [3,18] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,23,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [21,37] [16] 1 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1320,(zp true [14,31,47] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R Z2100 u120 120),(zp false [9,24] [40] 1 0 (by decide)),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨Z2988,(zp false [18,20,23] [] 0 0 (by decide)),Z2988,Z2988⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 8 2 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z923,(zp true [7,26,59] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1527,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1527,Z1527⟩,⟨bk109.2.1.1.1.1,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z273,(zb 27 0 (by decide)),Z273,Z273⟩,⟨Z1097,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1097,Z1097⟩,⟨Z1833,(zp true [31,35,38] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R u80 Z396 80),(zb 48 2 (by decide)),(R u80 Z396 80),(R u80 Z396 80)⟩,⟨(R u56 Z1208 56),(R (zp true [13,25,41] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2017,(zp false [3,54] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R (R Z2786 u120 120) u126 126),(zp false [9,20,23] [] 0 0 (by decide)),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩,⟨⟨Z593,(R (zp true [28,47] [16] 1 0 (by decide)) u93 93),Z593,Z593⟩,⟨Z1351,(R (zp true [19,25,28] [] 0 0 (by decide)) u93 93),Z1351,Z1351⟩,⟨Z2176,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2176,Z2176⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,33,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u95 (zu 62 1 [58,54,30] (by decide)) 95),(zp false [23,29,33] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z746 u16 16),(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 Z1399 95),(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1399 95),(R u95 Z1399 95)⟩,⟨bk107.1.2.2.2.1.2,(zp false [18,39] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z167,(zb 14 2 (by decide)),Z167,Z167⟩,⟨(R Z983 u87 87),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u95 (R (R Z1622 u87 87) u93 93) 95),(zp true [25,31,59] [] 0 0 (by decide)),(R u95 (R (R Z1622 u87 87) u93 93) 95),(R u95 (R (R Z1622 u87 87) u93 93) 95)⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [39,57] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨Z320,(m.conC 11 (by decide)),Z320,Z320⟩,⟨Z1122,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u116 bk113.2.1.2.1.1 116),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R u116 bk113.2.1.2.1.1 116),(R u116 bk113.2.1.2.1.1 116)⟩⟩,⟨⟨Z472,(m.conC 6 (by decide)),Z472,Z472⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u56 Z2055 56),(zp false [5,57] [40] 1 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2844 56),(zp false [17,18,29] [] 0 0 (by decide)),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(m.conC 2 (by decide)),(zp false [24,39,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u80 Z812 80),(R (R (zp true [7,13,28] [] 0 0 (by decide)) u78 78) u93 93),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨Z1425,(R (zp true [21,26,28] [] 0 0 (by decide)) u93 93),Z1425,Z1425⟩,⟨bk43.2.1.2.2.1.1,(zp false [20,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z193,(zb 19 3 (by decide)),Z193,Z193⟩,⟨(R Z1011 u52 52),(zp true [11,14,31] [] 0 0 (by decide)),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,9,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z357,(zb 37 4 (by decide)),Z357,Z357⟩,⟨Z1140,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1140,Z1140⟩,⟨Z1962,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨(R (R u116 Z2680 116) u120 120),(zp false [6,9,29] [] 0 0 (by decide)),(R (R u116 Z2680 116) u120 120),(R (R u116 Z2680 116) u120 120)⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [11,61] [32] 0 0 (by decide)) u62 62) u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1308,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1308,Z1308⟩,⟨Z2077,(zp false [6,33] [40] 1 0 (by decide)),Z2077,Z2077⟩,⟨Z2946,(R (zp false [17,27,33] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 5 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1484,(R (zp true [22,25,41] [] 0 0 (by decide)) u87 87),Z1484,Z1484⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z244,(zb 24 0 (by decide)),Z244,Z244⟩,⟨Z1057,(zp true [11,21,41] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1778,(R (zp true [28,31,47] [] 0 0 (by decide)) u93 93),Z1778,Z1778⟩,⟨bk113.1.1.2.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u80 Z384 80),(zb 44 0 (by decide)),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1164,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1986,(zp false [3,24] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨Z2734,(zp false [6,29,53] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z565,(R (zp true [22,31] [32] 0 0 (by decide)) u87 87),Z565,Z565⟩,⟨Z1324,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1324,Z1324⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [9,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2995 u126 126),(zp false [18,23,29] [] 0 0 (by decide)),(R Z2995 u126 126),(R Z2995 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 9 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z930,(R (zp true [7,28,47] [] 0 0 (by decide)) u93 93),Z930,Z930⟩,⟨Z1540,(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1540,Z1540⟩,⟨bk109.1.2.2.1.1,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z285,(zb 27 5 (by decide)),Z285,Z285⟩,⟨Z1101,(zp true [11,26,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1852,(zp true [31,37,41] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨(R u116 bk113.1.2.2.1.2.1 116),(zp false [5,9,23] [] 0 0 (by decide)),(R u116 bk113.1.2.2.1.2.1 116),(R u116 bk113.1.2.2.1.2.1 116)⟩⟩,⟨⟨Z402,(zb 53 2 (by decide)),Z402,Z402⟩,⟨Z1215,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1215,Z1215⟩,⟨Z2022,(zp false [5,17] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨(R u56 Z2793 56),(zp false [9,23,29] [] 0 0 (by decide)),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [31,35] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1355 u92 92),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2202,(zp false [17,33] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R u64 Z3065 64),(zp false [20,23,33] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(zp false [23,29,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u80 Z751 80),(zp true [47,62] [32] 0 1 (by decide)),(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [18,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z179,(zb 17 0 (by decide)),Z179,Z179⟩,⟨(R Z988 u87 87),(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1636,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1636,Z1636⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [54,57] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z330,(zb 33 4 (by decide)),Z330,Z330⟩,⟨Z1127,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z480,(zb 62 4 (by decide)),Z480,Z480⟩,⟨Z1266,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1266,Z1266⟩,⟨(R u56 Z2059 56),(zp false [6,17] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u64 (R u56 Z2854 56) 64),(zp false [17,20,53] [] 0 0 (by decide)),(R u64 (R u56 Z2854 56) 64),(R u64 (R u56 Z2854 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 0 5 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.2⟩,⟨(R u80 Z822 80),(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1430,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1430,Z1430⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 20 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u116 Z1019 116),(zp true [11,19,25] [] 0 0 (by decide)),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1742,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1742,Z1742⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z365,(zb 38 3 (by decide)),Z365,Z365⟩,⟨Z1144,(R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u93 93),Z1144,Z1144⟩,⟨Z1966,(zp false [54] [40,46] 1 0 (by decide)),Z1966,Z1966⟩,⟨bk49.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1312,(zp true [14,25,59] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2084,(zp false [6,54] [46] 0 1 (by decide)),Z2084,Z2084⟩,⟨(R Z2968 u62 62),(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 6 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z904,(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),Z904,Z904⟩,⟨(R Z1490 u31 31),(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨bk45.1.2.2.1.2.2,(zp false [24,53] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z261,(zb 24 4 (by decide)),Z261,Z261⟩,⟨Z1067,(R (R (zp true [11,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1067,Z1067⟩,⟨Z1784,(R (R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1784,Z1784⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨(R u80 Z388 80),(zb 47 0 (by decide)),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1172 u31 31),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R Z1172 u31 31),(R Z1172 u31 31)⟩,⟨Z1991,(zp false [3,29] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R Z2759 u62 62),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨Z581,(zp true [25,31] [32] 0 1 (by decide)),Z581,Z581⟩,⟨Z1330,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1330,Z1330⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2999,(zp false [18,24,29] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z148,(zb 11 2 (by decide)),Z148,Z148⟩,⟨Z934,(zp true [7,31,38] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1556,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1556,Z1556⟩,⟨bk109.2.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 28 4 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1105,(R (zp true [11,28,31] [] 0 0 (by decide)) u93 93),Z1105,Z1105⟩,⟨(R Z1863 u52 52),(zp true [31,38,47] [] 0 0 (by decide)),(R Z1863 u52 52),(R Z1863 u52 52)⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(m.conC 9 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u56 Z1219 56),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2034,(zp false [5,20] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨(R u56 Z2797 56),(zp false [9,24,39] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [31,47] [16] 1 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1360,(zp true [19,26,59] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2206,(zp false [17,54] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3105,(zp false [20,24,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,bk109.2.2.2.2.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z688,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨(R Z1381 u31 31),(zp true [19,31,38] [] 0 0 (by decide)),(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨bk43.1.2.2.1.1,(zp false [18,23] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨Z160,(zb 13 1 (by decide)),Z160,Z160⟩,⟨Z957,(zp true [7,35,38] [] 0 0 (by decide)),Z957,Z957⟩,⟨(R u95 Z1604 95),(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨bk45.2.1.2.2.2.2,(zp false [33,39] [40] 1 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 5 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1110,(R (R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1110,Z1110⟩,⟨Z1876,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1876,Z1876⟩,⟨Z2575,(zp false [5,18,29] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 57 5 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1239,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1239,Z1239⟩,⟨Z2046,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2046,Z2046⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [9,29,39] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk65.1.1.2.2.2.2⟩,⟨(R u95 (R u80 Z758 80) 95),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R u95 (R u80 Z758 80) 95),(R u95 (R u80 Z758 80) 95)⟩,⟨Z1418,(R (R (zp true [21,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1418,Z1418⟩,⟨bk107.1.2.1.2.2.2,(zp false [20,29] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z186,(zb 17 5 (by decide)),Z186,Z186⟩,⟨Z994,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z994,Z994⟩,⟨(R u95 Z1653 95),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨Z2435,(zp false [3,5,54] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨(R Z349 u87 87),(zb 35 3 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1133,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1133,Z1133⟩,⟨Z1943,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1943,Z1943⟩,⟨(R u116 Z2669 116),(zp false [5,29,33] [] 0 0 (by decide)),(R u116 Z2669 116),(R u116 Z2669 116)⟩⟩,⟨⟨Z495,(zp true [7,31] [16] 1 0 (by decide)),Z495,Z495⟩,⟨Z1284,(zp true [14,19,47] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2064,(zp false [6,23] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨bk49.2.2.2.1.1,(zp false [17,23,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 3 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u80 (R Z827 u78 78) 80),(zp true [7,19,35] [] 0 0 (by decide)),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1435,(R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1435,Z1435⟩,⟨bk107.2.1.2.1.2.1,(zp false [23,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 22 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R u116 Z1028 116),(zp true [11,19,41] [] 0 0 (by decide)),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1756,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 41 3 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1151,(R (zp true [13,19,59] [] 0 0 (by decide)) u78 78),Z1151,Z1151⟩,⟨Z1975,(zp false [3,9] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨bk113.2.2.1.1.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [19,31] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1317,(R (R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1317,Z1317⟩,⟨(R Z2096 u120 120),(zp false [9,20] [40] 1 0 (by decide)),(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2976,(zp false [17,29,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 7 3 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z920,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z920,Z920⟩,⟨Z1522,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1522,Z1522⟩,⟨(R u45 Z2312 45),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z269,(zb 26 1 (by decide)),Z269,Z269⟩,⟨(R (R Z1094 u87 87) u93 93),(zp true [11,25,31] [] 0 0 (by decide)),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u80 Z393 80),(zb 47 5 (by decide)),(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R u56 Z1205 56),(R (zp true [13,25,26] [] 0 0 (by decide)) u78 78),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨Z1996,(zp false [3,39] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R Z2783 u120 120),(zp false [9,17,54] [] 0 0 (by decide)),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1342,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1342,Z1342⟩,⟨Z2173,(zp false [17,23] [40] 1 0 (by decide)),Z2173,Z2173⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R (zl 62 0 [60,58,54,46,30] (by decide)) u31 31),(zp false [23,24,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z695 u16 16),(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R Z1386 u31 31),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u43 Z2225 43),(zp false [18,29] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z164,(zb 13 5 (by decide)),Z164,Z164⟩,⟨Z962,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z962,Z962⟩,⟨(R u95 (R (R Z1619 u87 87) u93 93) 95),(zp true [25,31,35] [] 0 0 (by decide)),(R u95 (R (R Z1619 u87 87) u93 93) 95),(R u95 (R (R Z1619 u87 87) u93 93) 95)⟩,⟨bk109.2.2.1.1.1,(zp false [39,53] [40] 1 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z309,(zb 31 3 (by decide)),Z309,Z309⟩,⟨Z1114,(zp true [11,31,41] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R u116 Z1882 116),(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1882 116),(R u116 Z1882 116)⟩,⟨(R u116 bk113.2.1.2.1.2.2 116),(zp false [5,20,33] [] 0 0 (by decide)),(R u116 bk113.2.1.2.1.2.2 116),(R u116 bk113.2.1.2.1.2.2 116)⟩⟩,⟨⟨Z466,(m.conC 1 (by decide)),Z466,Z466⟩,⟨(R (R Z1249 u87 87) u120 120),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨Z2051,(zp false [5,53] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨(R Z2839 u87 87),(zp false [9,33,39] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 0 1 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u80 Z809 80),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1422,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1422,Z1422⟩,⟨Z2242,(zp false [20,53] [40] 1 0 (by decide)),Z2242,Z2242⟩⟩,⟨⟨Z190,(zb 18 3 (by decide)),Z190,Z190⟩,⟨Z1001,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1001,Z1001⟩,⟨Z1678,(R (zp true [26,28,35] [] 0 0 (by decide)) u93 93),Z1678,Z1678⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,9,23] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z353,(zb 36 5 (by decide)),Z353,Z353⟩,⟨Z1137,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1137,Z1137⟩,⟨Z1955,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1955,Z1955⟩,⟨(R (R u116 Z2676 116) u120 120),(zp false [5,29,57] [] 0 0 (by decide)),(R (R u116 Z2676 116) u120 120),(R (R u116 Z2676 116) u120 120)⟩⟩,⟨⟨Z505,(zp true [11,19] [32] 0 0 (by decide)),Z505,Z505⟩,⟨(R Z1305 u93 93),(R (zp true [14,21,28] [] 0 0 (by decide)) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u56 Z2068 56),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,24,54] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 3 5 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1474,(R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1474,Z1474⟩,⟨bk107.2.1.2.2.2.2,(zp false [23,54] [46] 0 1 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 23 2 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1042,(zp true [11,21,25] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1773,(R (zp true [28,31,37] [] 0 0 (by decide)) u93 93),Z1773,Z1773⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u80 Z381 80),(zb 42 2 (by decide)),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1158,(R (zp true [13,21,26] [] 0 0 (by decide)) u78 78),Z1158,Z1158⟩,⟨Z1983,(zp false [3,20] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1321,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1321,Z1321⟩,⟨(R Z2101 u120 120),(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2992,(zp false [18,20,29] [] 0 0 (by decide)),Z2992,Z2992⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 9 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z924,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨Z1531,(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1531,Z1531⟩,⟨bk109.1.2.2.1.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z276,(zb 27 1 (by decide)),Z276,Z276⟩,⟨Z1098,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1098,Z1098⟩,⟨Z1837,(zp true [31,35,41] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,6,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u80 Z397 80),(zb 48 4 (by decide)),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1209,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1209,Z1209⟩,⟨Z2018,(zp false [3,54] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2787,(zp false [9,20,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u80 Z596 80),(R (zp true [28,47] [32] 0 1 (by decide)) u93 93),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1352,(zp true [19,25,31] [] 0 0 (by decide)),Z1352,Z1352⟩,⟨Z2177,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,39,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [23,29,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R (R Z747 u16 16) u31 31),(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1401,(zp true [19,38,47] [] 0 0 (by decide)),Z1401,Z1401⟩,⟨bk107.2.1.1.1.1,(zp false [18,53] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z174,(zb 14 3 (by decide)),Z174,Z174⟩,⟨(R Z984 u87 87),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u95 (R Z1623 u87 87) 95),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R Z1623 u87 87) 95),(R u95 (R Z1623 u87 87) 95)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [53,54] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨Z321,(zb 33 0 (by decide)),Z321,Z321⟩,⟨Z1124,(zp true [11,31,62] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk45.1.2.1.1.1,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z475,(zb 62 1 (by decide)),Z475,Z475⟩,⟨(R Z1253 u120 120),(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2056,(zp false [6,9] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨(R u64 (R u56 Z2848 56) 64),(zp false [17,18,39] [] 0 0 (by decide)),(R u64 (R u56 Z2848 56) 64),(R u64 (R u56 Z2848 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 0 3 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.2.1⟩,⟨(R u80 Z813 80),(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1426,(zp true [21,26,37] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨bk43.2.1.2.1.1,(zp false [23,24] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z194,(zb 20 0 (by decide)),Z194,Z194⟩,⟨(R Z1014 u52 52),(zp true [11,14,35] [] 0 0 (by decide)),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,31,37] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.1.1.1,(zp false [3,9,54] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨Z359,(zb 38 0 (by decide)),Z359,Z359⟩,⟨Z1141,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1141,Z1141⟩,⟨Z1963,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1963,Z1963⟩,⟨Z2681,(zp false [6,9,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1309,Z1309⟩,⟨Z2079,(zp false [6,39] [46] 0 1 (by decide)),Z2079,Z2079⟩,⟨Z2949,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2949,Z2949⟩⟩⟩,⟨⟨⟨Z87,(zb 5 3 (by decide)),Z87,Z87⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1487 u31 31),(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1487 u31 31),(R Z1487 u31 31)⟩,⟨bk107.2.2.1.1.1,(zp false [24,29] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩⟩,⟨⟨Z247,(zb 24 1 (by decide)),Z247,Z247⟩,⟨Z1063,(zp true [11,21,47] [] 0 0 (by decide)),Z1063,Z1063⟩,⟨Z1780,(R (R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z1780,Z1780⟩,⟨bk113.1.2.1.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z385,(zb 44 1 (by decide)),Z385,Z385⟩,⟨Z1167,(R (R (zp true [13,22,25] [] 0 0 (by decide)) u78 78) u87 87),Z1167,Z1167⟩,⟨Z1988,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1988,Z1988⟩,⟨(R u56 Z2746 56),(zp false [6,29,54] [] 0 0 (by decide)),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z568,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),Z568,Z568⟩,⟨Z1325,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [9,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2996,(zp false [18,23,39] [] 0 0 (by decide)),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z139,(zb 9 5 (by decide)),Z139,Z139⟩,⟨Z931,(R (R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),Z931,Z931⟩,⟨(R Z1541 u62 62),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨bk109.1.2.1.2.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z286,(zb 28 0 (by decide)),Z286,Z286⟩,⟨Z1102,(zp true [11,26,41] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨(R Z1858 u52 52),(zp true [31,37,59] [] 0 0 (by decide)),(R Z1858 u52 52),(R Z1858 u52 52)⟩,⟨(R u116 bk113.1.2.1.2.2.2 116),(zp false [5,9,29] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.2 116),(R u116 bk113.1.2.1.2.2.2 116)⟩⟩,⟨⟨Z406,(zb 53 4 (by decide)),Z406,Z406⟩,⟨(R u56 Z1216 56),(R (zp true [13,26,41] [] 0 0 (by decide)) u78 78),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2025,(zp false [5,17] [46] 0 1 (by decide)),Z2025,Z2025⟩,⟨(R u56 Z2794 56),(zp false [9,23,53] [] 0 0 (by decide)),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z618,(zp true [31,37] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1356 u92 92),(zp true [19,26,31] [] 0 0 (by decide)),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2203,(zp false [17,39] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨(R u116 Z3080 116),(zp false [20,23,39] [] 0 0 (by decide)),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(zp false [23,33,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u80 Z752 80),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1414,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1414,Z1414⟩,⟨bk107.1.2.2.1.1,(zp false [20,23] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z180,(zb 17 1 (by decide)),Z180,Z180⟩,⟨Z989,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z989,Z989⟩,⟨(R u64 Z1638 64),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,5,6] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z333,(zb 33 5 (by decide)),Z333,Z333⟩,⟨Z1128,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1128,Z1128⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u116 Z2662 116),(zp false [5,23,54] [] 0 0 (by decide)),(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z483,(zb 62 5 (by decide)),Z483,Z483⟩,⟨Z1275,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1275,Z1275⟩,⟨Z2060,(zp false [6,18] [40] 1 0 (by decide)),Z2060,Z2060⟩,⟨(R u64 (R u56 Z2855 56) 64),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),(R u64 (R u56 Z2855 56) 64),(R u64 (R u56 Z2855 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.conC 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u80 Z823 80),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1431,(zp true [21,35,41] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.1.2.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 20 4 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1021,(zp true [11,19,26] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1743,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1743,Z1743⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z366,(zb 38 5 (by decide)),Z366,Z366⟩,⟨Z1145,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1145,Z1145⟩,⟨Z1967,(zp false [3,5] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨bk49.2.1.2.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1313,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1313,Z1313⟩,⟨Z2086,(zp false [6,57] [40] 1 0 (by decide)),Z2086,Z2086⟩,⟨Z2970,(zp false [17,29,33] [] 0 0 (by decide)),Z2970,Z2970⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.1,(zb 6 4 (by decide)),bk1.2.1.1.2.1.1,bk1.2.1.1.2.1.1⟩,⟨Z905,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z905,Z905⟩,⟨(R Z1492 u31 31),(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),(R Z1492 u31 31),(R Z1492 u31 31)⟩,⟨bk45.1.2.2.1.1,(zp false [24,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z262,(zb 24 5 (by decide)),Z262,Z262⟩,⟨(R (R Z1089 u87 87) u93 93),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z389,(zb 47 1 (by decide)),Z389,Z389⟩,⟨(R Z1173 u31 31),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z1173 u31 31),(R Z1173 u31 31)⟩,⟨Z1992,(zp false [3,33] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨Z2770,(zp false [9,17,24] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [25,61] [16] 0 0 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1338,(R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,18] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z149,(zb 11 3 (by decide)),Z149,Z149⟩,⟨Z936,(zp true [7,31,47] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126),(R (R (R Z1568 u78 78) u93 93) u126 126)⟩,⟨(R u109 Z2328 109),(zp false [29,53] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z295 u78 78),(zb 29 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1106,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z1106,Z1106⟩,⟨(R u116 Z1866 116),(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1866 116),(R u116 Z1866 116)⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 57 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u56 Z1220 56),(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2038,(zp false [5,23] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2807,(zp false [9,24,57] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zp true [31,47] [32] 0 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1362,(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1362,Z1362⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk45.2.2.2.2.1.2,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R (R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93) u126 126),(zp false [20,29,57] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z692 u16 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1382 u31 31),(zp true [19,31,41] [] 0 0 (by decide)),(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,24] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z161,(zb 13 2 (by decide)),Z161,Z161⟩,⟨Z958,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z958,Z958⟩,⟨(R u95 Z1605 95),(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨bk45.2.1.2.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 31 0 (by decide)),Z300,Z300⟩,⟨Z1111,(zp true [11,31,35] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨(R u116 Z1877 116),(R (R (zp true [31,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1877 116),(R u116 Z1877 116)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z455,(m.conC 2 (by decide)),Z455,Z455⟩,⟨Z1241,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1241,Z1241⟩,⟨Z2048,(zp false [5,29] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [9,29,53] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u64 (R (zl 63 0 [62,61,59,47,31] (by decide)) u62 62) 64),(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.1⟩,⟨(R u95 Z764 95),(zp true [7,11,31] [] 0 0 (by decide)),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1419,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨bk107.1.2.1.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z187,(zb 18 0 (by decide)),Z187,Z187⟩,⟨Z995,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z995,Z995⟩,⟨(R u95 (R u80 Z1654 80) 95),(zp true [25,59,62] [] 0 0 (by decide)),(R u95 (R u80 Z1654 80) 95),(R u95 (R u80 Z1654 80) 95)⟩,⟨(R Z2457 u16 16),(zp false [3,6,23] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z350 u87 87),(zb 35 5 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1134,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z1134,Z1134⟩,⟨Z1949,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1949,Z1949⟩,⟨(R u116 Z2670 116),(zp false [5,29,39] [] 0 0 (by decide)),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z499,(zp true [7,31] [32] 0 1 (by decide)),Z499,Z499⟩,⟨(R Z1301 u93 93),(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u56 Z2065 56),(zp false [6,23] [46] 0 1 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨bk49.2.2.2.2.2.2,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.2.2.2,bk49.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 3 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u80 (R Z829 u78 78) 80),(zp true [7,19,38] [] 0 0 (by decide)),(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1437,(zp true [21,41,47] [] 0 0 (by decide)),Z1437,Z1437⟩,⟨bk107.2.1.2.2.1.1,(zp false [23,53] [40] 1 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 22 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R u116 Z1031 116),(zp true [11,19,59] [] 0 0 (by decide)),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1768,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 41 4 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1152,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1152,Z1152⟩,⟨Z1979,(zp false [3,17] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.2.2.1.1,(zp false [6,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1318,(zp true [14,31,35] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨(R Z2098 u120 120),(zp false [9,23] [40] 1 0 (by decide)),(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2986,(zp false [17,39,54] [] 0 0 (by decide)),Z2986,Z2986⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 7 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z921,(zp true [7,25,62] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1524,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1524,Z1524⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z270,(zb 26 2 (by decide)),Z270,Z270⟩,⟨Z1095,(zp true [11,25,41] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨bk107.1.1.2.2.2.2,(R (R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,6,23] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨(R u80 Z394 80),(zb 48 0 (by decide)),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1206,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1206,Z1206⟩,⟨Z2000,(zp false [3,53] [40] 1 0 (by decide)),Z2000,Z2000⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩,⟨⟨(R Z591 u16 16),(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1343,(R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1343,Z1343⟩,⟨Z2174,(zp false [17,23] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u95 (zu 62 1 [60,58,30] (by decide)) 95),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),bk65.1.1.1.2.1⟩,⟨(R Z697 u16 16),(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u95 Z1397 95),(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨bk107.1.2.2.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z165,(zb 14 0 (by decide)),Z165,Z165⟩,⟨Z970,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z970,Z970⟩,⟨(R u95 (R (R Z1620 u87 87) u93 93) 95),(zp true [25,31,37] [] 0 0 (by decide)),(R u95 (R (R Z1620 u87 87) u93 93) 95),(R u95 (R (R Z1620 u87 87) u93 93) 95)⟩,⟨bk109.2.1.2.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨Z310,(zb 31 4 (by decide)),Z310,Z310⟩,⟨Z1115,(zp true [11,31,47] [] 0 0 (by decide)),Z1115,Z1115⟩,⟨(R u116 Z1883 116),(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u116 Z1883 116),(R u116 Z1883 116)⟩,⟨(R u116 bk113.2.1.2.2.1 116),(zp false [5,20,53] [] 0 0 (by decide)),(R u116 bk113.2.1.2.2.1 116),(R u116 bk113.2.1.2.2.1 116)⟩⟩,⟨⟨Z470,(m.conC 7 (by decide)),Z470,Z470⟩,⟨(R (R Z1250 u87 87) u120 120),(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u56 Z2052 56),(zp false [5,54] [40] 1 0 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),(zp false [17,18,20] [] 0 0 (by decide)),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u80 Z810 80),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨Z1423,(zp true [21,25,37] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.1.2.2,(zp false [20,54] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 18 5 (by decide)),Z191,Z191⟩,⟨Z1003,(zp true [11,14,19] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.1.2.1,(zp false [3,9,33] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z354,(zb 37 1 (by decide)),Z354,Z354⟩,⟨Z1138,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨Z1956,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1956,Z1956⟩,⟨(R (R u116 Z2677 116) u120 120),(zp false [5,33,53] [] 0 0 (by decide)),(R (R u116 Z2677 116) u120 120),(R (R u116 Z2677 116) u120 120)⟩⟩,⟨⟨(R Z506 u78 78),(zp true [11,31] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1306 u93 93),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u56 Z2069 56),(zp false [6,29] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 5 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,21,26] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1475,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1475,Z1475⟩,⟨bk107.2.1.2.2.1.2,(zp false [23,57] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 23 3 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1044,(zp true [11,21,26] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1774,(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),Z1774,Z1774⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z382,(zb 42 3 (by decide)),Z382,Z382⟩,⟨Z1160,(R (R (zp true [13,21,28] [] 0 0 (by decide)) u78 78) u93 93),Z1160,Z1160⟩,⟨Z1984,(zp false [3,23] [40] 1 0 (by decide)),Z1984,Z1984⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1322,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1322,Z1322⟩,⟨Z2102,(zp false [9,29] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨(R Z2993 u126 126),(zp false [18,23,24] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 9 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z926,(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),Z926,Z926⟩,⟨Z1533,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1533,Z1533⟩,⟨bk109.2.1.1.1.2,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z277,(zb 27 2 (by decide)),Z277,Z277⟩,⟨Z1099,(zp true [11,26,31] [] 0 0 (by decide)),Z1099,Z1099⟩,⟨Z1841,(zp true [31,35,47] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z398,(zb 48 5 (by decide)),Z398,Z398⟩,⟨(R u56 Z1210 56),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z2020,(zp false [3,57] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2790 56),(zp false [9,23,24] [] 0 0 (by decide)),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u80 Z602 80),(R (R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u93 93) u126 126),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1353,(zp true [19,25,41] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨Z2178,(zp false [17,29] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u64 (R u56 (zu 63 0 [62,59,55] (by decide)) 56) 64),(zp false [23,29,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R (R Z748 u16 16) u31 31),(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨(R u95 Z1403 95),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨bk107.1.2.2.2.1.1,(zp false [18,54] [40] 1 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z175,(zb 14 4 (by decide)),Z175,Z175⟩,⟨(R Z985 u87 87),(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u95 (R (R Z1624 u87 87) u93 93) 95),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u95 (R (R Z1624 u87 87) u93 93) 95),(R u95 (R (R Z1624 u87 87) u93 93) 95)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [53,54] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z322,(zb 33 2 (by decide)),Z322,Z322⟩,⟨Z1125,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨Z1913,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1913,Z1913⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,23,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z477,(zb 62 2 (by decide)),Z477,Z477⟩,⟨Z1254,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨(R u56 Z2057 56),(zp false [6,9] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u64 (R u56 Z2849 56) 64),(zp false [17,20,23] [] 0 0 (by decide)),(R u64 (R u56 Z2849 56) 64),(R u64 (R u56 Z2849 56) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 3 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),bk1.1.2.1.2.2.2⟩,⟨(R u80 Z820 80),(R (zp true [7,13,47] [] 0 0 (by decide)) u78 78),(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1427,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1427,Z1427⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,24] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 20 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1016,(zp true [11,14,59] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,31,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z360,(zb 38 1 (by decide)),Z360,Z360⟩,⟨Z1142,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1142,Z1142⟩,⟨Z1964,(zp false [20] [40,46] 1 0 (by decide)),Z1964,Z1964⟩,⟨bk49.2.2.1.1.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,(zp true [14,25,31] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2080,(zp false [6,53] [40] 1 0 (by decide)),Z2080,Z2080⟩,⟨Z2960,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2960,Z2960⟩⟩⟩,⟨⟨⟨Z88,(zb 5 4 (by decide)),Z88,Z88⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1488 u31 31),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1488 u31 31),(R Z1488 u31 31)⟩,⟨bk45.1.2.2.2.1,(zp false [24,33] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z249,(zb 24 2 (by decide)),Z249,Z249⟩,⟨Z1064,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u126 126),Z1064,Z1064⟩,⟨Z1781,(R (zp true [28,35,47] [] 0 0 (by decide)) u93 93),Z1781,Z1781⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z386,(zb 44 2 (by decide)),Z386,Z386⟩,⟨(R Z1169 u31 31),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z1989,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1989,Z1989⟩,⟨(R u56 Z2747 56),(zp false [6,33,54] [] 0 0 (by decide)),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z573,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),Z573,Z573⟩,⟨Z1326,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1326,Z1326⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2997 u126 126),(zp false [18,23,53] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨Z141,(zb 11 0 (by decide)),Z141,Z141⟩,⟨Z932,(zp true [7,31,35] [] 0 0 (by decide)),Z932,Z932⟩,⟨(R Z1544 u62 62),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R Z1544 u62 62),(R Z1544 u62 62)⟩,⟨bk109.1.2.1.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z289,(zb 28 1 (by decide)),Z289,Z289⟩,⟨Z1103,(zp true [11,26,59] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1859,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨(R u116 bk113.1.2.1.2.2.1 116),(zp false [5,9,53] [] 0 0 (by decide)),(R u116 bk113.1.2.1.2.2.1 116),(R u116 bk113.1.2.1.2.2.1 116)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 5 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u56 Z1217 56),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2028,(zp false [5,18] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u56 Z2795 56),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨bk45.1.1.1.1.1,(zp true [31,41] [16] 1 0 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R Z1357 u92 92),(zp true [19,26,37] [] 0 0 (by decide)),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2204,(zp false [17,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u116 Z3092 116),(zp false [20,23,53] [] 0 0 (by decide)),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(R u64 (R u56 (zu 63 0 [59,55,47] (by decide)) 56) 64),(zp false [23,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u95 (R u80 Z753 80) 95),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R u95 (R u80 Z753 80) 95),(R u95 (R u80 Z753 80) 95)⟩,⟨Z1415,(R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1415,Z1415⟩,⟨bk107.2.1.1.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z181,(zb 17 2 (by decide)),Z181,Z181⟩,⟨Z990,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z990,Z990⟩,⟨(R u64 Z1640 64),(zp true [25,47,59] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,5,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z335,(zb 35 0 (by decide)),Z335,Z335⟩,⟨Z1130,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1130,Z1130⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u116 Z2663 116),(zp false [5,23,57] [] 0 0 (by decide)),(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z484,(zb 63 1 (by decide)),Z484,Z484⟩,⟨Z1276,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1276,Z1276⟩,⟨(R u56 Z2061 56),(zp false [6,18] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R u56 Z2856 56),(zp false [17,23,29] [] 0 0 (by decide)),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(m.conC 7 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u80 (R Z824 u78 78) 80),(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1432,(R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1432,Z1432⟩,⟨bk43.2.1.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 20 5 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u116 Z1022 116),(R (zp true [11,19,28] [] 0 0 (by decide)) u93 93),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1745,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1745,Z1745⟩,⟨bk49.1.2.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩⟩,⟨⟨Z369,(zb 41 0 (by decide)),Z369,Z369⟩,⟨Z1146,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1146,Z1146⟩,⟨Z1969,(zp false [3,5] [46] 0 1 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.1.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1314,(zp true [14,26,59] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2088,(zp false [6,57] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R Z2971 u62 62),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 7 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z906,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z906,Z906⟩,⟨Z1519,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u87 87) u93 93),Z1519,Z1519⟩,⟨bk45.1.2.1.2.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z263,(zb 25 0 (by decide)),Z263,Z263⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨bk43.1.1.2.2.1.1,(R (R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u93 93) u126 126),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.1.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R u80 Z390 80),(zb 47 2 (by decide)),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1201,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),Z1201,Z1201⟩,⟨Z1993,(zp false [3,39] [40] 0 0 (by decide)),Z1993,Z1993⟩,⟨Z2779,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2779,Z2779⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1339,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1339,Z1339⟩,⟨Z2155,(zp false [17,18] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨Z151,(zb 11 4 (by decide)),Z151,Z151⟩,⟨Z941,(zp true [7,31,59] [] 0 0 (by decide)),Z941,Z941⟩,⟨(R (R (R Z1569 u78 78) u93 93) u126 126),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R (R (R Z1569 u78 78) u93 93) u126 126),(R (R (R Z1569 u78 78) u93 93) u126 126)⟩,⟨Z2329,(zp false [29,54] [40] 1 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z296,(zb 29 2 (by decide)),Z296,Z296⟩,⟨Z1107,(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),Z1107,Z1107⟩,⟨(R u116 Z1869 116),(zp true [31,41,47] [] 0 0 (by decide)),(R u116 Z1869 116),(R u116 Z1869 116)⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 57 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u56 Z1221 56),(R (R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u93 93) u126 126),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2041,(zp false [5,23] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2827,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2827,Z2827⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1364,(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),Z1364,Z1364⟩,⟨bk43.2.1.1.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk45.2.2.1.2.2.2,(zp false [20,29,33] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
