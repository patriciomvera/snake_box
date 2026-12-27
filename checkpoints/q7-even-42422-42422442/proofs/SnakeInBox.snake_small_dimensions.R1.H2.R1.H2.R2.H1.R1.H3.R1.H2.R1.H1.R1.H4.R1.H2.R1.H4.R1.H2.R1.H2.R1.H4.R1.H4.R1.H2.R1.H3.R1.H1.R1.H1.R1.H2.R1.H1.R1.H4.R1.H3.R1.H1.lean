import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s40056 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 974963) (lf 950363984509779982) (lf 57349)) (node (lf 2080595979) (lf 3506559) (lf 8707800029585975410702) (lf 2080595979)) (node (lf 11585104751532957909034) (lf 1144013271063314448) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 974937) (lf 1144013272673927208) (lf 974937) (lf 974937))) (node (node (lf 40134926082057) (lf 1843393) (lf 1004407181648838694) (lf 40134926082057)) (node (lf 125906229469349) (lf 10940039198) (lf 828753601907441700) (lf 125906229469349)) (node (lf 21475369022) (lf 123155503644696) (lf 21475369022) (lf 21475369022)) (node (lf 2056347) (lf 12886376512) (lf 2056347) (lf 2056347))) (node (node (lf 918828891447050372) (lf 3162411) (lf 720654014831771656) (lf 918828891447050372)) (node (lf 837764100167843978) (lf 100067639058486) (lf 1062953978012991550) (lf 837764100167843978)) (node (lf 128106595147973) (lf 837764092583575580) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 1008911881727639616) (lf 16443613413) (lf 16443613413))) (node (node (lf 46731190542357) (lf 3490133) (lf 855771899526365196) (lf 46731190542357)) (node (lf 8929061901273753084066) (lf 1135030259721961539) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 8781650092566125297862) (lf 9371720695450234617886) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 9298059838636526469184) (lf 15906676909) (lf 15906676909)))) (node (node (node (lf 1335435) (lf 206715971502168) (lf 1004407180440879124) (lf 1335435)) (node (lf 10551960982613777399822) (lf 878304191582781456) (lf 882795697656070180) (lf 10551960982613777399822)) (node (lf 102816351084699) (lf 7600923328666862616592) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728711) (lf 9371846801737359360040) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3195149) (lf 1098994318964588586) (lf 110512261177481)) (node (lf 127005875298439) (lf 864783498371137576) (lf 9002803831672416895012) (lf 127005875298439)) (node (lf 1597507) (lf 7822257240352062128152) (lf 1597507) (lf 1597507)) (node (lf 1826975) (lf 139650191573046) (lf 1826975) (lf 1826975))) (node (node (lf 927828394321764490) (lf 3326259) (lf 1071944681372106760) (lf 927828394321764490)) (node (lf 11068262641749675245580) (lf 864791194952532022) (lf 8781695128555888640080) (lf 11068262641749675245580)) (node (lf 8560262142083443753096) (lf 100067638165532) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257863) (lf 1144052855897833596) (lf 15638257863) (lf 15638257863))) (node (node (lf 954862087250813074) (lf 3539297) (lf 6494019602851450667020) (lf 954862087250813074)) (node (lf 12148056213) (lf 774698303697944592) (lf 12148056213) (lf 12148056213)) (node (lf 12396576851988690042896) (lf 1135006072748081182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718415) (lf 9371873840927309676616) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 9463472261) (lf 16846315707) (lf 14966784160) (lf 9463472261)) (node (lf 123705863954585) (lf 878301993096364056) (lf 1098971778305130538) (lf 123705863954585)) (node (lf 138551351525548) (lf 900803493189877784) (lf 138551351525548) (lf 138551351525548)) (node (lf 794713) (lf 138550008840236) (lf 794713) (lf 794713))) (node (node (lf 11476770955) (lf 3326229) (lf 116012436881488) (lf 11476770955)) (node (lf 57727649128457) (lf 1008913530458210348) (lf 8560081975002093977638) (lf 57727649128457)) (node (lf 117111478853765) (lf 9371864807339775852568) (lf 117111478853765) (lf 117111478853765)) (node (lf 942187) (lf 112163608428616) (lf 942187) (lf 942187))) (node (node (lf 10035389090457605750792) (lf 3506497) (lf 828759097586614280) (lf 10035389090457605750792)) (node (lf 8707655931444491223180) (lf 1008913531397734458) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 59928551661581) (lf 1135009369000722460) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638241449) (lf 8265060179407863906358) (lf 15638241449) (lf 15638241449))) (node (node (lf 10671546515) (lf 3162479) (lf 1071957875780075532) (lf 10671546515)) (node (lf 101717107859607) (lf 9297870661063897497616) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206733) (lf 7600923336363444011038) (lf 15101206733) (lf 15101206733)) (node (lf 15906513073) (lf 950350789967396872) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 9597689991) (lf 14093884496544902529118) (lf 950357388916310052) (lf 9597689991)) (node (lf 417827) (lf 13087703068) (lf 114361558630480) (lf 417827)) (node (lf 106115691405471) (lf 8264898033328603856920) (lf 106115691405471) (lf 106115691405471)) (node (lf 614427) (lf 8264979109117012951084) (lf 614427) (lf 614427))) (node (node (lf 42334217805837) (lf 3473695) (lf 1062965523690389572) (lf 42334217805837)) (node (lf 128105521160357) (lf 13422362691) (lf 8560226092389193351210) (lf 128105521160357)) (node (lf 13893165191) (lf 1134993975837704220) (lf 13893165191) (lf 13893165191)) (node (lf 8929278100447367282850) (lf 139653010145376) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 114909770817673) (lf 3457357) (lf 8707908112678497615880) (lf 114909770817673)) (node (lf 12953460881) (lf 918844288233209928) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 1135020364117164060) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224444023324234301610) (lf 9371810782835944980538) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 119307280490633) (lf 3506553) (lf 1098966279539032078) (lf 119307280490633)) (node (lf 101717107875993) (lf 9371720687753653223440) (lf 101717107875993) (lf 101717107875993)) (node (lf 64327135043605) (lf 105564391079976) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329415253) (lf 950352989259120652) (lf 68727329415253) (lf 68727329415253))))) (node (node (node (node (lf 548871) (lf 8523800631) (lf 1044951121556996110) (lf 548871)) (node (lf 12550660251) (lf 107212047613968) (lf 8781695092272004923406) (lf 12550660251)) (node (lf 94905178124557991190806554) (lf 7822239221555506102288) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 679959) (lf 9371765736944066543656) (lf 679959) (lf 679959))) (node (node (lf 79791760605869320014209028) (lf 3219847) (lf 1062965521677123622) (lf 79791760605869320014209028)) (node (lf 6641602578041397330052) (lf 878307491057238046) (lf 6494019616045590200356) (lf 6641602578041397330052)) (node (lf 12953575609) (lf 864790094702706712) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 14228553812) (lf 16980386013) (lf 16980386013))) (node (node (lf 9961376916589078724614) (lf 3309867) (lf 8559928836122088685576) (lf 9961376916589078724614)) (node (lf 1053944578863022218) (lf 107215270084672) (lf 1062963873617641552) (lf 1053944578863022218)) (node (lf 128107132035269) (lf 1144008871808172060) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443547813) (lf 954873084245606472) (lf 16443547813) (lf 16443547813))) (node (node (lf 10182981044251920580612) (lf 3424599) (lf 1062937482385784844) (lf 10182981044251920580612)) (node (lf 101716973740197) (lf 1144052856904466556) (lf 101716973740197) (lf 101716973740197)) (node (lf 8781650092016033906830) (lf 105563719991326) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 9298077853035035983936) (lf 139104127393965) (lf 139104127393965)))) (node (node (node (lf 7158066364012550996100) (lf 8389615723) (lf 1071972719723921428) (lf 7158066364012550996100)) (node (lf 88521357582479) (lf 878307490117713936) (lf 1071946882005975076) (lf 88521357582479)) (node (lf 12953542829) (lf 7822320286348798918672) (lf 12953542829) (lf 12953542829)) (node (lf 2023647) (lf 9298113868637915480104) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 3162383) (lf 950363986925699122) (lf 7379454313395251101828)) (node (lf 8486322021408760414342) (lf 1008898681950724136) (lf 1071957877390688292) (lf 8486322021408760414342)) (node (lf 1614019) (lf 7379562404179991855128) (lf 1614019) (lf 1614019)) (node (lf 193520556818512) (lf 113262180548666) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 9346855575561) (lf 3506487) (lf 7674584199774221926408) (lf 9346855575561)) (node (lf 95119232770189) (lf 954870335600754742) (lf 9003083092232709718120) (lf 95119232770189)) (node (lf 13893214411) (lf 116560312827932) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 8264979114614571089974) (lf 16577781927) (lf 16577781927))) (node (node (lf 1237015) (lf 3260771) (lf 8560054939110678544396) (lf 1237015)) (node (lf 9002839869819446395028) (lf 837748699420655632) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 114912858317001) (lf 7822239229252087496734) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040960209) (lf 9371873843126332932172) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 10000375941) (lf 68727732084845) (lf 107762877620292) (lf 10000375941)) (node (lf 106113677861009) (lf 918841536568459288) (lf 936845490254381104) (lf 106113677861009)) (node (lf 35738356244535) (lf 810734804546076696) (lf 35738356244535) (lf 35738356244535)) (node (lf 729113) (lf 918833291573428268) (lf 729113) (lf 729113))) (node (node (lf 13624270987) (lf 3473689) (lf 130856045183086) (lf 13624270987)) (node (lf 92919941079177) (lf 1597620) (lf 9002893904764476096550) (lf 92919941079177)) (node (lf 8412670172896167502018) (lf 9298167903037351002136) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925349) (lf 139651399532616) (lf 1925349) (lf 1925349))) (node (node (lf 97316511015053) (lf 3195205) (lf 936849886690279432) (lf 97316511015053)) (node (lf 35737416605713) (lf 900825489529700416) (lf 35737416605713) (lf 35737416605713)) (node (lf 12249124496039062568972) (lf 927847081589604380) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 9371873831031705026614) (lf 7449976939) (lf 7449976939))) (node (node (lf 12282159239) (lf 3342703) (lf 8781587004781436207116) (lf 12282159239)) (node (lf 135802505322663) (lf 7084306408210998558736) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085524113) (lf 9298059819944828796958) (lf 123709085524113) (lf 123709085524113)) (node (lf 1712305) (lf 855758701561626632) (lf 1712305) (lf 1712305)))) (node (node (node (lf 10134610055) (lf 17114816703) (lf 1004407181514620964) (lf 10134610055)) (node (lf 1466531) (lf 105564055535644) (lf 882809991307231294) (lf 1466531)) (node (lf 140200551866551) (lf 6862963498122637312024) (lf 140200551866551) (lf 140200551866551)) (node (lf 1810643) (lf 7822320301741961707564) (lf 1810643) (lf 1810643))) (node (node (lf 81000834017453136196747268) (lf 3195173) (lf 1062977069569114216) (lf 81000834017453136196747268)) (node (lf 128105521160329) (lf 14227767331) (lf 8781695107665167712298) (lf 128105521160329)) (node (lf 44535120453701) (lf 819747494782369820) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047258181) (lf 954863188640956470) (lf 7047258181) (lf 7047258181))) (node (node (lf 7674638247921714299016) (lf 3440975) (lf 6051171644292049518604) (lf 7674638247921714299016)) (node (lf 63225878470707) (lf 927853686511222860) (lf 63225878470707) (lf 63225878470707)) (node (lf 61028331806735) (lf 1144037459110920220) (lf 61028331806735) (lf 61028331806735)) (node (lf 68726792429613) (lf 8265060181606887161914) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 6789122479188201341064) (lf 3375485) (lf 7674584203072756809742) (lf 6789122479188201341064)) (node (lf 106115288604825) (lf 105562780467216) (lf 106115288604825) (lf 106115288604825)) (node (lf 121510599237829) (lf 116559507521576) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727329300565) (lf 1044951121422778380) (lf 68727329300565) (lf 68727329300565))))) (node (node (node (node (lf 1204357) (lf 17114783927) (lf 1098994317085540366) (lf 1204357)) (node (lf 156132597514260) (lf 878294295977984016) (lf 855771900063236116) (lf 156132597514260)) (node (lf 16845889723) (lf 7084387473004291375120) (lf 16845889723) (lf 16845889723)) (node (lf 581655) (lf 7379562412976084877352) (lf 581655) (lf 581655))) (node (node (lf 110511187370119) (lf 3285391) (lf 950357389318963242) (lf 110511187370119)) (node (lf 8412526040113556504708) (lf 1008913529518686238) (lf 8560054952304818077732) (lf 8412526040113556504708)) (node (lf 106115691323553) (lf 1144013271600185368) (lf 106115691323553) (lf 106115691323553)) (node (lf 1135030266232471756) (lf 102266795671606) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 87420906365063) (lf 3211569) (lf 747685508200841224) (lf 87420906365063)) (node (lf 59926672416811) (lf 116561320247380) (lf 1071984267011932264) (lf 59926672416811)) (node (lf 128107668971721) (lf 12885426204) (lf 128107668971721) (lf 128107668971721)) (node (lf 7449944167) (lf 1008918478797406284) (lf 7449944167) (lf 7449944167))) (node (node (lf 117108257235091) (lf 3490139) (lf 828752500785184780) (lf 117108257235091)) (node (lf 16443154611) (lf 6715299469142098378768) (lf 16443154611) (lf 16443154611)) (node (lf 44535523155985) (lf 116558836432926) (lf 44535523155985) (lf 44535523155985)) (node (lf 69826438291535) (lf 8265096213702441074752) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 2483101701) (lf 8523833403) (lf 116009618112550) (lf 2483101701)) (node (lf 105014031999119) (lf 1144021517400522768) (lf 101166211137574) (lf 105014031999119)) (node (lf 16980074669) (lf 9371864802941729341456) (lf 16980074669) (lf 16980074669)) (node (lf 2023575) (lf 100067101294636) (lf 2023575) (lf 2023575))) (node (node (lf 1006739467) (lf 3408145) (lf 1044951123972915250) (lf 1006739467)) (node (lf 22542605918217) (lf 11544059948) (lf 7674728330355460833316) (lf 22542605918217)) (node (lf 46734412161093) (lf 9298023787849274884120) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101206689) (lf 139650460008506) (lf 15101206689) (lf 15101206689))) (node (node (lf 44531361898505) (lf 3162431) (lf 6494001586253917896712) (lf 44531361898505)) (node (lf 130303739125901) (lf 1144014371850010678) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893197963) (lf 837769590141796380) (lf 13893197963) (lf 13893197963)) (node (lf 7047274569) (lf 7600923349557583544374) (lf 7047274569) (lf 7047274569))) (node (node (lf 3691192343) (lf 3211625) (lf 828759097855049740) (lf 3691192343)) (node (lf 65424633258023) (lf 1143993478645252112) (lf 65424633258023) (lf 65424633258023)) (node (lf 123709085573321) (lf 7084387480700872769566) (lf 123709085573321) (lf 123709085573321)) (node (lf 1958097) (lf 116009886015530) (lf 1958097) (lf 1958097)))) (node (node (node (lf 13221666949) (lf 208915598835820) (lf 122609506451536) (lf 13221666949)) (node (lf 1008894837821472912) (lf 1134990677303123992) (lf 1098975076840013872) (lf 1008894837821472912)) (node (lf 69823350956087) (lf 8264852997332330070040) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 6863008545114027376684) (lf 15101272265) (lf 15101272265))) (node (node (lf 1155085) (lf 3391773) (lf 1044951124778221630) (lf 1155085)) (node (lf 128104984289447) (lf 13087719478) (lf 828759099868315690) (lf 128104984289447)) (node (lf 8412670172895966150788) (lf 10603446300) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925351) (lf 139651667968076) (lf 1925351) (lf 1925351))) (node (node (lf 97317584773263) (lf 3342661) (lf 1098979473275912200) (lf 97317584773263)) (node (lf 1369121227708629008) (lf 954868685058244672) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 130306155323589) (lf 1144019866924613660) (lf 130306155323589) (lf 130306155323589)) (node (lf 7181262891) (lf 9371954895824997842998) (lf 7181262891) (lf 7181262891))) (node (node (lf 10330573011789929414664) (lf 3309941) (lf 8781713105571002810380) (lf 10330573011789929414664)) (node (lf 9076626847213796245654) (lf 8264898028930557345808) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728595) (lf 9371900839435329765406) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 950373879711924232) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 13356032135) (lf 2089213) (lf 1062965521542905892) (lf 13356032135)) (node (lf 10773348923201055662114) (lf 116559171977244) (lf 1098982773421408318) (lf 10773348923201055662114)) (node (lf 1144019871287689398) (lf 12080840728) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1827019) (lf 7822338316140471222316) (lf 1827019) (lf 1827019))) (node (node (lf 112711552835723) (lf 3326245) (lf 1099009165123027054) (lf 112711552835723)) (node (lf 8560118005452542083208) (lf 15033720928) (lf 1044936280431722544) (lf 8560118005452542083208)) (node (lf 44535120437257) (lf 918826688060915740) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 900822192135667770) (lf 7315693605) (lf 7315693605))) (node (node (lf 3422724115) (lf 3211601) (lf 8707502790911056789516) (lf 3422724115)) (node (lf 11289920815357025861650) (lf 1144026468625399884) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 100949364644900102929465358) (lf 6862945487022662680606) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429720636300764741676) (lf 8265096210403906191418) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7969822190145161576584) (lf 3473789) (lf 828753600431046670) (lf 7969822190145161576584)) (node (lf 833265998702641304) (lf 138548129792016) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 121510330671253) (lf 819754099502661672) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 950349690858405902) (lf 139104664330421) (lf 139104664330421))))) (node (node (node (node (lf 1204359) (lf 1693418338862825560) (lf 950352989795991572) (lf 1204359)) (node (lf 1302559) (lf 98965710462992) (lf 765702107344224292) (lf 1302559)) (node (lf 12550758555) (lf 9297996761853464100880) (lf 12550758555) (lf 12550758555)) (node (lf 1827033) (lf 8265006128515753967656) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3350935) (lf 950373881993625642) (lf 92919001325701)) (node (lf 10847144904496058220550) (lf 1144001175226966046) (lf 828759099465662500) (lf 10847144904496058220550)) (node (lf 1581241) (lf 8264961083723387158552) (lf 1581241) (lf 1581241)) (node (lf 778271) (lf 113261912113206) (lf 778271) (lf 778271))) (node (node (lf 113810124955783) (lf 3195187) (lf 855771899257929736) (lf 113810124955783)) (node (lf 26941055082509) (lf 138551552802940) (lf 1099009163311087726) (lf 26941055082509)) (node (lf 7969930299079227113608) (lf 14227767324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449927719) (lf 1135023666410520660) (lf 7449927719) (lf 7449927719))) (node (node (lf 117110136316053) (lf 3408225) (lf 8781388846397831544844) (lf 117110136316053)) (node (lf 16443187381) (lf 8264825971336519286800) (lf 16443187381) (lf 16443187381)) (node (lf 53331750395977) (lf 819754098831573022) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114718443) (lf 9372081002112122585152) (lf 17114718443) (lf 17114718443)))) (node (node (node (lf 4630618117) (lf 16980598971) (lf 122607358967856) (lf 4630618117)) (node (lf 8191210140627843072142) (lf 10200834072) (lf 882798996190953514) (lf 8191210140627843072142)) (node (lf 16980025517) (lf 9298167898639304491024) (lf 16980025517) (lf 16980025517)) (node (lf 5973385289) (lf 112161729380396) (lf 5973385289) (lf 5973385289))) (node (node (lf 2885804043) (lf 3178773) (lf 116011228921918) (lf 2885804043)) (node (lf 57727112241161) (lf 878301994438541356) (lf 8781695104366632828964) (lf 57727112241161)) (node (lf 117111747322053) (lf 9298059816646293913624) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 116561118134336) (lf 942181) (lf 942181))) (node (node (lf 44533509398537) (lf 3375425) (lf 8707610875103090622472) (lf 44533509398537)) (node (lf 130304007577741) (lf 864793387533336634) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710733) (lf 900822184887795740) (lf 59928551710733) (lf 59928551710733)) (node (lf 13282128667113555558440) (lf 8265042165009354391606) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10268893331) (lf 3195245) (lf 882806691430170636) (lf 10268893331)) (node (lf 105015777091763) (lf 6715326490739862650896) (lf 105015777091763) (lf 105015777091763)) (node (lf 14027448465) (lf 8264979101420431556638) (lf 14027448465) (lf 14027448465)) (node (lf 15906709713) (lf 950340894362599432) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 1006706695) (lf 2072797) (lf 134154579869812) (lf 1006706695)) (node (lf 1008911880453030032) (lf 92369915805724) (lf 1044932980823097394) (lf 1008911880453030032)) (node (lf 69823216705567) (lf 7084306412609045069848) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 9371765739143089799212) (lf 680011) (lf 680011))) (node (node (lf 24740957921293) (lf 3522845) (lf 1071972722542493758) (lf 24740957921293)) (node (lf 101716705222821) (lf 13087752250) (lf 855785095679164458) (lf 101716705222821)) (node (lf 13893181639) (lf 864777994168942620) (lf 13893181639) (lf 13893181639)) (node (lf 1925315) (lf 123159530176596) (lf 1925315) (lf 1925315))) (node (node (lf 114908697043081) (lf 3457353) (lf 9002893888271801679880) (lf 114908697043081)) (node (lf 11879686289) (lf 1135014321366990912) (lf 11879686289) (lf 11879686289)) (node (lf 130305886822541) (lf 954875276826345500) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943819) (lf 7600923351756606799930) (lf 16040943819) (lf 16040943819))) (node (node (lf 84122774184073) (lf 3408249) (lf 792721504877281294) (lf 84122774184073)) (node (lf 101717107974313) (lf 6862963493724590800912) (lf 101717107974313) (lf 101717107974313)) (node (lf 1728707) (lf 94569274638376) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 1098994316682887176) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13745036271621) (lf 2089153) (lf 950357389050527782) (lf 13745036271621)) (node (lf 99517413531813) (lf 138551552344092) (lf 1062977066146562152) (lf 99517413531813)) (node (lf 1144019321196298398) (lf 109961363914776) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 2056403) (lf 9371900847131911159852) (lf 2056403) (lf 2056403))) (node (node (lf 774698310208405636) (lf 3260711) (lf 828739306377019400) (lf 774698310208405636)) (node (lf 10994520700901422022666) (lf 16912449603) (lf 9003074054247129382960) (lf 10994520700901422022666)) (node (lf 99135164195684672269221896) (lf 1144006672784883740) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906709733) (lf 900825490670551104) (lf 15906709733) (lf 15906709733))) (node (node (lf 1220629) (lf 3375445) (lf 747685508469276684) (lf 1220629)) (node (lf 102816485367955) (lf 1135023665269669972) (lf 102816485367955) (lf 102816485367955)) (node (lf 131405666967695) (lf 94568603549726) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906726093) (lf 7527172407557188288576) (lf 15906726093) (lf 15906726093))) (node (node (lf 1946378259) (lf 3383707) (lf 8707628892800135020558) (lf 1946378259)) (node (lf 34638576115755) (lf 900818891184865296) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 927840490559750184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041812513849524) (lf 1004396184921784334) (lf 1135041812513849524) (lf 1135041812513849524)))))) (node (node (node (node (node (lf 90117) (lf 1040503) (lf 1004407180038225934) (lf 90117)) (node (lf 3959676955) (lf 3539327) (lf 8781587005880947834894) (lf 3959676955)) (node (lf 11585104751532957909018) (lf 7084369458605781860368) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 729111) (lf 7084369471799921393704) (lf 729111) (lf 729111))) (node (node (lf 79790579942186610048679940) (lf 139654889996480) (lf 950367284655325222) (lf 79790579942186610048679940)) (node (lf 99517413499013) (lf 10603749406) (lf 7674593222366639472676) (lf 99517413499013)) (node (lf 175926223028272) (lf 138548666662936) (lf 175926223028272) (lf 175926223028272)) (node (lf 9224371956932425629850) (lf 13423247432) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 918828891648401540) (lf 3195179) (lf 6051171642093026263048) (lf 918828891648401540)) (node (lf 1053944578930204834) (lf 102266662314042) (lf 936856486981271620) (lf 1053944578930204834)) (node (lf 110514274869385) (lf 900814488306286620) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 1135012671294242880) (lf 15906676933) (lf 15906676933))) (node (node (lf 46730922074117) (lf 3539285) (lf 882793497290637324) (lf 46730922074117)) (node (lf 8929043885775664726162) (lf 1135030264486920288) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8191291231262545068174) (lf 12080889886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 9371846814931498893376) (lf 16980484301) (lf 16980484301)))) (node (node (node (lf 1597579) (lf 2056315) (lf 950367283447365652) (lf 1597579)) (node (lf 10551960982613777367054) (lf 864770297587589136) (lf 936838893184614436) (lf 10551960982613777367054)) (node (lf 138001260109995) (lf 9298023783451228373008) (lf 138001260109995) (lf 138001260109995)) (node (lf 2023635) (lf 7822338313941447966760) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3244301) (lf 122607895969840) (lf 110512261243017)) (node (lf 819747502366670982) (lf 878307491728326696) (lf 936849888569327652) (lf 819747502366670982)) (node (lf 565315) (lf 8264979098121896673304) (lf 565315) (lf 565315)) (node (lf 1843297) (lf 105565599039546) (lf 1843297) (lf 1843297))) (node (node (lf 927828394321764486) (lf 3359031) (lf 6125057697579801018376) (lf 927828394321764486)) (node (lf 11879686315) (lf 878307492667850806) (lf 9003074071839315427408) (lf 11879686315)) (node (lf 1663051) (lf 105565196386332) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 7084387493895012302902) (lf 15638257831) (lf 15638257831))) (node (node (lf 7822230218758660702340) (lf 3162467) (lf 828755799320117260) (lf 7822230218758660702340)) (node (lf 16443154597) (lf 9663905808) (lf 16443154597) (lf 16443154597)) (node (lf 12396644407632502292496) (lf 1144013272002838558) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1144045712696983758) (lf 9298113886230101524552) (lf 1144045712696983758) (lf 1144045712696983758)))) (node (node (node (lf 10000343173) (lf 16846250171) (lf 104464342736958) (lf 10000343173)) (node (lf 106113677910161) (lf 878304192119652376) (lf 801737501433020464) (lf 106113677910161)) (node (lf 138550948823212) (lf 918817891967795224) (lf 138550948823212) (lf 138550948823212)) (node (lf 6510288921) (lf 139649520484396) (lf 6510288921) (lf 6510288921))) (node (node (lf 13624254603) (lf 3375385) (lf 127557510299752) (lf 13624254603)) (node (lf 10920940888539839889416) (lf 1474595) (lf 936849888703545382) (lf 10920940888539839889416)) (node (lf 125908377247941) (lf 9298086838244058185752) (lf 125908377247941) (lf 125908377247941)) (node (lf 876611) (lf 116561655005256) (lf 876611) (lf 876611))) (node (node (lf 10035389090457605734408) (lf 3522881) (lf 7674638242969750470664) (lf 10035389090457605734408)) (node (lf 1450033) (lf 1135014320964337722) (lf 1450033) (lf 1450033)) (node (lf 12249124497688531386436) (lf 1144016568389681180) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15638012073) (lf 9371864823832450269238) (lf 15638012073) (lf 15638012073))) (node (node (lf 12282159251) (lf 3211631) (lf 1098979473544347660) (lf 12282159251)) (node (lf 135802102669479) (lf 9371657637358869921808) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709085556881) (lf 7822284265248361283614) (lf 123709085556881) (lf 123709085556881)) (node (lf 1908945) (lf 950352988990685192) (lf 1908945) (lf 1908945)))) (node (node (node (lf 10134560903) (lf 14093884496544902398014) (lf 116010826104868) (lf 10134560903)) (node (lf 1351843) (lf 100066497314844) (lf 127555698163816) (lf 1351843)) (node (lf 106115691372703) (lf 9297915701458217795608) (lf 106115691372703) (lf 106115691372703)) (node (lf 1007643) (lf 9371783753541599313964) (lf 1007643) (lf 1007643))) (node (node (lf 80999653353768227677749252) (lf 3490079) (lf 1071972722945146948) (lf 80999653353768227677749252)) (node (lf 128104447385737) (lf 13423370312) (lf 8781587021274110623786) (lf 128104447385737)) (node (lf 15503777927) (lf 1144001175226662940) (lf 15503777927) (lf 15503777927)) (node (lf 1876069) (lf 139654889193596) (lf 1876069) (lf 1876069))) (node (node (lf 114910844690577) (lf 3490125) (lf 8781695088973470040072) (lf 114910844690577)) (node (lf 864788446778294416) (lf 927851487487967304) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 8707854109071898132620) (lf 1144027563506122780) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941613) (lf 8265042167208377647162) (lf 1941613) (lf 1941613))) (node (node (lf 101715631349897) (lf 3539321) (lf 6125057700878335901710) (lf 101715631349897)) (node (lf 106115288703145) (lf 12080775184) (lf 106115288703145) (lf 106115288703145)) (node (lf 12544308436063486623812) (lf 109962437656616) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 8389566565) (lf 122607895674892) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114783987) (lf 1062965520066510862) (lf 77978150488493595035746308)) (node (lf 12550627475) (lf 711647908310794256) (lf 765699907515662356) (lf 12550627475)) (node (lf 12819325107) (lf 8264961079325340647440) (lf 12819325107) (lf 12819325107)) (node (lf 778311) (lf 7084387486198430908456) (lf 778311) (lf 778311))) (node (node (lf 84122371432583) (lf 3227907) (lf 1071972720931880998) (lf 84122371432583)) (node (lf 8412526040113757855906) (lf 900827138461597726) (lf 828755800930730020) (lf 8412526040113757855906)) (node (lf 12953575585) (lf 900818891721736216) (lf 12953575585) (lf 12953575585)) (node (lf 14832804045) (lf 15033860192) (lf 14832804045) (lf 14832804045))) (node (node (lf 9961593089371192508422) (lf 3326251) (lf 7674512142180183867400) (lf 9961593089371192508422)) (node (lf 1417261) (lf 109963243708488) (lf 1071971072872398928) (lf 1417261)) (node (lf 114912455598217) (lf 1474588) (lf 114912455598217) (lf 114912455598217)) (node (lf 15369543845) (lf 1008916279774150728) (lf 15369543845) (lf 15369543845))) (node (node (lf 10182981046450943836164) (lf 3490135) (lf 1098966279404814348) (lf 10182981046450943836164)) (node (lf 134702591025331) (lf 5829855753602429288464) (lf 134702591025331) (lf 134702591025331)) (node (lf 1712209) (lf 109961766567966) (lf 1712209) (lf 1712209)) (node (lf 9298226494919463764140) (lf 9371864829330008408128) (lf 9298226494919463764140) (lf 9298226494919463764140)))) (node (node (node (lf 1089541) (lf 8389615675) (lf 1098994317488193556) (lf 1089541)) (node (lf 105014166282391) (lf 900827137522073616) (lf 1098968479770247204) (lf 105014166282391)) (node (lf 16980123835) (lf 9371846788543219826704) (lf 16980123835) (lf 16980123835)) (node (lf 1826967) (lf 9371900844932887904296) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793767399558) (lf 3293455) (lf 1004407182454145074) (lf 7379454317793767399558)) (node (lf 1035927981061849222) (lf 1008913530189774888) (lf 1098979475154960420) (lf 1035927981061849222)) (node (lf 1630403) (lf 7527136356769936703512) (lf 1630403) (lf 1630403)) (node (lf 15101305041) (lf 116560715481146) (lf 15101305041) (lf 15101305041))) (node (node (lf 26939175854093) (lf 3359035) (lf 8560027915313891016712) (lf 26939175854093)) (node (lf 130303739125925) (lf 1008906383028650038) (lf 9003083094431732973676) (lf 130303739125925)) (node (lf 15772262603) (lf 123157382692892) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 9371783759039157452854) (lf 15503777959) (lf 15503777959))) (node (node (lf 1677910035) (lf 3309923) (lf 8707628891700623392780) (lf 1677910035)) (node (lf 1499191) (lf 864770297587531792) (lf 1499191) (lf 1499191)) (node (lf 123709085573325) (lf 8264961087021922041886) (lf 123709085573325) (lf 123709085573325)) (node (lf 1958121) (lf 9371900864724097204300) (lf 1958121) (lf 1958121)))) (node (node (node (lf 11074117765) (lf 1711436586065756268) (lf 116011631378500) (lf 11074117765)) (node (lf 123705863905425) (lf 954870333587488792) (lf 1044931881311469616) (lf 123705863905425)) (node (lf 35738356244511) (lf 6862900447727854010392) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101272277) (lf 954862088592457772) (lf 15101272277) (lf 15101272277))) (node (node (lf 11476885643) (lf 3490073) (lf 134154580066420) (lf 11476885643)) (node (lf 128104447402149) (lf 12214255651) (lf 8560226090190170095654) (lf 128104447402149)) (node (lf 7822338331541218279556) (lf 9371954879332323426328) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990885) (lf 116561923440716) (lf 1990885) (lf 1990885))) (node (node (lf 114908697059469) (lf 3227973) (lf 1044936277747367944) (lf 114908697059469)) (node (lf 35737416572945) (lf 900827140743299136) (lf 35737416572945) (lf 35737416572945)) (node (lf 130305886871749) (lf 954868679756480540) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 8265096208204882935862) (lf 7315742795) (lf 7315742795))) (node (node (lf 1253401) (lf 3482023) (lf 9002947933666353479692) (lf 1253401)) (node (lf 7010591510958326464662) (lf 7379454313390888255504) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14027399313) (lf 9371846796239801221150) (lf 14027399313) (lf 14027399313)) (node (lf 1071986469257216176) (lf 950363984107126792) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 11208351879) (lf 17114783935) (lf 950367284521107492) (lf 11208351879)) (node (lf 1351717) (lf 107215269134364) (lf 936853186835775550) (lf 1351717)) (node (lf 140200551866527) (lf 7822194189957278826520) (lf 140200551866527) (lf 140200551866527)) (node (lf 1810635) (lf 8265042159511796252716) (lf 1810635) (lf 1810635))) (node (node (lf 81000834017453136398098436) (lf 3227941) (lf 1071984268823871592) (lf 81000834017453136398098436)) (node (lf 6789194545579406164104) (lf 14228414548) (lf 8781713122063677227050) (lf 6789194545579406164104)) (node (lf 57729259987013) (lf 837761893560287260) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1008906384169500726) (lf 7047258149) (lf 7047258149))) (node (node (lf 7674638256168252850316) (lf 3457359) (lf 6272532573176966791180) (lf 7674638256168252850316)) (node (lf 11289668611578869858322) (lf 954875284275494988) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 61028197556295) (lf 1144052852273938460) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 9371864826031473524794) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 7969714099905612644488) (lf 3391869) (lf 8560027918612425900046) (lf 7969714099905612644488)) (node (lf 7084382990303170461848) (lf 112159850332176) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 134705007239381) (lf 123156577386536) (lf 134705007239381) (lf 134705007239381)) (node (lf 13724936101522781798484) (lf 950340894765252622) (lf 13724936101522781798484) (lf 13724936101522781798484))))) (node (node (node (node (lf 1335429) (lf 16577781943) (lf 122606285127700) (lf 1335429)) (node (lf 156132597514252) (lf 9663963152) (lf 1062937482922655764) (lf 156132597514252)) (node (lf 12550824107) (lf 7527109330774125920272) (lf 12550824107) (lf 12550824107)) (node (lf 974871) (lf 7527136365566029725736) (lf 974871) (lf 974871))) (node (node (lf 84122371432581) (lf 3293443) (lf 116010826154026) (lf 84122371432581)) (node (lf 1368103) (lf 1135014319085289502) (lf 8707628904894762926116) (lf 1368103)) (node (lf 12953575601) (lf 7084369463003828371480) (lf 12953575601) (lf 12953575601)) (node (lf 794719) (lf 105565330604086) (lf 794719) (lf 794719))) (node (node (lf 113809185431687) (lf 3244337) (lf 765699906710355976) (lf 113809185431687)) (node (lf 24741897609229) (lf 123157383241824) (lf 1099005864776204392) (lf 24741897609229)) (node (lf 128107132035209) (lf 13422362652) (lf 128107132035209) (lf 128107132035209)) (node (lf 7986815079) (lf 1144026467618766924) (lf 7986815079) (lf 7986815079))) (node (node (lf 117110136283283) (lf 3539291) (lf 7010501415318493364236) (lf 117110136283283)) (node (lf 134702322573477) (lf 6862873421732043227152) (lf 134702322573477) (lf 134702322573477)) (node (lf 53331750412361) (lf 123155906297886) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584176538450182222) (lf 9298113881832055013440) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 4630585349) (lf 17114833147) (lf 116009886548010) (lf 4630585349)) (node (lf 8191075032088930599054) (lf 107212584484888) (lf 792727003643379754) (lf 8191075032088930599054)) (node (lf 12953493677) (lf 8265069165716397735952) (lf 12953493677) (lf 12953493677)) (node (lf 9076798002143725928598) (lf 102266124582956) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 1812045835) (lf 3457297) (lf 1062965522482430002) (lf 1812045835)) (node (lf 57727112241189) (lf 11543273516) (lf 8560226089090658467876) (lf 57727112241189)) (node (lf 97926681079912863791333380) (lf 9371810764144247308312) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8302034753247350751392) (lf 109964048269376) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 26939175837705) (lf 3211583) (lf 828753600028393480) (lf 26939175837705)) (node (lf 11879686309) (lf 1144021519950659638) (lf 11879686309) (lf 11879686309)) (node (lf 8634004080183119200394) (lf 864791188308672540) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7047274537) (lf 7822284278442500816950) (lf 7047274537) (lf 7047274537))) (node (node (lf 2080563219) (lf 3309929) (lf 7010555458514021908492) (lf 2080563219)) (node (lf 11437512784544503578646) (lf 6346391609265000529936) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027448521) (lf 7379535385880762466334) (lf 14027448521) (lf 14027448521)) (node (lf 1958065) (lf 116011228192830) (lf 1958065) (lf 1958065)))) (node (node (node (lf 13221798021) (lf 16980599021) (lf 129756533358700) (lf 13221798021)) (node (lf 1008911880453079192) (lf 1135014318682636312) (lf 101167016443954) (lf 1008911880453079192)) (node (lf 69823350956063) (lf 9371657641756916432920) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101272217) (lf 7527091331768779194412) (lf 15101272217) (lf 15101272217))) (node (node (lf 15944059559947) (lf 3440925) (lf 1044957721847988286) (lf 15944059559947)) (node (lf 101716168335497) (lf 12482723875) (lf 7010555475006696325162) (lf 101716168335497)) (node (lf 1630279) (lf 98966649946140) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 116562057658446) (lf 1990887) (lf 1990887))) (node (node (lf 114909770817679) (lf 3375433) (lf 7674701293364533772296) (lf 114909770817679)) (node (lf 1369129474381414416) (lf 954870336271843392) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 114912724033677) (lf 954873077803057180) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040960235) (lf 9372080996614564446262) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261056275853262868) (lf 3342709) (lf 9003083041655174840332) (lf 1261056275853262868)) (node (lf 9076653869361651826838) (lf 9371702673355143708688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 696403) (lf 9298167906335885885470) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 1044951121154342920) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 7305658333200028598407) (lf 17114833121) (lf 1071972720797663268) (lf 7305658333200028598407)) (node (lf 88255274378863047984037892) (lf 116553870237724) (lf 936856485370658884) (lf 88255274378863047984037892)) (node (lf 9371810785588751548574) (lf 100065759117336) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056415) (lf 8265060173910305767468) (lf 2056415) (lf 2056415))) (node (node (lf 95117487743109) (lf 3162407) (lf 720652915320127496) (lf 95117487743109)) (node (lf 8560118009301034123400) (lf 15033983072) (lf 1062950678941237296) (lf 8560118009301034123400)) (node (lf 57729259970569) (lf 954855485616750620) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 1008908583192756282) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403094675) (lf 3244369) (lf 8781289767206029213708) (lf 10403094675)) (node (lf 102816619602099) (lf 1008922871206674467) (lf 102816619602099) (lf 102816619602099)) (node (lf 100949364644900102929432590) (lf 7084306415907579953182) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110016824868412175078228012) (lf 9371900854828492554298) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7969822190145161560200) (lf 3506557) (lf 8560036925811680657422) (lf 7969822190145161560200)) (node (lf 864792845495894168) (lf 139647641436176) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134704470204565) (lf 837768498012176424) (lf 134704470204565) (lf 134704470204565)) (node (lf 134705544077493) (lf 1004392886386851854) (lf 134705544077493) (lf 134705544077493))))) (node (node (node (node (lf 1335431) (lf 206716105818216) (lf 950357387842568212) (lf 1335431)) (node (lf 17044242358287) (lf 98965710725136) (lf 792723705108496420) (lf 17044242358287)) (node (lf 16845856939) (lf 9371783738148436525072) (lf 16845856939) (lf 16845856939)) (node (lf 1777863) (lf 9298023796645367906344) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370117) (lf 3547567) (lf 1044951123436044330) (lf 110511187370117)) (node (lf 88859811120682653817520134) (lf 1144021518340046878) (lf 7010555471708161441828) (lf 88859811120682653817520134)) (node (lf 1581233) (lf 9371765728147973521432) (lf 1581233) (lf 1581233)) (node (lf 1843423) (lf 116560447045686) (lf 1843423) (lf 1843423))) (node (node (lf 711647915559436422) (lf 3227955) (lf 936836692550746120) (lf 711647915559436422)) (node (lf 59926672416805) (lf 139650057355299) (lf 8707800059272789360708) (lf 59926672416805)) (node (lf 8560226109437932765320) (lf 15033171996) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 6912794663) (lf 1144030865665278036) (lf 6912794663) (lf 6912794663))) (node (node (lf 117110136283269) (lf 3440993) (lf 6494001588452941152268) (lf 117110136283269)) (node (lf 101716973625493) (lf 9297843639466133225488) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 900818892124389406) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943823) (lf 7822338331533634011208) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 2483200005) (lf 17114816755) (lf 122607493185586) (lf 2483200005)) (node (lf 8191210140077751713934) (lf 10201096216) (lf 936842191719497770) (lf 8191210140077751713934)) (node (lf 105565599989932) (lf 10200776728) (lf 105565599989932) (lf 105565599989932)) (node (lf 729173) (lf 113261241024556) (lf 729173) (lf 729173))) (node (node (lf 5033287691) (lf 3227925) (lf 122608298688574) (lf 5033287691)) (node (lf 26940786647049) (lf 918828892922937388) (lf 8781713118765142343716) (lf 26940786647049)) (node (lf 125907840344261) (lf 9371846792941266337816) (lf 125907840344261) (lf 125907840344261)) (node (lf 827459) (lf 123158187999296) (lf 827459) (lf 827459))) (node (node (lf 10035244958226898321416) (lf 3408193) (lf 8781397851398063046664) (lf 10035244958226898321416)) (node (lf 11611185293) (lf 900827140340645946) (lf 11611185293) (lf 11611185293)) (node (lf 59928820162629) (lf 918836583665713180) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638257865) (lf 9298059833138968330294) (lf 15638257865) (lf 15638257865))) (node (node (lf 10671562903) (lf 3244397) (lf 936849886958714892) (lf 10671562903)) (node (lf 101717107957927) (lf 6862900443329807499280) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085556937) (lf 9371783745845017919518) (lf 123709085556937) (lf 123709085556937)) (node (lf 15906709681) (lf 87970057707528) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 2617319431) (lf 16980549869) (lf 134155385176180) (lf 2617319431)) (node (lf 303139) (lf 107213658325020) (lf 1062947379332612146) (lf 303139)) (node (lf 69823216672799) (lf 7379454317788934766616) (lf 69823216672799) (lf 69823216672799)) (node (lf 1007699) (lf 7379535393577343860780) (lf 1007699) (lf 1007699))) (node (node (lf 42333143965709) (lf 3359007) (lf 1098994320306765886) (lf 42333143965709)) (node (lf 97318121808009) (lf 12886237248) (lf 1062950678538584106) (lf 97318121808009)) (node (lf 15503794375) (lf 900806791724777500) (lf 15503794375) (lf 15503794375)) (node (lf 1925283) (lf 138552693194836) (lf 1925283) (lf 1925283))) (node (node (lf 97317584773261) (lf 3539273) (lf 8560226073697495678984) (lf 97317584773261)) (node (lf 106114751733905) (lf 1144019866924613667) (lf 106114751733905) (lf 106114751733905)) (node (lf 130306960629901) (lf 1135019264605519900) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040943787) (lf 7822284280641524072506) (lf 16040943787) (lf 16040943787))) (node (node (lf 88520954912905) (lf 3424633) (lf 101165808336910) (lf 88520954912905)) (node (lf 101717107974297) (lf 7527046280379342618640) (lf 101717107974297) (lf 101717107974297)) (node (lf 1990867) (lf 12080971816) (lf 1990867) (lf 1990867)) (node (lf 2007157) (lf 1004380791624548364) (lf 2007157) (lf 2007157)))) (node (node (node (lf 22541666230281) (lf 17114603713) (lf 116010826121254) (lf 22541666230281)) (node (lf 95119098552453) (lf 139646432731164) (lf 1099008062188847212) (lf 95119098552453)) (node (lf 1581121) (lf 112160387203096) (lf 1581121) (lf 1581121)) (node (lf 1728667) (lf 9371954890327439704108) (lf 1728667) (lf 1728667))) (node (node (lf 918813498284261508) (lf 3309863) (lf 7674476113383164837896) (lf 918813498284261508)) (node (lf 10994736873683535806474) (lf 16913031292) (lf 936849889508851762) (lf 10994736873683535806474)) (node (lf 99135754527523827993837576) (lf 11543085084) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16443580645) (lf 918839889180065856) (lf 16443580645) (lf 16443580645))) (node (node (lf 15944596496403) (lf 3391829) (lf 765699906978791436) (lf 15944596496403)) (node (lf 133603213615283) (lf 1135023667417153620) (lf 133603213615283) (lf 133603213615283)) (node (lf 113813078204559) (lf 6715389548831227346974) (lf 113813078204559) (lf 113813078204559)) (node (lf 15906726061) (lf 7600959383852160712768) (lf 15906726061) (lf 15906726061))) (node (node (lf 1946378251) (lf 3408255) (lf 8781415869095107444750) (lf 1946378251)) (node (lf 32439015923739) (lf 918833289694380048) (lf 32439015923739) (lf 32439015923739)) (node (lf 9002984002601856041108) (lf 954862088324022312) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9298262528114529304756) (lf 1004399483456716814) (lf 9298262528114529304756) (lf 9298262528114529304756)))))) (node (node (node (node (node (lf 90119) (lf 974951) (lf 950367283044712462) (lf 90119)) (node (lf 10671579283) (lf 112163272884259) (lf 9002947934765865107470) (lf 10671579283)) (node (lf 11585104751532957843482) (lf 7379517363785671557136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 680007) (lf 7822239234749645635624) (lf 680007) (lf 680007))) (node (node (lf 79791760605864921497911300) (lf 3162371) (lf 950373881725190182) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 13087522846) (lf 8560036937906308562980) (lf 125906229502117)) (node (lf 175926223028272) (lf 139648178307096) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101305045) (lf 13691682892) (lf 15101305045) (lf 15101305045))) (node (node (lf 1171471) (lf 3244331) (lf 6124958618387998687240) (lf 1171471)) (node (lf 1053936882281627786) (lf 107214867431482) (lf 1044942878038360132) (lf 1053936882281627786)) (node (lf 128107132035271) (lf 954857684640038940) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 1144019870549000256) (lf 15906676901) (lf 15906676901))) (node (node (lf 46731190509573) (lf 3359063) (lf 936836692819181580) (lf 46731190509573)) (node (lf 8929061900174174208146) (lf 1144037461594194016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 8781650092566125297806) (lf 100066161770526) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980484269) (lf 7822338327135587500096) (lf 16980484269) (lf 16980484269)))) (node (node (node (lf 1335443) (lf 8523849851) (lf 1044951121959649300) (lf 1335443)) (node (lf 86441664369572064459407374) (lf 864780748316999696) (lf 1044925284241702948) (lf 86441664369572064459407374)) (node (lf 9224227823600260169882) (lf 9371810759746200797200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728663) (lf 9298077839840896450600) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3293453) (lf 1004407182319927344) (lf 6198790635083801870468)) (node (lf 1035927981128999074) (lf 900827139132686376) (lf 1044936279626416164) (lf 1035927981128999074)) (node (lf 581699) (lf 9297996766251510611992) (lf 581699) (lf 581699)) (node (lf 1585320401457315920) (lf 109963645616186) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 927828394254614662) (lf 3408183) (lf 6493992579054663139336) (lf 927828394254614662)) (node (lf 130304007577771) (lf 918841538581725238) (lf 8781713156148537688168) (lf 130304007577771)) (node (lf 5302231115) (lf 112162266251292) (lf 5302231115) (lf 5302231115)) (node (lf 16040911047) (lf 7527109351664846848054) (lf 16040911047) (lf 16040911047))) (node (node (lf 954862087049461892) (lf 3195235) (lf 7010528436916257636364) (lf 954862087049461892)) (node (lf 16443154581) (lf 98965710405648) (lf 16443154581) (lf 16443154581)) (node (lf 12396644407632502259728) (lf 6863008537417445982238) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16040960233) (lf 9371954905720602493000) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 11074084997) (lf 9372081034555501134010) (lf 116011228725310) (lf 11074084997)) (node (lf 123705863954577) (lf 864780748853870616) (lf 101166882226224) (lf 123705863954577)) (node (lf 138551351476396) (lf 1143997876691763224) (lf 138551351476396) (lf 138551351476396)) (node (lf 729161) (lf 819754099771097132) (lf 729161) (lf 729161))) (node (node (lf 10403045515) (lf 3408153) (lf 129756533555308) (lf 10403045515)) (node (lf 97318121824421) (lf 1474723) (lf 1044936279760633894) (lf 97318121824421)) (node (lf 117111747289221) (lf 9371873814539030609944) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 123158724870216) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79724190736521) (lf 3547567) (lf 8560081958509419560968) (lf 79724190736521)) (node (lf 35737416605737) (lf 1144016570873266234) (lf 35737416605737) (lf 35737416605737)) (node (lf 12248998395249496195084) (lf 900825483422728220) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1049465172316979368) (lf 7822347328837284118582) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671546503) (lf 3244399) (lf 8560226075896518934540) (lf 10671546503)) (node (lf 105015642841255) (lf 92368640737296) (lf 105015642841255) (lf 105015642841255)) (node (lf 14027432081) (lf 9298023791147809767454) (lf 14027432081) (lf 14027432081)) (node (lf 1908913) (lf 950357387037261832) (lf 1908913) (lf 1908913)))) (node (node (node (lf 11208302727) (lf 14093884496544365527102) (lf 122607895871524) (lf 11208302727)) (node (lf 1368227) (lf 107214597963804) (lf 129754721419372) (lf 1368227)) (node (lf 140200686117023) (lf 94568200896536) (lf 140200686117023) (lf 140200686117023)) (node (lf 12765696389844098957338) (lf 7527172396562072010796) (lf 12765696389844098957338) (lf 12765696389844098957338))) (node (node (lf 81000834017446539126980612) (lf 3522847) (lf 1062965524495695952) (lf 81000834017446539126980612)) (node (lf 101716705222793) (lf 13691805772) (lf 9002947950159027896362) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 11274616860) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 864791196093382710) (lf 7315726437) (lf 7315726437))) (node (node (lf 6493974569610265067656) (lf 3359055) (lf 9003074032256896827400) (lf 6493974569610265067656)) (node (lf 1466419) (lf 1135017070347386952) (lf 1466419) (lf 1466419)) (node (lf 8707854107422429315212) (lf 1135023662652096540) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792478765) (lf 9298059835337991585850) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 119307817394313) (lf 3187075) (lf 828752500919402510) (lf 119307817394313)) (node (lf 106115288703129) (lf 100065222246416) (lf 106115288703129) (lf 106115288703129)) (node (lf 12544182333624451366932) (lf 112161460944936) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389566549) (lf 950363984375562252) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 1106053) (lf 16577880247) (lf 1062972117136277518) (lf 1106053)) (node (lf 12550627467) (lf 711647910458277904) (lf 792721505279934484) (lf 12550627467)) (node (lf 12819325099) (lf 9297978747454954586128) (lf 12819325099) (lf 12819325099)) (node (lf 778263) (lf 8264979106917989695528) (lf 778263) (lf 778263))) (node (node (lf 92918464454791) (lf 3252619) (lf 1098994318696153126) (lf 92918464454791)) (node (lf 8412490009117514285188) (lf 918841536971112478) (lf 7010528450110397169700) (lf 8412490009117514285188)) (node (lf 1581247) (lf 1008905282778824728) (lf 1581247) (lf 1581247)) (node (lf 16980353237) (lf 16912908412) (lf 16980353237) (lf 16980353237))) (node (node (lf 87420906365067) (lf 3391789) (lf 8559955857719852957704) (lf 87420906365067)) (node (lf 26941055131685) (lf 112162266964044) (lf 1098992670636671056) (lf 26941055131685)) (node (lf 128107668906181) (lf 12214255644) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 1144024268595511368) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10182981046451145187332) (lf 3359067) (lf 6272631652368769122316) (lf 10182981046451145187332)) (node (lf 12148170917) (lf 6346364587667236257808) (lf 12148170917) (lf 12148170917)) (node (lf 44535523156041) (lf 112160789856286) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 7822347334334842257472) (lf 1957999) (lf 1957999)))) (node (node (node (lf 872488965) (lf 8523833459) (lf 116009483894820) (lf 872488965)) (node (lf 105014166282383) (lf 1008913528579162128) (lf 765703206855852070) (lf 105014166282383)) (node (lf 12550840493) (lf 8265060158517142978576) (lf 12550840493) (lf 12550840493)) (node (lf 2023623) (lf 9298167911833444024360) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399556) (lf 3326223) (lf 950367285460631602) (lf 7379454317793767399556)) (node (lf 1384489) (lf 1144021519011135528) (lf 8707718976887310499876) (lf 1384489)) (node (lf 1663171) (lf 7600923333064909127704) (lf 1663171) (lf 1663171)) (node (lf 15101304993) (lf 123157785346106) (lf 15101304993) (lf 15101304993))) (node (node (lf 44531361898509) (lf 3391803) (lf 8707601867903835865096) (lf 44531361898509)) (node (lf 11611234445) (lf 1008913531129298998) (lf 11611234445) (lf 11611234445)) (node (lf 13758980235) (lf 138550545711132) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 7379562420672666271798) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2080579607) (lf 3342691) (lf 8781415867995595816972) (lf 2080579607)) (node (lf 34638307680295) (lf 927820693310242832) (lf 34638307680295) (lf 34638307680295)) (node (lf 14027448525) (lf 9297978755151535980574) (lf 14027448525) (lf 14027448525)) (node (lf 16040927441) (lf 9372081013107238862932) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 13221601413) (lf 208915598884980) (lf 114359947386960) (lf 13221601413)) (node (lf 123708011454617) (lf 1008913529116033048) (lf 1062946279820984368) (lf 123708011454617)) (node (lf 69823350956091) (lf 7084261376612771282968) (lf 69823350956091) (lf 69823350956091)) (node (lf 14564368585) (lf 1008905284121002028) (lf 14564368585) (lf 14564368585))) (node (node (lf 13624500363) (lf 3522841) (lf 950367286265937982) (lf 13624500363)) (node (lf 101716705222823) (lf 12215148598) (lf 8781695105466144456742) (lf 101716705222823)) (node (lf 8412634141899923931268) (lf 756691601501437980) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876163) (lf 123158993305676) (lf 1876163) (lf 1876163))) (node (node (lf 88520417992841) (lf 3260741) (lf 1062950676256882696) (lf 88520417992841)) (node (lf 11215908654132547092496) (lf 918841539252813888) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 112713566560397) (lf 1008911876090232860) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 9298113876334496874550) (lf 7315742763) (lf 7315742763))) (node (node (lf 13745439023113) (lf 3178869) (lf 8781695091172493295628) (lf 13745439023113)) (node (lf 9076653869361651925158) (lf 7600815242275805528080) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101206673) (lf 8265060166213724373022) (lf 15101206673) (lf 15101206673)) (node (lf 1990771) (lf 1004407179635572744) (lf 1990771) (lf 1990771)))) (node (node (node (lf 13355835527) (lf 17114718399) (lf 950373881590972452) (lf 13355835527)) (node (lf 24741763391493) (lf 109964249595932) (lf 1044939577892864062) (lf 24741763391493)) (node (lf 140200551833759) (lf 8264916047727113371672) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056413) (lf 9371846803936382615596) (lf 2056413) (lf 2056413))) (node (node (lf 95117487743115) (lf 3260709) (lf 1099005866588143720) (lf 95117487743115)) (node (lf 8560118009301034123428) (lf 14227767363) (lf 9003074050948594499626) (lf 8560118009301034123428)) (node (lf 57729259986953) (lf 864783491727163420) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852630117) (lf 1135007173736103990) (lf 7852630117) (lf 7852630117))) (node (node (lf 7674638256168252850312) (lf 3539279) (lf 7674485122781442850828) (lf 7674638256168252850312)) (node (lf 11289920815357227327522) (lf 1008918479804039244) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 100949364644900102929465414) (lf 92369580261406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788191944845590604) (lf 8265069188806141919290) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7969822190145161576596) (lf 3416479) (lf 8707601871202370748430) (lf 7969822190145161576596)) (node (lf 864792845495992488) (lf 116557896908816) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 134704738771141) (lf 138549740404776) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664576181) (lf 116009215311886) (lf 139104664576181) (lf 139104664576181))))) (node (node (node (node (lf 1597573) (lf 1144050111280365750) (lf 950349691261059092) (lf 1597573)) (node (lf 1279038238836817932) (lf 9664225296) (lf 8781695095570539806740) (lf 1279038238836817932)) (node (lf 12550824091) (lf 7600896307069098344464) (lf 12550824091) (lf 12550824091)) (node (lf 103367511432038938879508502) (lf 7600923341861002149928) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454789) (lf 3318163) (lf 1004407181917274154) (lf 92918464454789)) (node (lf 10846928731713944436742) (lf 1144001175226703902) (lf 8781415881189735350308) (lf 10846928731713944436742)) (node (lf 12953526449) (lf 7379517368183718068248) (lf 12953526449) (lf 12953526449)) (node (lf 778319) (lf 109963377180726) (lf 778319) (lf 778319))) (node (node (lf 113810124972175) (lf 3326257) (lf 792721504474628104) (lf 113810124972175)) (node (lf 59926403964965) (lf 123157382692931) (lf 1071986466035187820) (lf 59926403964965)) (node (lf 128107668906121) (lf 13690830876) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274567) (lf 1144027567130394702) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516071190661) (lf 3318163) (lf 7674584201973245181964) (lf 99516071190661)) (node (lf 12416622757) (lf 7084234350616960499728) (lf 12416622757) (lf 12416622757)) (node (lf 44535523123217) (lf 138549069316126) (lf 44535523123217) (lf 44535523123217)) (node (lf 1648386740300103782) (lf 9371900858127027437632) (lf 1648386740300103782) (lf 1648386740300103782)))) (node (node (node (lf 1409392645) (lf 16980599027) (lf 122606956314666) (lf 1409392645)) (node (lf 8191210140627843104918) (lf 878288798956634136) (lf 801734202898137130) (lf 8191210140627843104918)) (node (lf 16980123829) (lf 9298086833846011674640) (lf 16980123829) (lf 16980123829)) (node (lf 1777753) (lf 105564659515436) (lf 1777753) (lf 1777753))) (node (node (lf 2885787659) (lf 3490065) (lf 1071972721737187378) (lf 2885787659)) (node (lf 26940786663433) (lf 13087637548) (lf 8707800041680603316260) (lf 26940786663433)) (node (lf 97926681115941660810297348) (lf 7822320290746845429784) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 843877) (lf 112163071557696) (lf 843877) (lf 843877))) (node (node (lf 44531361882121) (lf 3326271) (lf 7674593206973476683784) (lf 44531361882121)) (node (lf 11879686285) (lf 864793387331960867) (lf 11879686285) (lf 11879686285)) (node (lf 1679437) (lf 1144014369366392860) (lf 1679437) (lf 1679437)) (node (lf 7047258185) (lf 9371810780636921724982) (lf 7047258185) (lf 7047258185))) (node (node (lf 2080563207) (lf 3342697) (lf 8707655913298387664908) (lf 2080563207)) (node (lf 11437512780695877238806) (lf 86871082516496) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206735) (lf 7527109338470707314718) (lf 15101206735) (lf 15101206735)) (node (lf 16040730801) (lf 130856044576863) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 7231862348606289805445) (lf 2072821) (lf 129757338665068) (lf 7231862348606289805445)) (node (lf 1008911880453079184) (lf 1144021517937393688) (lf 855781796473192498) (lf 1008911880453079184)) (node (lf 34638576148511) (lf 92369177608216) (lf 34638576148511) (lf 34638576148511)) (node (lf 14564270233) (lf 7822239236948668891180) (lf 14564270233) (lf 14564270233))) (node (node (lf 24740957888523) (lf 3473693) (lf 1062965523287736382) (lf 24740957888523)) (node (lf 128105521160359) (lf 12483584058) (lf 8707655929791062081578) (lf 128105521160359)) (node (lf 5302198343) (lf 819741997224149020) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 123159127523406) (lf 1892547) (lf 1892547))) (node (node (lf 88520417976457) (lf 3408201) (lf 7674728314962298044424) (lf 88520417976457)) (node (lf 97318390276241) (lf 1008911880586788928) (lf 97318390276241) (lf 97318390276241)) (node (lf 130306960629957) (lf 1135017065582231580) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726059) (lf 7379562422871689527354) (lf 15906726059) (lf 15906726059))) (node (node (lf 1261056275853262856) (lf 3252619) (lf 738678309348737038) (lf 1261056275853262856)) (node (lf 9076653868811560468630) (lf 94567664025616) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680003) (lf 9371954882630858309662) (lf 680003) (lf 680003)) (node (lf 16846332147) (lf 1062965519663857672) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 1122313) (lf 17114833089) (lf 1098994318561935396) (lf 1122313)) (node (lf 10773348921001831055364) (lf 116561319460892) (lf 1062957274937262148) (lf 10773348921001831055364)) (node (lf 1144019871287689374) (lf 102264782405656) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1826971) (lf 8265069181109560524844) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787525) (lf 3211559) (lf 6051162634893771505672) (lf 112709673787525)) (node (lf 8560118009301034107016) (lf 16912449571) (lf 1098979475960266800) (lf 8560118009301034107016)) (node (lf 57729796874249) (lf 1008898681950502940) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564517) (lf 1135009372759359546) (lf 7852564517) (lf 7852564517))) (node (node (lf 12013707411) (lf 3293521) (lf 720657313635139596) (lf 12013707411)) (node (lf 100617462112403) (lf 1008922871206674499) (lf 100617462112403) (lf 100617462112403)) (node (lf 100949364644899552838074382) (lf 9297915704756752678942) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13429788191944442740780) (lf 9371954898024021098554) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1269787) (lf 3539325) (lf 7674611224670521081870) (lf 1269787)) (node (lf 864792845361676440) (lf 819754097892048912) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9003002018649834406084) (lf 864790095776448552) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135041812513980628) (lf 950350790370050062) (lf 1135041812513980628) (lf 1135041812513980628))))) (node (node (node (node (lf 1597575) (lf 206716105818200) (lf 116010825973780) (lf 1597575)) (node (lf 10551960965571011592206) (lf 107214464483344) (lf 101166076919844) (lf 10551960965571011592206)) (node (lf 138001528610995) (lf 7379562399781945344016) (lf 138001528610995) (lf 138001528610995)) (node (lf 2023641) (lf 9371810772940340330536) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3293449) (lf 1062965521945559082) (lf 92919001391241)) (node (lf 100616656707719) (lf 13087604776) (lf 8560081973902582349860) (lf 100616656707719)) (node (lf 1581217) (lf 7084387477402337886232) (lf 1581217) (lf 1581217)) (node (lf 1827023) (lf 123157516910646) (lf 1827023) (lf 1827023))) (node (node (lf 7600770206283894702214) (lf 3277107) (lf 1044923083607834632) (lf 7600770206283894702214)) (node (lf 59926672416781) (lf 139650057658494) (lf 9003083072441500418116) (lf 59926672416781)) (node (lf 8560262138234951729288) (lf 16912449564) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040927463) (lf 1135030263480287328) (lf 16040927463) (lf 16040927463))) (node (node (lf 810731505810817156) (lf 3490145) (lf 828753600296828940) (lf 810731505810817156)) (node (lf 134702591025317) (lf 9371630615761105649680) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 918833290633904158) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718439) (lf 9298077857433082495048) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 4630683653) (lf 17114816747) (lf 12349341779) (lf 4630683653)) (node (lf 88521357598865) (lf 13087473688) (lf 1044928582776586282) (lf 88521357598865)) (node (lf 1135012671697354924) (lf 98966247276568) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 5973385241) (lf 116559775957036) (lf 5973385241) (lf 5973385241))) (node (node (lf 9597722763) (lf 3277077) (lf 116011631575108) (lf 9597722763)) (node (lf 57727649128485) (lf 918841537910636588) (lf 9003074047650059616292) (lf 57727649128485)) (node (lf 112713432342661) (lf 8265060162915189489688) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 138551351017536) (lf 876647) (lf 876647))) (node (node (lf 10035389073414974177288) (lf 3440961) (lf 7674611221371986198536) (lf 10035389073414974177288)) (node (lf 15906218149) (lf 918841538850160698) (lf 15906218149) (lf 15906218149)) (node (lf 44535388872717) (lf 927843783054671900) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257833) (lf 9371846809433940754486) (lf 15638257833) (lf 15638257833))) (node (node (lf 10268893319) (lf 3309933) (lf 1044936278015803404) (lf 10268893319)) (node (lf 105015777091751) (lf 7084261372214724771856) (lf 105015777091751) (lf 105015777091751)) (node (lf 14027432137) (lf 7379562407478526738462) (lf 14027432137) (lf 14027432137)) (node (lf 1941713) (lf 116009215262728) (lf 1941713) (lf 1941713)))) (node (node (node (lf 2617368583) (lf 16980484317) (lf 950350791846445092) (lf 2617368583)) (node (lf 319523) (lf 1335324) (lf 104465953980478) (lf 319523)) (node (lf 11732417495893935570974) (lf 7527028270378879615000) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 679963) (lf 7527109346167288709164) (lf 679963) (lf 679963))) (node (node (lf 42334217707533) (lf 3408159) (lf 1099000917376532542) (lf 42334217707533)) (node (lf 128104984289445) (lf 13087801408) (lf 8707718980185845383210) (lf 128104984289445)) (node (lf 13490512007) (lf 918821190502694940) (lf 13490512007) (lf 13490512007)) (node (lf 1990851) (lf 139652204838996) (lf 1990851) (lf 1990851))) (node (node (lf 114910844559501) (lf 3375437) (lf 8707800026287440527368) (lf 114910844559501)) (node (lf 12953460905) (lf 1144019869408149568) (lf 12953460905) (lf 12953460905)) (node (lf 8707854109071898132676) (lf 1144026463994478620) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16846250155) (lf 8265006138411358617658) (lf 16846250155) (lf 16846250155))) (node (node (lf 101715631349909) (lf 3449251) (lf 936836692953399310) (lf 101715631349909)) (node (lf 106115288719529) (lf 7600833256674315042832) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728659) (lf 100066832859176) (lf 1728659) (lf 1728659)) (node (lf 8389566579) (lf 87970326142988) (lf 8389566579) (lf 8389566579)))) (node (node (node (lf 40133852274697) (lf 2072801) (lf 122607895887910) (lf 40133852274697)) (node (lf 125905692598437) (lf 139651063988252) (lf 6272640672762163413028) (lf 125905692598437)) (node (lf 175926223028272) (lf 113259898847256) (lf 175926223028272) (lf 175926223028272)) (node (lf 2056395) (lf 12215287862) (lf 2056395) (lf 2056395))) (node (node (lf 7527046280383705464964) (lf 3326247) (lf 8559919828922833928200) (lf 7527046280383705464964)) (node (lf 90068884532266470469812234) (lf 17046986878) (lf 8781695112063214223410) (lf 90068884532266470469812234)) (node (lf 99135754527527676485877768) (lf 98967589584924) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241477) (lf 927847088434823232) (lf 15638241477) (lf 15638241477))) (node (node (lf 46731190509587) (lf 3424597) (lf 792721504743063564) (lf 46731190509587)) (node (lf 102816619585683) (lf 1144030866671910996) (lf 102816619585683) (lf 102816619585683)) (node (lf 131405532717199) (lf 6862963501421172195358) (lf 131405532717199) (lf 131405532717199)) (node (lf 16980484325) (lf 7822320312737077985344) (lf 16980484325) (lf 16980484325))) (node (node (lf 3959660571) (lf 3441023) (lf 1044936278150021134) (lf 3959660571)) (node (lf 67623924949035) (lf 927840488949137424) (lf 67623924949035) (lf 67623924949035)) (node (lf 9003002017000365523092) (lf 1008905283852566568) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041811574325428) (lf 950357387439915022) (lf 1135041811574325428) (lf 1135041811574325428)))))) (node (node (node (node (node (lf 155655) (lf 974903) (lf 950373880114577422) (lf 155655)) (node (lf 10671579275) (lf 878285499884830736) (lf 8707908115977032499214) (lf 10671579275)) (node (lf 11585104749883086422042) (lf 7527091316375616405520) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 974931) (lf 9297978760649094119464) (lf 974931) (lf 974931))) (node (node (lf 79791760605869320014209030) (lf 3187075) (lf 1044951123167608870) (lf 79791760605869320014209030)) (node (lf 125906229436549) (lf 864780749256523806) (lf 8781397866791225835556) (lf 125906229436549)) (node (lf 21475369008) (lf 819754098428919832) (lf 21475369008) (lf 21475369008)) (node (lf 15101305037) (lf 13825900622) (lf 15101305037) (lf 15101305037))) (node (node (lf 43432789811215) (lf 3260715) (lf 7674485120582419595272) (lf 43432789811215)) (node (lf 8633913990596238000266) (lf 105565197197376) (lf 1044949475108126800) (lf 8633913990596238000266)) (node (lf 128106595147913) (lf 1008900880973791260) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547845) (lf 918844287226576968) (lf 16443547845) (lf 16443547845))) (node (node (lf 10182728842672787832836) (lf 3408215) (lf 1044923083876270092) (lf 10182728842672787832836)) (node (lf 12416622771) (lf 1144037463741677664) (lf 12416622771) (lf 12416622771)) (node (lf 8781650092566125265038) (lf 102265185058846) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906480301) (lf 8265060184905422045248) (lf 15906480301) (lf 15906480301)))) (node (node (node (lf 1597587) (lf 8389615731) (lf 1062965520469164052) (lf 1597587)) (node (lf 88521357615247) (lf 864770297789153296) (lf 1062939682751217700) (lf 88521357615247)) (node (lf 12953542837) (lf 7527172381168909221904) (lf 12953542837) (lf 12953542837)) (node (lf 1827015) (lf 8265096200508301541416) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 3326221) (lf 116010826219570) (lf 7379382255801213173892)) (node (lf 1035920284480454790) (lf 1008898681950502947) (lf 1062950678135930916) (lf 1035920284480454790)) (node (lf 614467) (lf 9371783742546483036184) (lf 614467) (lf 614467)) (node (lf 193520556818520) (lf 112162668904506) (lf 193520556818520) (lf 193520556818520))) (node (node (lf 1187857) (lf 3424567) (lf 828752500516749320) (lf 1187857)) (node (lf 11611234469) (lf 954863187500105782) (lf 9003074085033454960744) (lf 11611234469)) (node (lf 7181295691) (lf 113261777895452) (lf 7181295691) (lf 7181295691)) (node (lf 16040911015) (lf 7822257256844736544822) (lf 16040911015) (lf 16040911015))) (node (node (lf 954862087250813060) (lf 3228003) (lf 7674611223571009454092) (lf 954862087250813060)) (node (lf 134702322458773) (lf 819734300642738192) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 7084369466302363254814) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958125) (lf 9298086866831360507980) (lf 1958125) (lf 1958125)))) (node (node (node (lf 13221568645) (lf 2072701) (lf 122608298491966) (lf 13221568645)) (node (lf 123708011454623) (lf 878307490654584856) (lf 882802294725836848) (lf 123708011454623)) (node (lf 1564735) (lf 86871619387416) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 837768498280611884) (lf 5973286937) (lf 5973286937))) (node (node (lf 11476787339) (lf 3424537) (lf 129757338861676) (lf 11476787339)) (node (lf 101716168335525) (lf 1474627) (lf 1098979475289178150) (lf 101716168335525)) (node (lf 125908377182341) (lf 8265096191712208519192) (lf 125908377182341) (lf 125908377182341)) (node (lf 1892581) (lf 138551887888456) (lf 1892581) (lf 1892581))) (node (node (lf 88520417992845) (lf 3178821) (lf 7674647250169005228040) (lf 88520417992845)) (node (lf 26941055115281) (lf 1144021520219095098) (lf 26941055115281) (lf 26941055115281)) (node (lf 12249124497688531386380) (lf 918839882200645660) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1925227) (lf 8265069186607118663734) (lf 1925227) (lf 1925227))) (node (node (lf 12282224791) (lf 3285391) (lf 8707800028486463782924) (lf 12282224791)) (node (lf 105015642742935) (lf 810740301567426576) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206729) (lf 9371810767442782191646) (lf 15101206729) (lf 15101206729)) (node (lf 15638077617) (lf 116010825875464) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 13355786375) (lf 14093884494345342271550) (lf 950363985986175012) (lf 13355786375)) (node (lf 1400995) (lf 107214866432028) (lf 134152767930484) (lf 1400995)) (node (lf 105015911309471) (lf 6715389545532692463640) (lf 105015911309471) (lf 105015911309471)) (node (lf 1827037) (lf 7600959372857044434988) (lf 1827037) (lf 1827037))) (node (node (lf 81000834017453136398098442) (lf 3178789) (lf 1071972723750453328) (lf 81000834017453136398098442)) (node (lf 128105521225897) (lf 13826023502) (lf 8707908131370195288106) (lf 128105521225897)) (node (lf 1646665) (lf 98967321116700) (lf 1646665) (lf 1646665)) (node (lf 7852597349) (lf 918834391621926966) (lf 7852597349) (lf 7852597349))) (node (node (lf 7674566190327676371080) (lf 3408207) (lf 720654015100207116) (lf 7674566190327676371080)) (node (lf 32439284424723) (lf 1144024269602144328) (lf 32439284424723) (lf 32439284424723)) (node (lf 8707854109071898083468) (lf 1144030862041055260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68726792429645) (lf 9371846811632964010042) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 119309428072601) (lf 3219847) (lf 7010501416418004992014) (lf 119309428072601)) (node (lf 101716973658265) (lf 102264245534736) (lf 101716973658265) (lf 101716973658265)) (node (lf 12544308436063486623764) (lf 113260972589096) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 7852564565) (lf 1004407179904008204) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1138821) (lf 17114783975) (lf 1071972719321268238) (lf 1138821)) (node (lf 1279038238836817932) (lf 878288798419763216) (lf 101165808386068) (lf 1279038238836817932)) (node (lf 12819325083) (lf 9371765723749927010320) (lf 12819325083) (lf 12819325083)) (node (lf 974919) (lf 9371783751342576058408) (lf 974919) (lf 974919))) (node (node (lf 92919001325703) (lf 3260675) (lf 950356289807319082) (lf 92919001325703)) (node (lf 8412526037914533249156) (lf 954870333990141982) (lf 7674611236765148987428) (lf 8412526037914533249156)) (node (lf 12953575609) (lf 1135006072345427992) (lf 12953575609) (lf 12953575609)) (node (lf 16980353229) (lf 17047126142) (lf 16980353229) (lf 16980353229))) (node (node (lf 113809185431691) (lf 3178801) (lf 738678308946083848) (lf 113809185431691)) (node (lf 26941055131661) (lf 112163273736268) (lf 1062977067757174888) (lf 26941055131661)) (node (lf 128106595131529) (lf 12482723868) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892455) (lf 954875283268862028) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3391835) (lf 6493992581253686394892) (lf 99516071190675)) (node (lf 12148170901) (lf 83572547584016) (lf 12148170901) (lf 12148170901)) (node (lf 53331750412365) (lf 113260301500446) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826438324303) (lf 9371873836529263165504) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 1409359877) (lf 8523833451) (lf 122606553661476) (lf 1409359877)) (node (lf 105014032031887) (lf 1135014318145765392) (lf 792724804620124198) (lf 105014032031887)) (node (lf 16980074677) (lf 9298077826646756917264) (lf 16980074677) (lf 16980074677)) (node (lf 1630359) (lf 12081004588) (lf 1630359) (lf 1630359))) (node (node (lf 1138699) (lf 3375377) (lf 950373882530496562) (lf 1138699)) (node (lf 26940786663461) (lf 11543085091) (lf 8781505953182282924068) (lf 26940786663461)) (node (lf 1613893) (lf 8265006119719660945432) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 138550948364346) (lf 15101272225) (lf 15101272225))) (node (node (lf 26939175854089) (lf 3522875) (lf 8781388844198808289288) (lf 26939175854089)) (node (lf 15906218155) (lf 1135014320695902262) (lf 15906218155) (lf 15906218155)) (node (lf 15772278987) (lf 139650057355292) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 7527136373262611120182) (lf 1908841) (lf 1908841))) (node (node (lf 1677910023) (lf 3178857) (lf 6567833600744187363340) (lf 1677910023)) (node (lf 30239992635415) (lf 1134986279256293392) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912858316945) (lf 9371765731446508404766) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040927409) (lf 116009617580070) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 11074183301) (lf 208915598884972) (lf 116012436684880) (lf 11074183301)) (node (lf 864779649745617040) (lf 1134990677302861848) (lf 1071953479075741744) (lf 864779649745617040)) (node (lf 35738356211743) (lf 7526983234382605828120) (lf 35738356211743) (lf 35738356211743)) (node (lf 14564368537) (lf 1144013272942362668) (lf 14564368537) (lf 14564368537))) (node (node (lf 7453250302387237781643) (lf 3375389) (lf 950373883335802942) (lf 7453250302387237781643)) (node (lf 97318121824393) (lf 12214362166) (lf 9003074048749571244070) (lf 97318121824393)) (node (lf 8412670170696942895236) (lf 774706000279355420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876131) (lf 138552156323916) (lf 1876131) (lf 1876131))) (node (node (lf 97316511015049) (lf 3293509) (lf 1071957875511640072) (lf 97316511015049)) (node (lf 1369129474381414440) (lf 927847087293972544) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 130305886871693) (lf 1135012667535654940) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960491) (lf 9371900852629469298742) (lf 7449960491) (lf 7449960491))) (node (node (lf 1261021641035644936) (lf 3277173) (lf 9003056020057410568204) (lf 1261021641035644936)) (node (lf 9076653869361651925142) (lf 7822176171160722800656) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8265082710607389065360) (lf 9298113863140357341214) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7852679219) (lf 936823494854443016) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 11208417415) (lf 9408965512754617893054) (lf 1044951123033391140) (lf 11208417415)) (node (lf 10773096719422698307588) (lf 116553869975580) (lf 1062953976402378814) (lf 10773096719422698307588)) (node (lf 864796144299327646) (lf 9371720692151699734552) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1810587) (lf 7600977387255553949740) (lf 1810587) (lf 1810587))) (node (node (lf 112709673787531) (lf 3309861) (lf 1099008065611399276) (lf 112709673787531)) (node (lf 8560081976655523119240) (lf 14228676692) (lf 9003083058147849257002) (lf 8560081976655523119240)) (node (lf 57729796874309) (lf 900812289282998300) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 1144014372990861366) (lf 7315693637) (lf 7315693637))) (node (node (lf 7674638256168252833928) (lf 3178833) (lf 8559928838321111941132) (lf 7674638256168252833928)) (node (lf 11289920813158002606098) (lf 1135019269370642508) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 100948774286038799349235726) (lf 810740302506950686) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590572) (lf 9371873833230728282170) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7969822186296669536392) (lf 3441021) (lf 8781388847497343172622) (lf 7969822186296669536392)) (node (lf 864792845495992472) (lf 123154966773776) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 134705007206597) (lf 139649252048936) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 122606285078542) (lf 134706483601589) (lf 134706483601589))))) (node (node (node (node (lf 1138823) (lf 7852597337) (lf 950350790772703252) (lf 1138823)) (node (lf 156132597465100) (lf 13087408144) (lf 747687708834709540) (lf 156132597465100)) (node (lf 16845856947) (lf 8264979093723850162192) (lf 16845856947) (lf 16845856947)) (node (lf 1777875) (lf 7822284270745919422504) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499205) (lf 3326211) (lf 950367284923760682) (lf 110510650499205)) (node (lf 10847144912192706764834) (lf 1144003926154002462) (lf 9002776810074652622884) (lf 10847144912192706764834)) (node (lf 12953526433) (lf 7527091320773662916632) (lf 12953526433) (lf 12953526433)) (node (lf 1040479) (lf 112162400469046) (lf 1040479) (lf 1040479))) (node (node (lf 113810124955787) (lf 3162419) (lf 101165808287752) (lf 113810124955787)) (node (lf 59926403964941) (lf 123158390014048) (lf 1099008063799459948) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 13825064988) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7047274535) (lf 1008922876843917396) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108257235077) (lf 3375457) (lf 8707601870102859120652) (lf 117108257235077)) (node (lf 12416622741) (lf 7822104113566684741648) (lf 12416622741) (lf 12416622741)) (node (lf 53331750412305) (lf 139648580960286) (lf 53331750412305) (lf 53331750412305)) (node (lf 1648378493627318350) (lf 9371954901322555981888) (lf 1648378493627318350) (lf 1648378493627318350)))) (node (node (node (lf 2483134469) (lf 16980599019) (lf 116010289201200) (lf 2483134469)) (node (lf 8191210140627843104910) (lf 878294296514854936) (lf 101166479573034) (lf 8191210140627843104910)) (node (lf 16980123821) (lf 9371873810140984098832) (lf 16980123821) (lf 16980123821)) (node (lf 6510288981) (lf 109962706092076) (lf 6510288981) (lf 6510288981))) (node (node (lf 5033271307) (lf 3522833) (lf 1098994319501459506) (lf 5033271307)) (node (lf 57727649128487) (lf 107214464712748) (lf 8781587017975575740452) (lf 57727649128487)) (node (lf 97926681115943859833552900) (lf 8265042148516679974936) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876645) (lf 113262583201856) (lf 876645) (lf 876645))) (node (node (lf 44533509398541) (lf 3350935) (lf 8560036922513145774088) (lf 44533509398541)) (node (lf 15906250925) (lf 864793393975787578) (lf 15906250925) (lf 15906250925)) (node (lf 59928551710789) (lf 864793387331960860) (lf 59928551710789) (lf 59928551710789)) (node (lf 7047028777) (lf 7822320307239519846454) (lf 7047028777) (lf 7047028777))) (node (node (lf 3691241495) (lf 3178861) (lf 855785093665898508) (lf 3691241495)) (node (lf 11437512784544503480342) (lf 810734804009205776) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 123709085573265) (lf 7822257243650597011486) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941737) (lf 950337595827666952) (lf 1941737) (lf 1941737)))) (node (node (node (lf 1105927) (lf 2072813) (lf 130856044986478) (lf 1105927)) (node (lf 8265006124671624741008) (lf 107212987154460) (lf 936846589766008882) (lf 8265006124671624741008)) (node (lf 69823216705591) (lf 810740302104297496) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627771322520) (lf 8264961094718503436332) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 15944059559941) (lf 3490077) (lf 1062972120357503038) (lf 15944059559941)) (node (lf 128104447402121) (lf 12482797626) (lf 9002803834970951778346) (lf 128104447402121)) (node (lf 6912860231) (lf 837756396002066460) (lf 6912860231) (lf 6912860231)) (node (lf 1990891) (lf 138552290541646) (lf 1990891) (lf 1990891))) (node (node (lf 97316510998665) (lf 3424585) (lf 8560172030501967134728) (lf 97316510998665)) (node (lf 11879686313) (lf 1008913531800387648) (lf 11879686313) (lf 11879686313)) (node (lf 121509793800333) (lf 1144024264971190300) (lf 121509793800333) (lf 121509793800333)) (node (lf 16846282987) (lf 7527136375461634375738) (lf 16846282987) (lf 16846282987))) (node (node (lf 1261056275853246472) (lf 3375481) (lf 765699907113009166) (lf 1261056275853246472)) (node (lf 106115288719541) (lf 6715389541134645952528) (lf 106115288719541) (lf 106115288719541)) (node (lf 1745107) (lf 9372080983420424912926) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 1071972718918615048) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13745036271623) (lf 2089185) (lf 950352991003951142) (lf 13745036271623)) (node (lf 10773348923200854310916) (lf 123158389325852) (lf 1098992669026058320) (lf 10773348923200854310916)) (node (lf 1144019871287656606) (lf 105563317338136) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 8265096202707324796972) (lf 1728715) (lf 1728715))) (node (node (lf 112711552868493) (lf 3227943) (lf 6124949611188743929864) (lf 112711552868493)) (node (lf 1400875) (lf 16912769148) (lf 8707718983484380266544) (lf 1400875)) (node (lf 99135754527527676485877828) (lf 1134999473395925020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 6778560549) (lf 1144016572014116922) (lf 6778560549) (lf 6778560549))) (node (node (lf 7748434236364146507923) (lf 3342673) (lf 738678309214519308) (lf 7748434236364146507923)) (node (lf 133602945179827) (lf 1008922877850550356) (lf 133602945179827) (lf 133602945179827)) (node (lf 131405666967751) (lf 9371702681051725103134) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980484331) (lf 9372080998813587701818) (lf 16980484331) (lf 16980484331))) (node (node (lf 2080612379) (lf 3359103) (lf 8560054940210190172174) (lf 2080612379)) (node (lf 1531963) (lf 837768496401563664) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 918833291304992808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1135041812513980596) (lf 950352989393338382) (lf 1135041812513980596) (lf 1135041812513980596))))) (node (node (node (node (lf 1204363) (lf 206716105719896) (lf 950363984912433172) (lf 1204363)) (node (lf 10551960982613777399830) (lf 878301992559493136) (lf 855774099891798052) (lf 10551960982613777399830)) (node (lf 105015911211163) (lf 7527136352371890192400) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777815) (lf 7822320299542938452008) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3326217) (lf 1071972721200316458) (lf 110511187435657)) (node (lf 127005875314855) (lf 98967322124328) (lf 8707655926492527198244) (lf 127005875314855)) (node (lf 106115288670369) (lf 7379535382582227583000) (lf 106115288670369) (lf 106115288670369)) (node (lf 2089183) (lf 138550679928886) (lf 2089183) (lf 2089183))) (node (node (lf 927820697673220230) (lf 3309875) (lf 1062937482117349384) (lf 927820697673220230)) (node (lf 59926403915789) (lf 139650057355331) (lf 8707908152260916215888) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 17046683676) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16577798375) (lf 1144037462735044704) (lf 16577798375) (lf 16577798375))) (node (node (lf 954846693886673028) (lf 3514795) (lf 9002758782482003574796) (lf 954846693886673028)) (node (lf 134702591025301) (lf 711647907975233552) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 954862087652933662) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040911055) (lf 9371864833728054919240) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 4630814725) (lf 17114816699) (lf 14161477792) (lf 4630814725)) (node (lf 106113677910169) (lf 98966986489880) (lf 1062942981286101034) (lf 106113677910169)) (node (lf 138551351525556) (lf 864774695634042904) (lf 138551351525556) (lf 138551351525556)) (node (lf 6510288969) (lf 123156845821996) (lf 6510288969) (lf 6510288969))) (node (node (lf 10403029131) (lf 3293461) (lf 114361557999696) (lf 10403029131)) (node (lf 57727112224777) (lf 954870334929666092) (lf 828759099599880230) (lf 57727112224777)) (node (lf 125908377215173) (lf 9298077831044803428376) (lf 125908377215173) (lf 125908377215173)) (node (lf 843843) (lf 139650862661696) (lf 843843) (lf 843843))) (node (node (lf 10035389090457605750796) (lf 3473729) (lf 9002776794681489833992) (lf 10035389090457605750796)) (node (lf 130303739076749) (lf 954870335869190202) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928820162573) (lf 1008908577555300380) (lf 59928820162573) (lf 59928820162573)) (node (lf 15638241481) (lf 7822338321638029361206) (lf 15638241481) (lf 15638241481))) (node (node (lf 12282175639) (lf 3342701) (lf 1062950676525318156) (lf 12282175639)) (node (lf 135802505339063) (lf 8264852992934283558928) (lf 135802505339063) (lf 135802505339063)) (node (lf 114912724066449) (lf 7527136360068471586846) (lf 114912724066449) (lf 114912724066449)) (node (lf 1941681) (lf 950349690455752712) (lf 1941681) (lf 1941681)))) (node (node (node (lf 4764852231) (lf 2089087) (lf 950352990869733412) (lf 4764852231)) (node (lf 352291) (lf 1597468) (lf 107764488863812) (lf 352291)) (node (lf 106115691405495) (lf 7822176175558769311768) (lf 106115691405495) (lf 106115691405495)) (node (lf 1007691) (lf 7822257251347178405932) (lf 1007691) (lf 1007691))) (node (node (lf 24740957888517) (lf 3440927) (lf 950373883738456132) (lf 24740957888517)) (node (lf 101716168319113) (lf 13422362659) (lf 9002893906963499352106) (lf 101716168319113)) (node (lf 15503843527) (lf 954849988058529820) (lf 15503843527) (lf 15503843527)) (node (lf 1990819) (lf 138553498501216) (lf 1990819) (lf 1990819))) (node (node (lf 97317584773257) (lf 3391821) (lf 9002947931467330224136) (lf 97317584773257)) (node (lf 11879653521) (lf 1144021520621748288) (lf 11879653521) (lf 11879653521)) (node (lf 8117504253868195217548) (lf 954876376337989660) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15772246187) (lf 9298023806540972556346) (lf 15772246187) (lf 15772246187))) (node (node (lf 101715094446217) (lf 3473785) (lf 1062937482520002574) (lf 101715094446217)) (node (lf 106115288719513) (lf 8264916043329066860560) (lf 106115288719513) (lf 106115288719513)) (node (lf 1744981) (lf 102265856147496) (lf 1744981) (lf 1744981)) (node (lf 7852679253) (lf 122606285062156) (lf 7852679253) (lf 7852679253)))) (node (node (node (lf 40134926016521) (lf 2072769) (lf 950363986120392742) (lf 40134926016521)) (node (lf 99517145063557) (lf 10603487262) (lf 6494001601647080685604) (lf 99517145063557)) (node (lf 175926223028272) (lf 116558433779736) (lf 175926223028272) (lf 175926223028272)) (node (lf 1663131) (lf 12483723322) (lf 1663131) (lf 1663131))) (node (node (lf 918828891648401546) (lf 3522857) (lf 9002641686692668473352) (lf 918828891648401546)) (node (lf 10994736881380117200906) (lf 17047249022) (lf 882809992917844030) (lf 10994736881380117200906)) (node (lf 99135754527527676485861384) (lf 819749693805658140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638241445) (lf 954868686199095360) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944596496389) (lf 3473749) (lf 101165808320524) (lf 15944596496389)) (node (lf 133603213631667) (lf 1135030262339436640) (lf 133603213631667) (lf 133603213631667)) (node (lf 131405532684431) (lf 8264916051025648255006) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 8265042170506912530496) (lf 15906676941) (lf 15906676941))) (node (node (lf 2080595987) (lf 3473791) (lf 8560226076996030562318) (lf 2080595987)) (node (lf 11584834533905444192282) (lf 1135006071808557072) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 729159) (lf 1135006073419169832) (lf 729159) (lf 729159)) (node (lf 2023543) (lf 116010825924622) (lf 2023543) (lf 2023543)))))))
set_option maxRecDepth 524288 in
private def p40056 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xca424742318eb6098c06387728013002420f8725065622441948231091d2246143802b05c21f2a247d0fb050e450c883816902562f8a118c02b058e44d411883ad22a60eac247886d08ee08b488d47258ab238ba20fc02b058e44d412e839d0736457c88587cf02e20dc2118c00900560b848ad82c7226a1c5c12e8559055a098c1b693bf06d61ae436087cf2216001c8af804f074e0a6c384829111e60cac194888722ba43ec4db8724801300ac170915b058e44d438b825d055a246444488f50012454c1d68296801300ac15682c7226a0b848ad87171232222447a825d00120eac14b400980560ab4163913505c2456c38b8919111223d448b8887121e0d9412e8559050e450c1318fd10532015c02e9107018e00248af839d1cfe2b24717841f04f600a49e9835102ee049c118811a801300ac16391351232222447a825d055a0b848ad87170532017488380c70012247444889a904c61b9c3e786c50e8e1dce19383048ab30a1c8a1826306161564364870522ba0c7418890fb275a44f22acc30b276e442c3b980350ab11dce18582872286098c8aa915d063a43ec0258772a2ab0c2c8aa8559a1f6012c131877289a312a42ac84d0a6f7128c37985e1096d455618593b722160a1c8a18263061e44f43aa915522be0e8c9bd8304a76f098c02783a105214556185828722860c3c89e82630eaa45543b9c7730521155632685f88a9715542a58682a2ab0a1c8a1830f227a0c2c131800f00a64edc1839155228e0fdc25186f30bc209843e7817106e2245c44388b9128e062c07084b68057098c015830b27e21dcc14553f180560a1c8a1870522ba0c7487d877327bd4fbe4f28916a7db075444dc89b11994fae4368470a7d31fac0c589d1912a27429f3c91b13aa24129f2c7490e221dbc36289b713ca268a9f1c4a909a14f8603886329c93128c25b87eb129a273e4e389ce805700ac3b9c395229100ae3b9915f17b64554379802b0e0a45749ef90fb0ac21504724832727b644f29efc26300960cec14453db8e9a097c9ed402b8ee6457c5ed91550de6128c131828b051e0c9c19d833d0056013c89e90fb22ba442c12f80b50e9a15042f082fb096e24044f289468ee7098c384877307460c9c14553dd80d60a9a450c8a113ce24429e1c2a3054a005c36883088ee71c2413193c3227a0cf48ae874d04be0e8c19d8bdb21f6455405a85410dde1dca9edc0b50a821dca9ecc33d22b91dce3b889b7110e1dca4dfc899137d4f5e4f288f2a7ab0cec87d5399816a15049cc82fc97b7098c029870b051d23de4db8770911b223447b4abb84c60a4438591550e0a4574143914321f615842a08abb17b526b6362889913594dee18582872286098c00780c1052243ec382831d22b91c963b885350a824dec8aa457f895601b42bf872509c94f4e487834f08f6446c0ee83eea7a323cc4f2890e85431b8401482a10dc200a440993cf83920f4a9dbc04b21f6003c143914304c60c748ae8413276d4f364878350a797215c3c553c990aa1fda9e3c8f513ce240a143c333050e45229e2c00d001e0a9c3688304a7870e8c14553c18eaa0c129dfc17106d54ef6448891ca77712a4029870b09994ee625480530e16133a9dbc755060d22fe0c48895912a22fa9dac9e512014ece47a93b193ce24629d7c261000e015c1b783ab05514eb60608304a757005c18245678c3e0f4a2b0c5670cd615829d4c52d0ac503a607493a7937a22964ca88a4a74b228c4a5c9d512951dce48082fa850f0b6413193a322aa4e94143839505150a1e027910b009643ec015800f0946098c36486e30e0a1c24143915d22be15042f084b7128e252c443888d120226ec182913d04be1d3405a831705fa1dcc1fb884708854e9616c8263072a0a229d1c26300a61c2c14653a1937623ae4ea88eaa73f1bc401d8276a73b1d7c06683069577031c55d82910d920c124d3c88d134e1b129cdc75b06094e663b8890113ca26da5edd0fb0686441c0b4812b17b54e5e342864b0d654e5612f805d053122be457939393f2236a091c67f0abd048609080170245455e8ab91610a8243f29c8c05b0e2e0a629c7c803103e4e36242938b93b6277449e538993be4e1e4e58958a70b1a6c32885c90d654e0e34d85d70c9618ca9acc2b7055e44aa7f3c69b0b5614a42c1450d8d3a4d62280c50d0a0218ca7f2cfe51fce18ca9c0c84310821b829bfd34504764df610380288a43148430d851aa6f712a42f9870709a11d6643584768eaf1d643ab8682a6f319540f753778caa07c29bac99926e727b44bd537192fa2774469536f841e1a949b6c8d126d727b44cc53698a4a15129b3c5310b114d9691082d9248d4d8e8bb82d922f94d86131826505e14d7e3a1851ea6bb0f9c0cc81ee8c1b184c30688628b531a7426c85290b52160a9adc69b0b624d6626c8586a6af14a42ae53558eb60c229a9c8db13f2230a9a8c699040620c4110934f90c64d36471899f14014d2e40986e0a69307f420141f38ebe1a0a0f4c1f30c3e07a24b8c4f10966169c4a489e712e14d1e388874f0f2d4d160e0820504754d0e34c81f726754d061048234a67f028c28e533d8c92207299dc44f26694ce61f381eea66f1a4c31b86a6a66b06dc10f53338b3a1512998c0bf01861a0a997c6db0d92013c148532d82ea0e0a139c25b04e5) (ReplayFast.packedGroup 6 0x533ca5e55099056200ca7e5507835a523aa82c1810421523e34c948eaa070f6c9fd55018bae17e24f5c81d079b0f344f553ff889606b424093ff285953fea17893aa9fb11649a7c697269d53be32494eea9f719242e981810fca179ca7cd4d9103950f634b943ca9c7174c0c094e28327066c0c98028a9ef1a840e38209047553d6317862d079d53ce2948682a9731a4c41294b8a9e3236c4fb821f0cc6218aa77c1d329db4eac40e43cd93da27621e5c3cb0c620f32a75c8d7133e27ca9a7d34f043d53a60df94e78c9e07b2a72c5d329c71f942f354418d425102a31c6490fca518aa70c803089a50f2a6fc8e3043d4ff69fe8482a9bb193ca405475820a51d2a2cc66f0cce5162a23c469288d536e04f9376a9b34dcc4ec54d78126022c01454d5905650a2a69c803284550563498641282924961d98403124a24b64f6892c924727e449154d193b22072a3dd44913ad26164fc89850c295006227940128f5533ea278484a99b198ca2154cb8fb620724a1c945128553264ff896b939625aaa63c7830b8a158aa62c1810fca507aa61c07d03a953060c081d2a69b1a6422d934ca97f0f940f4549f8bae1fc4a4f54bd8c821a9aa5dc693100e20c422b94b990c6512c35354b788921202a5ac6a108d64d022fcc1990bf152ce2ed8682a96316e42c354af904a510aa56c07d03a152ae2589272a9531bfc145541983ee209422c93f584224fd4a0c54a7a7ea27daa50c6a1294152963508463294a018411c54a58d42118ca2d93f1040a00a29a6c825269a4cd2a51c63f0b3e1a92a50c4612681527e34685f8a93b27e44fb9444a8cb24e44a089f9133e236c4ce9465043d2aee2eb8abaa93750fc0d689a1043e23964a288e4a9331a1c2e186b2924f277449354978c8650fc0e994959336524e4ee88c6a92327e4a0c534da69a510aa47d401043d52364f689eb109d522e412943aa913185446189f91309521e4a0899f133a1a9aa1dc451287651129fed3fd13ed51be34b946ea8bb517446d483b907a20ec37054858092067400f8100a89b176c41d87d891c7238ca268482a9071a7c41f846b10dd52062eb868b0bf151fe2eb85f8a8fb12e42fa547b836e50b2a3cc0d1042551de109947581a20592a39c5d70be951c64cf899ca8df190ca2886a6a8db07f4108546b842251a6a0388c4a7ef07dc0d693f7043d519e9a981d2815b06b4a1640ab8156003405654658c061a9aa31c181282f174ca0b546190562132a2fc7990f3a1b82a2bc69728ad51764fc8996a8331a5ca0c545b8d42118ca2cc1c70469515e353899713f2506646d89f728315156103810d0465507e31e85d3283d514e99b94518902513e4ce944d933e2502a25c997289327e44fb544786e60f3aa22c6971012114443154438d2e202422d8862a883119c0e39340a837114ca0d543f8c861a9aa1ec863287727dc4fc943992721202a1bc4530d324fe4a1189eb0c0227b44cc86a6a86b20242289422a867136428f5431a6d62132a17c9ed13d550b634c844b0406087aa15c999266d50a64c0899f13e62132a13c0db00fa43caa12c9ed12a925f64ee897ca8471a5c41293f910c650864f589ed13f5507e2f381d3283b25ec4f688c4a8371a5c41293f913d627b446e89fb2833087c3098862a82f179c4be89dd11a60842a0ac84d0d4e4dae9b589eaa82706fc0f6541186e61112a07c7db109950364cf88e2a817111c10f5409a6da0842a03c9ed11a150164ce899f13c1500e2279343280312049ffc8db27fb27e449c53fb837e20441e753f9904a21329fbc21111b64fd64fc88cea7e706ec9a053978d364e5a9f8c20704694f6634584b90bed4f5632481d4a7a71cac39486328ab3099439585588db71b6c3688065054d4eb60248100a75727848afc99f119545769f788e68a031bf42808744a2ab099c060832d060d454e0a480f886631d540608331060d0a1e6ec8ddb08663782081c723050d03fe07f800f0205451e42a8444a2871c9c3ad93ab0555442e3aa830292331c1c3fb49038e9e442a168c72305a24f72479c05d04b623cc14c86b50d7a09c448c910a91e7096c47988f513ca279c473890304e21adc885513d819215ec08d80690c65442e05c82faa20f08b42374abb8d0a17e24e9c0c70609253e2518541096d247634193310a9a040248cd3b511cd245e4ca894e8ab74f5c473454f8a9e156c34149018566456a44cc54d0d05224626e80289113128c2f084b4910f1d243b74885816204ac071477b8c9a18ca3b9c77b0dc1156603882a8805722644e94009805600241639148891f08341058028850f01ac1554009891e00ac004913d04be44d4156914905c2456c38b85591206222447a8299000a0a1a247c48f229115668a4848f001244f42ac80b527a91566004913d04be156417d874d27b10a1e01582e122b609e40048287227a097c2ac82ad22860cec19e90fb22ba1d3437282fb1202221c48789b706a21dc406d8d0a8e4b2214005448f8ab20e54717441f845a21b423a4009801245221a6c06b060a1b44155423182560d32004c26300120fdc20f875b06121c94194841f0eb608c4063848e8e4b107c3ad823100120fdc2ac8263060e003c0608aba883f0e5420f4231801200ac13c83f704c60c0a004c009228e0e24118841f8e4a0cac44842318012451c1c482310e4a)) (q (ReplayFast.packedGroup 6 0x4fce35093f2a6f700f49bd410384ca040a481c25f1205274e13389d2a7bb09949ee53678d3a4d9a9aac26726a90a461318290851f098c14744c989521322267c4a9099d1f662ed87d882ef17740bb428b84c60a2a146c26305190a2613182888553099415442ab84ca0aaa180c26706011ace34d86b2854f099415342a584ca0a92151c265054517f62eb85fc8bef175c2fb45fb8bae17ea299c4ad0a65132e25484ca899b12a426645838d3a160a272c4ab09c90c2613383088607099c181430784ce0c1a182c2670609161634e85848b031a742c045878d3a161a2c4c69d0b1121be34f886ea2530024894438584d20e121c1c26907050e061348380a65b09a499642398d4208e2119c6a104654d063509340846b1a8411a42378d4208da2ddc6510b7553de23394f6a89b202ca26433184ce0cc2168c26505a14e76133939ca68b1a849a25593837207aa11dc6a10475564610e86610add563e2948562a7db4fb44d0558da8f62072ac5c041014956260b080aaab0f11b4a2c558583620eda2fac7370be9560e34e84d90c65560649688dcaaff07b40f8819129ad51563509454aafb141c319557b88ce071c1e75569895e50fe3b18560a84b1cbc28b45bb8d361a1c2dd86b2933b07dc9a6496393e6267c4b14959930227ca465c4d526d213e4a12895e918f1a4ca1f899d1336267c4ee89e1118e556a464c693287d17d62eb80810c9255a4309860f03aa232446589cb133e25644f084fb104212bc3ed85f4aaf30434abbc1110051538e32494e2aab7192404087372ab555d60dd94b48d4f1a4c35355738b96027c0f5862f0a3d555e3209556aae3201c40e556f90565052ab6c3cd109955aea3581ceaa1306b4a8455698bae192439b9567103e18444ef89e11396267c4ac88cb09f6073c25781790bed559e32480810e6e07549d5881eaacb09040f655618d0e16ac2ae555f84825102aacc69b04824fcaaabc9eb109954764ec8818aa1f0f6c0cc94e8a9531a640d6821ea6e30604a364e6d84c652a272fc6932a1d396e0bc81ce92af05e4a3f4837906e20d437045af8b5e157246dc9dd12ad17962e9818128da4dc42f248d1a92a073a3bbc77d0eed233649e84808a373764a8e8e3511a221c428d47d1919a13e44a2895a8a3718d430d88db0ca21954326851b2ace1a4c3e88c6f1cf252f40c0897b934251b446cc94511b1146e7318c691cc2397c40185d303024cdc4cc899d133627b44cf89dd12f6278446385e5103e073c257872f00ea01ec28d85cb17b1236e46d95651cb6557c32594e118de39b473c8081293f06040e7946928d9396eab286351cc631a472d8e611006020439b864b103e397c4f08181133e232c0e748db8c6a194cab095592aad234671a951d11b621c443e95691c661a4ca5e94e1133231bc4f688d128da05e40c08e4f293e39e2ab0d5611cd5557eaaf8e6aaacb555c3498641297a1f444ce899b18de39b44cf89dd01021cdc4f088c72ab754f40ea5557aaae396a3bbc7770dc1236ea8e8e352ab621c446d4e47837608f404f81ea91b7376443e95652ad237643498641297a265c4ce89f9133e236c4a089e12ad6398c6be8453100607dc99a94cf103e391c728834b0e5e0b0415e83db17b2027c2e585212746449aab2c87d2ac955ae3e8848108963602ab2d5652ad33984ab3d4e11cf555963498641297a26644ce89ed133e23444a08487069655945f087d117b155960dd823d013e07ac0bc946d1c65556e438955aaac71634739555b9bb2547471a955b2ac639b472d94e18d2e5382ab1ce352a3a376443e9561aabe3982a70c83129c1557e73d87370c8a200c418844d2abb207c4eb89f793f21a5c4fb8862aab721c4aad8e6d1cb619043e8555b8c7e555caacce430fa307f43498831089a1a9c4cb899913f227b449589f711a2100c202944510c62194a36821304c205c43e8874f016a0bec9f3836e9237275448d55578c7e1a4c73194bd0e6e200caaad405103d554e4fc89f72aa320c434b84571012218aaa7c8312a9b07f422c9457a8ae180c300934eaa97036c8c255498c8220c422c9456aa8f201c40f45f98c9e17e2aa2c5250b1e190434987370962135427b856f12ca254aaa1c0f5005155062e985e4aa7f036c1095521aa42121a0a1c07f0285537e34c94deaa7b184c40f553ba80e24eaa85c4d509f953c622988030d3206b4324950b29e1224e00589951125544e2349512aa7307dca4dc699293517e63f885f8a737099c9cd55378df21b82a9ac1ad03a5502e34c940aaa67114c2405531813e172c0b6540b8ffe184ca0583ceaa5f03440b4552da68638c2729c07b03a92f5e5eb80db1ca554ae0bc8210a66b1a6422d9334aa5307a40f581bf07d9549e32a809f02de05b405e8101009a0124a92c519227718bc0f54981933e260245bc945116d44be8b1912f056644ea4b2c9f912c94f0602080f883af099c9e041cf83ae180c0e755238cc60842a90c1d32a3f524c49e551d885e38baa3ec5d728f9546e06d8591027d4f662eb93d8aa33250c243551788a21202a8ac4bb0ac1544e1b99502a99f1a4ca6745558bae1a343f88554a98318f4a6045f98bae1a342fc551183761a8411e823303e207b4086818f29ad543ea5e950d933a267c4a08486aa1727e449c89d71186121440f82c103a914362d9850ca99f) (q (ReplayFast.packedGroup 6 0x12cab4fd15f03a9590608396410ae15a76083821cad371c0c2665699840e045c119533583ee4cd2b4bc1f7043d5a562728632ab7706dcadd5693820e57a2ae9d3692ba6178aa6cc5e329b22062b48c82b1315261e4c389e0ad1f233c9c989652c8f591c10e568d8da61fdab45c7430b8e147a497c403125e27d2b44d6732d0f4db4353568593c25a0ea3886a68fab1f543fb5681820e47723bec7830efa1332b3fc0bd01f159f641f886eacf706fc0f8567989b21602b3bd455275d5716a03942f2b8959d632f8546ace707dc10856718a4a262ab37c04d099559b639289b6acd718c40f656698cfe158ab33c707099d552626a9548accb02741af82f4acc718dc2cc84b12ba15756aea85e6acc3133c3818562acbf01ac155565d8e6e551a9dfc4d5277d4d5e2d6935691ef264c47b565b8e96262a004c81909de1cbc2798008acb351743525657813a07a2b2ac09d03e1594e1bf87d8aca3186c31781eeac9f06a410e564d8e164f8ab25c63103e159260dd81f0ac8f18442b756458b1e5522b21c4550406566ab20c661043958fe03282ecac7b06c4a60563b88da08d2b1cc10713c958dea7c85e6ac6b013426644e389c64e0aa64c56d29922182afad4932be958ce44d89f4ac63236c27c562f838e204423683ceabe7191c3ed85fd095e57cc27c562d8d620962b15c0d10ac958a6408846d10dd589e082823aac4b151cb11c96111a956ee10195baac43018405353bf820e4efab0fc0a72c3b00640ce561b92d6238241bc8370d055866309881cac2f1cbc28e5615809203e2a0ed41d039d584e40683770fb158463318862ac1f130428c560da7265124a66d4cd2669582e37096098a5e1e6c2c0560793f65816a179460ac0720944018860ac0313ac40c55ff8ba6147c29084d3095e225c9b985e2a75757b49d59546abfb082411d55fb803e0672afcc4af0a2d57060e195c0abef031c9cd55f591be25a49df55dfabda4eacaca544388b6577ca2155f38c220752af8c83112af200c43147578fb6255a2bec7570afa14caaf7c4b12bb557b60d881d4abd7200ca5c55e989aa15ba004c00905e9579e4c789b0abcb011c26555e38a561a0aaf0c0bd02014f0e0e493c2abbf2804a068222abbb06b40fb821cabb71f9499b9375a6ea178aaecc6a703ee265c9c9821cabaf512c35355d5a6e6266435355d392c225faae8d54126e6573e4cc86a4ab9b070401455cb900657264128862ab8f08cc1048470ab8b548c42655c3819e00a2ae0c37502ed56fe38384ccab7b03440828166a9a353642f147fd8a5216023fcc7fd0d961fe2a0fc63d0fca179ca0f93730c265342addc83108aa4d3aadcc5250add56de330856eab6b07040bb55b38e4e0aaaad8c447047556be4498990ab5b45741b755ab89da2612ad4c6fd099954f6a4989a50c9254f4a6055a787ee1102ad2c6490302538ca0e81d0ab47053404a9350a79f0a749e755a18e4a22e2ac8c7e52b2955fe029870b052155ce4cb86a4aa9314942b6550989da207aa5ec373079552c639784f6a94b0144266488b91160392a51c6fd099109fe140827f27c5222e44588a2a92f136428b548782f25202a32c043008e17da9fbc1c900ce18ca9edc7db02f217ea9e2c04f0bf54f0e0e18028a77f1a54ac853af8c9e55fa9ccc6ef273125c62518970a73f071ca5253918d26525a9bfc693290d4dbe34c93f6a6bb1a4ca324e498de639229acc265275d4d46350937ea2871a4c9b7510b8caa55ca4fcc2032a1127b6101954893cf1904a5d4759862e4f6a249c4930eb1279622c935093bb1a74a5849db8d26528a4eac6932979272e13393c2869b099c1a648878dca221a4e4c2672215253e377894e938f099c8a149c1856a4d624dcc261277d26d615c93909357099c9e2499f84b64e7a4a2c64f26b9088634c8220852b097414a436f84c20dba1b6c26106d90dc6130837086d709841b5429984ba0a6214bc25d052d0bee12f82fa85f3097c17c42fd84be0bf217fc25f05fd12ce25184b2896b128c25a44b7894612da138c25b04e109de12d82768adf1a542b745e78ba6179a2f1c5d30bc51aa634986a890c71a5c43142258d32089210ec6990439088e34c822290cb1a5c43248618d2e21822bac6950ae915ce34a85728adb1a542b645718d2a15c213ac25b04e909be12d826e925f251449748ff928a23fa4c6c99f1319261e4cf8986916b267c45a48d7933e235a445c9d5111522ee4ea88ba931f279c4c7494993ce2522474c9e711d126a64f389b892c3272c4b048b3939622ca30ac9dd0c2926964ee89da931327b44c4495f93da257a486c9ed1219262e4fc898a925727e44954937926e27224cac937136925de49b897692a324dc4a84975932a25d2455c995115522764ca889c917b271c45e499393ca264a392c9e50e49268e4f289c09263279449848a993ca22a2362c9a90d89264e4d186c4932326ac362498f934a1b12332c9930cc926364c88664931726343324989931e199230ac9890c29261e4c58614912f261c30a400b912e002a447c88f0015222e445800aab3f200ca7ec831040653f2acec7170537097414d53c98df64f22acdc1b7043f1a6410f55998c861a9634986a4a8fb1934345947cab2f06ec11a48678d2e219aacac80726794cee34c933aa9331a6ca4c4e478caa391a9f8c6a127e1) (ReplayFast.packedGroup 6 0xdd41e755bb901256eabfdc69b0d420f9c12957f1afe2411abfcc63f1ef95fde1ec83ceafeb1a84bfa8da588a611442268da4afeb1a7c3508d97089e3a82bf9d71b01c55fc634d86a104a935c634f86a11ae21a7c35097f11ae6116470e57f18d3e1a84225844d1aed5fbe22d84571b615fb623a83ceaa9b20acaa657eb80b65f1abf4c4551ec15f9e0328727054d5f9634d86a102be0952bf1c8e912220d42bf0c0b905f55f7e34f86a108e90a6e02d829aafbb13d439c57dbaf9e11dabecc74f05f55f5e3888738afab04e41a84d719c1635c4be9c4531c1d5f4602e8298af9f0f6c12957cd886610e4be5c69f0d36220abe4c3db03e15f1e38c8298af8b017438b8298af87031c9aa57c183ee083abdfc1ef04a55ef631b86a4af771ce44ca88fcaf731c9c9ee57b7806e09babdac69d0d42031c0358124af674aac98982bd25e95ec60188272864b1d5419289d2af5f1bc4bd497ada7421dc2bd5c7110dd65cfcbd4c03704e54f469dd84cd008e0bd24a8c05d12a122861a888a101c9254638b835127a20a6235ac6b50d7a1dc244fc08512a2227abd3c0b505f55266329824b29315e9626a85930add5dde02081452eed1e7e3cf84df0b015e8e34585290b5a1dfc261855c906f1a3c41b450f8a1e1bf402384ce8a0f18bc28381eaaf4318fc2c986a4af3f05cc0628028af3b18fc35253e58dca4f92bcdc06b101d49fe0e38463048608e2898c64f0126065c0f543298652012c0805125a24a0af415b82c12245449689282bf056644c2892d27f22493976011801502012f665ec8d0101b63972bccc0452f2f1c141464bd797ae33fabcac8b713415e4e11f8234af231c24145578faf1e038406c8c12af1f2ea406e8d3a980f038406c8c06ab9f04ac09b965904394af69b68212a543501cae75297a52e4af418892a0af1b1d6c181578b8132023c0145789862a484a93fc2b924fd5556aaa86a6af0f0b6c1445785803e0692bc1d3312e8e03e2bc0c70505155dfe0708214acbf1c9cb2f577d8e3e2052bbdc7432dd95de60269777817a03eabbac105035208caa4ac6430b3e01f435294952bd95dce4d98738abcf579c39c577184ca098c177576f809e17f2bb6c04f00a617dabb5d5550d495da636780130dbe06743fb947e901f0aac407872710dd5d9e25c9714aec71904b5dd6bb0d4d129601794a9044619740fb820103fe016430a818b094a5682b7bc9a529265d8a9ecc64d28fa4f643ed81792ded5d9612e826107691966470896b11be1a6408384d50c2a19642b741d38c92074abb1c6492b2a1d5c0e9575b8c961a14bac87d7265a5d6abb0c99d18915bde40396f6aebf1c043fb5757a8e65d5ca3f575d8d1617f2badc7f70e0e17dabacd47f28e605d4babc05103394d7e2e5935eaeab036c2cd813c9f931a540d888070c92135403e971d1f925222ba9d3452ea208ec9a8867f09c2160aba8c62f038a160cba7c53100515d362c385850c5e19fc11d574b8c9a4f62ba4c72f103d5d1e024804d0bed55e6b9a957926fb5cd411c8237038a4df2ba2c095011a00a2b84c04b2e115d0e05e811eae8302840b6573f8e722654478573d90625b82b9dc209046d5abe2df8520ab375abcacd5405ab2a5014464573989c2044c2c1573786364a32b8ac0a12e295cd610281c104695cce2e5816eab6b0814ada573188c208dab65c81d079a21423c4c7890ac9035e06b96caae5f2664464572d83624e42b95c04101f515c62928570a9df1f6ca77568b8ca25a2aae6c1c52b995ca603e81ceae4f18ec3228cb4ae4b201c4018d34930f261c40f57238ca2172428f4c378d2e1a5461b54f98fca53e2b90c9a5103d5c7e415884eae3b192403e95eca9f353e42f154298fca50a42f3571b91d6228ab8cc7a1023d5c5e3b5884eae2b1d0c2e585209ea7201c4018f52ae271f9478b57118e120a42b87d70f1b0a1164748570f88ae116c6c345118c821442a33c1ad28ce52a2b86c867198f512c35245118c76192466345058a221414319570b8e421c7c31956e1adc21a92b84c705067e0a42b83c803100e303ab82c1b103a55c0e2589540ae0325649fc558d904a563443156ff903a50143524c9b9006201c64d56fd8c922694a49881f0c26074ab77c1072ddd5bee0078304aba712c4ae956f98c761f94b1b56f7836253bab7ad59528f65542b79c7e51dd9554eaa989e8ade307f410956efa2ce440409991d8addb13642d9851eadd719048a156e9889e5b9e9bf8480adcb27549b69672a6ef028c1f081bf26ed5adeb5b8516a843209422c94612842218ab71d407042551aea3581d0adc327dc4cb56df80f6073aa15d4072855069e34787830ab906860d3801103415b760c09390adb71f9440e56d98e460aaab6bc7e510995b562e28168ada707ec44956d1a8c250bc46e56cf801e029ab66d42f10995b2e06d80d30966002e4a8800aad93012c07c56c7818e00a21a6c0c706995b164d6807700155b0e99b899926e6538aa04c18103ee502446456c1a6da2322b5fc7db134a5652b5ed3372d7758344cb56b98b5a1612ac5c0652b155ade02393e2ad6b12b43415591ab22501499b414180fe0502b59c5e3095e157ab58c7a10b015abea2e9336ad5b1f94aef56ab8ebe0c12b54c75f019a0c12a66c9fd29995a9e0258290ad4b200c40e56a38ea61b82b50c991122e)))) (q (q (ReplayFast.packedGroup 6 0x114bc357278c925c9ab1dc0c70601253e0e3963a807300e44a755d18c6e5742c19c1bb306510063258400b0a320c42268956b09f0deca26584386ca101c17b838d068160e6412845328ad238e4718220ae9f161c2c284e12e9d60ce11f94a08ef7175c3bd58258b2613542b6580da7261a64415942d040618244c557fb8d0615f6064857ca88f2044a2357f5837e028c4a257f184121a8441c868f0d055f961048232afbf08f40dd81f128aa535abe7c6372d115f2e29297a4af7f112456857b596221f9458c57978b8a157aa14c6372851562e4fd942f109555864fd942f27f14a1e25484ad2ac144be325868528e5431e863912f05720afc94352cd89521b74366864f0bee51cc0cc87f6a50b2114341513783b218ca892c2db0519431e8b192cd05624ae2840c5cb218d2706892908113824a1415d9136a92f1164431933f8c26087a960c015004603e4080929d8b8a069a8aed14525b60c6c9685145861a0c5497950dd8caa12a42558743267d435e34f85d90956416e408905aa1a720e43414b698b5a069a5b1cb690b1e16645b14b6996d2164c5b041a7895212b40d350c7895212ac04f86550a3142ae2dc9094a14b12a4256868f0f061592851d1b1237e0c448d15095895a12acb585081a24a451494e82b1258141a695e97bca0b706fc3195055a80e54fa823c1c707a541065b88b6709622df2087c10f0a62160a81dc5b3292d100634285f687ff100433183fea05f00340ce50219192512caa850138d525174110500d899e1572268c04d0e061342801ce170fca386a7fdcaf715f61b826dbc3010606003c6db4ff98ec21b82192c47b20b60c924dac25d13693fce0ab83629fdf45741b84fe582ae562a7f1c06501493f7e36883049fb7004c0804fcd80965e5a6dbc6c905190c96192980d2fbe42ea667cccf205d35c60608300999f40e418690348ce71bfc198c04b05190c9623d97cd0d361a843338619072e0e64a3f83250ce65fd41ec8d71068a333c7e6844d1b720cc46db4fcd8d3e1a6c3508dd506623742667c69f0d36114c2258f751ee60cc6a869336864b11ecbe6869f0d420c94198847307b20f6c6ec869f199e1a7c3508fcd1b024ffc7314fcda9e253846be4ccf98d253846374331864a0e641c38397072a11ecbe6869b0d4241a481090ab21ba00ec0b886f504ee23b445e90472ff6094c22081cb0a36061a192c395064a5f7c8348331214a333c0ad9046999f11ecbf8433186360c3486b8331212919d68179055063640e2192cfcd199e19d4192847b1fb6428c18e90c69fb71a7c34d885711053f361928fe2999f333c81d869d0d423f34c268fda9f9b333c34e86a1309a333c33a8325207611ec34d86a11f9a5efc12a4fcdaf9a3fe4bf28ff2999f0c9482046758cea0c9423d9833217519d6be6867308f6416a192d03b08f61a6c3509839072a0c948018ff31fb63fbc33a8fcd04a611ecbe6869f0d361a841f38ccf0a36220a7e6c31f063240343df8ffa8ceb11ec34d86a12f9d19ce34f86a10ce636042258e628ce7114c2268d7c864b11ecbe69839072a0c941ec83db1f9a603433a867306e66094bda84249f9b189c314869b0c561a8430c90471fca41a4c2182571f9a054484097cb21490c961ca983908f65f3431386290c5618647ef984320263f948348fcd2ff642046ec831f06260c6486b9095064a4292840c2bf05760ac486990a505a24202bfdc47b2ff5404e23d869f0d3660dcbfa4fdf870e0e54c1c847b0cea19cc7ef902f208e404cbfa831f0632109482a8325207161360a88120b0970ef423b4ff9863e0c4c80697db1ff1612639182a4b08f1f3c1b858438d361a840f1814d04ad5f6e3aa840d060540ee23d869f0d3640ec44157cb8632376281dd7cb207611ecbed869b0d420954129812707b60f9cbe686270c5218ac30c8395085e215cbfa90d71fca41a437880b1063e610abedc69f0d361a84bed5845802e0c12c21c0370a3660b2c20c723077a0a92bf2c69b0c561a8430c83a12fc960fe45d8904b07b1bec3a2583b840652a2c19c69f0d3660cc44157cbaf9660e6350869f08f6416c23a5837885e220abefc47b2fbd60d637f82e33043011414642d785ae6082bf2c2532fca07bac19c69f0d4260cabe5d0bb2f9610bcc0657cb88f65f2ac17c085113a23babdfc15f08f61a6c31586a10c325efc314862b07420e3cbe583cf085e215cbfa90d7063e41a282dc42f2f95333e667844f19fd40ee23d97cb085e5f7cc1a501388f61a7c3508395072e0e1c1cc902f202640ec82d80370dea09dc0b887cf11ce4fbc1b7837107560fdc224982eb06b60348235833885e11d2c18c5411cc9606637a9818b05f11cc823582dafe609dac15c723055160a66e184b11b795fd634f86a12fea60a4bf797e9afd2371ac14d7f50d3e1a846d38f35304f116479158258c5218ac1ea838707a541f61e283bd07514196851907d055e41923acc6ef0eb1608e3e7817106dd608639180650551607e3a682fab03b1f3c0b895ad04ed606e6ca8eaf2a9e3472c0cc03704ed605e39382a4b02b01ac15158139b123adc0838be8b0231d243b8580f88a6116c749580d8d3e1a84c068eb108a6361ac06c69f0d42112c2268d96b01715a49a35809808602a2c03c065054d601603282a2b0070194c00c723054d5ffe02c8084affb) (q (ReplayFast.packedGroup 6 0x21dccc1598588a63a3acc1c7e51a16506c747598190ee347ab74c6a332e25ba2cbfc3ed29b556e62c795b8add31a8c3f295db24ee14ec441927b102211a43d3967cac371ec4b3e4f7b8c825ba27a6c7a10ef53d164c585251ef53c9e7a68f451812586c793582788b6609acbec4b132f565d622999748adf14942b7597b8c76178acbcc27905e965de4f1894309013ce67b195bb1e7165d640198870c06659ab89d7131e3965ce1a58deab2e3220c3d8877b902211a4b3e45038d3e06fc40883db0ef6140c9bc596f8e061322cb6c1bf07c207bacaac10532a95b2e40396cab2d70d64b9955098c2a2694a84596987c2595aa6cc63b29b1659e9c6881cb2cb114c64249ff820e1494229995d13fe28044b5940d0ade184411154ff88965184a7f8480b2c71d7c29959618b224da2cafd3810d05657622995caac37041c29286990406112c41582212c362374304898892c72694b0c44f7895e13da2a4c9630a9115be2c8856eb2b764f42a459598b361494b495957820a034403a995586860592ca9c7e51d1165463258aba8b63194426c85b10a3122462558890b29f0d24721594d895e1002ca5c17908016526325974731e1651e401988cad6f16c426c86512d6e624aca2c7030df2145aca1c93d090957d603e810709aa57d49ea56118c92200c2299610b283114c75848af915e04fab0dc6990a4a041c2c8961b043a18144c488dcb27f16dcb9c593d895e64ee3ed912eb2731d0c3e559378b9a4e5ac9ac82510563d820c3c05f03fe080444788bd030d64ce1ec827906aa6392c96c9a52926249cc2a959503a64f541d983b70f9e05c4c96593188a6113c7a8592f913a0212c96c371276626d2c95c4531dc164a647a93b106e1649e2278e9cb1074e4ca249882b24b245c25a5923ab3e3e5a7bad9231eba114c7ba5923889611647cb59219f22112c7b8591f8d9e1b7e36f87f6b23b3aecc8dc44b1d596466364878106120d02c8bc08103a95a36363968c925f24bca3059158f7a05bac89c6cd0dba1fdac88c6d50dba205407952858dba1b64256928482070bac08182f4b21f1f9478d56378c7658dac86c5890f62160ac85c0bd3213018408d590787a60f2c4068384ae67027cb994b9798be01fc5cb5905a892219ac81c50b0a120bd4b26c0532c99640626584c92776011c37e82f4b1ff200c41884592ab963f61cd804f051d584640e89d727265124b0894a88813097c1308408b1f7013cc6358f9817a046ac7bc6c90d962112c7ac7d30fee1b1c40a58f385460a9403793d2b1e3192c55d95bf080163be153806f079d63b62859465099963ae9e18632b1d3033418458e78eaa0c1ac72c08d053a0baaad4c5092b51638e31d94e4b1c31c1414758df8c3a187c1e758b78c3e18741e89871316d637636486d70fed636e03080a4b1b3201c4018e08b1af20ac4128e0eb1ab4c3c95382bf2299627e176989f05e9634e0d6969cb1a3186434158cf8fae6292c66c61d10dd5a4634c9690b18b6314a5758cbb0e2535ac64c58f0d49631e3828290b0f761ec40e58c58a6e27eac61cee108b23ab2a66c8df2999630640194fcb17f1a7426c877ab17b166c26a961ab1771cdc25892ecab172094ae5876b2b1562e64019566b16f0a7401458b5a8f6572ac59c70b2d4d58feb1f82f4b1634daca3058af934a5a922b3c61d0acd58feb1f80a6b15b1164af858ab8d8e0aaac54c8252dc1629e03280a88a6f50bc9b9863b0fca178c29b8a70a6eb166425893750d49629638487f6b1475124ae558a18ed6214229bc5371095627e03282aab13b19240ea881f00ea1cbc179573d88b25cf2c4dd46503d562661e6881aa9fb06b4a7e57af889e112c7954da59b4a5ebc6dd5897a9fe120ac4ac00d001e046ac49c6510b6250cac48c453310e180c9c7561b8a4a041c10e961b0add50e62299439310b4e4ca249884b11f0d24243588d88a6523c331943cb117080c22594deb113204c26f9382b10f200c229848529be24e433189f6b10b114cc41c9570cc652a2c40c44d27fa61429a9c44b035a60ec9a993d4b0ff4e4ca2482210cc6255ac3ec649103d61ee1e6884a90771cf43a0883ab0f3201c4018f349e073c0c3f28efeab270f6413c82eaa9a30c1c364829081e712ac2ec863281db03b40798028a5f3193c0c8959284ff09fc17a52ed8c76534296bc37930e94a5e94b92d706360c3497652d7a5f20c5496b58778d921b443a25875837205dac39c6170c4a07b2b35c61d2cd561c6134826507a144ee30d913aaf5f112cbd7586f8b8e1aca538c5d31311298e5388a75005102265328a630051021e0cc986a8003021c0008088af9306fcbe4481b9036180441054d1a9a22082b48c2032d2161b60df809d07c207c2c35c3e72cad61a60de809103d5619e226986590061f94a115863896253e2c30c239046e187c33786b2b0bf11342248d34b0bb186c35957418b965d0232dc6972892261432d8956b0b716dc359861b0c3e160cc2cc67f04655ebe224844d1b5d5e3e18f97ae92a30adc4a84bd9af1e2f62c2bc6491ca5577e32495deabdf18fcaf753ab8c924eaa2bec66b0af9510e0db9442afdf1144bf757a7861e5e9a283c61b0a0d576e31b95dab0ab1924aa355ed8c9257b2a0dc1f72835124e1e48492b0a72094a224fe5859e3f92bc9c1bb2f250ca60608328af0f) (ReplayFast.packedGroup 6 0x9da32cc997133250bcb224187b316061a283c63b2db5061e0c385070cb234f443b8d428cb3141c4b685431e7a3cfc2e0896d0a86061c2838f3d1e7e16d42e686590406112ca008e091e4d1966698858b0b9a16d42e386589e7b543ccc74d3d8fca53fa32ccd3d1752196469c4e098ca61a140cc840128fe1c1cc7681eb0352523a283c18712da194c2a181f72806141c31d87e5282e05e4a0994ff10ee3caa283c187280625b42a18e091e7a3cfc2e085069e7f4e5c43b96b28a0f500c4b685430b6a141c793cf271e7d3cf62e68877272e3d3a704c6532a1e504c0bc9673180e21dc7b94c0791b227d4a03893b119e24ac9c9940303ee1d2e225882b28c26034a1684050442120c201884f0fba1d2c0d980b906de0c449f345078ca665220c3c96d0396150ccd08507030e3434a898d1e830f1f9431d85d30d32201c22781b72ae253e4b7c89d7094600f49c98923130a4cec1119765030d141e4b686532e26150c4b68653334218ec3f281f7282e05e4a099403180e21dc7a18507181e036c10988d913ea21443b5842d1cb1141ea09986b1c1262ec79e910b013e1cbc2838519095e4bb2603c653282607dc2e685b50b8e301c0f681a910ee3d0c6078f49317a3cf2603c5cd085a0e6460359a38ed603848c44c0781fe462c6038bd6a8270f6ca0959a1b3423464cd199a1a72e1704cd059a392da150ca018edd2a263a6acd0c96d0ca6150c9cb99498d0a0664200947f0e0e63b4b77c39903d157d61b886b904ed22fe45f891e92db662c4b64abb8692120a4b6c96d0b824e5c43b8abb2be95ace7a794031acd57d643b8c84a87f4e4ca05526d84262144068943e9f570f64a234fa1ad66518406889f311ae5bc27cfd51f090d331606c82129983112c936496d90ee25b466081ad198a4e5cc9b858b0b6a171c7cf4cc59f5653146ae496d90ee25b46428abb9a3e06b4a628edc92db21dc2a19397326e162c2da87c90b8e25b455d8bb11ac657d46ab4abb8c924e5c342864b0432660c0bc8abb080263c4ca487f331da0034007811d198a509c5f94cc598565bbc7d0496d988a2e746628cbb03ee25b2ccfd3ff1a1d6676035811ab3370f6415344c1ae8e03ea02ac4c128ca5d1cbb68054b32b03440b55623860a1092aa4c58d2a91151629296230a89660ea9a94692ce5150e2a18e8cb2ab1904c429897932e1a9a2a1d98b0a855c4e34397128a87150c747585d83ee084c10e848701a26552b57c4b9013e5ababe3c34b090d5c4e2e086b29f5317049cb4f9f98623e7cafa8fa8ad67174ca3089e913e65a444c085232d65205e02d888d2f8d150e74688770a86205c4159953282a3a2a2a1c81727fe20ac2a188771d0a1a2c7458c71282a193c68587db28fe49c60bc96e4902f205c73f526d9056625c426526b8d0e16acc2e87fc902f666c43b999508d22044b3e87ab24da49ac3fc9271102e5b9cb89526b88d2665423d8877102259f4cb8926b0a863a143d587a70f423a2c74386410d4e164c4cd8e832926660accdce7d2806342a2e4c5c9272d66665ed8340b32b150c23d8447089e21dccca8e7d0fb620fc40899712cfa594c7458ac51592654c742878d0f421e9ca2f86410d4e51f43458e870986265c741855d09aa25942c985230ad966562278e7d10ee111c2a1847b102265c4b3e8e8b1d0a1e343d086410d4e3a1c4cb899b12ca524cccb99951d05665ec12865f282966563208447102259f43d587a715922b1441f99830ff23a2493396532bb6517c257870d0ac2148416f93deb3072b1432684b92e961a2c2ae85610a2e05e4024852d2a6a22440c88c70b27b123c3415683898644bab18d631133524a640381b707665a0c4945685817a05ba7a3d6852ae11f563fc867d0cda1f542618f46ad2719f4336947d09721f547a3c7010ab9302e2c585c50b5a302cb498f4695bf2b7c5708ec50c8250543538829104e26644cd89a1285e26944a188511036207424386e5100a263c4c989b1136e1b9439c83450ee15bfe32096feb0df113c74f4659820e1914403844f036e196411155f5835a57d2b90d51913c55866301961892c7258ca4753e7a7ce0beab22c98b0a72213a4ffc6132e41150e2a19990923317dc48c947e8a873a34b22993d0a8666540fb8e8b0c821a9cc1c899920aa30022a1d93d2c8a3a34cc193970c961a142c5986f0b6a150c6978ba513fe349a2a1c69903ee665c4018453104a65749a789fb0c12501c2a189890a72084accbc1f718023c344b68f14b27b5914cc199371d1a64f4ccacd2b0c821a9c4cb944932ba34bac9ed645330664dc74681f7327a60e4747593db3163c7a4a8c807089e06dc1db881f090a25441115645ac8a342a2a1c95f285e150cc9e8850ac8b07dca0188771d161904353899713324e4c4b294070426034406d8be31cfa11ec234881132e259f43c687a10f6605ac082821d0c2259147434543909e197c2a15993a9d6084aca5c4af3295655e10e821327aa655c243568f820e1494b478212b2b333941a58ba292c724f4301896292db036ccac821311b225b2cc1d983332311ec21f59839d12660c32086a7133626943fc847b1d1a1f94b7495711cf9663e43b8d66ac4b036cb12953eb31b12bc29059879a1606046385983b30e660c78b998b10ee3c6acc5c80308a66626412943cb30f3c64cc1ce8d1d16))) (q (ReplayFast.packedGroup 6 0x4e4cb2e58918f8665e2c42d97124c161760c38c76b04b172ca3c8166b01b12bcb7fc7db0bf519664cc940703ee1a6441586592de15976a3c965cadb712fc2905661902211a4b3056c1830e3442b59cd4b2bde3512b30d45f2cf959760fb81ad03aa087403a810502ce05943e08359334638d2b22ce0b118e3272ae7d6c12de1549632a86412df253e4b7f8179095e162ca925591934a2062a7fc09d29fd56061ac816f02ca16e408297cb1f1955a61ed81bf03d259acc65553b8b323df2a7fc35f02dd53c63b190a3062e0c7496854d5898a157aa53c7e52add4b5e2df84b90abd09fe05087432e2a0d7c13f52598fde584a92bc1ad1eae567c7c54fa7ab02101279bc8c71bc1359603080289ab71914b2e4d558c760daa457c5c502dd0dae3f295708367120ca9d8212830f150c1b5847b115e217c0d983e7030e114c10c847724b9332632997129987529ca364c63806209d2528d9950425061e1b5847b115e217c0d9854307b2220c0c3950f0ca63dec9bb97130996497c7678ec709623b6a527cd651aaa12c46ad436b915e200c0c39259311906ce0d988af030e3a7c40181b73119086e10592d68367535445784531006217c0c3854308f61214c40988732ea624449c893b1282180c0d681b30dce5124c3f940728e2255c4338105043620bc416878d0d4e0dac1ed924511061f243df86530d66498493294132e2619ac2b481790b0a358479b8fa686d71c443c68105075633246318ca5149e294439b83730d8a32e49de85c726b60dac92b856919855356a7894d5030e37b4457854307b6194ca09845310061204ca3893d0c060e844d2921d057a207aa78d4d5115e061c64181ad0c925844a7898850fb6230ca9a817919ee5304ca88e28a9ab22bc99dc85f25db11ec4415267acc2157a92dc187190549660d68c829ef702647b8c19503d13d1e2a9966e9e6f14fc10748af915e061c63ec8771dc530262e19396980f038410948af830e22bc76f4b73830e3b7a457cb73115e27544cb93932686061c74f4b73830e301c77186411e4e150ca898b72980f061c4578ee3030e320c40889d51336524c4cb939303ee061c23d81ad2a7250b410e93d5088e041403a8b7332e259f43d987a102da3b5c0838bf096e7061c75748af830e34720dac8af0441061e23d8187036a217c4414a158fca5182509c5c50ac1258e4b18480836b061c50981b5142a500c74e44a5934a1f6cb0c41b59426061c77084a50a86543c50981872a2628540da81792ce6234c603897d31c63dc20dac1f707b6543c0e5847b241e3024223948f090206cc0da8939127624f49c99407134a08841099619016200d43f2818916ea2dccad04c09aa260f6ca87950324ba0e4463e992095bf1f94a6a98e2942b2854509c4a5030e11ec50988831e8e07dc32086a71332501c10980d12dca05e456f85430e9626844a1899b134a50bc2408487088e3dec604967d1d361f94aed87a70f62214425785610a823a5a604c3430ffe59ac40e881f07ce1f94702834b0e6e3024b998f369ef705e432085430c9e3dec1f3808703da2f940d495ce9ef737741a28f49885a38c2494c9b9117f05c445f474b8e96190435389a11286266c4d2899712464e4c4944f478e96190435389a11286266c4d2899712464e4c6868929900e113c0db89291e8e4cec1db881f090a088c3ee81ff00ba1c5c15b837127660a6256fcadf0e9750043a54a13894a061c2a1847b14263826a898882942712940c3847b1106150c1d5874b0c821a9c4d08943142531f63f2926694270f6ca878481088e540c1c892670fca3aaa252c187142612940fb940318fa32640d69927291d31f62528a1318fa500c6394c7d83ee19043538999280e084c4d089431336524c4cb9393280606b424393d52b9e01d4c2e8be4894b061c68d8c3b14261904353899b132e4e4c4918d0d0c8206b4a4981d52a6a1a64403844f2b22129256fcf7b1d21284e63e8a13333e285432481ad0d4e266ca4981d500ea54d40bc899712ca4e4c2a18373030e11ec4419971107e11a4408886f0f661eac3d0878d14ba297c68b8e091a2a3d2468c87e52bb6665ccc68ade9c13163c2b89641020a05b45d14a15830e346a509cc7d27fe19240d681f71426285435389971332266c4d09393280e524c4a1821d04260754243812b00ea61745f34a15830e11ec0d681f7323a523a509c1ad03ee523c2238649330605ec0bf8179298a4ffc1d581870a8611ec1b9888332e2382441f88110d4e21bc4cb8999133626843d987a70f564e4ca0394931286087410981d5090e0414058812b01a201640b58a151426224c48f89b924a6496492d83d9085a0b0418e8dd89c130dcc23d8883107e20444378af11db22bcc3d987a71c123d263458f3d28be3d0e3f98f3f898617f279ec7ef0fb13826766842d1c7e1dac9269265068a0f646f54c7d98fa38223a5c6410d4e26844a18999285e265c495939304061d2a704ce090c8231d4793c44b2dcd38260c38c809a7b55a44284c7d830e150c23d888332e220fc234881110de1e343d087a718fa30ec31d81f719021a9caed8999095e501c10980d10ac234f263ec1870a8630ec0fb8c810c821a9cb728997133205e44b294070426034469e8c7f18fa1a2cba5856318f2148cc124d3d98f603842168c64894b5d94252496d8dd6) (q (ReplayFast.packedGroup 6 0x523a64fc2b52fd5322e0fb8d3e904320844ea89a11286277ccb2848096a30d7cba04821b2aa20844ef8e8e90432084caa81ad0c8213dc4ef8b511a3e5b7476e4b518aaa05e4a9a8aa3a926266c46449df90e213da4a9c34328ed208627b882112a613dc645995510e23c32410c4f71042254e65b81ad10e2651c7d24821904213dc2178f27193e65544388f66904319043248cb689ef13dcc5e46df83ee027ca9581ea89ef061c27b86df2d8220844a9897fa9323aea410c5c503ee1f94410933692a71b7c31d84f72cba061c34c85c5187e07dc4a9868710ee32cc412880330f5254e0fb85c50c761f9465786a71043576c4cc84af280e50bc93646df830e13dc6a694990dbe352c0fb8f910c821a9c4cc940728f2266c4d28997272617144108f7d12a63ccc0db8d5b043a385c082809d02cd254e6a686df030e3bfc6a686df030e13dca4c8f911a96190435381f7104238241ed94991f2219043538999285e501c4cb892b1eb655bc3ed85c51a9651e47ad882b28da213c0bc876303d2158404984cf0e160ea42208359308520864cc94070caa6174cc146df89ee52640c389531e02254c0c384f71042171436f96c11d6619140fb86a728ea26641f69407013a0d7ca3c816e92a7061c27b94990b8a1b7c759868b0c9e021c0cc947f1d761f6c32281870d4e266c4a987371bc1254e4d2881a8dbf5d2c0cb81990dbd208627b9499030e3aec0c384f72932193ca87986d12fe17140df91310dbe277c32289530d4e26644cd942f134a2084551873727f23872551c81910063c12410d50f104225fa4a9c7db29023c040bc96888dbf51f4b5789530df61b7a4efd50f030e3be24bfd50f030e348a4a9c64f0d16175cba584b9013e5a4c0c885190c4e2244998852d25ad13de0c384f71d6914de9a68f2e89ef13dc6a69277030e173443b895330f23ae431d853730c625fa29bc63b0fca61e43298699013e277c0fb881d13b214dc412863b0fca174cc3c86991e6a55c40db89d71ef253e24efc63b0fca61e434c8d331aa206dca5795ff13fa1cbcac8497f9a8a3e0c79681f726e9254e27b8d4d0ca61734359866b10ee49dc0c381bf30da254c4bf89df1df23bfc2588f0510066034a6c49df813e07ac0bc8eff0c765394b7c898312fa200c46c89ef1aa262840fb8e35042a0344cb5497fb0da06fc10c97c928260f6c03a80930116027c0bc818f1e8a19144ef94e5096225fc9c395ef16a25494b59873715465ba65508028ad671914a6c860f09f557be26a858d09f12d467c795ef1c29277e3228b5316a23e5470b802910061cdca9288191f1a277c2c693872a1557be39b880329b13d1634c82191a8a3df45a58b491f0607dc2e9863b29ca00a441289792a4a3d124a9c4f71a9a194cc3681bf0b9a1acc335887724ee061c34c82190fca3c0c6a58b5316a23e5470b97c928260f6c0fb882500ea024c045809f031e3df401486450e6e54947c685250b1a542c4a9904d13155496087879f0c5a0a9c1e883d306e611d29bac699104a631293bd93709ef13dcca44f79895e261426985188cb31f9475c44f78c8213dc0c386991a9a196493b8d471e5e3e140db88070ba61f94aed86a7132e266ca928985134a58047bc52778c8249dc35393752a4b26649b99407132e4e4c0fb8641013e1954c129983020a05e410e94e5036e3cca9bac6410d4e266c4d28eb90fca4dd4ab88f2ca4ef352cb598d330fca027c40395248cb3353432084f7030e06fc32c8d471f0a07dc3f286a72ade3bec4cb899913363d5c1ed939326e626941b994db29ca502c7bc81791032595c39b8e128cb306fc32081870cb21fe478186a720b255bc4cc888326e62044af785cb013e195493b81eb2b06163c0bc94e51f1957beaf799712dd254ec93b4659830e06fc1ed94db2d661964ab78e092bdf3d6caf78f548cb3190435383db030e1f947be8599310a40f432c8f5aac9f1c0c3809472a8eb07dcb2e81870c821a9c4cb899913364e4ca0389a51912593c327809d06be595c0f8817903525f04a3a821cb0bb05e4b3944f789ee061c740564f83ee0fb4c2e809f29b6593cc12585d9df237d46ad8ee49043193cc3681bf0bae061c34f88110c66134c32786410d4e266c46d89a51332501cb398179330607ac77c80751042603639b8df490432084c0684fa9a9b5974c2e44f7830e3aecb2e8d4d32f207dc0c386410d4e265c4cc899b2726501c4d284f7036e201c10e881f020a662c759873718ee021c6f0598bb04a027c63b44f78c821a9c4cd88db134a59740c38c931e5e193c04381991c06660c79685990e6e208440f87db0c1e13dc2fd59839332501c4cb939303ee027cc1281eb2c9f0414b275979830e543c63b4d4dacba061c6a68c3f0c821a9c4cd89a50c82348c043950f033233b469995471ab61cbc8858d44acbb061cb2e8ebcb2eb07dc46188c52726501c10e820f020a0344070816b06b238d2c3dc7e50ba653e4c3d881d095e1d8c4eb855d0a46262aca4c1871d755976b6081872cba17349cb81ad298a3ae2b2ec1872cba3aeac93c76b180e632ea75884e9a9b061c6a6565db17a5b040fb88c91332501cb2e9479035a265c9c9821d020a266ca4986490b8a632c0b35921aa9e3afac65c07503a962f60c38ebcacbb061c75a81872d8219043538999280e07dc4cd9493132e) (ReplayFast.packedGroup 6 0x3ad432281d109ee17e410f85990d4a266c4d28eeb1ab63e44c3581792cc65aec7ca4f91ad763872775c6450b321a944cd89a51332501c4cb896503a213dc2fc821f1dd6598c0bc81e907b661e440f873730d6380a775cf3307b607a40bc8eeb2f82034407095811c693d0630e964a9e6f356c6764eeb82f2351cb318d4a94a3087c75d821f13be190452896bb1d7d294610f81d11f0e027c32a97c91d25208632086a7132e4e4c41096bb2c863d82410cf352a9e3c8a10ec21f1d75074679b882109fa087c5289257043e3aec27b842f043a087c75d84f7119210bc0e8477d8302179a0e8c99b292629444ef84fd0c9206b43be821f1e823bac0c085bf03a201d481e4a51843e3a044ef81ad0efa087c27b87f128fa10bc7758fa5043b087c27e89df1f2207dc0d688c9132e4e4c10e81051332501c3be85c506be294292bceff28123c02915c1812ce540f60c081ad03ee265c4cc9393280e0874ade820e9f2f004c012819c8efb13dc43e877c9f0f087c7594f5dadee533279bc21f18ed1df610f8c7709fa087c79b89df0efa3e1c75d864909fa087c27b88c91eba26649b98eb903025c0c2178efa9ebb06b44648999280e087cb3981811e811df610f8ebb043e3a0427b842f09ee1fc40fb81ad1192265c9c9821d020a266ca4988db1332501c7ae84e70d1a087c92b96730b3205e42fe84af27760d7c7cb8075012a57cc3be9251245649ec18d84391c693e5e2cc88c91332257c10f835f02ca05b406885b926d23a8caa78f8e9ebb06b410f84f7207a3e5cacf8f5d085e3c0288cd33102013cde0d6821f13be3e1c79b8e1931723e5a79bc21f1e6d3e96c918f5c9f235914463954f1c393e1e10f84fd0c9249b47d28f871efe3e442e5818122313e9627e821f1f4949b627b821f09fa277c324903d1f0e3dfc2e5911902f215547805119835a65d4a9a503d9192266c4d284f70d1a19240d6821f272205e4759864d0aaa51fc78287db2d493e960d696dd1d713d4630a899a9e9751fc2fe864d27753d16b7e899a9e833e54acf8f5a9dd73e0cacf8f54981713142fe48738e064f8a27ecd11043f087c43984f713be13f443e9403181612044a0947113aa3baa605d40308a63bba27ec21f09fa3e94439986d32d2194c6054d69a87a3d142404c0b82f25b94745421f93be087c43984fd1f4a02741f3903d30d605e427b85f91ad221f41af96e503ee1914c988f511e96084446788d312ca5124c3f897d12ae0414b81865f02da302c7a04d69843210bc1f38d68a07b191434c81b7100e4d0c88b903d2a12237a7d2c4f710fa277c4398fa5325632040fb95069f4b27544d08943090265944ea89a11286266ca498999280e265c9c981f7035a655a7bcc31f249935a6c36861d037e595c1c797ec90e713dc93b84f710e649b427e821f10e235a47d28ef39ef212026b4c871013a0d7c32284e730da0f84cb4864f222e10bc697925d0e5e13cc17a925f009e34fe38584ce90e713dc43e887313be35a469f487389ee13f49368ef3013a087c322821913be21cc69c8473223234bcbb1925d09ea5e744cb944930a234c2439d26d09fa277c1f0821924e221ca779c21907ce21c4779526d93be13dc936927790fa346a936cd1f32aa30ea779cef310e527fe22597d289fb27fc27b887d09fa37aa4ffc4f709fa21c46f789d51342250ca9949538bee56fca3f44fd843e191439b926d03ee27fc93b845309ee21f44ef8ee10b1649b40fb821f0e6e19144ea89971332266c4d09393280e269446d8943103e184c307821d09fa041403a8952a4ef114c27b887d13be3b8493681f7043e1cdc32289d5132e26644cd89a12726501c4d28943103e184c10e8105090e0d0c52849ff93fe1202938c44b328149b627b89df043e21f468d87370c8a497468f49ffa91e27fc49e525d900655528a1c8032ab93bce22584531a8525463ff886e90e711d492e421f843e208643e84f6843f21cc10f8e8b085e13da10dc18f0435087e779882113be25444ea8997272649b493889d5132e4e4c0fb86410caa027ca678221043e0d0c08281a902da05940f5858b01a205e48a15271a686114c750526d8caa027c0df927103d53e9622784531a6925464a88d0a9ef319049bf4951813e1954be4895107ce536c317935e92a3049c6868641089e5d8c9bf89d519f212144cb899b068a4e4c49189a512a1254e4a98486930f06dc22782228e371c6c4c34f29aa5651fa779ce8309ee10bc4394d4d84d209941ea4873904221cc6a68ef313be027c7948d69a9c235a2794c44b04061954a478481035224ec0f5940702f251b2779c655013e3bcc7944f4592763ce6a0395229e5334fca018f289de75f247794d4d904221cc4ef8cb71a9a3ce44ea899727264d0c7484f399a865d8c6984ef1889e3a4270bd3431c1351744ea4d4d813e1954be48e7e9a73114cbd7487390e613dc4388d3890e7208427b821910e211d46a6925d07b621cc65b8f391f4934e67788cb729c23e9265bc6411e4d21ce4398f631a7207dc9ae848090e7112c2298f66904313dc4108689270a31e441084f70d124e1465b887328723c3265bc4f70c922084344938510e6353468981f728ce05e40c08cb71d8535362298ec8996f1fc4ca84caf8fb66542645c3d92cbd20864108e8b09ee10bc4108c81104264740d693ff1916))))) (q (q (q (ReplayFast.packedGroup 6 0x369624c83ee9a7334e46d254d9848a616a2bec67f0af93bc61058ef0a99b18dc2f154cb901a594aa63c6392e0552ce32a98688ebf1d7cc7454978bae5e0a012c0252ed152460e09750a8ef18ecb5653bf8b2a4efa465c58d11954e6612f939892e300cc4b854758a561d82a2ec20328924e4c4189496a89f031ccce536bac1a4daa9c4c7870ac94e1e22994908c23165c3548611132d4dd62de8562a67f603c75f49f78cc65b3449d486793ee24e2432d393289221944338663267d4dae4cb86a8979f2f3c03e8e1ea6d31bfc97cc04f05213cfeb888f3f05214b5e25684a90ac94b2e412884e8adb1e342b645bf8b7e54524c8c6432d751fa63f087e9132118464b29393020e088c11086112b6d49dea2786a4969f1904c41989684ff0f6413f473f87ce2d3a39dc73f0e7549ce7b096431e6949c648a8350a4db0f6417a52579c8609e46f7473b8e761b8281ec1052f493e964638ea49f231764b5a4f87835a622a7bfc7870ac53dee2258eaa9ea3076c1794effb20a265a77ec1bf07c25fb2778c37d30e93bae9b5884e929b22f44a64ee588963bc2691c5290b5a158a676c349069637625a7c0a326f129462d684fd09561ff24f0c7430a2d25fe29496b889fb175c34e85290b5a1e7c27e48378d3a53ca410c4c50bed1b7e0bc94ee8ce31a743cf84f689ff165c35289972726259426944fdaf46657a27bc6e1270252ca269c525097b041cb23421fac8225944cb9598843b14a42d696b083b316e4b584113843e074427f949902263c0408981d9097613dc10f864510e23b920ecc1d9022612ec27b84ff043e13f410e81790b8a1e0c26e85610a5212bc77f8efd0b26574210ec4fd03b2074410e81130976139c27b84ff037e027404985c50f0613740d385610cfe14b45ed84cf0d9e535c0bb837d08760d64c8c41d983a2087404e81130976191427b84ff0d1e087c26983ed097a1b7c0ec86708dbf087c0e884ff09ee1a3c25d864502260874269809d07da12f432781ed0bee06e425484dd0a5a1b7a25ec82102f2076425e482181de193c0f685f7037212a436fcb0729ad134e0e8821d022612ec32284f709fe087c0df84d302f2077c25e86718b8a13740d3852d160e4eba25ec0d101de12f45358a69275d134e27b821f03a213fc25d821d013a193c03a868f290217dc3ed84d309fa137634794c689a712bc322852909a6137439b8e150a9b164cb1897a089bb191440d938909f5134e29585290ce212a42eb84d309aa2d3c26e421d83a213fca4c854d0439189e26a8d488a9b13dc27f87830b8a044c25d86450d1e087c353899712ca13f40b38563020a148c29497a51df913f627e84bb0c8a189a274d15b25660ac496544dd837e193c2618633101a4d2a089c1d109fe526410f8ebb03a2044c26e84f709fe12ec10f80930bf2139c34785c50a9a499c29684e88a9b03bc274c4e910e23dea274c5c5034e02746998a691dd6535c4eb821b289234dcaa888711aa1044e0e884ff2932087426e84f703a213fc2fc84bb0c8a087c34c85c510e261e408994ff085e20846998d4b0a9a3bac0db817909d1044e10f84dd09ee21c47bd84ff01ea03bc10f84dd09ee074443898790b8a069c2fc84bb0c8a1a646998d4b14d206dc2e9854d02f2063c01484e91dd60d7c0b681131a9213547a897a089d3174c4eb89d913c226149b994712a8213a4bde454d843e074427b88711aa212ec322986b19da1cdcc7f842f1a6d13760e884ff2932087c75d81d109ba13dc25d864509ce13fc2a680930bf21a3c2e28783034e189c93385610cfe14b426786cf14a2535c0f095c08c4f1a9c4cc940703ee51e22a6c21f03a213dc2fc84ff14d229ac26e809309761914273868f0b8a294430d81e110e23544401854d24ce19fc29695c12ad1153653580ef028a55a410d95c11a6e19fcb9e85830b26352226ec1d109fe087c4bf84fd03a20f6c0f4817909761914b4444bdad0e5f0225dc6df09fe074427b85c5034e348c7c3809f0caa3dfc7c8835f2e2a2d443a1935f29fe5dc425e84bb0a9a442c310862709b61374bcf88369f23195404f83ed2a52536c31781b90a3212f40d24f7f83a2348c27b84ff2932087c27e88711d76087c27b8f7b885e208279bc3e71ef5348e36f8f8703a219540df809f03d605e4be484ff2932087c7808eff2f9e348a528d7c92826024c045818f005214b407792668dbf074432784f70bf213fc2e286df14a2027c25c85190c5e5d9ccbf4a5189ee087c0e884ff0dbe21c4a4c8f7f1f065d8c79646df843e074427f84f70d1e17143c181bf226221c479b88030c9e526436f872f2d5e3dfc3208d450d4e26644cd9407134a532c52846df843e074427f84f70d1e17143c181bf2262193c7c8809f28fa12e497c87db0a32157440d852d13b22244a0386df14d13e4610f81d109fe13dc34785c50f0606fc89888711e6e200ca4c8f7f0c82555279bc64f16ba3e0c04f84b925f214642ae852d112113fe27f821f09ee21f475d4f0589be18ca528c68d14a113fe10f86a309fe3a02775cf371a653b9678296bb1dc92946c2e947e93bf5134a2f44ff843e3aec4ef8a51043e3ad40e884f70bf2139c77580930996027403a8645043e1664352899b11b613fc2588f9089ff191427f95ef24e61cdc2dc8e149f2319147ca88032e7a10bc7ad4eeb843e) (q (ReplayFast.packedGroup 6 0x171c2e6888110ee2f5471a8e43310651eca768e2f1c7a33b479b988b833263c2c42c87d0d0a38f444088771c6a51ec721588390fa51ec71e950f1c5d61ee329824b30d961a608a927eb0c70b74736585d8f3659e2c2dc23d2ae96136116984c8ab70b54c15429b80620a6c2ad8272851f0b64147531b86665e1a95ac6f1063e5ea2958d31b256a1bbc958531b8dee1bc498d5731848e5cc2c24c1bb04825f92c12c61d2ea15f86a06983aa69320ac9a455eb8c8257aab50c7db27f157d6a30817906ca1f6c1d455e3abc61b82aebd7fb10dd55f67d58bcea96701c4153533985ee0d02924c64326fe52da497c82b125d40e632095d730a140de401943c9ff3189430b93389fdf1dfc370454d8c7e13542a64ee9a8ca254a65ac68528ca63c2614c58f0d4a57fc4cb4bcfabde2044bdc83d4972f128cb5046b78d6e1b047f782768f9b1c8c9ee471f8bb2176c33b86791ff116862d08bcf010201ec61445a1972e32d22acc6fd099d14563a697e08a0b14ec27884b28a031424264443d8ad216821f8c90511d6246cafa439da7de5f4a015c7c500550a3e1998395051500ae38f9825241a48bc01598490776490c37f87230e8a139c81c903707560f042808505051e1454abe428fa48e00f40b8828f073a4944be986f30bc2649448f428fa22a4924923828f0516012c8be816f026a14f45fd806f8f0e1582015d20d243600ec9178723207240dc38f98250ab200ac15483f107e601bc0e594b30a021d1437186fb0df210f41c39242887b483492392510bc249340b8894d0f8614ec924402b8e4640e481b83ab07820eec2809243248e00ac92886fb0e8a139c2829249087a1edc926443d8dee05c401d853b0966251c48b93ef137a23bc4dc836f04ee0fdc360830b0eda0e64423843c8ab3483490d803b245e1c8c81c90370e3e6094c2d83f107560f041dd85012486491c0b886f70056494437d874509ce141492487b7249a14ec2598947122e4fbc4de836f0f9a1b043fb88470ed900ae37b8171007617843e797d3123e24849f789170056239c9bd84b50fd609dc273876b0e8a1be492643f1a41a1c8c81c90370e5e156416b82a907e2445403794b30c6614043a286530c9e491c37d92510bc23c5c7748f09100e13c4bb5585bb04a48bc39183d705491c7ec12871f30b60f0c152585b8f8a48bac12c2e705aa48bac06c315133d02a600b800f01515fb600b800f01495f76070818a831305c40c457d38f9e0dbabe4c6f5007609d247ec10b11562422002c8fd12160a6400282faa987071caf786810475224632394c281231954448802901221462a6cc0510abd3dc6abc94d71ee1531e08a85b92d7108161028232a83b5074a6344d392ca4e4c0fb84d28a8b65448978179095e151410b45b78b6e5362be0c1bd047a044411957bd83d263b49cb49d182e217843e7818913a21faa4a6c189129a12da724c5e10f9e3922bd7c019003e047abd1c26304ca0fa4175576b8c825daabd0c6412bb1404e0fb9012a97f092404f94beaf3f09149c25795ac625e0ebca813ea81f503cca85647ac8e4872bb4cdeb068a38fab9ece011bfa5cf46f8575183e207b403080432f3d5d0602286ff051d5cf64f38df2ae0717742eb81a4adf31a4434156cd8c9e065cc4d56c1aaf2535c07a816ead7306eca2a823302da0814a6b4225840606dc22a8224a543036c95096f0ad6b1b9438b97dcad670b940f180a4ad63031c18456af83266542b56c00f023d5aae1d0839705d95426407979b038a08eaa80c64f2a0101563268054a0a338fc71895091af1413e82790510d055a56354944b30a1537e412845303ee537c241861310cd5a4ea89824ead13501ca179670ad0f233c4f49671a8da5184b2ec179195d13862c0858509c2046ab2cd39b002e0a9aa68c38d064e104cac08385003e5342b29c2bd2f51592e94c92a5056e4a02b23d245057a498ab22d3d32d29590640483b6897b25949c984bcac63167435455ff8d2a59c20b9c1730339571e2eb95c6ab07560cc5f95c78bb61feaac8c2410376571cac8460588f6044a2b5c6050ad62622af7c81110dd09ee1be83bb005209ec17754d9822a5364122866b0cde160cae8c62f046556f637c8744ab6f0f7ca6d559f932e5124c28899b100606c4228992cab2306ec1208238ab0300440078413064e0c1c36b8384aae700b437285412ad313cc259555d89364912a76ce311c8253b4721953388a24ff4c2954ed9c6211ec67d84412aea35e422781b703ee537a465ce392a662f54ab4887d10061924aae8e3d272e192c2e385b51c6e38ec03e88cb095e17dc89781790fb653b40e748cb80fa232c06d8cfaaad31a143448e3d2abb51ecaaa553390be54ccaaac8811c6951ee72087e50c76061cc33947b1af154ce23d8e43022635e443e85cd1c824e5c71e863b30ce1f94a3dce33288251ec7185511aa220814bef552b888e11349a08e32aa4b5104a7b86a10bae1a0c06496ab084a0dcc24e8444aa2b1d544e95509aec65422a54c24930d93e1e22582030c824d4ca548f87272604e4ab94e099c12590aa84c8791c85541e4f38e30a9e71f94a0a547baae251ecc2954ef87961b4c40698ee9edf06049b7496b8406112c11048e191c211642258f8e91c33d642298f6e82830d2c0a045ff91c259644b585ff0ae5539600d80210235) (ReplayFast.packedGroup 6 0x49c0a4815d23ae48ec02c889f0a0917c618d831524661254185914683430c2c3b1831b062a66b4cd581cb246606849279237092a17c493d97c911ce23c49f7899510b20e1c91a81712fa60eac1f982e7059a484c91696b50f9248ea42cd7c911ce4fbc18a831f22f6013481a876324f20c2c222843b07ee20e444c9235082a216448e489982e2611a2f8c399228d0686185876324f20c6c18a831f22f666b4cd581cb246640d413599a5009a12541cb8445087606840b99485107217c444c59ada4660afc3e2923cb3570c5418f917b063648cc378804d00620c2ccd5827480570afc158923d005648dacd5c8ef113a66ac0418127009a03fcb3f855323ae04c491d59ab80b2475c8a9c0bd22a549d693a9220b34b4874bc4c315246d217618597910e125a9cbc4999705b22172bc4d99505b245fa93dd241062a49ea93cd033062a414a93ad275062a48e2927d7892415484e91e831524f1223644687f70616484c18a830b01fe1efc8c4521381fe45ea446c7f7111a66ac18999a4911b484c3fb830b249e66b44469786b35b447c18b9112a24b011489259ab8fee486418b99aab353011cb4d52138fee484ccd48317062666ae3df9226b353484c3fb9219334b0c7c3df923eb34304d46135529892a0d8a909d213249f1efc3fb5213911a1fdc92799a900ea0c2cc3199ab0e16668442e82d9092a0fd4a94865524260c5c9059241247a48e42f0854109e63e6a909d27b24ea669490985e11f3603745f659ab851e2172cd4c3a3334f21543fc524f8fee0c2c92783a310aa126c22259a5a4f213cc93a524f8fee493ccd0c30b3342013c9db83a10e0a0a2416c9264b343013c185831707420a24ccfc2d9246d493e3fb830b1e961a343df849b088a22361ca885da4ca0c5c91b47f7b3421d4c906888d008a1fdc1879113026621748bac395246d21765d280e117f51fdecd08753241a667c382830b10ba1fdc8c54d5990b663743c5485db3421d4c906888d008a43cc02991830616667c38293b722ea17848c2885d17da04e46ac485d8fb65dbc42e8445093245fa906d20d22f60c348bb520d86320c3c90c488d8616667cc6399a1072a22348bf5185872a45fa6acc7bd23092236ccf830b318e0e543a9830f246d1d4ecd0999f061648cc8be8313243635643a9805333491d4e185831324361c1442e878b334e1d4c927874724a2491c189921b06161c149db920d10ba00d405a99a53346011488a86f30e0a4edc906978108860ab41fb82ff120a22344a597eb111248bc27982cb2495669e1d198dc9ab345f4189921b0e0a0c2c6ac87f790b61fdc36bc6d70f1535661858705276e48346ac99a5b18e668e1ca92449ab34944bb78053248e17845f680d901ba35623fbc3a30fed668618580feb33f0c2cccb80ff332966761d19710a7d3178401e81710f9e4fa2ccbd997063a0c5c9195997a47e0c3c9265995a2fa4624188917ab31f0d2c242598d900e64b2cc5c24b0225660e79b8028b2ff0604a0f5979839e5974b0c5975928652dacb5d3a30bf565861229440b2bf0664ca856f783625bda432c45310c965760fe80d9257a1aa2306c9fb11ba20c4306942cad8b01ac08f407980f25b12bb7c0532edd656e4a786812c51655e12c8255037657f2ca9c45327f9652626a85950ae55a562cb9694b28f1214ca1c34b1bb556363f288032b1920d641a9612af0703641a49782b2630604aa041d184a60742c95c4532a713bfe77f88c8b24b1f94aea55d7a96a11ac41f86312bae08dac91c8d511b225844fa884f10a2197ccad591d980e198cb8b5905ac32074ac7fc6630425083e0c0820e8fa3165426a87d1039d57ce06d99609cb7396caf958ef8d1a1a0ac74c1f7307153aea7593f8b18b08240dd823d046962f60dd823d2fc962e6cc993f8aba719143f295d282870d1c0a158b5813207babc1d7830d51626e41585d30fca26344f99460ad1f07dc06d85912d1d625e04e81eeb10f06b4c435885a926650a45ac8b5128155a6347878884d309a413283caa5071ba4ab444e9b10a4a0c15c84e8b10b09ac15f84e8b1071a2c25c855ca7fb20949fe8956a83b0604040941c91a323443535451a8a22322c16c17932a1602600d8021023d5a4e1348267084955560df83d303e207b4a95c065301154960c38bb8a9db032408f4ee59dca36142248d86a0b71a7c82d4e3f9c7e486aa6fc31f0de260b2944c317251138fe919831322f9318e37a8c6299db654c74648e59d46362422a8e92849b38fc4658ced18ca092c120824d17aa35e467d8e3503ee53b443e8e4111ca21dc72194df32ba04acb7189fa91cb07dc47254ed9c6a35e44658453089e112c7218e311c665a4c71748e58442239450188772b96390aa3dc45303ee2094a1e8613291d33b671f88771c8638bc465947b1af2091c71a8ced1c62522c43e8e4099db51ec6bc88cb048e38d467d94e11c660824401824517aa1abc35686b103962ad4558842f08ce3904a7d88251c7a549467683d9297a0a7c14e93810fe651fca399683033612fc71c80ff1c6e029c87dc0db00fa166c87d4ced9bb233b403d8487127624f4a1794931cb6503aa3dc8771c8650e4aaa48cb91965c4c44088770c3e192c43e8e351c8638f47208187100635e4283952b3169232ea3d8c6510ee232c721547b8ca621f4b8998850d66))) (q (ReplayFast.packedGroup 6 0x1f9c3ef95e68cbb197430a51798c8e52b28bac62d0b01449606d95d2a223036c8b35055aeda5c4281ac6a304993b0611681209ca74f84b224dfba6da54fa69fd05511b907ce0f9842493a30e8cbc849b188ae38ca4a6c6d310260e141e749498086587a48ec1b111fb4dc4a3494c0915b0924b2a488d8f321d8242ec09d04a9216696282bd257d1e5e1de98168347010c0d145538c8606c472944fd8d1613f225ac2a5302a0a8c36a800d26f90e06369874485ff5e44bb7828885bb0b742c9956285bb39ac2c78e64845f102c1c38380818b08bc06282db89c20482015c04d1239002e005802b3349068637e963480a702e42b488fd05fd002e015800b24be00ac0298311248a0c2c18b82db24c206848bf42db86164e8c16e926306164e8c38591251a7e0ab488b88ad2d6906860ae85528057002c0298317062200ac18581a105b6460c9b193a285b70e54b5393df0e164d920d0c1a1243645dc91084b505b6488c2a9c55301fd0b6e25a82db111a443a16dc6e509ea0b6c8ea879710b2485c42e82a98e220aa2456c9af113f4f5c4da4859859a26c23cbc2ad13610b6e05c805902620b6a25ac12702ae05240ae910f23aa488c05c805905b71ecc9148569268e12d408541a183420b6a3a9c7190ad2042c3cb84b5926e22b20d0c395096a491cc59917c8017014c18b831100560c2c00581a105b60e5425a917d2466492a25ac39505b2618c9ef918685b7486c3e292248343669400581a124c503f62f086ef01f906860298317062245fc185867305ba491207ec17113a21dac4a6400b80a60c5c188802b0616002c27984ef034203f41ca82db27be0a2402290f285b70b6416f911481fb486c8bb910f092a03f442c428b8c9e51ca0d0c02b00a6068400584ef24460c443e4921a8343002c27984e700a60c5c188830b222e49148bf82db008a068207ec15702ba446a005c053062e0c4401587530016486c8be99a327bd002e3a9805301fa0c5c185800b230a0a2498d828b001a43cc36382a7096a45e2005c6ef0946097c9ef83a1071a0e5444f8157029205748ed80b9222e4984907925300660164005489f86162522005c50502e2002a3b6c2b9246103f63a98053062e00ac1859177113e485c3b6872f01fa0a9c3938dfa81fb12bc006801700ca03f40ae92230a4214ec7604dfba22226c48ea9229206a14ec6fd50358dde40d425951118066443c0ab80fea06b251c4d193470ad237ee3e492228edb14d4029802b06161d4c18b91771362475405c86ef0e9a37ec0ab910f00664a0c4a38917276a26f43b68847243a125422083f705fd37ee1858753129126c60a4894989360d8a44fc02b113e443c25ac2b90969227e0158053062e45dc3a9830b02ae54a490e475380a600ac3a98033113e252488782e53349252644f82d905b6445a44fc3112436445416f92448ea7014c188802b0ea61c5c6fd87530e2e34fc01587530e2e227a42ec7b324511d4e029831100561d4c42e8dfb0ea6217469f802b0ea6217444fd217059a6692444c9172ee51d4e15688890dde014c18b802b06164e5481a89b11366252444e84b30a6a1d4c44f8059010a049c88882c501fe45da888c0ff22f11d4e1568053062200ac90d922f0ea60b2409397ff222940d615686ef0e7137ee90d922f058e491269fc2d9058a48c244fc89f22220b14887489f859e0b6c90b48898dde5eea42ec2ad096a014c18b831100560c2c42e888905b645dc8ea804102ae59fa444c30b243645f48ec804520692176185910f222a43cc880804b22a512d638b84f30dde0aa6bdd89b480a748dc02992390dde227c01592190ec60c2c1ca885d05520b7c16c82e12226665c91e91d7332a12d490942a9a4820e5437784e705124f7c145800d009e01148bd86c70dfe482c8898541247a178401e894727de490444482b9245a0aa41d583bb304648d2444cdf728fa37ea25ac9b12416012c25a403d807a2222029d23700564864029830b0e160e54148489f8056486469f999f113d12d64a484b4913f34fc01592190616227c91e917530c5227e01592190616227c631c04f07420a2244fcc63222600ac90c830b274648e4279920b247645ec2a0889f22ea5e4492085e11e123c1c345976ea477012c44f4d3f805648643b1830b332e6654025889f061600ac90c8763332e6654025999d24821bb463191131a7e4edc1d086ff0e1648f491c923b096b00cc27984b52506177c29a81a5003e4eb269fc30b005648643b19997332a012c63191132416475c91c93bb1a7e155c8ba8f3ea3af0c2c01592190ec6665ccca804b333a490437691d72477245c4d99213246d48ce37f96a6a4270ab416382e1245a48f438b84f30e71475e017830b005648643b19997332a012ccce92410dda2224279923d05c248da631c02b2432318c16f9236a06b0514b3f4c638616011444fd175051106860ab81a080570c2c18d8315063e48cc8bd802b2226055cbc4888d892a216617283628be3005c07c41a1815203e2015c26b334a1d8c13581a124ea0c54378831b0be20e641cb838724f6493c01592352f9217843e788ed11de273c48b87eb0ed64dea2f8c31b062a48cc3e2876304d6068493a8031062a0c7c8bd831b24661bc490982bf09e617c493d8859113e14d4446489f89e60afc01886f10966245c4778c6290b3) (q (ReplayFast.packedGroup 6 0x2a6c5968a4d089243748408aab145a0d2c23e893b280e54fc1098b6d01a203642de85610f0e2b027c3c7e52a392a6e7c3887715353e1e43b904095732ab425481cb15362ae47c388772a922cb27c3c87716ed2ae60fe88fd28c606c4597887d16592ab632a86510c9a28d43238b2d149a24745bb4a35802a009c011801d146a28cc9248088946b27544cc89a1280e250ca5b8a4126e22ca225dcaad26a612ec3268a3d146a46944ea4a358d4600540138023003a28cc53193a1207227cc53e8871142a29e225dc6a309ce28d45198ab9102249ec1298a571f0e12ec5044ab98c8212a42558a7d2ad249742e59424946b12a40fe89d5132e26644cd90392726501c4d2821102f228d455c93ff150a49ec3ff8811267a5bfc5be4a3594aa1a7c40880f324f606a4a168a34a6a7191c54d8877153620440fe8a4d26a619345bb94632b354d4e93d93ff1521278625480150956007432889e10b8e566254dc4a9002a12ac00e93530ca227842e38a9b2b314d4ea708b869537172c25484ab0ca221f428c94e700ea5384a4f935316fa2a6c342979e8c8f29dc43b8646955b1764255865521ba420482d8aad2082191c53b504183fa538486e9081155a1a545c3887d214a4c6c5c48ed120822df2556d03914622ab4af9c34b1cbd55a6504969514f955269ca94b702f224f4b5f85faa76f08f40dd94da957312a425593710302527c46996fd00ea585a55ac3cd0a0d281e49d94b68f13176425581fd13aa40e4a5389991342501c4a19371042652dc3c48a071462552450f478981a227544d08943296e1764255859732ba036c55c9569156a1e24768954914911e2625484ad276e1e22ab4c5d909562e2452995498caa416a9dbc68f15f52ae625484ad165e2c94ab48ab8a53b11249db4b67a8da23644fa9460954b06ecc8845e595ba2b9c5528b670bca297a820c5253135191e53e864710fa29e2323d85113f650bc2548015004e008c00e986727f264ec53145e5a08221dc2f283f710fa12a494e96070881179682088770b9a552432385e529c24ffc9cb82451535552643b887d0a4a4f840fe869529ce4c6caa48b7d31362e22aa4c5250d2a61444fd8a7115dd539e2548a5514a61134401923b284664ec52545e5a9c22df425885e4a08321dc852904129c22dc2820d0a5142e07f4254953f119e2354a24896130a257cc820840102f2539c52a887d2635539e03e956aa53b538476850a589520054256802329cd2d9e5528add29c221dc5b34aa595c62b745738af30c7e429452f81fd154a2bfc31f98c9132e2594be581052a921e3494e94c32f7e18fcb73529d950a18fc7934aa5b192265ca248831089a218c3038c28946f2a9451b50a595ca2b9c579929d0b26429452f52d7acda1dc2852c1fd0c7e1a944cc94070426285c06890a501b22ad457d8787294e4b5c3458aeea53b164cb078ae50db21b7436a86cd253a3feab07c82b2f3a2664a03942f109e1d8c52f84a92de203445098ae4ac0f171407b806eac0b22d424255e78d164b32ad5c1fd2a7d567e2ec84ab0c9e416aacdc871170556660528518a9f709142e6887d272e2d64a7d8b52aac7060456f55298b9a09149cb551f8d46094aa61c46d29855476426942f2a39539e34385c10aba539c2af49e1895212ac32885c713c1539e3c380f8954b01f403d8aa4a983047c11d54b983fa566495ec0d9257952b6acc91a59332501ca36818115dd464e8d2929b251a0c3c8c954698046007411f81bb023e08e2a08c20303fa295a888c10722214b0696090a49fbb049c34a85350a4a54fc06d80fb119e3f744c553e1906220ac5c453b78406566a9d0d47111ae4dc499b8a76a72b1924a5b951f2e094df641c8f90a6cb094c0c353638a0e1f94b0289d89f231a841048f90a68f1904c92531b8d0a4b32941c7db23b7193c8ed42e385c65d0293dc6a1038e03ca93cc09702dd49d63a486f10ede4e84bd851a5a34a0c6418992d2a34b46cc18691a4a34746448d18315237d4986109813d03ea589a92fc31f2531494e20c8682a49f0ccc4e84c3181c2036461847738f021dca3a9c7490ea5492e37384f30079491e1169908a48b069400696aca48346c48c8830d234548f61f29238a477572c3f29606a4730664a7352379062255ca2589d4a46b111caf5522fa042320a300c6a70c025722916cae30b262b9a558d23515621194230922e95632ac491a8dd910f2090c55a957918ca06c49168e431362528430f862f19f6093432188c92dba266c71e949303aa01d40408e370b96583a916c243049a31947218643101252e491652359c5e0d840dd82431bb20f94a6d824d15622ad471b94c7100e1cdcbb585931c7548ce17596d905e948b6720887f245948be721824d1c665544500947111923192916c24d19f6390428d8e431c6a48b44ea959f18c948b671781bb013a38d4c3583e702f207c431a86a7132e2664a2494072a465112914d98d12794896242951f112120d622784531cb11fb63f68834a30f53dc104877b107e461a911c00f052148861fa97b907a548760d8880730aa56acaf65219901a0dfc1e752138ec658aa907cdfb2c61482e06d963126da085a8edc1990bf53d760d68f5ca3af1a9c301942ca3ab0654b285187abee50442125185aaea11024aec95d0a8d460e3ed995ea2f718ec3f296ca8fbf) (ReplayFast.packedGroup 6 0x2cf459f8a490d66162c2e685c714422cec2ff95d29493516451bc44730c90dae1b58a33841e28cc56c43a7a8e60e9c2fb4a35833a17f2519c427159128b62548015004e0674c8985fa941f0604aea436b950a12f4351836b141e220c346937c941f283c7c8882326fa2beca798aee941f283c3518691145710bc5644a0f86d61a8c25685d92fe2220a2efc5df140b2df45c48a7d32fe29522efc6d90dba1b543668ffb15ba522c5684571b2ae5cea1b5c64109521a9c4cb899b12ca2694a49836b0ae228142ef8a65142255c4519928314c1281632086a7132e25942b8836b133626944388015004e008c00e8a7914ca3554531457190e220fc7c886a30d42071c40880f30bbe283c348436b907e3e4432086a7132e259443886a30d420dac0e394f72c52204450781050f1a03cc348864d0ae10dae1b588711456281451e8aef2bce2b92502c83f1f221904353899712ca1a8c43885350d22177c5158a05107e3e4435185350d221904353899b134a12a4ab887db0bf605e49058a3d30b6285a502c46b0412008c00e8a05148128ae1b586410d4e266ca4989a5132e25942548aef0bbe2b44508d59527b65c122efc83f1f221a2c23582090c3a187c326948304761e34082857086d720fc7c886410d4e266ca49899926e621c435185df0d22283c1b5963d29c62cba507c46b0952008c00e94f7230e581c08f436b8c821a9c4cd89a510e22824529836b14812826235820900460074502c1bb30b653022b9c7e510a115c65738b630ae215cc26a8b6093d7200c4f593f893b71f944018875956a4fe23c4ca3714211a2634d84ad0bb21a24869477d83ee0882323cf9f2e0917fe53380db1679179651e908115c513fe04f9378897b083c56c44bb904a3baa10fc1ad020e165c2ff821e894305e43ed8b6688cb1f945bb4307895212b4a03942f0426484c427420f8f122bcc23284bb15ce297c107887f060e294c0fe86410952529cab789d514961f6c4cc94070942084452481792eb90c1e464899906c213fc25e830689ff501c0fe84a9095a171410980d11426157c3b1868b285e501c0fe821103025c7c5bd43079332501ca1783f70db2008c5b78b0f10565bc442780d1093210cc18394f1157912f64cc940703fa084c4cc84a90c82128458c80e108663902250d42f280e07f441596f11852213c2a0849d2091083e50b8a5f08ca12ec57384a10c8e083c52a8a4b294e12f2107c6410b2e1a944cc9373280e12a425694b9041e21fc2f294e325425bc455f8b6b01a24e22107c6410d4a2664a0381fd09fe1a3c43a8b7116fa036c10744ffa9721904352899926e613fc2f294e308662afa323c6410b2e1a944cc9407095221fc2f2956f254251b43ed81790bfa1a2c43c8b708bcb21e45c444bd90ea294a250c465147a2b9c4018a5f0c82165c3528997289220c443087910f1e12f457d94ad32ba19043528999285e501c25484a12ade4a84a3687e30fba1f6c42781790ee217f44db868b140a264a27fd7b50bc912f643f84ba88cb297c25e84bb10f2119457f954f1509119625d8465097a092484086d90dba1b5436684ff08c6516443f92cd245a2b8c5778ffb2f3a1f94c5844ff897621e427f880710062cca27fcae708ca420425d84bd10f22b8c2c9864115fe2b4441884572dc112f63c48af288cb1e245798465097612f443c84ff10fe2a3454995e7294e2a3a27fc9ed15fd12f625e848d097512f6a3484ba88cb1e2457384bd0caa119410186470c8227b427f98c91462265c86b8aa48c8f29dcb478a2c88cb12f432a878909762b9c3238a09141e28b40fe86a1047e29343208465145e19bc41592cd1852174c5f646478c8e12f432a8015004614d407d878909761b74366877d14ee2a4406d86a108ca19bc52692cd0fea2e0c5bb87e523151df632384bd0caa00540118ae70a4a12ec34a8027003a1904c648999280e56ac52b86a113b6119433781f514e2298c51a92cc88cb1df4232979293b720c44158a7d10ea29e2323cae70f1212ec11f941114ae2a443208dfb319112f629a878909762b9c011801d0b9e191c11f9411023a12f452b8a0f15162a442c88645254112f600a80230a6a03ec2928a2b0b22041c25e916d132e036c53689db14ed28ae51689ed10f228c2323c5350f12173c57384a90046007452d86470432047454d8a2d1456163ca55464794b61e2425d8ae70c76174c43f887927c2191c5048a2d03fa30a2323d3e10bbe14d4348863b0ba614941fb86950bb2164432386a1250a07d43328c2911b256ac53b4a5b8a6a1e242e784bb15ce00540118a5b0c9e2aac43f8879259a4f84333866f0efa504452b8fdd141d2aae5738023003a086408e8a9b145a19042c789ed0d4a28c44cb959f154b4e4cb218a1e95371644b404a5b802a008c29a80fb16ee29d45f6858f2a9528d63c48ae70952193c34685f702f2293450785911469293625d86a1037621d4c88846328d128d6a088a571522036cb754789910212ea3bed45b1549191e52b8a0f1516449454945e58efa2c4225dc5e515ba2b9c25d8aad0c8e29340fe89d513322684a038943042252dc0bc8a5b146a2ca4840878894b712a42fb85fb0d1a1f6cab78b2e949b190400a8027004600740448449149a49245194a4da1ba420452d8a090b2e49dccc746478c8e12ec25481fd1572)))) (q (q (ReplayFast.packedGroup 6 0x1b543668abf1ff6069c5728599155a179255fcab715e629b457f8015095a12ac2c0878d157b190455f4a6594da2bfc00a84ab095a16043c68ab715e6285c3208abd0b3a2b945328afb157f1a9ca259602957b2adc5798a6d15fe005425584ad0b021e3455cc6a910fe265c57d94492c052ade43e801510ee2bfc40184ab095a16d42c0878d0d9a2bec412960313f627f49b9942f134a2adc57787e510961d8c533863b10322b943978ab52d6e2b8a55bc01510ee2bfc25584ad0b6a16043c68afb2c0627f4a4989a5095244bc200931b0fb605e4c828a3c956b1f94cbe4aad8c8606b4aec8a5e8af302f40a585792d89239677288e48c1700dca6f456b8c1615aa555c59d25412a96320925c941f18dc5074a9b8c925c12549c0c7248d2a4610c951e951f1bcc9f4488d907a223231ec63d32612a363258cb48a0b1bbc2824a8b82be5aca52ac3192ca5145618b8a5487730c4428a422f877208ba53cc145321514be297985c807b1bcc01e4a77871a560253ac2d53081061e42381868afb19dc2be433f867e3f32538c0cd32c529b684a801494d742ac00a4a67a50e0052532cb690029298e9ee86d113a50a8613482a081af128c06b4a518d16294232dc8030cb5298631d94f894b71a2c79f4a57b2066402281c1990a0529563a6939894a702849af4a4d88a6609a525c3a1009e0672524c2ed03c60bba4f8d6d12c8525862ce97948a8f151c330865f319654fa2a3c0db0a8e58944b0866313e2213a523c0db280e50bca9f82170cc6290e0bc940e948307dc6624a33837644c4abc4a2f808259fa514cc91030234ba510c8412995287e4e8996a943b0cb407f439b809e0e6c1444a09891a11c2502c9e12e364ad24f0c0370a7e04b407248bb86360c748bb48218d162082456c8ad22664afc16092c4915b22b415a82b7229522b68a082b925e1216642c88ad2c95216642c9280915b0abc15992f090931a843418625046912f6b1d84bc8f131bc4bd845ff8caa026c0f544bd846e081c180439d838e641a1c2c6dd0709083e6e287e51b85047660486870b764032079d4b50c62520a069c461022a5cea044c8491332501c4cb892b03fa51b4b78953f006a034c06c80890e9a101c0c48171073a22e2044c771136e26ec9da88bb05f606242034027834a00a40de93ae802b1b3436a86dd0db2083c7fd8027023a06dc5688ae7004e083c52f81f7146600544ea8997272603cc4cc94070d4612f410c8023003a04940448add31d22bfa044c1f704321764255905b32e21dec04487b3030e09540f2952f042504765738027041e297c0fb8a33002a27544cb939301e62664a0386a3097a08642ec84ab2f425a74082811d04aa2b74c74821301a217fc57f905b32e21dec0f286df8f6605a2344c3451cbd17fe56e940315a10e7e1f39896823b044c0c38a2881e70864a8f8113030e291cc698a28802b083c36c86dd0daa1b347fd801514662b7200ac027041e297c519801501e6047443b947b140904760138a5f041e28cc00a80f303ee12a4200912f02f21f6c108941b11a62694a49990510ee2952079c21926ca2d5a00ac027041e297c51984bd095200545ab8b8328062cb40798b8728361f6c1cf91db162d00565738027041e297c51984bd04321b7401186cd003a4c6c3fa998b023a00545ac8b5314521f9408391e10d6248142c890a516990056cc5931b002a2fb451787e528062874a0d8a1f2a2628c200ad98b2636194c00a94032d1e17fc5b58b250fca435ca0d8ed08bff662c8524015a14a041c00a802301f617fc5b7859101b61ac48b645ff802a008c07d8a2f22222dba2efc3df037e193c4564465904a649a1cfc46517050dae25487db0fca29848ed8a74848f1f9440d422b8692654a107c87d097a009c2178af30c8210c49608a61161e2adc0fb86a726da301a079d513162d0226a898b08804f083c013836b168221f4013820f01e6299c5218b43011265fc59f4089841e009c58284a9041e0dac0138b4108020e94897402794122a14011801d004e510451094f6804f022454280f3004e21dc4408a4714d661e4a7d402795ce2a1407982090bfe187c107802701125c4c011801d13c208ac08f97308457005400e80a7004603ec5238b4d14d628a4a138b4a81132b9c1078a8501e617fc30f802710ee0824344847b011217349cb85de81131b542548015003a27840538089080244bc3429397145a0e9c1cf87c90f86591cc4f8789222d022623d85de804f06a41048689048a08ac1238027107e1ab47c84027804e294c5208a5519361144cc44027895229240138a051666100489788070dbd009e32484a9002a009c011801d14960224cbf89eb32762ca2525c80308a2614cc9689fc9493005400e8a2f165e2e2422889e1014e3f245b24247848e082434484a9148e2d645918a6b100e53145a984010dbe44ba2ffca85004600742ff846b296a57f4510c245023d17fe54282090d1203cc35099110c6a194432585ff144252849a08b5916a62d7c223958c944309141238a29148e2d645918b53169629ac03e81b12b4917fe54286a13222192c079847b150a082434485de81e72a1435081bb01e617fc50486532abe6442504c36b15e517fe5428a0901e72a141b5820f168221dc10781bb0d42194c079824115ce1b7436a8b47102a21f4b898b432636) (q (ReplayFast.packedGroup 6 0x1be4b51486b8bae00fc01b909709a23f82434c7390ea71f2427a90988dbb139c27984f5212e3d1c84c453180b204bc04245158ee60d02270c6770c421ac4c8685ce89b30124b8144cd90b61452249c5db279112460aa90328537175c2ee8043053511de018803b1f864064154c2a92065107602085d90bba02f46b242a98bae177414dc1db033d088e30b98d0836b04c40da4221825a1b720dac53b0ea50696a7890a3061e4b6a08dd4f125e503ee07d8319063a0c3c94940fb81f6465c18691aa81f70c4418d918c81930c6418e9070818b08b40a8984d092262543e2824f04aa194c35686b1128a0aa423a8477037e0eac062830b06c6454c3df87b310fa0f84ac780fb034a1fe41b983a503de642416780c922ea0f4207dc30b02a2095412798f103321112062c22d09220aa40a8824f309a095423a83f702361f1435889450d5a194cc4a8343088e1efc3d9887d036a1f6c07d958f2b7e63c40ee8199018a21a43ff87d3314a076cc4a98f102f204141108efb147a088c981854126110886241893912764e4ca249407044234b4a91877d10c6375a110c93b285e501c49c94492726572442686632a46088467140c58822031207dd895017a138429480fa836b12440a8822d04aa1ecc3df82a9049e613423a83f702361f1435889450d5a6544897950103b607740da80bd2ef214a427041b5ab1e11d41fb8477312a13349dd86e3036a47048dd90f9232246f43888031057e13d4b9f8272836b06d414d92a3224e4a9411184f51e0d06d68a89313261a06d427a99a085370a6c8a7914d2292452c29f87491e0e1cdcbc7429b8536088c09a8bfa85374c2498593070e220afc14d97a924ea4b0c47387dd078a4fbc1b6c36d25f50efebd884f52e7d088e29f98d5262a453498792a709ea5eaa0dad1c3262e14fc986411b845a1244154847708ea0544c2687c5049e095435889450d5a194c00e98950686111c08284d910fa1efc3d981a5077a0efc1ed81e310d213843cf80c5004202f406388232702499c37184cb083a1a8c1a181b5090a24e449e9393289226944ab811b321e3c8208dc11b1036586439b82231b9506d678189791aa206d47ca441d9da2255c5018943090a3bea0d2c7b3037e21ac0d288690f3e03149ee841d07a106963d981bf1456625431684930b0214c4c8481ef14ca0692435c7b30f7e06fc4a2989506ae454c435862d092616042989909088a2994cb6486b803a625443498710f3e499c06293810996107438682c507a11366116849102a2095443e822d02a26254c2687c50922093c12a86b1128a599c3ed82a908ee194c1a18447020a21ac29a87f907b625c450b88e309b23e52471c8e31ba2534c6e74a17836a25e41a1863b1006659a4bcc53509b3136454241b5868625e47c18dc7184a07dc06d859b036925e61a18a1712f265f250bc8e31b9525e64c18943090925c64b88bb11aae359c2cd84b1260525c668c8a17314625e44b84a178a6a293c670997b30fe25e24b8d97d1a2521ae1168151312a61343e28491049e095435889452cce1ab43298447020a25c2154c49102a208b412a86b10d5a093c329984d10d621a4154497186861efc43b93571da225c450b83571c8261947384a179c4a6194711497192e23e6c7c28645142d25c64b898651f3a18ec50bc737271d25c626c8dbe928b19543d98a6c90d31a7433b913c818b1604062857a8553054443680c50551145638095c685536134434857b10da054411686b10b0219dc50b411b823625c428a9323264e4b3c15491648a2b14548ac92df259202d418b894492e3467c8e591cf21fe0aa627a82a88a2b150428a913f25ca04d44b8411ba63a4bbc8e985152655008e29f90e0803b0074011811a89b33af4ae589fb14024dcca068221044607dc3018d471a962ad43f28d450bc61364afc4a859b8e371410794d294db59e4a1985313211238e0fb88e294cb0e8421682f106c515ee34e86210af61a0a52fc9a52926556a51ed1bb237e14ec8dc4a2b8032007c08d4a17942e14c408d4a1780d201b4357869d10d618ca4b9c7492f1d25163a797eb278e0bea36ec05d0db91d4e28284f1129625cc21e46dd81621d4a36cd2410db24a64187928a8db30c6418992d0834f483471f4141956e1b740a08883095600542568ab715e61b7457d81a70b16050457f8aad0f1a162408286410d4a268445b85b9142e16cc57185ad15ca1b6452f8aab2eaa2b6403e9833147905060a0887915b905062558015095a1e842c48105034e16cc57185ad15ca2adc57986410b161a944d088b70b72285c0a08a9d128a5d5452f4945802a069c2d98ae30dba2bec2d68ae5156e2bcc320858b0d4a26649b98ab515de16e450b86d900ea01f451e81bb128a2b2236ec6dd10e22bfa36ec1a7156e2bcc43f8add0b1628aa36cc015034e16e425684ab0bcb008c00e811b3219069e55c8a6515ba29b457f84ad002a12ac2c18ab715e61b6436e86d50d9a2afc7fd81a715ca16742cc8a170bca0454caa8a84957329b457f8ab715e6299456e86d90dba1b543668ab91ff628ae32086a5132e5124c288a2b15b12ae65368aff156e2bcc00a84ab095a16043c68aac94cb29b457f8015095612b42c0878d156e2bcc5328ab8955b1904663960294cb005425684ab0b06299408a8a85020a2adc57986d90dba) (ReplayFast.packedGroup 6 0x13c4613400184da3f0c00082b120ee1c8c132812f211e1eec3d7871e80030b3413a90991f860a647fb813100b2188433b8583025e423c849826d05ce0004018825b179a2f444778593325d0b36041812f06b2423a14cc12f211e0ec47e1826d025e423c1689077056200c412d88f1137e23bc48b82752132020c18586790cee176c2ec85d70c421eec3d7909d213e16043b086f10a0a6044c04873b212e14d4a51427584da04bc3e3908e84db04bc8478fc321361d4c84d8fc300620afc12d88f1132a1bac136909905325f5c84f426d84ea3f0c01882bf04b623c44ca86eb025e423c0419093026a04c47f08ff706724274b5a826c853304bc3da908e84eb424c7e18031025e423c37582bf04b623bc44e88f1132a09d43e4909884eb13d4042805900b63fdc136d077059a4f743878738825f3f0c018808306160aec12d88e9122204bcbea9098825f3f0c1a1827504da426c3d68fc3068609d413682d5025e0a647fb42759f860aec1a1808304d60ebc1a082750f72426a1d7cfc3057600c412d88ef113a14c47fb83af21361eb414cd09b1f8600c415d825b11ce4f5c849909f193e0a621d7c2bb0062096c477889d0a623fdc478899511ce4f5c37597d7213e15e44da907684eb020c185826b1fc20d043d497ab213d09b6041826b092a09d41a0400184da00047e14149af72427a000d08f0292000216ac0310576096c474891101060c2c1a8400180620aec12d88f1132a23bc4ba889d0d463ec433b85d10bae19a484c800121360b5427384f1212e1bf42ac84c9009a1edc2b142d5a12604e401882bb04b623bc44e8531010a3fdc02d8299a0ee0b543e6400182720aec01886eb09ea14c439c85a5010a00042d387110e2a1c4c3248525035e18544b4857484db09b47e142758bae139c27990970aa265ba136c0310f7e427437887c521360afc13a425b81060c2c137422f8e3a238a0a4c6b12065020e041822f02923f0c15f87c521350526136822f055a052414c86f50106424c12d86690c2e1efc3e2887d0f92426c35984770566078c2599077008e033a136c22f029209b481a422f89a20ebc14c808321261efc84e822f088a11044738397070e0fdc9f79019113242420aec6690c2e05740ad86b289a321f40a444958bae1b7213ac47704ea23c44ca8868829312540a48fc300620a6437a808304ea23c44ca87c5213611dc4344149892a05241d7808321260b946ec84d11fe63f82268c31f10ae427224ac4950f8a020a24ac14910ae427414c90930cee175c334909b05660afc83b8fc30346406424a8041008e3f8484b8565063e13362f085411ce1125684980650d82020a067c5d90bba099403280290cf619dc7f280a5029e033a0d1c5d70bba0e5c0ef81a282930ebc04187c52136052424a84cd2132134444146c1951640ca268d09d01061ecc84f874908ee0a6437a86790c46217c43784d1045e239c47889a3132a1e4c2c9873889a3424c15682b3057e41dc7e183bd300913363e480828967425c251909d213619dc2eb86210cd2185c84c85170aba13bc29d8f9d1cca12cc7cd8765122e1fa224ac7bf0105052604187bf029111de38887b3213d08be84997c9256a40647f0839709b1052684e8299092a424c04183af0f8a426c37a825b0cf219dc2ed85d70c42188c33488830f661f2442f909f10de42642c087490e2208bc84887cf08ee264c4c788e7138605247f08563063e14fc73944778fca2dd20a4d099075e0a6437a80830f2615a47fb81492e860d8c00682ad08ee09d224ad09d01061f1484d8b8121260a6478e83872122125442f87cf0dea020c12d87b3213e1d24388898f13861e5224ac3af11050ec60a89032875f020c849849f20650a6e1cc84cc853342848498083073212548a34271913e41da0e6c1e32065020e84985d7010642841cc99a68107423c041831906363f8484e81cd055a0af415782bb213641dcc018fc2839b424c0e684972065073643586f5212609d447388ed27de273c0e68847088a0e1c1cb9091076240620e6c5d709a2425c0e68387072e424480c87cf0bc21faa0e6c5d709a2425c26c90190bc2215c78c4083a11e0a6c6ec83af206a424c24c8e350dea09c447388ed27ae4fbc4e7808320321b0484d82e905aa3f0c83b805b039a393414c83ab05290a662eb8e4b0bb617741c18e4521220eb4a2941cd9bb2424c84d82d520ee0ba47e19035093238d47d8838707b20f9c84882990f9e05c444c81cd0fd60dbc47e844928a6341a360c6f5211e0a6c13888f1132a26fc47689cf075e390442b909d0bae221c3b78775213e1af436085350e721fac27384b1212e59bc7f0853f0f62426238dc3d90555020e13888f1132a26fc477889d1bb2390442b909d206a424c2eb8179072e13647258e4d1fc200dc041876f0eea1af4b3187388107424c84d82e905aa3f0c83b813300b6020c7a2933685370ebc72090930932175c15682bd055e0aec28d909b20ee3f0c28782d7212e0eec8488a8f20660a6c80c43af8dea424c2eb83af0e360e1c1cb82bd055e0aec8489019213641dc7e187cf007605c416b8277075656b238dc6f52126175c13888e727de0ebc38d838721211c6e84985d7075e0e5c80c884709320ec6ad38898875f1f94725429980b617442eb8c6b18ce18ec1d883af0e360a62471c5db0bb2))) (q (ReplayFast.packedGroup 6 0x5f4c13582cb04f2430c71a943b02c509ae2eb826b217a59349d18535067a4314376877084d71f3c48d84a30de6224c4d3870f26b1095e1ca830f016a097c1a180d1203a432401a817107461c9c86582571ffe04ac13582a7054a015c1d597d3123e4ef444989070d860bea135c27905922f5412dc7b102d1095e39382650bb61764bdc965f05020eac37097d30e8e4f9a0d1c149025e0fe41fb830f016a418c83383bd091211c453a906f10be058c436907282c71d3cbec8711121624dc3ca4149825e0fe41fb830f016a058c82e9063202a419c1cc8171091241d412b81a320e60524bec41a387f2419c1fb81a282932424455902d08de086411681491fe1095e18780b507565f4c9de88f9120e607cbec97a720e241cc35e87a5052e073615b906e82c704bc1fc83f706ca0e540b141a390da28220b1c30f016a188c31283d120f642e40b1981f2fb243143d390c882c702d4484890b115624dc81f848b02c611cc42f886d21921d3c38c879482c708641168fff029304ac02e8108825f0c3c05a814902c60e5480e83a3025e432a0b1d063202a0e6417c9075120a246c44c4149861e02d4135803702c605c40a4901c831b1c9c64593dc82c71adc1f882fc82930c3c05a9015073200dc81586f504ee0524473414f872a3f1a0a4d3b505f104be44c93bd120e0be207ec5db0bae1bec42a87f4819f034433484af0cee15942eb85e11ce215048624083a76a607a003c12b1fd90006000905f000e011433b85d70cd2033c84b80831fc203f4850909303460e5416f901931c2178484e85650a823c3a07ec5db0bae1c241d188550ff5020e041800120be001c9ef82df2125020e000808320bd033e000905f0e16033c19d80832d4d033e2eb800120be4ee4003850b2c9a19dc3348563067a55fc041c3952125001e000905f21260e5433b85d70cd2001c37f82a905c242849ef8e6d17b663f47f0833d212e159480c909d0a82178478740078002417c7e18007211e426c16080831fc2033c185833d213a1b9407e909709e655cc2a08917137a26cc35a873881fb000482f86770bae19a4076d64d26ea4ee2067d09b0106000482f9093072a3f0c31086172afe425c28e84f301da0a6cc7d90a1019e4062076d0971fc2001c84786770cd242742b2831d3061033e7e1800120be424c1ca957f212e13cc003908f0582175c2f0924b1c3e251c16382708107001c8478fc30582000482f9093072a012c19d849527be1364148999d2afe0b1c80c86e32142425c83b924b0e2e222201fc181194900ee0a698da800f000482f83330002417c00389d1000200fc82f40078002417c8508007007600fe16c90928077000482f839b2125001e000905f2126001c84d86ff051d001e80c800120be424c16c93a3212e17840038fc3005e175c31086170e5e13cc28e8e690076072c01f8fe100960cfc144909d071203f4848403f8bae39a433b866901a200fc7cd855f0f82159201fc0e11aa500ee3108617000e1cbc28e8fc3212e13cc33b85d70cd21684819815b02c63f8484c855f0a7a3e6a003d0930002417c00383952f0d001e000833320bd0006000829920310006819812f007600fc84d86eb0002424c0f1800705ca057c05584e7010641dc15987172e7e096a041c00102be424c0f182e50156127c01f867b0c42189430b80cf008e145c2e3980504ae0ef411d4007a12600040f1812f1fee001c850803b007e426c041826b211e03b415e804102aa096c47393d72f8a41dc1698fe2825f001c850803b007e426c0008083212609ac09781492066078c0a7908f057a096c478899501da010420e962104ca139c0c69076829f424c00081e304d6020c0978061007e185c17297ed015640ec08f4149a126000400390a100c200ec2eb80472cce139c360803f21361bac0009093211e0af412d88f104ea265483b97d705a60522097c14f028a03b614d8340800f000400380ed029a40ca076c00701060c2c01d803f21361bac13b88ef122e000409780ed212e00f4277909902c240ca076c001010619ec33b85d90bba011c13a907704ca019407695c2825f001c0978000800f020c185803b007e426c375827711ce4f5c0009093000e425c0e6907704ea0b941364275807e426c38b82b30002011c478899511ce4f5c041826b0bae5f447fb8275099e139c0c642758d9e1c0c20e834084db00fc84d8717056609b4be88ff684db0004023827521250736000804721260b4c03281cd0149063637582b30e2e1ce2003c083061600ec01f909b0dd609dc477891711da22f447393d70002424c2ed85d70bba17849bd803d17da139c0c682ad05a641dc38b97d11fee09b4b1080411fc2036c0c5800702e2567484883ab070e0e0a136d09300020b4c172803f04d62924819418d8a6a175c0c68bec807f0004041830b2126175c174850f212e00fc37b826d0532406415490a10bc22fb413b88ef122e22549bd803d0a6a139c0c6c0ab0152072c0c680db2e563f82154c39909250a660008043055109d60e698da84db000413685d70a1e425c819826b2126020c00081a320323f84093803f061605840af814d21320d047fb853d053602c485080e5274a4dea136c491000104be0af9032800319dc31086690c2e3f0c136827521320a647fb8131059a000437c86fd213a157484b85190a76) (q (ReplayFast.packedGroup 6 0x59349dc85090ac509ae13385db0bb21d5438286e084bb1c8c12e82c1072a430a12ec14f0d8e0ab402b8001008a0c9c146423180ae00041188395203908c615682670bb617642eb8037202a0c6415e82bb204a3ee43e687230a1e3fac81180b102561bdc13b88ef114a039414c822f8eaa54da02ec29100ba405411782ad055e0aec80b97e71f7108be148803700ba405418c822f1fd609ac137422f80ae08bc000405d80ae000402e822fabee10b4be141cd855e073202ec291006e015c00085d7045e0c2c147825d04620a5c7f881a320c202c4095805d065e05c4838829b056a0adc7df906f0a1e41ac251854111150a6e09580b1279a017412e93d70e4a1afcbe8429786160abc13788e711d24fbc4888295085a10cc1c383991ffa40440b897d307560eb49f59000852b04ac1a842318616418c7ff82af016204ac02e832f04de431447388e90c164f5c4548911052a0424a018230851f08bc1858291006e015c00083430bae0cbc216828f20c63ffc83d90c5016204ac393899f26aa23bc00b88a5054e039429a82570a82295c85e428f8eb60a3c82e8ff5211202c4095899f11de229444e80e513c214d42a0908521060a5c0078308852f175cad484cb210e139c28582bd0a623f02147c72726aa005c38d82a6845f0a4401b8057000208bc147838707320a5c846907920ba0c6437a829b04ed0a5e393939b138e005cccd428fa0f60a3c14b422f852200dc02b800106860a4c117906306320a3c154c27501fa0ea2117c26701a219dc2eb866905520abc15a82b720de3efc1cc822f0a1e41d406482d120e10aa63ad82670552034433b85db0bb2175c3348399058e0b3483a906f0e3a08bc37080c920e21bf4168c565099a41aa166c05d025602c418c826f11ce23bc24c93d71152229471a82950212500c44242c78f564022154c38707320aa47f88ffd20220c64137829b91ce4fbc14d42a984be1c5cbe888f511d24ec452a906120ea0a6e44c83f72f190a461ca80570002099c3ad829b0bb64074861829121720c9ca6883a32bee0a5c85390cb1ffe41ec0b883ad056e5f149d997d28523015c000832705210a6e2ed85d90e3a1bfc37042978c46189414b4299a04e15048114297938e0f3c148c40d2f190a3e209978c84eb0bb442c8dd884db10b471a426b82565f8a0d1c38d070e418a042c96d04ee1bd4876405780ae1ec4042405780ae02141c6838703461eac13590c2806f00dc01a901484d7095c86290630e9a0af4bc7425f8dd61b9c83a40238a7a008a12bd0c50a7e43020d1c7a70109015e042805720360c3c01a80b5034623bc45285d70c42185c12b87b1215e04dc07285350a7e42cc439996f0026011c117851e8107020c4734257816a0c3c12b9061006a42b437b827711de229412f80e5026e1ec4857425f8a7a150485987a9215d095e1ca90a6825f432c2f090bc810b04bc02b803504ae0e1c02b803504ae02141c890ca810b015c01a8257071a00d418780b521925f6448288eb010a418a12bc30f016a42d4bec890511d6068e8538149872a0e648308085216d04be02b830f016a406c814901d2fb20e241c58905202a40ac4759818810b1bd413b4057861e02d409783f707f2052401b8085203e068c1cc848920561bd413b88e727ae4ed445497d92052015c80b82af2f4e1af414b83ab04e9015e05a87970e4e0ef4169818d055611bc7dc8feb00ae0864099810883474074042c149006e0c3c05a825f02e20214bec8905121223ac48d826f04ee0ab415e82af0d721aec37a836f11260eac02b81a320f660ac86141a3873243b42ad908c810b05c40a48037025e0fe418780b504be02140d190c921b2422c24482af2f6e23cc473900f276a5e9c36190570e4a08b402d8fd703c6053412741a387f20fdc1b286230c4a09b412b90b9207e3ffc1e881a284af095c18797b711ce4ed49eb839904d6423486d905920225e9c244822d0d7a11bc1d5829684d700dc18780b52f6e23a448888e727de4ed40b8825f2fa60eac13597a70d861c9402d8275200241147e5849703c60534187962d219e0a0609b835084eb12249f5425782e200dc18782bd055e421c83d907f1fea0aa484686f504ee239c9f797d30756095a136c037061e09b415e82af210e41ec154908d0dea09dc47393b507721e94844426d82e20fec1fe830f016a1744bdb88f311ce23a483d8faf276a4fbc488839905f608c4846875104ea5f4a042c171029200dc09783f907f60ff418780b50ba2099404290b921b23ecc1cc90db0dea09dc47388e9276a4fbc48897d3075609b41dc82fb21aa08bc14090d0810b05c40a48037025e0fdc187828f05325edc14888ef05362274452830f016a097c2eb83bd0f2e063416995b31f6e003402b81331126021407284a309ce14d42659004853740fc7ff848b083d0a6639382ad05761e5cc038fc6852304ac18797e32f6d0a3e0b8803707f60ff41fb830f016a097c2e88fb521920ef41cc90f10dea09dc47388e9276a4fbc48897d320ae068c80782fb0d861c9402b855b21d60a0615e830f0ea208c413ad9750cc909c6164980684db4004b2f90d884d741fc7fa8257a062068e245910682c71ac44414149825e0fe41fe830f016a097c0a481a304ae1d3cbec89051212242c48d89bf072a407485c803502e20e8c81f90cb0916) (ReplayFast.packedGroup 6 0x189424c83d91c6a34e4b1d823a829300f40648dd9039a017409780cf006e03b413788f1137e0d0c2eb90d521b2052437887490ede5e3c42385350a7e433c52b84990881073602e86230cf221bc01e80cf006e0324076826f11d2244447393ef00ae00042eb83f7085a10bc21384131bb2390471a814f039a0e641f38231045e407c854889921b508c672c89db1ca908be22883511cf231bc0999476839b104c2168dd9029e109c71a86230cf221bc1a1867b0c4a0aa41a6823b217220d46bd84511b01053e31186252fed052686a90d9219a1bc4042412f80ae00043aa832f13a6015c000832f019205242138e350826033c01b803d01da09bc09788e91222239c9f783f719f60a54312867b04763fac7fe89b9280635e20a4c05700020cbc4e4412f865e5f6a076c0cf00ba03b483780c9006e00f402b8001025e41cc388832f086610e483886e50292053c7f841a38a1657920a7d02d20e6068c0a78350834719e43118127026e04cc8368fbf02c62a4c437414f8e92243c48889a313521e543b8885f0a7e058c83641498e921c44058812b06a22284487853f205a268c836879510be058a097c03d0192033c02e80ed202a015c000902d093a052442b812f20c61104830839907ee41d444c87bd27de41b44878280829340b424e907320de41c40a48441108e221c4df963b122a0a547f84149893a0d0c33c8623085e103443781630f9503b606780c901da01748399071007a03f43e1907520da1bb409b853f302226fc93840ed819200f402b8001045e0cbc39e8dd88193033c06487b700ae000406780c90eaa017418c830b007a099c06886770bb6176431086230cd203b40a481a30dc2053c396855f14c63fc409585c51789068e18c80cf00ae000402e803d06160324076814920d640542eb870120ea17843bf8e2301c233ca0a7c755279505263aa907304ce19dc2ed85d90c42188c38186e10e5a298c2c48a631fe2175c4d58de710e615a42a8906c81db0c64067906f00ae00040648755202a0c2c01b805d04ce0d0c068867b0cf2176c2ec86210c461894097906120c60f9c24c839920ea097c0a487030dc21cb4a8a82d3139210bc206878b10de08ecb6a80ec829305c4185906b0bc2052448f889907ee27220a4c917112a5f7425b412f88262722085c7e521dd03b630b812e819f033c02e805700020d0c068867b0cf2188431186250c2e0c9c1ca80ed218a1d54382826b02161cb4a8a82c9060607bc2178427081a1e2c437823b2daa04be12797131105042e19386210c461c14135828d13561cb2076c0d10cee175c334876301da0c743b183a3072a015c000832701a219dc3348565025e4072067c05d00ae000406886770cd2033c1478565064e0e8c1ca9835218a0c7409790291f72408c14c874902160972097d0bd0bae15040978e70821700b409989b7137a4f5c4528c9f01ca405c05882cb0e464f747f540cf8dfe015c00080d10cee19a43aa826b06561cf43dc93a3051a157c007878b085e639a01ec05700020ab401e82b50216052419580ce8293042c01e87b70399042e085803d056a0abc02e85d7029240540e6906320e63efc838850f20d61bbc2a080851376252c9bd839920e9052601e82b7056a015c000814f064e0e54c1a90c282170c7408580c9072a4312085c347061600f415a82af055a015c00085d7019e00dc80a81cd20c63efc1c3839920c241d428786f90eaa034433b85d70cd241ac0858e490bc2211c5f697970f15033ebcc814e807b00f4067839520f5033e01e9017006a017484585d720ba0c6415e82bb20f6421c7e0850f21061bdc13b88f1137e021484480cf0a7a1ee484240cfa0ba405c01a86f704ee23bc48b937b07324232042c7490a821dc201ec2ad00ba015c00085d7046200d4067803d0f9a1c8c11780c9010a0aec0a482d70a1e0eac148899f034623bc80790e3114a02c4095854101c90a4686290e1070e0e6437b90b3303a43ba0d1c5d70a1e1bc44cf874911e226fc3b88541004642f486f83db0a26562482541499f6e3f1c7ea80b102560e1c1cc899f0c163f147ec88e711d205c43e788a927de2444be993590212500c1a940858e4608bc06482ad0f9a00d48398ff1010a23bc48f906303460e640a4907502e22264be983f70756272a12ec6ef0ee108be13385db0bb208ba042c12b016200d413385db0bb2229448b808520d6042c9bd80e520ea032438087550dc1042e29e854120da1ee483840859156229409580b104ce176c2ec85d70a1e1bf47df86e100b21d5408580c90ad2039483685350a0100f60678231055a017402b800104ba0214185831901920d1c531907320de3fc483181a30732418483a8171052e5f4c48f891712ea00f4835870305210a5e1568296807b1cdc01e42918bae011c267887309ce142c29a843d20d90216067825d055a601c067825d046200d4156805d00ae000414882bd21860e1c1cc90b1010a43b40b888e727de5f4c14bc3ab30090a46368825d055a40b48318399092e078cc02907d0522031c531842d06110a4683386230cf221bc839867b0cee188431285891fe208ec127825302c21a8c836824d0ad210b44708d8e84bb097415e82bb1fa509767df82c120dd033e1d18057000209741358231055a0c9c1ca93a32196431485e831d019d0a3e33b85d70cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f63128623079d107e0228288883b451496843fd88ae48ea1fdd95b2f7208e21fcc19903d10fc608b9366873b5cd40e38239073a25349ee43bb98ba12c462f43b98492024c0f443b18dda23da1c4c05f10f25cf4c6b8ddf037608fc1f2923931b20e24a538e04871306ec11f83e524720e2432a81ed02f22b7c1d8438987121f941d8c9e71c550e2632094612a3a27a44f9944928e22604aa886a51c56388427794cc80bf35b402f8dde82fb201ca02985502f657b402c888f11264ef447d8899136a0ed202fcddd108e08641d88cf50712500c70c8aa71552115402f8e2702fa4dbc630819913e21f6cb2180bb11ba0d94496934882fb2aa4553805f1c4e500c70c880708aa080c41581b702f227c43ed87dd0fc605f44eb88c3119e27a4427964311ba237c4968927269210141b283670e9a02ec63095ed30aa05fcb7883b7016a0ebe02d82258e2e56ba0bed393125660ec9a48c6106ca02ee1f2864f075d017e4038455040620ac0db86990ba618ec3f28adf28c25474497818502fa27a44f98369272624acb4889851302089420287510176017c38a85e30dd256ba1d8ce091bb90ebe1d48433143d0e6e9dd83a887171dc44df88c087130e2c1c48dfc8717339c6ff8df11ade37cc101838b269a38021c5cdf11ade500c43d8df4871335bc6f98e091be10a06337866d077a0a021a9c5c506c209240dd848d2e6a4fc4b60433daf5e491219dd87b067621dc504433b90fa220419e833b04960d343028d871b2a360c6cb9867010e364219ec35f30f6092c04e8653067a0f9cc3581f1037a0e84919434d8226362219ec33b10f6662c6c1433b8496194c02b866f0b9a1aca19cc361115d050e06c8142865714a42d7430987d25e2c0f442f9998a2aecbc181f505f10bf6414965b109d0bee33196d685f30414ad842e9933258c2173c0fb253e4b5418991b485cb200c170c7e52ada141a16cc4831272250416bd44928e2180216ad721103d0b4e97f92d926021d648db42d1860a5aa4181820d0d050b36ccb999485970c7c50242c7a3460c5c18f928a85775fec11d42a98a3633f214dc3e731690a6689794a532a10a5e063811e852b205c4e242919d92114c6c5428f8f6621ba140c3bb084909be37582bf04e509ae0059189247e0c4c913425f8fe651fa12ec1fd3326518212bc64b2ead08c6b3f800d2e8508be0689338845b0a9c0e6c00d2c39021643c808482e36264a304163853e0f4a0b0c03d2e5d052600795fa825f394c1ea410ba7a60f5200ec4ab002a29ac00e87a10b1103f637e86fb28e503b612481bf2b6d03962248ef2819f05c401a88bf2fa50326a6b81ea8167061c66840af8c962462042c833107e10fa02ec64f1231015e0dd8241046900f6411866d280e50bc1088757109900de5f88023869637b2003c6f12f5a267a000c0570002017401e80cf006e0324076826f11d224440978149081a008cb1d800706a204ac8058973201d001e0648057000205242068023000e021401e8dd9025e02bc0b08ff90a6a175c18083031c7a33ec632800f0d9206049f18298815f015c0008149081a008cb1d81cc810b008c0649035000e14d402b800102921034011963b007a03246ec848d0c4a096439f84e10399001e29a86210cee017402b800102921034011963b0b1212340648e35007a3764223812f019e00dc076826f11e226fc33d85d70c4a001c81a8233010a2ecc5f68bdf17b22e845ee8f6f253a08b45c68bd726ee173a042c0570002052420680232c760324068803d1bb204bc067803701da09bc47889bf00ba0d0c2eb81650142414c82b95e50de20214825402380ae00040a4840d025e00f40678037019203b413788f1137e23bc452805d04ce0d0c06885d90bba10e40728163000e02cc0b5816f018e01840148047015e008c87290e721be4ac404240af815e414a059c66901a219dc2b186210b020d0c2eb8bed0f9603f40598c2f015e042a059c5d717da08bc0718bad17522ebc05980b70d2a626a117c5d717da19a430b86b3045e305461a94a7186508be2eb8bed0cd2185c35986950a4a08b460b8c3903fa626a116c67b0cf219dc334858f209d058e02e803d019e00dc06480ed04de23a4488814901ca19dc310858102c60d420d1c3db03dd058e0938ec102c503960a4848d025e00f40678037019203b413788e9122223c44df805d0bae0394358822d06a204cc0958fb72016403c3788749010a5e3c8028535034508b6116815304a9039602e80c9007a033c01b80ed04de23a44888057000223c44df812f000e0d42057d78f01ca1d1c0578308800f099c2ec85dd0266001c7de905320ae031c03086f100520214023904a839b00f40678037019203b413788e912220d440b1c1370256401a0a4c12f007a03b402e86790c4621bc0a484330872073486a90d90e925e3c29f90cf02c641120e6c149039a0174097803d019e00dc06480ed04de23a448888f1137e10cc21c834f0c4619e443783430cf619dc334822f0462212412b81630f960d44174813702663f4212bcddf089a37ba118cd3907b227fc6b6422f8462431486487492f1e0d4406d8ceb089a33e20a4c1cd00ba188c33c886f025e00f40678037019203b413788f1137e015c0008dd9029208bc118c3430bae431486486f10e920214bc790bd0a6a295c12b422f8cf6) (ReplayFast.packedGroup 6 0x538476e460b90f20fdc7448c7f1192265c4cc9449280e50bc76e95f1315a20c42238d9110fe3b6cb78884f01a21d8c2198e3d01b22fb41b08243097a0b32302c02f0c0a3a6c63f92491d71181601788791d3631fc8108edc805f00bc68c4601847a51022fbc791076100be0178eaa8bb711b440893cf037608ec9a8867b01320654b28905a8b5f0bd43a0883b28be57ba2adc1bb27e2660a17cc23d0b8a55e4acb809301ea1a04147816e805f00bc765855b0b5e0be22cbc7791fdd0be62ed81bf0b063ae4744951307b60dcc6c88edd1db6510423389d5047a53d44cb899913422fb4a249407128610b4b018e3d0f1a0be42c585970ffa3b4a2edce891d7210bc2ed8d9130b627545f689a11286623c2eec42d1c79176e76e8edb0b9e57aa2eccdd12bd6373a2e8c78706b2581c07b840d3331173e2288e9a8b5f156c01785af1d72160c74495130b4116be75c8e171d35168676e98e91db5162633196e28af71c441d8402f9d5615ec01786a30b0616240e394f708ce3a24441858f86e620fcabe45898d46094c75c8d91030e3b6a2c1c42f1d1115ee2ad8eaa8abf171485f455b884e3a22100c49d042207d4a2d402f8ab63a2463f855f1d5600bc74d418b81de550a017cedb119226844a1899b292626944cb9449005e08240d886430316080475c81d5090e3b7441f950930aa0d0c03a872f058237a42bcc2f3072a0bba100c44708d651447ca418bb0a63ae2017c1b10c8615e45378a731a96337c353844f1546265ca9a81d529364e4c01781ff0402261c0c580592b4115e64648997272636449a18eb88abf109c755455b90fe156c744455988a2190c2ac455b8abe3a6c2178f5b0042156a2bac82d056a64a4bf5455f885e32822adc8711ee515669bf848480f356bc03c81af27a9033e9a4946128da033cb784551ac06546450143bb8776316a1e4c4632af10f1e1e383c91ca50e9e9dd83a6873b51041ce44df8e6e547220ec6cf323e0a62205c653048206ec0f543eb8d0e20da0abc06d0c421a0c2bd94ec81a72164456804531c1012e2fe865680270454069804b0b72144c0ab80130aa20c443d98558862305b4020816a8097034c0ab8013047a156c025815b0f660d64222811529ee16e41af81570a2616dc4bf974d0b0a5d3c28689dd088e1034205866b0c3618b426f841d07d6157c22282a9058e5db41888f011df2231c644455f9c02315c6fa946f1bf90c461888f171e163c44695941d19190c46240894128e2514c3548f090b323c3a025c0d30096055c2db888284eb37fc7008df1291637d2025c55b022a16e4218804b060a5aa43cd85848097156c218823d01a6055c00981150a2616e42af8155062200a402585b908620c4408a94f704ea0fbc9194311ae7214a4298427588620454a7b83eb0aea605c13a83eb10ae0c422bac11529ee0fac21885130b725d344ee840b0c5a137c20e83110551157e2ad8431022a53dc11e80d302ae004c28985b902d25d14c02841f0abe5d344ee840b0c5a137c20e82e70551157e1f586d904eb1eac13a455b81a6055c73f8e8129c23a3a0abc1150b721e84ba6846b10e210fa009c0d302ae004a284c64311a1055e11e81150b6e055ca7b855a82af2c1c5898b01163a28fc010c45128dd004e00980d3022a16e4350802102ce05b419a81570c4a18bc284866b0cfa14a488c40218ab204542dc80210f6605aa163c2c725b6468c18992a682af5f9421d40218ab2034c08a85b70abe187c31781c703761424335867f0a5208dc238802102ae2dfc5958b8529162d520abc15704c609942ba8b5107d61eac42c8a9e8aeb1e3458e86cf2c6a111c03a8f970bee2c34585863f0b321a94b86899b0c1e202446d84f909622c9a010c4310041157e08a85b72fca156e5838b13160640e458e40d3822a144c2dc8361048605b40b580410aa215643d080d28ab304542dc858513ba19fcae84551822a00a4a4898592e71034e08a824301a606ec246823881a761a412180d30b6e28fc5898b011606408458e45418c9e077c77443818d960e0229ec24907d2595a29dd815300a0592298c00d002e0402289c4ad0a25147625584ad0b02005228cc4ab095a00542dc85188a1f030428745198b0257dcb5485828a2f1cf437042dd85ba39d473785991ccd014e3a780528a2712ac2848014804300847ed401fb186364a008c01f00220402287c0410201142e2eb98ee883b216c429841c8a1316e42c144378b96549a20ec7d90eed0c46188841c83c30784b81913688570c3406084e6834b126c24c8857093a10ac21b84350a12069416645099ae214160059264892f09a4c3480152af1107620e929888e711cc24b45018512318c1dc430d801613c4186924c89e3002c91f430d861a489a277cd9f1e3627b478b41a5834a35c4273c4e71176489c18c918889cf486c7bc917c89c3661c74442e781f60b9a26cc3012c76032e065823289a31a342fe44cd808a0b2414441a586060c0436492228237069408d44c9a0aa51ca25bcb4f18790b9e17384b7063e4a2225bd18f062a4682259ce7f08ae39f224bc49725350c468ae928b06224a9a041c0b501064ad2251d70b0e89127ea2e88ce892f4bdc18a92d2892b003cbc2449381824eb2248c1db00860672245c31d254d11de1018fa72c8511ce23992ad061a4b72239c3112e6d)) (q (ReplayFast.packedGroup 6 0x1d4424147a595fa0504014479ba7a60bb23cbd94f17e51e4e0688a128eeb1e3c3c889ac8edf12bc3b18a131d2d1d9623d8451301e36123b0d6bb190d1d6e5fa955118011d660bc94128eaf06f404581f08cd319a481a46338c661d4e9e994b28ea324e4331949c8e9f1144c42963c8e8f1134757473d889a3ab239dc4491d611cb6132826305d51c962288c728bcf5c042f34723871a0b9a38fc1bf07b62044c38846d0dfa08f411c83fb022a0054039471da72625aa2c1d407125a160a1cfc61d0c620e7a227c44f03ee19a238dc59d01b641a238bc0290537065414d458f88da163a2d5c5ab2b1d1c4e408883f08d20a3a381c81108da071c1478681129e1c0c11d46f98f661be22c7c1c70b1e53da33bcd4d07b20f3c33b82f48df303cc37c870382a2096237fc38707a91bf6408846d208d1be6a41846b0c6257f237bc46b04121092269cd6f178e37dc6fc859109a51bd61a58be281974d54be180ca803b12b400e467ba8621a9a038c1bb0d3e01c41e9467988922f9a2c1d42f0b0501c60389629298619e49e993dc80e311b40dd87272f720a9c11d80710cf6416a379d46d2ce6361a376d52d1af108ce33782328dc7017c71646dd97224d0c5c546cd889231d22eed699023200a22c1d3492bea51b2056cc7f0bba02b4117858304a61b346c8818710e23b6a2eec6cd015a1bb22c1c6cd015a21dc37640ad98fe1b8c2c186cd0dba3b64056887113aa266476d8e890d5217722c1c6f30b061b8a379c6cd0dc61b7411788828dbb21dc43e86a315d22bb476e8edb29163a6c74486dd17da01e42ee46ef8b823dfa371cc7f0d9a1b8c75581fd10ee3b6434980ad13aa514407289971332266c4d084471d363a244959407285e524c4a181c7102221c410985d9090e3b6c0688e3d068620ac42787630a7e14e4c21898b079e182430383d927aa5dac1608de88aa301ec24388b5027507ee35887ca83f3182417e40798c9227ac3f187dd1006623c06c8349127624f42a89407285e2694a498213042e4b2cc3e81f903f605fc3b2871100f10f161ed951080e708f4c36861b32d20f8404e81bf28aa3cdc0c79579316e00a41e2811100e515c6235857086d302d4c0f983f031108961b486e704491bb676e94391b211b8e36c8edc844b1fac44f89cc80b7201c0d881fd105652dc2249395124a24e449d893d02fe05ec1b489231256501ca1789a529260edc20296f128c2213cc2a95ed00b602d43f1874d04491b76cb08ed88db3538475546cf8432093c0c346cd845e3ae2361c2c12a8d1b060de81f08d7f5a140b646bd832a0ee224fc49f2de111960fb846489a7036c29284d312b91aee06d89608d7329c442446b7893a5102117ce89084e08ba35ac17927211aa6a179407323908be117887f1db519de1ba97448bb307f4603422f9a323a24755822f1d9620ac0fe9927086638f22dfd42f2e2d100eb3f9266845f2204117438988b262b4a2e95bb13f6233c4f4892d019d0c1e25e800a845f14d476c80ad805e3462044c763045d00be20183ab015a16fc0dd8307039600bc76585d9071211b44088d4d05f202245f642f994d60be2044c0891db5181649c8605127519a606c83490365100e0178e9b01ca0c1c75c438b880a100c3a6838b031116fe765802f015a0c1c1c483f70b7e183e43884408b7f16fc1d5838903960fdc2ec843f0c1e2fb475c86651b9e02264ea882b2ade26643f1942f0112213a332c1fd08964d742418665042604dc09590128ccb233ca0393931332475a307c7870756072c0fe835901ee199465b860f1b9d19961d581cb03fa3e4c307c82b13aa265c4cc892b280e50bcc2180cf088e540a2ecc871071116fe74d80e51c12370a277c09d2da90e2676e90391d710c1e43c830686a7002ca4643079d9600bc05681fd06a62fb4332823f09de20c41c483df08c6516ca2c82690cfe21fc4ea8999280e50bc76d830728da5bc4427817901a21d8c0f48565008e4e7a277c9d51332501c30a8e7910fe16fc7d694150866643a1c4c9e71d350d4e765802f015a072c35182490b8a21fc1b085bf06a60eac0df83df071217647d689d509de265c4cc84331256501ca178e7928da5bc4067884f02f20344223800b0a7a59ac0b58a6307a51766aa78d9087130f7c124846328b6125ca2c867f077203d4a6c43539d9600bc0568e9b10fe0e242df83531db90e2630783891c1237421c4d54f08ae17621a9c36110fe171412481fd08ae55444fd9407125a50bc1a981790712213c20282150ec60bdc06883172e6653fc5098ab127720d021c4c1bb28aa2de45bd8f192d7206540c7957686a755444fe89a513f650bc496845710fe0fdc351853d1c8e19a49a4884d07120d943ed867707ca0ee41d4843304c60a3436683528cef356c78446699f46356c71446659b22553c76e4625b0860ea2311c07d0a9918560fe8cc48af71d242bd460f9b52553c7a7460b932e2664302c92b280e50bc06745bf906220ac7d640ad8c0a00bc0fe86a31d96182c307881118fe23244cb8999133626849c9892b280e50bc4d2949312863ae457581411d1202b443882131b223b6c24380d1038e11b4415956f109e0d0c18e87db0ec638f4c2183cf07aa0f641fd8de904b2556c2e28ec30b7e11b430a83590f660964cad4615b08651344ef95ef0f9620f439d460f9d72) (q (ReplayFast.packedGroup 6 0x1a1432580552b9a560a16fc47b07de6544b46806d10ee1a143258ee912a600341559233307a270413a420b890224e449d9449280e50bcae5884d1da2198ca9f8c00825f1d1c77141258c5a2034b05406fa076222a036c47b087e11ec037824f00da12e4485406d88f601bc127864b145a1a1401283eb0ba201b409289110d0a192c34d85d72eb2095c51096830416070c0854125839a0524127864b145a1a1401283eb0b821a6c2eb83c7024a2444bac825714425a0c10581c305bd01b6342864b004a28b434d85d708f61004ca880af104204bc261968d31ba20343eb83c7120e16449e193f707a24e0c1fa806d06be5b5407b84448ba301bc2e88877109205e44a2986f0eca375a424c5d110ee3d4c03799510fb6246c4d288df1dd901be23d864b145a1a1401283eb048a2124ba5892510925d2c0bc947d041217442e0887708f65d6c4a3806e9093091423d864b145a1a1401283eb1092119c48494f69093082412285d108f6192c5168685004a0fac2e088772eb625040bc894700de212412b406f8be61f542128445065a01ba4a3c447128b3d4c6b48f2092835d6c2e888771ea608243258685004a28b434d840132a22084ada84c30fb65a34c6e98f5120e5734014938300da08ec223997712374cf440e86451971174623d864b145a1a1401283eb0ba212e448d890b049d246e23d864b145a1a1401283eb0ba25d2c122891b124b119c44594f6923711ec3258a2d0d0a00941f585d112825d2a1f5c4fd0d0208241f5824e8ba3174448d892512830824122975b0c96170443b86850d36175c49b84471092095c0ce98dd0be61f54ba384250ac21e1c1684937890224e4a2495cb1d1d249648d8209048a1744bad864b0b821a140128a2d10ee1a6c2eb840132a22084ada84c30fb65a34c6e98f50faa241c2a595cd00524e0c3d1806d0476111c2408939127a51244d295cb1036586439787cb0686300464892251e19246e2e88877124a05e448d892f890224e449d9449280e572c10881f71b4524962e8887732a21f6c48a891b8eca3a3a48ac481127224f49c99449134a572cb0c96971b451746342864b004a28b42e882450412119ca7b84fd121304bc445c149109240bc08f412f8d0a1a6c2009951025e130cb4698dd120d1746342864b004a28b423d824f0ba20fac34084fc8ba311ec127864b0b821a140128a2d0d36175c4848149122a5d6412b8a212d06006410581c3024a042c1e382df888a104420680f706b21e1c2e8868302d20d0429582df1115042e44288130215245623d89118be6242eb0384449213192c2e08685004a28b434d85d708f61004ca880af1042130cb4698dd0faa20343eb8907025e4f0c2c88447078e4e0c1e893f700da0fd4240835f127605a4a0380d101ee00ac0fa8212920f083429684f6825f1a14325869b0bae65440578821101a1f5c9e1812e91fb2e6c60688f51831068e0df81a291f75a2450348f991f2500c4508c0e91f32f0ca458bb8883b1074c2848f7adee3caa47ac6850c965bdc49e94b691e73abc9ff8d9491df5a2422587f491db2694b7e965d103523a64f788d32ce1238e20d925291c3082441f94f72ff61dea46fc8df26863652457c8af04d123461c7839132a123063f99682917f554420ed4492d0d0cee20e802706760fb245ec2092bad22ee1259936915f0e5c45748b583362082457c39932a116462eb974b10421394c75454584ba16442a248ab911e24ea450c1f708a6506c41287db32a205e49fa489f83223bc244ec0e13246301a44ac7db305a0842449c157270514a631983d487d7170c34285d70a520facc9f820b03165354247488fa80e50bc3e0940e91174d2c1e8488984be1b82048c5bd0122620a064d5b50191221e2e293a88d3b1a744098f0490d70344b6a40918a5a5d2c25c85bd0322024242ac52510d503260dd823d28aa03222d7c3d904f264cc1e795a306ee16ba28bc0b70a724b5a1bcc37906f65d1428b45e9aa1a232228bd6930af21d0428b44c78ef61eac3d387a129ee082441f88110d3e175c510966104fa0bbc38684c3097e131cbfd85e90f991e063c088548bb707f441596f101131014044884e814720440df846d1a9a175c327905b21ae06641ed81ef00e2028c2bf85da910b4e040f986e090f70e8c1a0487397da483c017486d802a16e428e486b8b1a57a2330d6350bf515263b580e1324e5c5c330854890d336142288d968f531ea46ea485d832e208242dcf3913312156142834090a7036c2a2c7db0a892126bd79344906b652c10b4833a9162fd240bd6310ff6482c4cc84af02f250bcb5085fa8ff7036cb18920f133219844af93328aeb4e04af145599192266ca4989972892248c321880908a206c42ac972d2c82511477f83b303aa05ec2ba410f8cde07d47944013821e004a3fac93b09011faeabf93c489435d2c250947c8fd3492473f47d99dee518479047cd802a1a8413295cd1ca51f1e0178e76846708cc35947c182f2085a377c6870ddd1eee08887b5849606eca2a85b7002a1ed23dcc3e7013a59223dad4d7005206542054205840a004a3d7c85d32d91eb62068413079d11f6bb4847c8f53374ca458daa8e771cec75045f788a23a721a5c34b1bdd17862288be48adf14e41d845278b2a1354af499490ade149c2fb454d8bc215323a8c4510366) (ReplayFast.packedGroup 6 0x33476893f3148e111c3fa4079804a01e40c381270c965c4c43b80cd078e321203cc02500f251040e6c1871b05033643b8d9680f30094093864b2e2621dc76883271909009601280cd00f100960e68025048236520e6c079004a0904450841d1b0e01e4012931b039a090440186852a021f6ca1184470eca0d2e34295010fde1fcc0cc864b0d36175c0df83db06e622bc0d194bd02165194032848e839b01e445080250482360a03cc8771dc60094120887700f2073202ec7d700b9073675888ef1b2d01e601288bb263621dc03c84a517e6192c34281990346519420095010fde1fcc3ed83db0d361a8c2eb81cd1276276424084871036111c1a1834b0e5e22bcbfa836d27a10736a03942f109a198c66281cc894b21dc7474257a662130203cc02510ee090412b8ea0804b009403c84a503f75384757406dae960e94a3e4025804a07ec252806d00f23652012c1fb00f2009412284f70a663b3ca7b86850c962fc455b82f101b61fcc12f912f03365de425f8ec72c4217d403e8ded07b243e2299c8c1214a0bc227bc0791d3e12940fd86850c965bdc49e9516894b01e463e41fb80f2320a066c453100662346b4848102f224f4252995080f3009443b80cd09ee01e40fd88a129c2361a0fdceb127fe365a03cc2450a5e19244f587db32a2066c0bc912f29c2522c40186a31d222b5c5698be700f2093429984b91d4e291c06d893b13b227ec10b8487103e580c0fd99228a672f9c32486850c963a942fa807d1bbe073c1ec835704f2226cb1f89e32e9114be2998487068614bc3cb830b1d6207f4b4488c517e60d2c1ec854504f23b4406d953f04ba234c3ed88ed32a21cbc0bc82f500ea073a2a2c6850c9622d447484a111da3b2439785f524ae58fa299c93b127a5a244d294931836291c76885330fb66544a3e81792e523d9a299d5c52c3205e4448974b1ecd14be342864b0e76120449d893d2d1223da27bc0cd10ee09d2155c0db0a8909d6642882500de255c4fd968918e90336012887708f609d4066824f0d620aaa1e8c76b11390aae32482ab104a2284a4589eb206e36143ed912f095e0f446c6854909c710b46bc43d1b2a2066c5108447156e2a04342864b0d36175c460947d06da0a442fa8d6c85572bfc1558ed107a210b472143d18ed622740fb8d968557095c75082ab07a2111c45788c10c9622d4342869b0bae51f4510829106da17d46f743d1888e22bc460864b116a1a1434d85d70fde0db46f785f505220e94ba5436d86e60f641e5829f053a123c2ba42ab91820dcc1fb86850c961a6c2eb8481055624ec49e8a97280e50bca49836d281e223c426884f02f203443ed876303a628840878887035215d4b57881309c50db6240893d11da524c4d2893b280e0aac54a8a990d0a192c41388292a4605e4ca8974b0fb6372cb0c85f50e6a1cc49ea8d770d8a13d41ec93bd06d9095ea018d96819b21dc0128275019a0f4412b449181a2223a12bc64913d61f6c89784af104a091412b8beb0a920fd62168bd483f71d8c1a1872f0f1a07ea1e8c64913d61f6cca88179225e12bc2548825206e522c12288c128fa0bc423d8acd1d2a17841f5807d0fa23a621e3ced10d0a192c19394f7078e28c417886c92c9e1fcc89784bf2ef21c2c61585f517a60f6421689d3058e2f821e3ca471276121c197c42d0f2d0c9e75086850c965bdc4698bf301b6291c10b89d902f232bcaca42f184121a14325869b0bae0dcc0e38467115e042c16fc84124b103361228877004a2fcc2168797090e390c49d80cd01b21622155c1f70902523c49d893d0c06184ca0389a5112a207213ac275190a22846234275848a32145c7882504af0334105c6a3039b10b412640cdb11e0364455402590ee0094057ce8f29c239fa037c44d18e901b632481f72c22114c3ed982d28cd00967468877004a01b43ed995102f224bccc28d8280db21dc012891500da19244f599851b4501b643b8025122a659462340258d0a01bc12b81c10c965d6489780af02f20824122806d004a28b443b869b0bae082c0e68447097e0334342806f04ae21dc0368245015e05e41058447268a44bc0e684bf0c965d6415585c704120914342864b004a28b434d847b111614bc338867d0afa1094222832f064607ec397874311da09d449e86f5090d0aae648948b190d073634280af0c9601b412281490982073423394f718e2252444585b51d063a1487d8be2841712043fa8939280e512410b95cb1da2036c60041cd8c961a14057806f225e01b4a5280fd0d8e4eec1228949039a05e443b847b07de24dc15582f104ea1bd4243893d134a524c10586492e0a556cb6f8c0484171c9464840cd9442042a037c877015e05e43ed95c50fea111c4ec85f331ba5a34122806d0d0a192c0128a2d10361cbc06694f700de02bc0bc95c513b22314c82887718f2321432289ea819b05e43ed95c513b2206c397893b090e0d0c3fa8447118a64142f9814904121a14325869b08f60fbc64d881d0c8a033481d853309ee593c38481fb0416171c290420b839a0914342864b28ca029424893452cbe0bb2066cc95291632ea057c209048a01b4342864b004a28b443b869b08f61004ca880af0fb65a34c6e870710821f5c3e984f70416111c212844514e203341918327078e0b7c0e3889329ed0f1e20099510e0e)))) (q (q (ReplayFast.packedGroup 6 0x31ca1c5d46d2de2518442780350fc60e2a197c00525d9082ea7b810d107e11a41049693038e3d34408869f14d60d642eb84c7041623842f585ef2e2a394a105c5d72c0e5d9c2f684c50f9907ee41f846904125a4c408957b05ea0dfc13e9660835710b4638402388a607dc41881fb3102501c49696f1061e1012002c87d0356008ca3d847b0416662c2298005065e02b2105c1ab004651ec5f883c70356008ca3d880309ae3abc10581fa89af008c0d5947b31023aba1e3c1ab004651ec5f881ab0046114c0fb8669085a06ac01183a7a8f63a32105c9e5280e04acb7840d78482332204dc63b0fca179a011c1ab10be11ec1e380d70ca6008c1258d9515ee3a340a0951107b6564408887b504165cd2011c0d70ca60f1c0d58bf11b2a3a3412080232abe504c7578179074d008e32982412e263b3c06d81bb000a3b6c31d81411d1a2bdc0d5885f08f63a7cac88451020a5384757821b0a4a0f9c0118ded271e135c39b872f1dae3b1c2ee809b2dd914960f8977722fd135eb02951a8417086c23840d781ae0014056863b078e06ac4018d9515ea2be464185b7048a0604a708ed72c6e3abca208e9f08a21d3cb1e81b10a4a230c44d865b13fa248c4f184d509ae255cb209855105e0adc3ef40d7800a02b41e381ab17e22bd47468c8329c23abc06b834904150f1e0d583c70d7a276c00286d88d7b1af4aaf800513b6364235ec825000a1af4a1d8e9b30ce3a4235ec825000a50ec74d8d8530ca111caac43c7800a276c05643c5a71a356a197cf6f190506ae63e832f0d8a06ac43b847b078e1bd2197c87703561b1419786bd0e3a194c398824b078a368c3838dba878b5264768824b0ca61b142db8015078a27cc4c098e3156a05e4a098e471e190f163f294610fb22d141e247318ca62f0c6008c1b04821c1e3ac8ade8d7b11ec38384710d7a201c9b18eb08d7b303c6d78eef1662092cac897350f750cbe36287e5035618ec35e832f0e3b1bd4362432f865e55c44f189430e0312045f98d97088e631235ec6c532fe1f940d583ab0e02194caaf81bf1786368ca4c824b0d7a0f6c76898bb29b6372a380c1ab0d8a2e74cb08700865f303c6d78eef166262f410d87ba835721dc77188770d8a06ac38e832f1d611c763f28a15198209744f4812b0e390cbe7478127065e11ec09386cf1d1e07dca018ea106e618ec3f283db037e1cc239ac52d24cd1cc62438709287e24e237fc6ff0df91c2e06d825c835721dc0d546f7900e1c220d5cee30dee1b143f281ab1b2d1c26b90881c8357194c12097131da2036c12e8eb1024e55642238e8f065e06cc4fb848281af060431d9521090e184c0d581af127624f4b1b940726e6524ca9e87e7042e18f40e784f301ad1c1ecbf8c9b26c6329a380cc5332fe375a37bc6c51dc61bd6cbf8c848d8b21dc0028edc8d7b35dcc368dae8ce304443d2460d90e2365a1e3d98b17e50e9e6619850825f1144a8b81b12451001643e800480f312049c5933c804b25245464005874e01e401280052a1e11ec097843e80f300949cb85cd025e01e443b8be7078e53846004603847a28ca2f9c0e51d35174628e974e8b9303bc44345c3847a1ee20dac6e53021020e18a8082806700cc0da4591828e59fa165c0b1059516266318a1e896b0c7c25a457d907e1bda249c3e50d790cb6196849284df00c41374145828a28ba1c9c393319d15161178d4a8a67193c42e452f8f3a1e643d080150dc109eebb8827a8a4b06c4c9644f78c924872274c649142113062339186823b170c08e44b581622782252c265096910763808d58867701d427441fb88b21832002c025326e00140978079004a5494a018bc11776282c506805b03f60c9a002c12f004a1a14325847b083a4c6c0dd96cd000a30242e4945512a606640c8833a800b04bc03c80250d0a10740dd96cd272e162c32597130b8e16d443b895302f206645ff8bf517f25c1c61b864517f62fdc0fe882b0892286450d8bfd18021d6c26a8525286a450c4fd89fd29921f743f187370e62501c4968989124e1e3c4d6977f000a101220ec025326e04bc03c88fd025e01e420e86850c962f9433c96f7119910765c988fb1721001630480052c810f1e20e852f17390c9e5cd8187171504be01293970b9a01e45f88025025e510403c8326825f04bc1d3c079004a4e5c2e68bf0864f061c5da41fb804a061c03c93970d0a173443b8bc32a4a50d43ed9501176d04be012939700f204bc2e6887711f104be03c8025272e1a14325812f03765b34b8985cd0b8e254c0cc8be2825f01e40128fa9272e173434d85d70d0a22f409781fb29162f920fdc3c7173904be4198c00819b54041cc923880f30334012812700f2192cb8993970f7a1f2434285c7074e0c9c2168877025e120449d940703f63ddcad58ed0864f40d413ac0ff09cd03367468079819a01e401293970d0a192cb8985c7332254040cc8a8d2ddd03360668079004a4e5c2c5864b2e2616d443b812704ea1924297841d13d63a9c4298ea8819b01e443b8e8f083a39fa03cc025030e4e5c3258079104a50ecb8985c7019a0c9ca8781991b0a2a342054327830e360caaf8e7c819b061c9cb858b0d0a0c9ca208c471b1a03346c54327904a50ec3428c731d2e3a54066c649148e01f44f58955118a396a03cc079004a061c325971310ee) (q (ReplayFast.packedGroup 6 0x501cb7880d11342250c042962917c608f4abc8093090e0d0c3d8816e85f321c45f8428593aa2664a03806f013251b40bc80e500e2266c4d28641037605045668be5047a391c74a8e7d30d6377472f87372dce0d0c40f8447298e1ffc301823905f23a642f981052a8a3a5a04cc07101322f9c38f8e7e813301c44ea89a11286266c4d28be71d22201c4388ad502823abc2408507088e180c755407190e2159409385db13aa57cc0fe920f0d7a0f6c4cc942f00e202644ea8999280e51b40bc942f000a390471c8a152ade0a143e34071902211b40388ded0c9e28546f446bd81ca3a5c33e89d51332501ca36817901ca50bc50a956f050a3a6a2edc5db1c66159409395f31bbe02661ab827908da0f6c0dd881107a60a7c9e7950306ee353404c45db8aca38cc43889d5133626947488641100e207c39795710fb626844a181bb0d423abcbe384870a0e176c1a18eab07ce09e4c4f85d70c9e1e6a33ec8711d3d1596438999087eb390c7478439065d0a5e5a28b47183601cc70742858fb653720f2c1ab00de07941428271aa2618044ea89a1128611ec43884c104e20fd45f142719e9a00543bd87a70f561e74389860129ee01acbdc82972e860f841a0827103f50fd6a8986fd07c2650c24342858c020a121f8c797090d07960d5806f07e221c42b281e530b60fd20f2c56508f6616c0028571020a082441f846b2a1255d40dd81e51e911776345950083cb27544d088b71286266c4d28641000a201cab897c7103e121c3ed872f068619f4b5585790bba1cfc03a81e51c8238dc28397550f8e520471c467d9bda141c2ed45dd84f229222edcde90c9e06648ed9481095e1fec6f24565b0b6082441f846b2a1255d45f18e7d13aa26844a1899b134a19044039571103e121c3ed8ced0e5e0d0c32799430aca07760ee8f508acb17eca4084af0ff63a121f8c1ab00de27544d0894304320a140938700850b27544d08943090e0cbc21887968357113c0d585db0d7a17bc037824d07b611b49fd837704d21bf4408871f03760a1413c8357279e0a7c04cc5650f561e8417a801501324d44be183f08acb0f6c37e829f08da20449e7835704f24fec1bb837504d21c7cb14995b298619f441e96b107e2045c2b2861b03ca16043e182f48acb06ec93d87168a2b20f4336959f0c9e066444443f1802a5d0c28a428587b611b49fd837706ea09a437e88110e3e00140dd85dd00e2186c3278655090e24eca0383f10f3a1ecc29797b9054e0a1411d8017323207d4a3c43f1927e22cc49d9407000a1774b1494c30cda19f441e81052d624f7403586c70daa1b342c587c90f7a15941f8802905060d0406896f1027e305a2b2c105023e5d0c362800f099e1592366c1050b02047cba186c5001e1cd2362c005127624fca0388b30d8a07f45f7953f1d991b1660b8f6d2a363da235ec1ab0bb66642227c005089d176e002865b0b1e10b473d438b8bae416cb6d857e8357001474e838b0356196c35e88710d8a52dc49d942f280e24e44958449000a201c037823d03760c9c1ac8edf26c6176c76c839524711b160028eac8d7b001423d8e7b0872220a1c5c1ab0bde0e2c33bc0051d390e2e4388807000a2fbc76f8ead296e07f42248939127624aca03942f2a7e07f44159363071519a61ab83ec8cb7001474545ef800a3b82292c5251dc1179e24385ddb2e62fba0d5c1ab049914964388ede835700140d5444f90e23b820d5c42d1d1501be23d80050356094c33b806e835706ac002844f0d8a3202227c65b03550f1e42f81b388f660da0d5cc8510e206ac0d9832788f611020d9c1ab0366179c23d84c1190906ce2928005089e320464289d5133626944cc86890c8231cc0378a6b08f6001437c846b041220fca8488072ae2207c3ed8c550e5e21c4104969300de31c464196ab0af21aa42838095011a31ec05695792902187cad1406f864e06cc0378b8f13aa2664a038668836701bc00281ab18da2e6462880d9069207dc22981b280df06ac1e389d5207226844a185dd18d22e4c0378aba8bbb0f1c4ea89a1128617ba1e3c00508f609640d58c6d173203641a49881194651043a88c98864f0f1c002847b04b217745ce8871064d17762ee89d51332501c1e38669889e33140fb8c46889f06ac63243c7878e001423d82590356510422789d51332501c3348b9d17262e34cad87032de25e343d399968cd3001423d8259288206ac3078c6f0c2a329a227c47b04b251043078cca878f0f1c2ee89d5132e4e4c36e81ab18e631942278c46878f17744ea89a112860f1c002847b04b206ac6428b8f18ca15c407986f90f420d2406c823122f906ae33486bd03561b1681c8c748d7b19a40d5800529c2328a33bc113188d19a60d5865b90be001423d983718e117be002847b04b2510439284808bdb0f6413c85ea835706ac2f3800508f60864129925a835706ac2f3c871190906ae0d585e718e232142ee8c4708da20440e3800508f61c0c63a8c8303fa27544cd89a5133250bca0389971256190434997cd061620acab794a72de2213c3ee80ad01a228e451d87630bae610c1ea83cf07b23154319864d18f21cdc40f856f8c0e201417e856f131117ae9e781c70cee0bd4ad194548bcf06ac292c5250bbb0014640452593aa26844a183c689af1f6c263c19b0d16302a1e3c4810d9a) (ReplayFast.packedGroup 6 0x250c4cd89a50c8200147938481090e377c7578447006e00041e984ff0c663a943278737048e3dea154c9d51342250c3208f273282120214bce4328f6390214ac27100de00741ed81bf288e0cba138c02313aa265c9c98099268637743208f271d2200743448f4883c7254440f41958872007204cc02313aa2664a0381e328da05e44cb944930a201c4037800508f609c46cb819503ce02620cac06f003a09c41ed81bf032a111c01189d5132e51240f1985100e2365c40883d31332501ca3681792de20c9472f80010c66193c04ccd91294e02620cac02313aa2664a0381e301ca265ca249851285e24ac03880cf032909c601181e301ca09c20f1c0711b0e078c42f81b30039078e03881e31b0d0a1641d87410a5e21ba0f1c01d00de01c40f180711b2e21c4142428f8a5e59f2142c01d004627544cd89a5133250bca03864100e201bc6c28d95100e55c428387db1b22193c0cc94811b1a6474271427180e236120f1d5131b2d02664388d94803b026400e802303c639fcaa7828483c7026400e82710756008c4ea8999285e501c4cb892b1cfe3a3422580ce832b18346ca401d803a21c404c81f700de008c4ea8999280e265c9c999850efa04140ca81e306be02741478e2f180e084c4358e84851f10c400e41e3804602644ea801d10e266144d0894317c62aec2188e2e832b27544cb99851342250c23d8e8f10ca1e340ca8ddb0d12121455282a906861cbc39b87850f96172c741401d84e201c4037847b03c60f8414a84690ef6007438993fb04d21e743cc87ab06fe1b84147809d05ea09f4222428f800a11ec04c807104aa150a0f1c09903ee01bc13881bf004627544cd89a51332501c038800508f60a5404284690ef62044cb887130f3a1eac6a68e8d030e5b94109825502f203440f1828e852b02641d38e8e83cf0f8432787af29d1078e0f381e302d204145e797a106fe5864297838b19d900de23d8255030e00da147c1bf07a6601c9ee81e902d20952142c8711d1d09c604c802313aa265c9c993431cf9063e0f781a90c625764b4b8105088e586c0b4409980e2360a011c285031e0264138800500463ab2138c24d031e026432d843904e10a1632d8005078e063a138d47b0463001476f418f889e196c00285ef031e026476f800500de544cc8d81f707563ab44b184810fca1812067ca15019d063e0c78098843700146c9418fa80619da04cc00500e2364a039c00516e501c6037807100e6086c81c81bb04620264779844708a205045f38ad51d2208f4a2a83db031e3dc204cc231043640e404c8e5f069210e471941b3800a06ca118c21b085e026210dd0391cfe086c3008be31cbe0d24717843115862b1c4ea899b134a1904b528803103e2664a17899728923a34676960325961f7432788170af5086e77984511cf906565f189d51342250cca34093905a4f92039c07100de0014049830b032a086c300821d0e7a2bc475698511406250c745807308f9086e42f800508f60794c408ead306e196a0cac30b10be06ec002847b0bee0654238821b047a0874b9a823902222bc475698511d16280c2ad894308f9086e0ca800503ca62047564195800a17dc18581bb0412196c10d8231047a515410e97c115e23a7401481951e6e17fcbb48deb078a3b12118c00503ca3a745f780d90ea1087600a81150a25024e0498070831f063c0eec3752b69024e00294e11d5a024c04c40a388623ab204cc0052675024e218824c80e301bc0388099014608f409381dd13aa2664a03868908f60874049871f052e51b40bc986b1bdd024e23d81bb03ba028c11e821d0616136400586890462024c6ee80e51bbd08c623d84710e760cbc42b926e843b0c2c21d40a3843a07744ea8999051e08c45f9887117ce028c5f8423183ba08c210ec1dd13aa26844a1828f090219e45f241dd93aa26844a1821903ba049cc2d870083bb087410489d51342250c4cd89a513321904142957504e211ac41f88712a120a3c243834317e22f9435488072ae22fac40f85070fb61cbc5f681dd29b90a3e4ea89a11286623a142c9d51342250c18583f0843b27544d089430d12121c1a48bc4813301c403785ef0132616c10e4231861611ec21d40998bde01c404c821d861611ec30740998bde11ac04c858f107e0824a84847b000a15c403881e5061601bc10e83e704622fbc06c91b1028a02f4b6482ea846300145f7820908d620fc2c7830b07ce0a3c30e823108f600142b881bb053659fc082950903ca0ab48ce87b30f7e121c8e091bf127e1c643a488b30f2a0a5409d4231800a0a1210ec58f08f600142b8806f043a2fbc1c380d9000a0c2c23d83630ae20414235883f041254241fb81e50afa0bdcafb80c7060a520c0eb85e70c5a1ffc49d893d127e501c48689a5116604fc10b83210276162c01887cb2c121cbc118881f2366466c8d7863b075a24a210ec005061611ec1b181e517de03648d880ff028a08c4b3f91d504390a1606c8bee83cb0d245f741ab81fe1a2ca4b40998bde01c4185847b10e21112049d86b031e170c30b83e7013a3cdc0dd94550d4229ac1af872d00525f04088866f0d0205940b685c531224462038c06f035627544cc81e507ea01c404c828501261c7c17c80a38e3e07f4a178a1517da028c327803d2c51024e0a08811037611b46a689d51332))) (q (ReplayFast.packedGroup 6 0x21443787a1002a1eac0e5997f015a001423d806f087d00e675694e11dc10086051865b004208c400093ff000a364c011881108da071c23d80050002072c38181411a9a024c01c823927e2656c1fd806b0f421eac02dc18d04f217ac08f40398046024c40881c708f6001400081cb0e060504ab180ad0bae20ac192825900b61f8c3ee80cf1bd618cc01c864d109e3b144f989ef22be2694aad40cf9022071c2368d4d0b5d00e60118093102211b40e3847b000a00040e587032ac602b42eb83251bd600e431989d9118a1934aad8ec48127071c23688110dfd00e60028deb0ec600040e580ad0bae20ac0118811064a07f41fb83ab06161924a03892d28da5bc40bd817f01a2610c1ea83cf052618cc1ca861b0c9a0d0476282f70ebe020439b840703b20dbc76a891f27de135448b88e7007209dc27d82c311fe256a02dc0cf0046204423681c708f6001400081cb0e0605046a6946100b605c404989f30e5e457c9ea82c10bda37aa067c023102211b40e3847b000a00040e587031a9a558c056882b03fa0fdc32487db0fe61fbc12e94610a5e03444f489ef2c52656ca6189a5107a0964b588115103a21ec76a86070f0e57fc76640a3804253842f740938002121c49e9493134a24eca17940708f600140e58703038e213497a961924a2198c41183d927aa09641c382132c522f3c03a80d104b501be234877b0e2620440e394f72882488412c8111021a05340fd820b04f60f5202dd461079a5862011c02329c2016c0728ea10cfa008c02d80012ade1f8c4ea8999285e20ac427940728da05ec0fe8213006a266ca4989a50c9203945678acb132e1a4c185807930fa01bc0ea8609035e0bf428b898880f31f74a17856f109d01be011805b01ca000432489d51342250c24381fd1332501c109813317ca01d40688e7d068620ac4cb892b285e213c3b198432ade1f6ca36817913362694b73844727fe3614a708ea102822b34185872f058237741a882790132243c1d48293115201bc05880590211016e002805b1d3a211c01180010c92201c0d8891d296e112403c8939127a248c4d2949307660edcaa382252bd9016e01180051d3a00043248807036252dc2248939127a248c4d29493076e5d94aa395ed05260ae439780750126026400080051552016c716409984f20d5c17740938002001478e8b1500b500de000861f03521ad4a3f4023804621c40118093006e00042ac84311d61024e0118005014500de2188e90804700dc011842d1d2101be00081cb32fe02b4216827900de0e5c1cc80930cda208c340883d28fe213c30f876304765ac41a081470469024ebcd950903ea043c109861d01a2096c437406f80de0bbc1c38399289a01c203bc075012a02340ea95790352568a038c72f050a1ffcc3e406f85d648c40a691f0806f000401089d51336524caf68075280a19244d295470e5e265c491880703625d94b96817f02f6008c4d089430616121c1a186c3006e09e41778293076a226448f93ef085a243c56b835113aa2664a038001026601dcb698212806f10b46ef402380420cbc73e800113aa266ca4995ed00ea19244d295470e5e265c9c99343010a072c23d83ef1342250ca2884870fd2360c22383430d8608246ed950905e5008632d8005085a3ab200ec00100423a3a004c9d5133626944cc942f280e6474283802e8003026400480930002114c225818e8003024c4388023013227544cc940703ee0024067899727261df4082821301a201bc000812b013a26844a1848306865b540f3954f003a01c43798179073e24ac23d80371dfa0d941ff830f1c85079e7198c071d4d063e4388eb08257002404c81f7004627544cc9407019e04ac2258be7198a38ca095c02313aa0024067809903ee024c4cb93930efa21c44ea89a112862664a038213090604ac3cb903917cd00de01b8092819f007421c8093801211ec220806f0002033c01189d51332501c049809903ee084c068801d0282265c9c98279065e0d541f3809d05ea06fc4089871031e111ca81819586ee0a120c7c77d020a1f0c0b440cf801202640118071000a11ec12a81871d5e19945f840938012008c4ea8997272602649a18999285e501c49580711d3e3a4477280ce801300742178008806f008c4ea8997272602649a18ea1004627544cb809908a661fc082800127264d0c0fb8999280e01c403781950dda301c6628213299e3a5c5f280d1048d002600e806f00020f9c01189d5132e4e4c04c934303ee2664a179373280e1904038800508f60024a898e9f030e5b94109825502f203441af809d031e193c32a8e9b1d2a15ccaed8ab50edd002600e806f00020f9c01189d5132e4e4c04c934303ee266c4d28999280e01c4002847b006e06fc1b9940b01260a5cb728213180e33140bc80d10e7e079c2d0800928f6114cc3f94cf1d9e2fc40828247868613ba004c6411dc63b445f98ec90fca576c2e2835f013a0022049c42d003900de74f98391d41000601b80010132008c23d80930a361a246ef954f10e237ba049c00106161e1443880370002211c037801d04e20f6c04c802300e211ec23a81f713aa265c3208f2715a62b5c7588453270e21945528093260100de00e842f000309c40118099052a0aa440889d51332501c03886f302f207dc109806f003a0f6c0df83251342) (q (ReplayFast.packedGroup 6 0x1c2c7c541b38802192c34297bc835f06ecab2418f80022ef406d8dbe809301240218338831b1a2cbab41718632122a027c41f0512013c0f44169af221fac1444163848651020a3c6cb0dad04ce0dc93ae82572094b6b41098c9e55fc82a828a81f7256455a40e5a9d62902070c00101b2038460f40cf81de4ebc0dc81bd03150246299809081971dacc9140af904a6544a0787db315e27ba02ec64f00ba51fa051c5d704ad02060398ea280f3103c20a83ce80e75174b4340719926662c601406f8d0e0cdc19a85aa80b7016c5e480811839016e03e807b1c2100e606d87db04b900deaa896f713f9008e2d98125317d00863f284de803b193c966975080133a2c44080059d02000600e88710002002401189d51342250c243847b000a072c10c8253022664ac01087968047008c438801c80470074002800108f600240d681f7291e114c7ba842f1e3d007600480050002072c23d821904a6061c0fb80211c8200744ea89990226501c6628bf0803b00140048001039611ec10c825300e5002601c8871001200e4408805b13aa266400081cb08f6008c00e802100de1a246b68a811b2a65fc35480ad1b1a11043458373107e1dec7d580371e7a1fcc297406f8042008c6bc4039865e008c00e8d9729c210bc6c34009801221c401c400980b627544cc803900460074010800128a2111c7728d79150236146ca88072e5a501400486a902f21f6c6c6984f0d1652042fe861d09860a3a02dc023043500e60118001007221a4a2840398046001400e805b085e1ea2011c01d004601bc438802100720c9a037c03913aa26844a18999280e0004002847b00de1a24a288487088e0d0c0a08071038e01e41ec826911061fb40428777004200040e5800508f6028c0fa820704260c04068811a814708d411d82592c76051c08d40859026058a03ccddf29c237ba038c0010e7653842ac8e9080df00e40108e3329c2390a01cc1b310e206cc41f800100de514422382090b1e5424b4989d51342250c243814106920d0c344899b2926269432481cb00e22f946ee8e9f00ee65fc2bc8039015901c60d9883f000201bca2884470412163ca84969313aa26844a1848702820d0c344899b292626944cb896513320c940e594052c7a6154af687db015a1cbc03a85d70af237b43548de50d164f6427e80370d06378c6f395fd0a4640f2037c20913aa266ca4989a5004200040d9846b107e163ca848e3130aa57b42f480750e5e0d0c16085791bb100e6038880b06f63cf2011c01d007221c40118021064d008e01c885f000a149400280390b1e3a740a08023041211ac41f96932a120c940108001039665fc05685d700de0d0cbb481e500f2234c4f7991d1d9a1a2c34196a90a5614b41bc857c80f30824b498649134a524caa380770e5e15e2037c001039665fc05685d7100e20fc1048649000a121c32382d50dee24e449d893d02f21f6c4b286a929263b34af6868b27b220dca4086831d8a3b5430e852309aa13d42b69482807306cc002803880470084126401d8cb600746c1802108f610ec010847b00de082423580852a1200040e5847b07de27544d089431336524c4d2848700f20d0c3448ddb1cfa201c0d8989c803b007423d80210875007632d8d83000227544d0894300420074a7b800508f6072ca2082591c5e1a240a3815302a2266c4d28649090e0cbc6ed8e8f10065a94c3e87db0e5e008c4ea899926e600040e580ad09c218f428484af09e65c5474140239072071c23382090d42175c346850b2d52215c21287cb01f60df4011976f1496296a00ec01d1cf901e60108e2e80b7001402d406f90e2130202dcdd529c236e2011c6a1057500860108439004221c421880ae8043016c000806f11e6001400081cb08f601bc129805b065e00840118f4d0ef61e346ca8ed70226087c5f8406f80f211ec00280010396008c197806f0b1e1c0c0e3846d00b600844ea8999280e4dc4a3696f1028202b40bc80d101461ec43d380cf2b0e08d4065867f068221ec2b18f4a819f1ec43ce870304b2033c04997b9300e05a2051c141102211b40e38d4d03961c0cb14995b298619b43408259021a0444ae080cf005237b402a88c71d8d01e6011832f00de163c02d8eae80df3a3402dc0210002514422389d51342250c2438343039665fc056832f1336524c4d28999285e501c4cb892b0d26008c185800508f601bc02d8253030e028c07281fd105651b4b789461109e2a0c53f817901a21f6c03c8763308661f4084827907b20ea2084c5d710221a7c3248d6d118e0b046c581d50c9a06a429440e5800a00040e5847b04a6061c6c340a3885a01ba02dc06f0002072ccbf80ad0bae0084a28844713aa26844a184870686008c19788110d3e266ca4989a5133250bca03899712561a4c1d5830b0c92001423d858f038e016c12c80a3024e29ac06781fd105651b4b7894610126213c0bd80d10fc61f743198763308619341e7839506820bdc203826106de24849f7890f06a2231c570807930fa1ccc16089ad03f2075202dc02310220004a288447038e35344ea89a11286121c1a1823927e2656c3d087ab012600541fd829d00b5028e23d81cb038e175c1a188110d3e096453580cf012618cc3268fa51bbd01be00081cb000a11ec0378253039901be1978023102200840009451088e) (ReplayFast.packedGroup 6 0x56c356903500a602e20aec16702ba4c7c959833b023a4b8418a88ca82bb057415888ca82bb4e5c000856900b216dcc308d5f1ac628dc6b040598002044c668405387ee0164029828081c700b4071810b80023392071c00311020d8c15f802d0f921f143d988771102038c86392a920e64adc08584f502ba4abc148824530c105761de984b2b220fca071c2bf005a1f243e280e3067641b408581318e6e04a60008d1282171a6c32897230c5e1d4a071c2bf057200b400187c909ea038c43b88810d360b2c8f191e50ca2194c35783f3077a042c8f340e3824e1f243d9834310ee220443e869b0d4615a42d2896f1346602c0718129048a1ab42208291026104a681a816701a20c84486893b08fe111c085d8610521038e000935b1a2d00b600187c90f8a21dc440887d01c600b203fc36f00fe3df40858f8281c74e8c2908c63249e65446f082d500631cdc7be8f8313b63e02016c02d000622043e487c50f7e21dc43e80310252056c0ae93971bc2038c16a42b1a3d6481c158831523e604748fb42d59d7e3af475c810b8c76096a071c2bf02160cec951811d01c609be39b8eb282170ae415f84f504de478c8f2811d021509be27a82b9057e049c71a86a30ad216944b789a33016485c08e84f0825300c4093802d0006220471a87c90f8a1efc3d9887d0d36059c35786ad088237841fb826f0502016402980b981724aca02cc12923d5014e02c805285030b54172831f25ce43a414042e59fd20a048d442d5a0de4a44140d6a911c509be34d82bf05720b2c137833b20da0a04951426f89ea09ba165cff123c64794140d8f307860f04319426f8ad23acc9ad8eb6826304c4b54840d08361064833868282634a2c93e984b251904a68b7831f240d02e698f831f238900b600188810f921f143d9887d005a493c9d1852118c66544222839526164c4427a93191efa1f947c0402d8062000c3e487c50f7e1ecc43b888110fa00b40ad815d272e04c486381290172047606096a9071626ac08e8100825338d40949325062a4ae2098ce1b1c3a400cab0960282530bdc86382bf256e4aa427a810b9d66038e34d93850ca2110414098f2805b00c400188811c6a1ecc3e4851d0f8a1efc43e869b02ce1abc3568441088a00b46f080e3264a4ae418f91cc81c7431c15f826520e64a5495498f30716103420d841908260e641e09613021500b6016831506264742041cbc9184630945f68c1d0043200c4128639004100c6001888106c500b695d83172331000e3e487c50f7e1ecc43b888110fa1a8c1858359066a0c8c19980030062020c1e38bc918463094b0189fb289250bc058802d01734ba415f92948163308c61288250d46002421696d718225a1c5f64083a412480c8b991ef026a0afc5e44031861600c41e28be8806300c46f08be9026204a48ca82bf238900c65f4803123fe04d48b74031806248048b6808323d100c627a813522d20afc37582e504dd000e1998323066a0d6418587c90f8a1efc3d986a30002000c01692e9252a0afc165402d816202e41e3802d256e4c8417c91c8805b01640169199239a00c415f84f5305e09ba016c0b9005a0b5445389bf12ee038c99292b90de214fc3a6877081c713d417c85a70a7e4aea058d209240645cc8f780b5026a0be2001c0010f921f143df87b30d46000c0588903120a23ac1bc81310252471c8ca91c5057e1e22058c0010f921f143df86a301620edc071916922de0afc5e240e3805a02d407188a3114e23ac4df8977077e481c8f586f10a7e60421dfc26f09ea47b429f85a6876f45b48f491ff016a0be2058c7c50f7e02c409a916922de45c415f86e50e220efa058c7c90f8a1efc900916d23d247fc041c2bf0105000e1e28003016215a41e6918d23520afc27a83b6879b00b416a88a712ee16942d184f50a7e4b9a058d28f25c202c48d34003a3f247dc8fa916b0a7e000a1e3c13102524722165d2eb23f646b497182cb25290f161e291a7026245aa1e2c129026a47d21dbcbcb0a1a2f321d9c1ad0c8657621d6c6c70da21e2a058c0b105f103e6b84816e8083010407c83a702925d2a1d3c0172d9d09ce1a78913121e23ac9da8272873f1c9cb2c438b8d8e1b24c2282a6871300342f8437b97d20de60008ba286df308c03f8f8086a319bcb3443379d760cbe0008d1a864f0104c5340e981d206d2152c2a3054a005c7ef4319b2b23442187c68b01f90a3e1478cd085f7017c67b40eb8fca08ba073c5691a2d000e37281b501d626f400188a501cd0be601897f304dd09cebec800304e50b9647889952fad03ae07593a730210b56058812901c50b0e161985f1a86114469842c39a6e354422b8d328583344468784491a190aee68882a99a1e113468f42978eba5ac214acd5d1aae16346b1428f9746041e0838d16850b337466d84b119bd09ee5d581071a9109de3f2854484e30e8c1d08f4a84c34e742ae8563009a133c364915484b7200c4128f8684af044c6d8424780023e4c76584651b8508c60898dc4844b14dc7c4421fb05236fa10dc82505ca370a10ad8e3130625f446c89ef05f60852044c1fd2aa2115c4fd9407125a50bc0448214841752943a0963e83f709743f280010712370a0fccf5b0fca3d7a0f2c0011b8a36c46d3955327f107660008dc51b62370c1fe8da6839b00047cc8c251ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec458940731fe223a096c227048a0414412819f3126046408b8215043e036444788b1027604fc0968a4519520fac2cd8caa843f28941f58193329a03a210ac24514d22eac61f8d452d5e01f43ed87f32bbe0bc4699419f904a0414c048d1117d2036444788b1027604a463b812d80fa3aca094c69b2d16148426d8157097e4e02062ce35020a18ec0628083020a38d431d89db018904866a38ab51a8903166588c231a9e060406c821711a623544be88b32a8204ec257807d0a423e02041cd5100ff65fc659403397922e542fa8c1c800f00b400187c90f8a1efc3d98877110221f40629397000e0d7c11881131b8e33646b9820f1b86200c412863b2a3a026c01981790302442c6264007a72e0484c4a8a2b312649ac00386530d6619ac09482da800f132c0cf812d1c6a0d5c19a833301063784018807f22c244348b1912b22ae1d24003412d82ce04b47cc8d51196630c40f8412dae4e059c75e812d104a1f94b6b89f311ae26042f1821f148234420f8c1810429031601680030f661f2428e87c50f7e21dc440887d0d5e1ab475f81510242624cc4a94e5049e031435181f1066601bc071842d1d7a622c265822903460f6c0df83a5071e1c3421e83cf0d3a0492114d70f0443053cae541f182a26254090824f088a38d42c8837b1a463af4688988b0441074e412944301ca34ca0aec1d31e65053e41289fb140250bca0696d70a8a370c99a8f32821734cc2a48f2e81d32eac2a48c1e80b3194c120964900a210fc222955f0cd100b600080030f920d0c43b888110fa00b40a88359272e110402c99612e4a347c0008d1d104a276c2e7886708fd015e88b876d24c50146329840b072e5922016c001000604143e487c50f7e1ecc1a18877110221f401681cb00ae01449cb815d090e24f4a49811d08820c2c1ab8323021601ecb6f85512242447c88e911b222600d429f80b501d1047600083f728820472028c87d110221dc1a187c9005a072c02b800100061ecc28e87c50f7e1a6c06286af0d5a089c1148487127a2694a49805106ae053c67c8bb11ad65b7cc2b81790c26586428387db32a2359a0a7c00129c204c421682a927fa3502098c0011a1504be0008d1c80a3000422084451a3e0fdc1b18343090e24f4a4989a50c920004b5287db06f604bc073837307b228840a79361297a53d40428885058a147c364870d0752274c0bc8051039e454c03e82c71a05015e1278130805b1f2443b888110fa00b405c86530376102c12086b303e219bc1cb8057087e1114233866882531604317913b03e20e5c24a405388a63342016c3430251000e0018357110221f443b835f005a11142208e3500a661241bd8ebd1d7e209468882210332503c4f98d8911ae2902110cd891d72074e3f280e480a7000c1ab888110fa21dc3d987bf0f920d7c016844106f6014ca7b8e3518ee3afc09a8ebc82cf02b42a24135904a19246888e9301b265fc0d88eb9015e223c0bc88c503a5014e71a824f00a6604c34d91df220247747f6800b026a5aa420d841922ce1a0c34380fe825b2e545d5824f272e65fc056402d80060d5c1af87c90f8a0d0c43b888110fa110401698490253000468f800119a20004ca98d1c805b04b409898612fca53dc223861f035218bc28f802d025105760008bb102ce2eba016c02d244a02e2098c001017204c46b5818719c504c6000988719a104b61fb8001049e53dc05c811d81ce04bc68f40e78002343205cc001187500b60008bb1175e17849fe4003823a000443e888110ee1ecc3df87c50f92000c016834302ba1abc05c80e719f233dc9fe953308a611346748ccd29ee33aa073c363066a0004098915b221243f40968ba281730004016869b26b6339428f86210c5a18bc00083630c660ccc86380b901ce44d4480912882bb042c000802d02ba0882029c0530b0d0886098911c82bb4e5c34d935b0a42194428f85bb0c5e18b4310964d046605720b3c9db17d90576319828f017302e4884411d9102378443e888110ee1ecc3df87c50f92000c0168363066a04748ad910921fa04b41bd411d910221f443b87b30f7e1f143e48003005a0d8c199826f0d361a8c9ad86510a3e18bc31686210c6602e4c0982330482047475f8ebd1a2231dc751997f03fa192475c956b02b705e4057411d885a038e0048d10817344141599102805b0d6401693a30a4211141ca914b017204c408540b984de3782019c737022636f2016c359088200b405c8033021502e61ac91612256458c8ad91090ad202e40ad9035063e43f205cc0010172345a019c359006604c205cc9dd00a7161430d866b0d6500ce34d86512e4618bc31686210c66431c029815b006640d2029d7e500b100b62208e3500a600b46f040539c6a4584895831f21fa056c9cb82d4805b09bc34d86512e4618bc31686210c66431c016815b006700cc159912d220644a411090f4806743dc891831f227100b6bf2834c80071f243e287bf0f66220443e8003005a014c9d18521088a042c1ca8131260e4c448fe930f00664c12029c00311020d8c016810b01c6000c3e487c50f7e1ecc440887d00a6431c95c932124124c449928441088a0fdc1cb83870732485497e93291132247c9f788a511ce12d4c0691cd25d2056c08e4053824e038c01680030f921f143df8877110221f434d844102ba) (q (ReplayFast.packedGroup 6 0x17049cb8a4519522e541f5864501b232b4447859509aa27644aa88b1028631640dc87db07320e8c40c872f2c7d06e6ca8912f07420e5c25794b12c7d060e03688c10c9622d42e085d7104a200c343869b08821e1c0c181c718ee192475985f501e206e4b4394492c06572c3c684470f961cbc251951d07b2564c3ed8269053a5aba0dccb371c16068eac9829d0052064c0ee40f18a5a03c4377418380da170432595290d0e055c3248e932dee00dc05788d318223d540bc839700fa085c8a481372281055e64e88bf192504fe00388811a2104a6412880305c2059a044c007000621dc440887d0d46055c09f80891f3235446e38f8b001207dccc58c252d1e54fc7c788d311b225f44fa81291f2a06641e8940f1c6a10b4c9a41298fca65eccbe84af0b623e0a044c13f0ca61a8c75e882503061a140948cd91b7e00240cc82710802068c04484af085a152471a41298d0a209432981292a0206643ed8401034612bc113842d1c6a06a40858d4708b6562a0c1cebd0d46038c10d8653037a06e40d181790306026c21682471c6906e60de81b9030506f6412854501365b5c0bc89e903465124a578d32827f3afc09f8d88830b032c41a40899b4e336441284411b620794b2e8088827f3af40c286a301c6209468881f7027e10b471a99271d6904fe039813f193906e613681a983ee2094c938224830b059c08b8c7682af001c0018877110221f434d86a30a6a1a1c10a81570ca652640e98b5d1f3235446e38c25001207dc0c28f950bae14cca80819900da1f6c1cc81a31f0607bc79a81a9037206f44f880291ec214b4106868309fa00f47c788dd12ce4efa0c2c69903ee2d6c2e9863b0fca505c0bc8185034661e479a81b713e23d842168e351482233c46988d9130a26944be89f51032178cb6b82fd0e2a1ba42758827172d074e43e888110ee000c003821502ae194ca4c8687100607ac2998ebd104a087ca80819900da1f6c1cc83a3034607bc0de81d31b7a1914a8e872f0e6e0bd46b941d3844e10b471a81d3133a039460141d394d22eac24781d309fa09ea113ca4d29a5087e3518881000e038a0f5c80302ae1a8c75e80e303d6083c43a8dc283d7194c0c1842d1c6a3ae441286530396026cb6b817913d227cc0d1960d11ae01c45208d32830710fc0c185451eb62674a0c8f3302f2068a0c1c82501365b5c0bc89e903465174b068f2282af3afc6c48c77022e059c2e08ebd272e04a432588b51182175c41288030c921a1c34d81ad1eba04fc0ab95671bc207ac1ec82df0e5a0fac0c142158b82299c3d3851c830700540c1844706d9060e4128803269e060c0fb862683d734ccc07819f83ee4d3a0c1c82510061a5cae5934f0cba27f20abc06d1d6504fec608ea282531a8c07141179d7a026c0c08d1080df044c1188dbd1b8636fc412806e81ef152c17340a381ee1bba003c00110ee21f40038117025e061c0518ce300a234ba051c87d110221dc0018007022e04bc32997130d3604fc2e385cd0b6a1ef4355812900a206ec2059649087e11149a098492abe08242068411067a0fb4051815706824e0c13e98f5053104a60c380010252334c0cc96ef2a0104fe3298001272e04a4028840b02f2026c6944129830e000466f9865013611440bc8cd5037e07aa08bc877006221f443b8007025e045c094413b93b63462094c18702430004668411db0ca346208cc1870b824e5c07d8117818a047405c40fb8002276c66f406f81f65b5a003c00110ee220443e86af000e092c12081311a3e00040978825287601bc2168117034605e40cc809b1a31045e41288031a7250f2037c00106f601640d181790332026c66f822b1a0901660008cd500b2654a003c6ad0d5e1ac4000800310ee220443e800700de04c42168d1f018b0004a708d0e810721f4097406f848a00042228441017204bc01c8bb114f6342453e988f127a01bca7b80831ace0bc407e964f04be23043e583a101fe57dc1734083b11e24f4a4989a5127650bc9b986490fca507c28396d72c322144c5085e303062014400882911221da45cb406f934a5c9469a85072dee359a01cc245000200e467d834906f501660008ba7069233fa01cc8252876276c4018001090e24e449e9449134a580cc3e878d0e5e14743e58d0d1a32593c178400790ee21f400080b9000e00b468f40318002347a016c001104a014c81b4007800235aca1c8ce0800700b43e487c50f7e21dc440887d0d46001c02c8003272e00e41ab8359066a00c201cc05908823af49cb816701064e5c0b387e50c764fe44f489f328922604ae585e3088e12bc9a085210c3e5c4c0908c76800721f4440800700b200b400187b30f921f143df88770d46091435786ad018a0d5c19a80311d7a00e46128d511966387400485f5085a3e0c7b0989309423e3c1558f8a80733af428e86a31a2200242168be90252624c08c811700de31dc09d8aa11c26382c01c96ae827719242fa80af1692064a096c7db29a504a663b81291bc217d475941298a4212e475b8eb505563a8a018c1670252020c0b387e50c764fe412d89f31302178c25785210ac200c41dd8121a9c60482094ce1b1962308c6a7807b00120604216956b03fa3d7a062c51d044e091402c810506860d8c22084451c6a03140b38ebd025a2d746128d51196604a406c8f8300fa) (ReplayFast.packedGroup 6 0x2446886850c96000ca328881326a01d429a85c1042a1e1c03680ab014e58841ab827900ca019c7f380631ec232cc612805102e23e3c32483d90b2a0f2cb1f84470e5e160c4aa950a80c7000c342864b28ca01b4053806300ce4e0c3ff8065003602ac46088d101020f64406881307961b84223852b10c6158c24889fa8103000c342864b28ca02ac440807502ae19240468f23275602bc3978080811b1a1432581dc80e764d40b396d713e62604a718c7680e31a8c43b80091102035c0e980732ab2557c21684471c6a02347ca80711d95023606b87e529a63e2c79a876b22f501ce3518009326a3ae412086532dae27cc4f78981134a638c0bc941330f2141a038d5cb0d5227ea037c8811a221a8c0048877041a01bc32481cb1102211c038800300ea07dc0d6811328c651ac35786ad02aa057c0a680ad02f2144c039808d1f160f4471a842d326a0754b19940e811b000c03a99510fb6577c4408f3516ba1fbc1d1825f0802519446885d70d3614d402885f51c3a023405184411c6a0db4247840d082203da051c0a301e219fc9e181772e8901ce037800300ea072c0fb9463015a19240d6815b28d501be03888471102000c0398c4d1b8e027ca4c824b027e01ba039c0711102662c63b40719102211c00180710396093c0398dc7022e02b4325868528ca4e5cb8985c70f921f0c1388089951a02ac040c3972c7d01ce32481cb00ea07dc0d6946328d602b40bc864b0d0a4e5c200825f2e2663b2038c20d11023afc412888100e610b471a81f700e2649c0408eb50d0a192c10a9713049e0d2ca808447025902064408073085a38d404080e506f50206440865880e722044238441326a3afc4408081100607dc0398089284262e460880db1ead022642387e503f22fb476580db03f501ce40181f70d321a1c3c3807328422134c5c8f5b13e603442e986ef0a462632039c803108e1f940fc8bed03f658e40688d231f1901c6440884700e22ef46268dc700e6086c342950103321f6c20084af110210b471a80d9104a2a1c0018075111e25544fd98b92c0607d42a4878d1b7e29440368dc10286165426a864509f101ce0ec918303c901c6440807100e610b471a80e103ee211c0d482131f162364065876b13ea15cc7ca407381d207dc0398c251e6a3d847c58d3f2c8501ce4ce95cb1e4601cc0a740719102000c0d9842d1c6a1a1c071815d2a021f6c044899d01ca01c20aec15d01130224612415d933a057403840e381c632ca0d9c6870b8203a4c9a81b3272e093c0ed9501281e1f6c4f494d3272649ca0d9c0e90d0e17040d982211f2906ce3f294d303663d82106c8811b1107be0008d0e83d7220463b41d38376090434280cc837b000468c41b38c763e8209fc24b2932027c3428541027d06166e1800119bd060e5de8001173d050e6de800119b504fe32986850332097c0d9413982263132028c0511da103a607497e91e6903a652680e8825310bc751410bad521a0a074d7ef1b4d038e649899d1899022679a8a41036e233c9c9933f2d2d01460368f828067201cac24023872e0e3c1e74007897e008a001c007000621dc440887d0d4602240a180331f3235447c5800900a232cc07181672a52309406d80e9085a38d407ec0cb07a2085c3318179329a1522074cf8b184a036c65986850d460024138864b1f323d84c9a81cd0556223c3ed8f8f118a65448978179072e066cb6f8e1d2ef6082a071c87d10ee2204cbf8f988067022400388810d4600cc02880e28067060c0a18089000e000c44086a301c604fc09495290d0a09c40de8033041210b471a80ff006e1ac42da87bd05ce103420d86b8806f54a42168e3501c203fc342864b104a223c4fd96030f1a147401b82f101fa593c3e5403781c2223c46289d90c9600dc09c805b9e5e0614085403781d2300c25784e8806706f443e88810006001c0a18183027e04a435180e3011254a422081eb0b16171c35885b50f621f0c185868504e2192c01b8eb524da00cc02d80db0a8e4454887911d21e644843b382bd143a09cc88940378c921a14325882510061a5c0e981ef006e300c1558f3083df30447918f551eb2036c0d884d500fa223c7dd889683d71a1432595290bae209434d81b9038e3ad475181fd2d0e5124b0195cb0f1a111c28e837b01b60aaca9f888f04ba648c46287db0ec665443e58179071e0e5c07e970b2dbe53d41e7826905325a2c0928e1483731a14325952903a606e40eec0371d2506e632486850c96304479180db2dee06e20e9cf57006e3cba0dec881000e31da0d1c87d1d7904e6342864b2dee234c10b817932a21f6c1cc95df237604e48d84051848201420c1c87d1102001c75e41438112001c0018877110221f435185c101ae08540a18b5d1f32354465980090c9265fc0b39529272e23040368c251f0601f40c183eb05e23e3cc3c8f350d2a165426a81b12e3a3f3ca4441838c9632cc34386a31aa200240368f830bea3874a948c2500fa22d47cc8b5d088203c40d181719ec207f4c9a864b19663cd4b7b956b13de290a0a1c215011221f444080d70d0e001c00186a310063af441281292a52192c09f80091182060c21682f11c6a050c32481bd2dee02bc46989ef02f20e841cb884f042e1d8c0b8925e837b04d460141b9815e234c3e04143885a38d4036864b116a))) (q (ReplayFast.packedGroup 6 0x2ca034c00710f2344201bc9d51332257c3b580dd0b3a59d4032402d8d520ba2003c87906161104016883f0d3e000c01b985b041215c408280b113aa26643548007017201a401740b993aa2664a179373280e265c4b280012dae198c32f80810426034402985bd0b5a3074bd28c20800f27544cc86a9000d01a62eb81990c9e1a2ca40868307225aa42be403790f20c2c220802d2a260004058803700d202e46d340c58fb6177410740b9900e190400089d51332266c35489a51b7e171405c81990c9e01b4a4081430fb60e641d18d5b103235cc3979664817327544cc942f26e6501c000820f030a5054029866328f101a601b80b10c8221e4185802d000207dc3538999280e4dcca1786a92ce6084c0bc80d11d6a1714029802f0c9e520434587db07320e8c42887630ac65aa41634037816200b4000887913aa2664a0386a9006e060c6df80d90102085c3318179282a1f6ca6e820e806f27544cc940710f2000401b40538c761f9469e85e2806f29045f4402d90f20c2c22080b1005a014c034846b107e0824a8480030df200044ea89990d5200dc63b89d51336524c4d2883f08d60824b49800132fe5cb4a0298552bda059c0bc87db0e5e01d4c27857907e622b47098039290214bc30e948280d3000c05786930002094c09c8da713aa65fc4cb89991336059c35489a5292636fcc2a95ed0b8a01b40a184f709ea4132029c00310f202c401680af14d60c2c220800108d2163c1298139150e2754cbf899902ce1aa416f8dbf2cc200e41cb805a805b02c443c830b0882000400182590172031402985710df203cca5a80692bee1e843d397430059014e0008c4d1b4e060ccbf949500a6059c0a1806d1b7d0316a208d8881731904185844107ee000410c81f70d4e02e404089971e9a2e549c998132bb902e64ea899b292626944cc9407132e248c9c9800103ee2904b398213144e288c5ca8c0302fe03540d6817d2bb902c6000887900063aea057c21903a1020e3ed87e5010502ae0bc819915be08ba053c24906c20f94219853d013a0e84081923302da059400b85c527590296a03861517e1028e5f8871b1d9d02360bc81992ce650ac117408982f20664a14822e810717741174081a57a275203fc7db0fca131c117407380fa167c72d40718006346a037d4a72ade135c1174067a94e08ba032ceeb13a9016e345805a80c703443b1831d09ce0e34921406193aa2664a17940710565bc4427831d09321274aae405b89861fcca3985fd00b30e3cc6f405393aa1aa44cc40518006109c756403ba6da176201cc68b1e8500de0008e92805b1c8c2be4025905607f44c5400780023ad2001c00700060004cc04003800e009401680250006001ca9480010275000e00180258106001a001c0030262001a001c053006e0094a2086ad0d5e1ac401d8803000e0004440800300ea10b405c864913b600e41a184870e1224f43ed9493039e05e4ca88d18804b00ec00388810d9e21dc001824f01f604649cb80510049014e4128803000e014ca1e40258b8e0092029c00700021144686403b800e000443e8d1d000e04c401b803b000e0004440842d06f6014cae58a0312862aec67d4053aabe0004029403b806e001c001869b0076276c02c824104125564c24841100c2016c2eb8685272e1a0c2da94ec80b700046944059904a200c3b2943c807700dc003842d00b255640e9844700750166412943b00b100de003887d025e001c0008877006e016c6228d431102000c03a80631ace0aec240893d134a524ccbc93d480c7192450a936313e6184cb4f405b818a001a01bc03710fa220421f8877000e000432983db00b6074c0d782bb02f200ec6a18adf1acd016e43b80070002347c43e8881087e001c00080031006016ccc5809f293204fc1428a610309016e00380011a1e200c01b887d110210fc1ed81bf10ee001c000844d30ca06f4342931b2a02234406687f30d62620423a8319079e02145d1800119a229744f28125020d014632593972e26018a01bc877000e000401b80c51a6900de01b8007000221dcb928051188a350c9b188f51acd0146a458006806f00dc003800110ee5c9444082c310fa10fc0e980010076350c9b18d668077000408e4037800e21dc0008d0d0002522c67194011a85001e44081a31102344403788810d4621dc0048071000e10b471a80512a520194070803701fa3e2a01bc88100de21dc03880070d4600242168e3500a254a40328063272e0384342864b0006519403a88250102223c3248037118a27ec04495ed2b96111c02d94f7297a0b3c01d4065910201bc43b8071000e1a8c004842d1c6a0144a94821511820bc41bd8c77026a3afa028c16700fe059c04d818118ed001e03780710d4621dc00488471102000c03a844100e6192c342952928ca0144138806516ba2d7c7c58f61184a05c40e682ab038e1f6c7c79951225e62241cb800701560d5c105406580062204037887700e2211c22080730d460024a94805100c62344342864b28ca175cc9a869b1006019c0e380810c923ad4044808d10c2572c3c6844700c90236423888113f65124a17888f01b602c2044c397015d019628e83cb079e09a403293d3101a0294053877306ae64e2040c07103d5019e0dc815680c71a14138864b000651942e387c90f860222028c6a310ee) (q (ReplayFast.packedGroup 6 0x47603083e507ee06ec11f80b1045e4cdc4cc942f01ce4b2a08cc7b710b1045e18586c70da21ca43c58723079d044e2d6879f27ba3cdc9bb840281fb0f2c1e9838f2cd503ce00a811f00d603ca030c11301fa001c0308d1e82270c2cad340fd86160fdc07e8440821f0c2c183410d93d20b5c4f941078b9649e207ec0fd00c230ec32186a7132e5124aa88d0c81cf0c2c07340fd893a018407e8463061620ac1fb84bd0165040e464800b097503f64f68cd081c718dc07140fb98da27e46bf40f780060cda079c269304a0f4a078d22f1d3d03a699b8999280e34749b88c8281cf136400540e584860f22071c181016d038623180f5092d037623183db0926125a06bc0071d7d0336219842d1ec1032e2168d36816f25ec35340578c8219ec3ed805703f102d60dd923c816306ec91c4099834e024e4e484e680ef18dcbfc403daa7600ba012d371005d001e0128003000e0cba012c00310f23aec003c025000e04ba01ace47072e4eda012c8791d7a001e01a8025000e00f40008cb719a100f60008032806b009400089d513322684a178943007a00d4a5b8a1528c21f6c1b580e70126346423683db04d220440dd869f0bae193c8ed86330a0601da01ac035004901de14f846d2a060ddc40881bb0d3e175c327851520b6394c14d96290afe15dcba9403d93aa26844a18999285e009443c8003006a0fdc50a8441007a11b40e38093037a01dc12c80b480ef05041328811038e000434f85d7019618cc3268c3b000233944638d12807b00041608480806b0004003803399f610b4687402590f2344401e8879000e38d4216800313aa265c4cc892b280e00940e58033013220ac0fe94a72de2182c03280d1088e23943b1950307b606fcc21835904aa48e44394033839627544cc9407132e24ac34983ab1d46239441581fd1c1255bca53807528da5bc40589349081210140328dc3150e2a243ed87dd0fc6034401a836503120bdc3a687632a02513445c866b132622341ac87810e1e1b82012c9d51336524c4cc9407132e24ac71a842d0006094c0198ea3105655bca53946d2de201940b3817901a21d8c0128c7700ee02dc0d6828730ae0dea05bc18f1ae65d2c463814280ef09e40bc87db03fa10b403b83d907520d5cc21407791ca54e46d34025905601943b189d51332501cb7880d128da05e4a5381672ade1f6c0fe800304a6265c4958693015e04e46d380771ae6231c6de947d1b7e14fc29c85cb209a0092019c9d51336524c4d28999285e501c4cb892b12461a4c1d588e508de410c751882b03fa3824ab7807528da5bc4012840905fa31343ee87e302f605fc05b8032816b656c05a8238807b21e4688803d0131032e408846d04f20d541ec85eb032a58ba04cc879000e38d42168ea280af066432791db290212bc3fd8f56807b21e4003803d039627544cb8999280e51b40fe8213006a24acab787db10560194a53864100ae111c9a483690809015e75c940728da05e4327810f2902565c11e8eb515560dea01ec87900ae00f42368e92807b015ca53816703fa27544cc940704260344a368179132e24ac41580650ec655bc3ed8879000e38d401e81c70126032c03b83fb0132530c11d8727300e035a065c1c700060964065995b016b4fc40359718813304440a881532f7260043e5407784f20d541ec8624807b27544cc940728da05e44cd949311b655bc3208879192600f46018aab1e5e1a2cba580731e5900f643c8b2119262c8c4ea8999280e51b40bc81fd0426265c4158065000e38d4349803d1c060fcc4638f2d2e963cbc29f8539004a172c85f403d83fa27544cc9407042603444cd9493134a20ac03287632ade1f6c216864104f20d541a08077007a033439782972f86078a02bc69313aa265c03a8999280e51b40fe8213006a266ca4989a51256248cab787e30fba20ac03288790756015c2238409269210141b3874d016a31dc019d8552bda0ebc0194075894e17540124057a94e059c4ea81fd1336524c4d2956f0fb621e40038e35000631dcc2a95ed01ba1cbc03a825901320fcc2528056813327544cc940701c208d430f81c502c2203c04c40e181961a04bcd809881bb07f44ea8999280e084c068946d02f2266ca4989a5132e24ac41580650ec655bc3ed8879000e38d421698552bda1cbc03a803d07e6033408a9815021a044400a805702a2610c45695b507520a0cb74405780ae3782066c21301a2035c11d861f0c62058406640d78d02043c30e80cd90de1ec436f403da80e084c068827906aa0bbc1a080cd2a1200f430f8297047503363408207021e4d54c6640cb846e08e430f810e818b2a440c340b193aa2664a179407132e4e4c320882b28c25b5c3ed80b12c863364062818f2de102c66998c031e662aac0cc864f29023cba003c0b1000e04ba058c00710f23af2038c82b2c86115423b88dd05ee0d4a034c07d0a9a45e2003c30b10f202c40349185000d01a603880b110f227544d08943000e08f4034988f06f5001e03880b1000e0c2c43c84412a263444686874b19a102e603294150ed61f6c13b85dd1a8d01c600380708167002c03240b180d2001c18588790006110441f80b108d608242c7950900e21be432086a7133626844d29493128630ec68684872bda61541a280750e5e15e467240b190f201a4003800304a6) (ReplayFast.packedGroup 6 0x6b40668f61006e398c60d8d4306c207dcbd086a9042604147b580d10b8a12740b5400b805610b4213800b1c6a000467d400b80aa00cc01584270016209405c803d001600ac02a8427104a26740fb9457324e111c01781a9282a1f6c3f285dd1e6500be0fb842700060f6c1b998df005e0954a09950f02f25f3c439402f86e606fc1ed94150fb61f94017819923b6520427f839a80ab00f4090805b005700f4011802b0002335c019c4532bd500ae005803d004600ac019806f1d4607dc4ce882508660f9472881bf13aa50543f28999010608bca039239042609245ec40339afa10cc6d8402b801600f4011830b00561104412803300ca50543b580831a7500ce412899d03ee649c01980550106505202ac081182500cea0a803301063c92019c2492a1e03aa015c8251b620194a0a876b010636d2005c03d0046015400080570066000c23d8253085a0c94412812108a660e4a1b82d9021a07d40ff92cb2e2e0c6c18e800b081a106c20990452302487c92a83a106521f3c1b89211123e245c015937b24d100ae2ab802a80af008c0f7805580ae109c02a405b884e00f46c440578046015c0388ea280af008c01e80571d46343c4128069045e016c32188c90cf626644cd94070d52236ca49807314822f9a039cbbb1b6a01b434580731b65016e5c98c4b03ee020202bc0070006015c0118d0f007a008c001805b00e2094c12b4071886638ca02dc023007a0c2c2208c7511922664a0386a900b636d40fb81e680b723244cc86a9280e4dcca1792cb0ec6016c117868b0b920c2c180849d020501be03780cb1c6901be2198d0080b748ac02d8db4807b001c01e803100de109c01e80d6806f008c00380cd1ec2398c6a180d903e2275401b8081045e266c7b5866311b6524c345806d282a01cc7b3406f807a008c0038eb0807b00f4035c47b00ab001c02a403d800e000c01e8057884e220a01ec0231d4600f402b823f0169015e011843300ae31d44648999285e4b2caf5806b13623942035c44700c312740874057804610cc0308e3311922664a1792cb038e015a030c1c7004610cc4128c6900ca015e24e80e6807b00f402b842d084e38d4034854517da00dc0174057807a2094011806b00c234dc02b8c10807b2094037842700e200d4c628077088e572c4fd8a01285e51c49fc86a504ee5b5c01e4071904a000c0b38511012501be412802300d607e4a0a406b845e01a641294f280c3000c12c8c9d16722cd47ad8d3708823044507818111920c2c3f0920b132e26644cd8f5712ca501c9b9942f29261e1ca8282170c7a4b2c0fa80d1095e15842d685bd1eb23d5403497750a4d016e0c0863d042e12bc3c94023800e000c011888280ab000c4414023893a008c219800700aa390c4f68d7880ab008c02a8433000e390a02ac0230866541c011805528b61a040fa84632e6a071c9f883d7086620ac1fb94a709b208bc4ea8065282a265c3b187db19f62f540a094492c26483cb018e390f1a01bc02d94750541015601184332a0e10cc415800307ae118ca2d927f30d2125ca2c81f5020a529c117819b00aa190403086a5155a2acc5578e3b132e26643c7856b0f2255bc03289652b72019e3ee83b080c3516c33f846328b2125cc34858b05ba0384a6a402387ee0c2c220849d00ce008c003808900c201ac10180711a6a0204607406187ee01840dd830b09b220ac05940898936019c011806107ca20ac1fb80030132022429e94bf03d2017c185882b07ee601405980bb860636dcc3b88588133124c24680070376515411c97350ce1019e030950f00cd024e3f2867a80d7338c5e1805983fa0202011c49d023a018402c923507ee008cb8795ea80470f941ae830b07ee06fc07e802305920264185882b07ee35c40594059a46a126c1fb811d0006018402c80bb00be5c3c1f2830b00d6030c0768093232503b61858db730421c1408d40c387ca20ac04481e880d70f9418580071ae20e2407f98f9054601ac07793c1067e0cc433980a90d8e1b242d485bd0f461f2a05dc3e506160fdc0df80fd0176008c36d980706061b1cc1080bf8936069a011c1bf1e82008c0f440bb87ca06fc07e8389054e1ca4011941303d219541934059a46a0d840308493049204741f2830b07ee000c02c970f014e017c0768117017614ec0b587c30f7a21646db811a8177029c12483e506c2124c1858007000635c40808531017e030c15180ef07460e841c6833130e602ecc7b90bb2df1045e05383e506c2124c185963b302a578407793a3051a1c1416940ed8616001c2e280ed0a2605ac0b68d7101166014077826307420e3419f83310ce64e8c0c586c70d921f2cc3a87a30cde0caa077c11908e503b6185963b302a01ac53c919327460a343bf8a1280d707a445683a10f6e11ca02cc36100c2124c124811d07ca0c2c1fb81bf01fa03b4a87822f0c6e016403580ef023e059436d98070606045a08fc2492a1e000c348805907ca06fc07e8493000e040429880bf01860a9c36886d30e522114011822303d903be185963b27ba578408b406b84d206fc2e2806b0a2605ac0b680ef0116601c01487292ff9016612483e529520164c35406b80d60fdc185963b0b8a09a4bdc93dd300221b436387290e561f2c14683cf0ffa1d8c1ba92cb031627cc8c9947108b21a946c585931b1d)))) (q (q (ReplayFast.packedGroup 6 0x26649b989972892248c321800b1006538cb01822f005a369473e80512e5a207cb5281b1292a154c1ae86e70e22627439c8293135e0ed49f78898805b23244cb94492c0657ac4018ac515860504563882504120fdc4cd89a5133250bc321821900020eaca7b845d020a24cc49a89311352243c016803d1d0a13f401f8e86807b23244d088b70002036c2ce86bb027a01ec1a7402d958a2b0c0a08ac7005a4fe4742803d09fa3a1a028ce7d0aa6376a009c01300162f8a01dc03b009b002c746403b8096004c0058be3007623244cc942f280e190c77b96c3155602dc30a96f128c208bc78981791c9e03443ed868b094217f43c38d231e1a12bc3118f1480775b0c1178e7f104a23244cc942f280e265ca2486430d262aac03a86152de20344965876315863a14b01868b0e92348c01d87911d0d004e005800510f2004c023c00b0009004e005804b009a23244cd949313324dcc1218013002a21fc02384612942187c21480511c9e3c847778b1d29c62a6c3549579045e05e44108f1280a323244cd9493133250bc73e8e8d1c5e4fe43548a9b0fb633b4a438e84808f011c747404d8486516c0fa927f020a118ca2c816311922664a17899712ca190c009801506c221fc0268f211dee3c5458e95cf01c602dca3080e501a208bc0bc87db020e17f478684c510aa3c4a026c8c9132e51244b289991d0e39fc5638ac31d1a20c40329603021e1d242b587912b7200ea009c5b9009a18bc0e08012809b0454a2a82048097002c63840479cfa408473f404390f23b8a01fc03d109606d440c403d8fc61f743ba403ba82a019c03240398016002201bc00b083900d600584428067002c9ef403182fa2a6a013c027033900be02181e08057002c2804025908607ca011c2ad01a5002e001800b000e10d419b400b8046002c77980070016000421782a88017001c00584351a21002e00384350252001c438800a804721c4003400b800e002c21a99211b11002e003842f086a3a8c0118007086a002c2fc803500ee08f40fe84391c6a10bc3538999280e1764109821101a205e4c358025000e10d475a40258d1e1e0c2e28a1304c24e8c135402383fa002c00385f9086a10e471a8873266e2664a038615000e10d45f4400b800e10d42178ea30016001c21a88711d7d002e0038435087238d4011800b00b22e52011c1fd000e10d421c8e3518ee232481089991336501c2ec8213042200940688179000e1fc426884a90aaa1a3421a8eb31d263ad491b8a5f0fda1e0c2e285c909ba00e426284471bc20d4429583d92b820a82005c8c91332501c30a8be8800f002c0018edf000e008c0058ee2804701ac005802b0046002cc0d4023801600ac011800b1d5e002c32094bb1d3d008e0058ebd00460f6c0dd800b086608fc231945b2a1e037407e945927e208e40fa867f045e03cc08980a31a3900ae2138ebc8047002c097802300163af400584271d5e002c078402380163af4005842700463abc4018c8329fa3652011c00b0866390421380231d5e320c68e88c900763b3a011c00b084e10cc7208023045e0f5c2318269038e1a2c036802b005e35045a18ca51eca2324072899913423064a0388b701b2167c03e9260805f320c68e88c90282266407280a48047118c0e380e91a82329401188c91332501c108821703ea036411a82431831008e01f8d4080430a9c1e5401f8c92645a005c00b0006001c77080230866109c0058003003e00840178e6117be35fc68380fb093e116406d94d3010639ca017c4270016000c7568021003e002c001802f1a36000c0fe8825324e00c406c849f04ba020c6e64031900630b45df8083284100be0058021084e00ba010c00b003e10cc12680510006008468d402b833622d426298df072217f2010c427104a000c5f7848d0c2a23644fa8061109d007e21984270016000c01582490042007c7308d7f08b262b4055923b13fa52fc29e822f134a39ac6ec950f1ab6395a00fc00b00560084213800b000e000c00f803101d6534a018c00b084e001c001801f04920f941b084330c9e0664a87808707f21624a5f847900be601405d80ee804309241f284270006037401a80b1014e08bc0188f6300423832018c00307fa3a72015c02b084e002c017c0070006007c68d8825000600bc6518db9100606b40cf402f8006572c5008c812fc2364a015c4330016093400580031a36109c00580031d5a002c003821d0056090c21388250006320474e8af114125bd4aa8957900fe27ec2df8ecc805710cc1218361084e000c1eb81c708c649fca2a84d928b2125c088802b015a00c46518181013500ae134802b032600ba015d4652eda5d1c01540318006558c640402f80061874c6f83d307220e340178097008e012a017c02b01ea052c02685fd0cae09fcc00852080576454173402381ee002e0038023001600c2011c0070046002c0668ebf000e008c01e800b005e00ac0e584271cc6350c0fb89d5010202344cc899b1836501c9b9942f0d5226941b08249297e14f4b3982131ed63d9c70780d101be020c2e28d5b00a621444948062805f36ec213802e8057002c0038031000e00f4005802b084e00bc21680031aa238d40fb80af01023092017cce30002371a015c00b007a008c0038ca71b7600ac23d80c48057002c003803d004636ec4ea8999280e) (q (ReplayFast.packedGroup 6 0x187430f98df0ace0df41c984cd00ee1a2c3fb80810f7a03e2010c45f07ba011c32794a9021200ccb3d400f893a0094007801506ba0f7422f8879108e011c014803b31ca09a433a84e7061a10ac20d84130a3253d4c6f96a9060a294c01086c931ba0cb4330403bb1ca09a43de87a70f6e21b417682f5053e0254050848f00d201043b180490d4e03440a28011133217444af942f2596213c6ae82952ce900a6014867509ce0c3420d841331be06aa014c7bd0f4e1edc28e82ed05ea0a7c01d4025893a117c00a83dd037e486432794a9001e09a41ae8047004a09d40df864f03da065c029889f108e579c2158028804b193cb3d9377037e021413488470f7a1e9cbaf851d0b2e66a4145866b01fe2e8c3fb95150b0a0a3c8ec9167026e4772007c49d001d00862eb868b01ea64f2007c021002a0d741ee845f10f2211c0238025008a0f740078504808b55fc20c841b082601d4c6f85fb02924cbc182400f808e55fc22f83dd06ba1ef4c6397090f4e1edc28e800f008a0bcc0b7829f03ae1fdc3458123008100962eb884700c219d4273830d0832106c20980c129ea637c18281ab0d9263740128a530d165214330406184d2211c3b187bd0f4e1edc28e82ed05ea0a7414f803b012a02842478041006e5a6c02494850bf618d43538999285e1aa49658f128093069ca8a816a808309a42eb868b0efe1de42cb938100f900ee01d87f708261d540eb94f531be1e2cca283a6807709a42eb868b0efe1de402085972702069c03d92188043127422f801507ba06fc32794a906ba011c0f6967b00420424019c4cd0d160f2c20987f6804305e401084e700d60c32010c76313aa216c03240158932127400a836108be011c010816905125e0401998df14ee0b32010c879002a00ec22f836104d2011c0248e5d00420184186841301820f2c4d593c28043005401d804710f2117c024853106c20184186807f0826204c01040618ec61edcb238e01104a0192024c45f06c2011c27380bf0f7a104c0b58a63079500ee22f8361108e011c345803b05fe117c1b085d70092186430e861f31be01e43d6807f082e01b2024c68b0b8a117c13485d7008e28b4024862b0c6207240e18061031663743ea82d1017d0126516868b0b8a0d8422f82690bae011c90c8919009206740b98175079e18a440985750b2e0c3c18680710f9500ee2e28269108e06fc3279131113e1d5c02795e70052062c0b580c7034d005624e8015010601bc01d40838d4609446738ba5068e5572037c49d108e020a00ac0470d46005407f806f04a2126c22f80470fee104c03894f531be0f2c0b4944f09ce1d8c3de87b70b0e591c269406f802a127401dc0470c9e05a407f8847093659ec0df81ed08be011c3fb84e708261d543de94f507961e2cca2952a802b1274345845f108e011c04180150c3e18c40b4806131ba00ec48c975f02925854182826a802b211c24d845f2432020c34585d7002a01bcc6f83cb079e2464409822c80df117c90c82690826105c037830d010f00cc166406f808e5e042cb8ccf102601ba041c68b08be09a42eb8047037e193c02796cd2bce486404180912ebe51f2041c45f037e4864b3d81ed04d2011caaa98a7015218a440983cb2c2a165c13584230842042a040c49d0f5a141203fc49d0f5a0c3203ec37f2432109403dc62b05a101debb78a3480e755fc039866d0cde01d42fd814914964cbc0ba962280eb63741c9999d2df61092039d57f099101c6209839f079501be023803509361eb403c830d0fee01b62a781a680d70304b0a40698c8618fc6204067837659da031d2c725ea0abc15a82b725564544171931280bf015402f4061aeae5d640e183ce80bf334c69584b71a5d011e43f804680b73c8402cceed1322368202bc0071e390156690845b19a5014e04786c0808f002c0234015895612b42f28014808f0144214804680a3002c685404d807233d2025c6e300320bea023c019001100f600c8d0a80770dfca77401d8c8606b49f688c88033007400c803d003a00ea01eceaf003b002c00e803d2a9a002c43c8e8e8087004c6c6403f90fe001e0038e8d10f208bc00380691d1d00f60058e7e8077553c021402d8016360a015c02b007a2f8a015c87f06c208bc01f9337133626944cb803d0c6e174c349802b005a092401d8047036e201caec8985020a54c443c86371e423c343f296012bb5011e43c8eee80774cdc4cc86372d7600ec776402d90fe4cdc4cd9493005a58f4638402d990e5bcc507402b90fe0d84117803f266e2664a0381f7007a00b443c8047049206fc21483df2ce6084c0bc80d10a7a59ac01587ad034e390401d8e4e808f011c51493471e41011e99b8999281200ec647403f803a00f6213802d90f200b4117800b10fe4cdc4cc8ef51dee00eea17812a805b21fc016800b045e21e4aa7803a805b002c00ec0131b0500666ca80138016001443c887f005a00740058019002500b6005801330663bdc00e8013306600b201dd4a71e410066c1980191d1d00b677a84b32bd500662599236801b003400c8026803b004c11f945b0376118c11c945907be09a443f800b003a08bc99b8999280e0e7411f81bb08c64fc4b9a83df04d260cc100817903da0c241c298de8027011c43c887f009a004c0058e8e802700ec00983f7009623244cd9493134a) (ReplayFast.packedGroup 5 0x122421240118492002419c808b0b8a0d840b58533008e008400a81a70282031c099802880130024006800b004a339a004c49906c2002400880158492011c005804e8023092402380210856139c00a93ad0771002624c824906c2011c21b864f10fe00241dc969b0bf6002c02381472ebd0026023887f028e00440cc8009265a006a004c00f0011006e0a084990c9e066400081912fbe21fc440800d009612340a0864f04921d5c0cc8001032e123c43c8361008e10dcb4d8191004e21fc0a383ad006e20543de87a705161afc333866b0cda00bc21284e50052161200ac047004210ac08084e68023003400883e519cd00460a0888110fe0d840068249008e296421b8cf719ea33c40338cef001e33342cc863f19d221e467c845b101262a2006c87f008e00d4006800f1102109c01c8d2a801b002c43c8047008a015c00680bd2bc24eb424c83b8801b050400a836100660114246804700420034156887f00ae092421b801b00aa0184008838107060684298800100760c44024848f0e8a109437d866d252e0a2c01e40498282003400a8033008a123402b82ad00360154390804706c221fc124843700220e041c1977d0a620004188816d091e12642129065009219b4017864f1dd101861d695bc8037011c298801a80af0d8415682490b8a01840b6981506c201840228015001a27040a0800110fe092424c8057019e1fe202ac36100a901861568361001a022c022809f0036005402a80610e8a1bec02b406186c20054006808b008a006c02a887f2d1a015e0a0800110fe0d841248047004212643db80cf007a4a5a02ac49910b1011600a800d008900560068361055a092402380150041014e02a8d2e80771f0c0ac89c0801b0504000887f06c20ab412480470932013c006804900a621643e1803b02d605bc063813329ad00ee0a080cf0075014e02382ad054901263fc803d055a5eccc158062808b011c010824906c2069a020c03f007100f60058003045e1f9402b403b865a143c0f44033808e00840d28034800300cc0008a5c80672b6c011c49d0936011c010826704c60c3424c849b04c609943db82ed00462a7a018c17f0426035401840298282099cb634005800a342a00dc265002e0a8a006c01b011600340f440178492011c1f4835b0a7a02740068029246662ac97c400d8282005c006402985e64da41754025807e0022010ccfb004233ec01290350002414471a402599f6000471a800f04990086009824c802b5e04043400f801621fc746800f108e001a007c00b001e011c717400f801e211c01e400f8d6e1274023800f2afe00541ae83dd08be211c010804500e6))) (q (ReplayFast.packedGroup 4 0x7602d8c8e8037011c0104019987a323c6438c9100265d8200ac14109f90036003800d001612340098d1d002a20941219735008e0024401803529e6555ca50822f0fb6187c0c640078c8200540048007001e002c00bc7611891001e0068015001e001c412800b11922af4032899b0f1a1d8c4d283610b8a1f2c39798551cf9001e007801500b227544cd9493134a265c003864110061a5c40e881f0fb651f400b8dc91b5a231c27b95ed0b8a35d427a83e3217d005e00389d5133626943208803103a1f6ca3e881f2926265c34b8991035a007479d801f09ea13b4703898507c6157a00ac8811dc2002400a800b1921005600a800b1a5e004c6d14015801e011c01081ad1192265c4cc899b1246501c4d29493001634bc00c83b303ee59cc1fb8b1b163e00c4777400d801a002c789400d801a2204766400d801a005c00d801519b9006e0218017801e26440058ee6802b004c68a40119a4a004c6ce400d9102002465e8cbf1886003c0098c97133a313a004c00906b6220404e97a30016005c2ef800f008234aa004c00d11020024093800b009a00ac67340098012002c01140098282092400480110932033a008c14100121a2c299864f0b8a220443f8361001a092419c816b011600441f283df03be520402e87d50192012c24798750052) (q (ReplayFast.packedGroup 3 0x5479088c913321aa40064015802600b4007801b034a002c000800913220062002c00f00360694005800100120064009802d132234ba000c013005a0014007801b034a002c0008017003a34b46978053174a5af49a6936b0c2234a40fa859d1a4e0054692401d802e004c016801b034a002c0fb801d18024d345ff401d802600b40fb801b0016036410988cf27264cd47474017801e002c73e400580660012009c01300a1004623d800580160012003c00310be220c00d885f0c82002c001800f002e017c00e89d5007e20944cc867b0d521f6c003801f1b3200445db947d292a366a00fc9d51332501cbb18a4117e9) (ReplayFast.packedGroup 1 0xc000800b1d15000600580111d0221e4009800f003606940058001001200140038eee800b003c00d81a5001600040048019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40056 : (runProg 6 (evenMask 217) (s40056,get4 s40056 0) p40056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2192 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [18] [40, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [30] [40, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [54] [40, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h26 h28 h30 h46 h60 h64 h78 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s40056 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u60 (R u43 Z3002 43) 60),Z6138,(R u1 Z3 1)⟩,⟨(R u45 Z633 45),Z3885,Z7159,(R u45 Z633 45)⟩,⟨(R Z1488 u30 30),(R Z4837 u26 26),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u43 Z2213 43),(R Z5351 u26 26),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z161,(R u128 (R u120 Z3310 120) 128),Z6372,Z161⟩,⟨Z924,(R (R Z4198 u23 23) u87 87),(R Z7401 u28 28),Z924⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z4974 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2327 109),(R (R (R Z5511 u23 23) u26 26) u87 87),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z298 u78 78),Z3517,(R Z6732 u16 16),(R Z298 u78 78)⟩,⟨(R Z1089 u87 87),(R Z4422 u26 26),(R Z7744 u28 28),(R Z1089 u87 87)⟩,⟨Z1866,(R Z5091 u78 78),Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R Z5612 u26 26),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z472,Z3713,(R Z6924 u16 16),Z472⟩,⟨Z1302,Z4703,Z1302,Z1302⟩,⟨Z2043,Z5221,Z2043,Z2043⟩,⟨(R u120 Z2773 120),Z5759,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R u60 (R Z3078 u28 28) 60) u64 64),Z6204,(R u65 Z29 65)⟩,⟨(R Z748 u16 16),Z4008,(R Z7300 u16 16),(R Z748 u16 16)⟩,⟨Z1509,Z4861,Z1509,Z1509⟩,⟨(R u107 Z2232 107),Z5389,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3373,Z6442,Z186⟩,⟨Z982,Z4274,Z7432,Z982⟩,⟨Z1678,Z5006,Z1678,Z1678⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5531 u23 23) u87 87),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z350 u87 87),Z3561,(R Z6776 u16 16),(R Z350 u87 87)⟩,⟨(R Z1116 u30 30),Z4474,Z7834,(R Z1116 u30 30)⟩,⟨Z1889,(R (R Z5115 u26 26) u78 78),Z1889,Z1889⟩,⟨(R u113 Z2604 113),(R Z5652 u26 26),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z508 u78 78),Z3764,Z6959,(R Z508 u78 78)⟩,⟨(R u94 Z1350 94),(R Z4753 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R Z2072 u56 56),(R Z5245 u26 26),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u120 Z2821 120),Z5801,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z3150 109),(R (R Z6256 u16 16) u28 28),(R u65 Z62 65)⟩,⟨Z810,Z4076,(R Z7330 u16 16),Z810⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z4912 u78 78),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z5429 u23 23) u87 87),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3420,(R Z6546 u28 28),(R u65 Z226 65)⟩,⟨Z1008,Z4352,Z7507,Z1008⟩,⟨Z1772,Z5035,Z1772,Z1772⟩,⟨(R u49 Z2499 49),(R (R Z5551 u23 23) u87 87),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z378 u16 16),Z3618,(R Z6819 u28 28),(R Z378 u16 16)⟩,⟨Z1144,Z4536,Z1144,Z1144⟩,⟨Z1962,(R Z5146 u78 78),Z1962,Z1962⟩,⟨(R u120 Z2667 120),Z5682,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u107 Z551 107),Z3818,(R Z6998 u28 28),(R u107 Z551 107)⟩,⟨Z1394,Z4782,Z1394,Z1394⟩,⟨(R u120 Z2089 120),Z5270,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u120 Z2882 120),Z5974,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3232 u64 64),Z6306,(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4140 u26 26) u78 78),(R (R Z7356 u16 16) u28 28),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1601,Z4947,Z1601,Z1601⟩,⟨(R u45 Z2310 45),Z5459,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z267,Z3464,Z6638,Z267⟩,⟨Z1030,(R (R Z4387 u23 23) u87 87),Z7618,Z1030⟩,⟨(R u107 Z1828 107),(R Z5071 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2521 113),(R (R Z5580 u23 23) u87 87),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z397,Z3675,Z6874,Z397⟩,⟨(R u120 Z1247 120),Z4592,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨Z1992,(R Z5176 u78 78),Z1992,Z1992⟩,⟨Z2731,Z5716,Z2731,Z2731⟩⟩,⟨⟨Z606,Z3863,(R Z7066 u16 16),Z606⟩,⟨Z1447,Z4812,Z1447,Z1447⟩,⟨Z2175,(R (R Z5330 u23 23) u87 87),Z2175,Z2175⟩,⟨Z2952,Z6050,Z2952,Z2952⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u43 Z3018 43),Z6150,(R u1 Z11 1)⟩,⟨(R u109 Z660 109),(R Z3980 u78 78),Z7164,(R u109 Z660 109)⟩,⟨Z1492,Z4843,Z1492,Z1492⟩,⟨(R u43 Z2218 43),Z5362,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z167,Z3320,Z6386,Z167⟩,⟨Z930,Z4216,Z7411,Z930⟩,⟨(R u94 Z1652 94),(R Z4981 u26 26),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2358 109),(R (R (R Z5515 u23 23) u26 26) u87 87),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z321 u23 23),Z3524,Z6743,(R Z321 u23 23)⟩,⟨(R Z1094 u87 87),(R Z4432 u26 26),(R Z7755 u28 28),(R Z1094 u87 87)⟩,⟨Z1875,(R Z5101 u78 78),Z1875,Z1875⟩,⟨(R u113 Z2557 113),(R Z5619 u26 26),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z483 u26 26),Z3719,(R Z6928 u16 16),(R Z483 u26 26)⟩,⟨Z1335,Z4732,Z1335,Z1335⟩,⟨Z2048,(R (R Z5225 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2780,Z5766,Z2780,Z2780⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u45 Z3113 45),Z6222,(R u65 Z34 65)⟩,⟨Z755,Z4012,(R Z7304 u16 16),Z755⟩,⟨(R u94 Z1547 94),Z4870,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u107 Z2236 107),Z5406,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,Z3382,Z6502,Z190⟩,⟨Z986,Z4295,(R Z7450 u28 28),Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R Z5535 u23 23) u87 87),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z354,Z3578,Z6787,Z354⟩,⟨Z1127,Z4492,Z7846,Z1127⟩,⟨(R u109 Z1918 109),(R (R Z5121 u26 26) u78 78),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),Z5658,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z512,Z3771,Z6966,Z512⟩,⟨Z1357,(R Z4757 u78 78),Z1357,Z1357⟩,⟨Z2076,Z5252,Z2076,Z2076⟩,⟨(R u120 Z2869 120),Z5822,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3163,(R Z6265 u16 16),(R u65 Z66 65)⟩,⟨Z820,Z4092,(R Z7337 u16 16),Z820⟩,⟨Z1573,(R Z4924 u26 26),Z1573,Z1573⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z5435 u26 26),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩⟩,⟨⟨(R u65 Z233 65),Z3436,(R Z6558 u28 28),(R u65 Z233 65)⟩,⟨Z1018,(R (R (R Z4372 u23 23) u26 26) u87 87),Z7550,Z1018⟩,⟨Z1778,Z5049,Z1778,Z1778⟩,⟨(R u113 Z2507 113),(R (R Z5558 u23 23) u87 87),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z382,Z3633,(R Z6842 u28 28),Z382⟩,⟨Z1215,Z4554,Z1215,Z1215⟩,⟨(R Z1968 u46 46),(R Z5150 u78 78),(R Z1968 u46 46),(R Z1968 u46 46)⟩,⟨(R u49 Z2682 49),Z5692,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u107 Z558 107),Z3825,Z7024,(R u107 Z558 107)⟩,⟨Z1404,Z4789,Z1404,Z1404⟩,⟨Z2093,Z5283,Z2093,Z2093⟩,⟨(R u128 (R u120 Z2886 120) 128),Z5997,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u128 Z3241 128),Z6320,(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4150 u78 78),(R Z7370 u16 16),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,Z4955,Z1611,Z1611⟩,⟨(R u109 Z2314 109),Z5475,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z272,Z3489,Z6674,Z272⟩,⟨Z1035,(R (R Z4397 u23 23) u87 87),Z7624,Z1035⟩,⟨Z1838,(R Z5076 u78 78),Z1838,Z1838⟩,⟨(R u49 Z2525 49),(R Z5592 u26 26),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z402,Z3683,Z6886,Z402⟩,⟨Z1267,Z4624,Z1267,Z1267⟩,⟨Z2006,(R Z5186 u78 78),Z2006,Z2006⟩,⟨Z2752,Z5727,Z2752,Z2752⟩⟩,⟨⟨Z612,Z3873,Z7076,Z612⟩,⟨Z1456,(R (R Z4816 u23 23) u87 87),Z1456,Z1456⟩,⟨Z2192,(R (R Z5334 u23 23) u87 87),Z2192,Z2192⟩,⟨Z2963,Z6082,Z2963,Z2963⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u107 Z3044 107),Z6162,(R u65 Z21 65)⟩,⟨(R (R (R Z694 u16 16) u30 30) u46 46),Z3988,(R Z7180 u16 16),(R (R (R Z694 u16 16) u30 30) u46 46)⟩,⟨(R u94 Z1496 94),Z4849,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2223 43),Z5373,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z176,Z3324,Z6406,Z176⟩,⟨Z934,Z4236,Z7418,Z934⟩,⟨Z1659,(R Z4990 u26 26),Z1659,Z1659⟩,⟨(R Z2381 u78 78),(R (R Z5521 u23 23) u87 87),(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨Z331,Z3546,(R Z6765 u16 16),Z331⟩,⟨Z1099,(R Z4448 u26 26),(R Z7760 u28 28),Z1099⟩,⟨Z1880,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1880,Z1880⟩,⟨(R u49 Z2576 49),(R Z5627 u26 26),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z489,Z3739,(R Z6936 u28 28),Z489⟩,⟨(R u94 Z1340 94),Z4739,(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨Z2053,(R (R Z5229 u23 23) u87 87),Z2053,Z2053⟩,⟨Z2804,Z5774,Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u45 Z3121 45),(R Z6238 u16 16),(R u1 Z38 1)⟩,⟨Z767,Z4048,(R (R Z7310 u16 16) u28 28),Z767⟩,⟨(R u94 Z1554 94),Z4882,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u107 Z2240 107),(R (R Z5419 u23 23) u87 87),(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3393,Z6514,(R u1 Z195 1)⟩,⟨Z992,(R (R Z4314 u23 23) u87 87),Z7468,Z992⟩,⟨Z1742,Z5019,Z1742,Z1742⟩,⟨(R u128 Z2481 128),(R (R Z5541 u23 23) u87 87),(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨Z360,Z3606,Z6794,Z360⟩,⟨Z1131,Z4510,Z1131,Z1131⟩,⟨(R u109 Z1931 109),(R Z5127 u78 78),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u60 Z2636 60),Z5665,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R u43 Z522 43),Z3794,(R Z6972 u28 28),(R u43 Z522 43)⟩,⟨Z1375,(R Z4767 u78 78),Z1375,Z1375⟩,⟨Z2080,Z5258,Z2080,Z2080⟩,⟨(R u128 (R u120 Z2874 120) 128),Z5903,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6272 u16 16),(R u65 Z70 65)⟩,⟨(R Z825 u78 78),Z4115,(R Z7341 u16 16),(R Z825 u78 78)⟩,⟨Z1579,Z4932,Z1579,Z1579⟩,⟨(R u107 Z2273 107),Z5443,(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨Z247,Z3452,Z6610,Z247⟩,⟨Z1022,(R (R Z4376 u23 23) u87 87),(R Z7568 u28 28),Z1022⟩,⟨Z1782,(R (R (R Z5059 u23 23) u78 78) u87 87),Z1782,Z1782⟩,⟨(R u113 Z2511 113),(R (R Z5565 u23 23) u87 87),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z387,Z3641,(R Z6846 u28 28),Z387⟩,⟨(R (R Z1224 u23 23) u56 56),Z4566,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z1981,(R Z5156 u78 78),Z1981,Z1981⟩,⟨(R u49 Z2700 49),Z5701,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R Z587 u16 16),Z3848,Z7031,(R Z587 u16 16)⟩,⟨Z1410,Z4794,Z1410,Z1410⟩,⟨Z2102,Z5302,Z2102,Z2102⟩,⟨(R u49 Z2908 49),Z6006,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u128 (R u120 Z3292 120) 128),Z6334,(R u65 Z130 65)⟩,⟨(R Z905 u26 26),(R Z4166 u78 78),(R Z7375 u16 16),(R Z905 u26 26)⟩,⟨(R Z1620 u87 87),(R (R (R Z4966 u23 23) u26 26) u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u109 Z2319 109),Z5482,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z283,Z3496,Z6702,Z283⟩,⟨Z1039,(R (R Z4402 u23 23) u87 87),(R Z7647 u28 28),Z1039⟩,⟨Z1850,(R Z5080 u78 78),Z1850,Z1850⟩,⟨(R u49 Z2529 49),(R Z5599 u26 26),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3690,Z6897,(R u1 Z414 1)⟩,⟨(R Z1279 u26 26),Z4648,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2020,Z5197,Z2020,Z2020⟩,⟨(R Z2757 u56 56),Z5738,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z616,Z3877,(R Z7085 u28 28),Z616⟩,⟨(R Z1463 u124 124),(R (R Z4824 u23 23) u87 87),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨Z2199,(R Z5340 u26 26),Z2199,Z2199⟩,⟨Z2991,Z6110,Z2991,Z2991⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u60 Z3073 60) u64 64),Z6182,(R u65 Z25 65)⟩,⟨Z724,(R Z3997 u26 26),(R Z7294 u16 16),Z724⟩,⟨(R u94 Z1500 94),Z4857,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u107 Z2227 107),Z5377,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3328,Z6426,Z181⟩,⟨(R Z959 u23 23),Z4251,(R Z7424 u28 28),(R Z959 u23 23)⟩,⟨(R u128 (R u94 Z1664 94) 128),Z4997,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5525 u23 23) u87 87),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z344,Z3555,(R Z6771 u16 16),Z344⟩,⟨Z1107,(R Z4464 u26 26),(R Z7766 u28 28),Z1107⟩,⟨Z1885,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1885,Z1885⟩,⟨(R u49 Z2588 49),(R Z5641 u26 26),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z501,Z3759,Z6943,Z501⟩,⟨(R u94 Z1346 94),Z4746,(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨Z2060,(R Z5235 u26 26),Z2060,Z2060⟩,⟨(R u120 Z2815 120),Z5788,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u109 Z3141 109),(R Z6248 u16 16),(R u1 Z42 1)⟩,⟨Z775,(R (R Z4065 u23 23) u87 87),(R Z7325 u16 16),Z775⟩,⟨(R u94 Z1563 94),Z4896,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u43 Z2244 43),(R (R Z5423 u23 23) u87 87),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3412,(R Z6538 u28 28),(R u1 Z206 1)⟩,⟨Z999,Z4324,Z7480,Z999⟩,⟨Z1768,Z5027,Z1768,Z1768⟩,⟨(R u49 Z2492 49),(R (R Z5545 u23 23) u87 87),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z372,Z3614,Z6802,Z372⟩,⟨Z1137,Z4515,Z1137,Z1137⟩,⟨Z1953,(R Z5139 u78 78),Z1953,Z1953⟩,⟨(R Z2651 u56 56),Z5675,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u107 Z542 107),Z3811,(R Z6994 u28 28),(R u107 Z542 107)⟩,⟨Z1387,Z4772,Z1387,Z1387⟩,⟨(R u120 Z2085 120),Z5263,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2878 120),Z5962,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u128 (R u94 Z3200 94) 128),(R Z6286 u16 16),(R u1 Z89 1)⟩,⟨(R Z829 u78 78),(R Z4126 u78 78),(R Z7348 u16 16),(R Z829 u78 78)⟩,⟨Z1588,Z4942,Z1588,Z1588⟩,⟨(R u45 Z2306 45),Z5453,(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z261,Z3458,Z6618,Z261⟩,⟨Z1026,(R (R Z4380 u23 23) u87 87),(R Z7589 u28 28),Z1026⟩,⟨(R u107 Z1815 107),(R Z5063 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2516 113),(R (R Z5572 u23 23) u87 87),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z392,Z3656,Z6867,Z392⟩,⟨(R u120 Z1243 120),Z4584,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z1988,(R Z5166 u78 78),Z1988,Z1988⟩,⟨(R u113 Z2719 113),Z5710,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z593,Z3859,(R Z7056 u16 16),Z593⟩,⟨Z1441,Z4802,Z1441,Z1441⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5313 u23 23) u87 87),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2942,Z6022,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z152,(R u128 (R u120 Z3299 120) 128),Z6358,Z152⟩,⟨Z920,(R Z4184 u78 78),(R Z7388 u16 16),Z920⟩,⟨(R Z1624 u87 87),(R (R Z4970 u23 23) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 Z2323 109),Z5498,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3503,(R Z6721 u28 28),(R Z294 u78 78)⟩,⟨(R Z1063 u23 23),(R (R Z4415 u23 23) u87 87),Z7683,(R Z1063 u23 23)⟩,⟨Z1859,(R Z5087 u78 78),Z1859,Z1859⟩,⟨(R u113 Z2549 113),(R Z5608 u26 26),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z459,Z3707,(R Z6918 u16 16),Z459⟩,⟨Z1286,Z4686,Z1286,Z1286⟩,⟨Z2032,(R (R Z5208 u23 23) u87 87),Z2032,Z2032⟩,⟨(R u120 Z2763 120),Z5753,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u45 Z625 45),Z3881,Z7103,(R u45 Z625 45)⟩,⟨Z1477,(R Z4829 u26 26),Z1477,Z1477⟩,⟨Z2204,(R Z5345 u26 26),Z2204,Z2204⟩,⟨(R Z2995 u124 124),Z6120,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u60 (R u43 Z3005 43) 60),Z6140,(R u1 Z4 1)⟩,⟨(R u45 Z634 45),Z3886,Z7160,(R u45 Z634 45)⟩,⟨(R Z1489 u30 30),Z4839,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2214 43),Z5353,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z162,(R u128 (R Z3313 u124 124) 128),Z6374,Z162⟩,⟨Z926,(R (R Z4199 u23 23) u87 87),Z7405,Z926⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z4977 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2328 109),(R (R (R Z5512 u23 23) u26 26) u87 87),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z299 u78 78),Z3519,Z6733,(R Z299 u78 78)⟩,⟨(R Z1090 u87 87),(R Z4426 u26 26),(R Z7748 u28 28),(R Z1090 u87 87)⟩,⟨Z1867,(R Z5093 u78 78),Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R Z5615 u26 26),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z474,Z3715,(R Z6925 u16 16),Z474⟩,⟨Z1304,Z4704,Z1304,Z1304⟩,⟨Z2044,(R (R (R Z5222 u23 23) u26 26) u87 87),Z2044,Z2044⟩,⟨(R u120 Z2774 120),Z5760,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3105,Z6206,(R u65 Z30 65)⟩,⟨(R Z749 u16 16),Z4009,(R Z7301 u16 16),(R Z749 u16 16)⟩,⟨Z1510,Z4866,Z1510,Z1510⟩,⟨(R u107 Z2233 107),Z5391,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3375,(R Z6456 u28 28),Z187⟩,⟨(R Z983 u87 87),Z4276,(R Z7447 u28 28),(R Z983 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5007,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2435,(R (R Z5532 u23 23) u87 87),Z2435,Z2435⟩⟩,⟨⟨(R Z351 u87 87),Z3572,Z6779,(R Z351 u87 87)⟩,⟨(R u94 Z1123 94),Z4476,Z7838,(R u94 Z1123 94)⟩,⟨Z1890,(R (R Z5117 u26 26) u78 78),Z1890,Z1890⟩,⟨(R u113 Z2605 113),Z5653,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z509,Z3765,(R Z6961 u28 28),Z509⟩,⟨(R u94 Z1351 94),(R (R (R Z4754 u23 23) u78 78) u87 87),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R Z2073 u56 56),(R Z5246 u26 26),(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R Z2839 u87 87),Z5805,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z3151 109),(R Z6261 u16 16),(R u65 Z63 65)⟩,⟨Z811,Z4080,(R Z7332 u16 16),Z811⟩,⟨(R u94 (R Z1570 u78 78) 94),(R Z4913 u78 78),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R u43 Z2249 43),(R (R Z5430 u23 23) u87 87),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z227 65),Z3432,(R Z6550 u28 28),(R u65 Z227 65)⟩,⟨(R Z1013 u28 28),(R (R (R Z4369 u23 23) u26 26) u87 87),(R Z7525 u28 28),(R Z1013 u28 28)⟩,⟨Z1774,Z5040,Z1774,Z1774⟩,⟨(R u49 Z2500 49),(R (R Z5553 u23 23) u87 87),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R Z379 u16 16),Z3619,Z6823,(R Z379 u16 16)⟩,⟨Z1201,Z4548,Z1201,Z1201⟩,⟨(R Z1964 u46 46),(R Z5147 u78 78),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨(R u120 Z2673 120),Z5686,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u107 Z554 107),Z3820,(R Z6999 u28 28),(R u107 Z554 107)⟩,⟨Z1395,Z4783,Z1395,Z1395⟩,⟨Z2090,Z5271,Z2090,Z2090⟩,⟨(R u128 (R u120 Z2883 120) 128),Z5978,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3234 u64 64),(R Z6310 u28 28),(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4142 u78 78),(R (R Z7357 u16 16) u28 28),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,Z4950,Z1604,Z1604⟩,⟨(R u45 Z2311 45),Z5463,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z268,Z3465,Z6642,Z268⟩,⟨Z1031,(R (R Z4388 u23 23) u87 87),Z7620,Z1031⟩,⟨(R u107 Z1830 107),(R Z5072 u78 78),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2522,(R (R Z5586 u23 23) u87 87),Z2522,Z2522⟩⟩,⟨⟨Z399,Z3677,Z6875,Z399⟩,⟨(R Z1248 u87 87),Z4596,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z1993,(R Z5177 u78 78),Z1993,Z1993⟩,⟨Z2734,Z5720,Z2734,Z2734⟩⟩,⟨⟨Z608,Z3864,Z7068,Z608⟩,⟨Z1450,(R (R (R Z4813 u23 23) u26 26) u87 87),Z1450,Z1450⟩,⟨(R Z2176 u46 46),(R (R Z5331 u23 23) u87 87),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u60 Z2957 60),(R Z6064 u28 28),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u107 Z3037 107),Z6154,(R u1 Z18 1)⟩,⟨(R u109 Z663 109),Z3981,(R Z7175 u16 16),(R u109 Z663 109)⟩,⟨(R u94 Z1493 94),Z4844,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2219 43),Z5363,(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z172,Z3321,Z6390,Z172⟩,⟨Z931,Z4220,(R Z7413 u28 28),Z931⟩,⟨(R u94 Z1654 94),(R Z4982 u26 26),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2360 109),(R (R (R Z5516 u23 23) u26 26) u87 87),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R Z323 u23 23),Z3525,Z6758,(R Z323 u23 23)⟩,⟨Z1095,(R Z4434 u26 26),(R Z7756 u28 28),Z1095⟩,⟨Z1876,(R (R (R (R Z5102 u23 23) u26 26) u78 78) u87 87),Z1876,Z1876⟩,⟨(R u113 Z2558 113),(R Z5620 u26 26),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z484 u26 26),Z3722,(R Z6930 u16 16),(R Z484 u26 26)⟩,⟨Z1337,Z4734,Z1337,Z1337⟩,⟨Z2049,(R (R Z5226 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2785,Z5767,Z2785,Z2785⟩⟩⟩,⟨⟨⟨Z35,(R u45 Z3115 45),Z6226,Z35⟩,⟨Z756,Z4016,(R Z7305 u16 16),Z756⟩,⟨(R u94 Z1549 94),Z4875,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2237 107),Z5407,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z192,Z3388,Z6504,Z192⟩,⟨(R Z988 u87 87),Z4296,(R Z7451 u28 28),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5013,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u128 Z2475 128),(R (R Z5536 u23 23) u87 87),(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨Z356,Z3589,Z6788,Z356⟩,⟨Z1128,Z4494,Z7849,Z1128⟩,⟨(R u109 Z1924 109),(R (R Z5122 u26 26) u78 78),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),Z5662,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3773,Z6967,(R u43 Z516 43)⟩,⟨Z1360,(R Z4758 u78 78),Z1360,Z1360⟩,⟨Z2077,Z5253,Z2077,Z2077⟩,⟨(R u128 (R u120 Z2871 120) 128),Z5827,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3179 u46 46) u64 64),(R Z6266 u16 16),(R u65 Z67 65)⟩,⟨Z821,Z4100,(R Z7338 u16 16),Z821⟩,⟨Z1575,Z4926,Z1575,Z1575⟩,⟨(R u107 Z2269 107),(R Z5437 u26 26),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z237 65),Z3437,(R Z6562 u28 28),(R u65 Z237 65)⟩,⟨Z1019,(R (R Z4373 u23 23) u87 87),Z7552,Z1019⟩,⟨Z1779,Z5050,Z1779,Z1779⟩,⟨(R u113 Z2508 113),(R (R Z5560 u23 23) u87 87),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z383,Z3635,(R Z6843 u28 28),Z383⟩,⟨Z1218,Z4556,Z1218,Z1218⟩,⟨Z1975,(R Z5151 u78 78),Z1975,Z1975⟩,⟨(R u49 Z2687 49),Z5693,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z565,Z3830,Z7025,Z565⟩,⟨Z1407,Z4790,Z1407,Z1407⟩,⟨(R u120 Z2094 120),Z5284,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u120 Z2889 120),Z5998,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u128 Z3244 128),Z6322,(R u65 Z126 65)⟩,⟨Z883,(R Z4152 u78 78),(R Z7371 u16 16),Z883⟩,⟨Z1614,Z4960,Z1614,Z1614⟩,⟨(R u109 Z2315 109),Z5476,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z273,Z3491,Z6678,Z273⟩,⟨Z1036,(R (R Z4398 u23 23) u87 87),Z7627,Z1036⟩,⟨Z1840,(R Z5077 u78 78),Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R Z5593 u26 26),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z403,Z3684,Z6888,Z403⟩,⟨(R Z1275 u26 26),Z4628,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2008,(R Z5192 u78 78),Z2008,Z2008⟩,⟨Z2754,Z5731,Z2754,Z2754⟩⟩,⟨⟨Z613,Z3874,Z7077,Z613⟩,⟨Z1460,(R (R Z4818 u23 23) u87 87),Z1460,Z1460⟩,⟨Z2193,(R (R Z5335 u23 23) u87 87),Z2193,Z2193⟩,⟨(R Z2971 u26 26),Z6102,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u107 Z3045 107),(R Z6172 u16 16),(R u65 Z22 65)⟩,⟨(R (R (R Z695 u16 16) u30 30) u46 46),(R (R Z3993 u23 23) u87 87),(R Z7184 u16 16),(R (R (R Z695 u16 16) u30 30) u46 46)⟩,⟨(R u94 Z1497 94),Z4851,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2224 43),Z5374,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z178,Z3325,(R Z6410 u28 28),Z178⟩,⟨Z936,Z4248,Z7419,Z936⟩,⟨(R u128 Z1660 128),Z4992,(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5522 u23 23) u87 87),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z333,Z3547,(R Z6766 u16 16),Z333⟩,⟨Z1101,(R Z4450 u26 26),(R Z7761 u28 28),Z1101⟩,⟨Z1882,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2577 49),(R Z5631 u26 26),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z495,Z3741,Z6938,Z495⟩,⟨Z1342,Z4740,Z1342,Z1342⟩,⟨Z2054,(R (R Z5230 u23 23) u87 87),Z2054,Z2054⟩,⟨(R Z2808 u56 56),Z5777,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z3134 109),(R Z6242 u16 16),(R u1 Z39 1)⟩,⟨Z772,(R Z4052 u78 78),(R Z7320 u16 16),Z772⟩,⟨(R u94 Z1556 94),Z4884,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u107 Z2241 107),(R (R Z5420 u23 23) u87 87),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z199 1),Z3395,Z6518,(R u1 Z199 1)⟩,⟨Z993,(R (R Z4315 u23 23) u87 87),Z7474,Z993⟩,⟨Z1754,Z5020,Z1754,Z1754⟩,⟨Z2483,(R (R Z5542 u23 23) u87 87),Z2483,Z2483⟩⟩,⟨⟨Z365,Z3608,(R Z6796 u28 28),Z365⟩,⟨(R u94 Z1132 94),Z4512,(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨Z1939,(R Z5128 u78 78),Z1939,Z1939⟩,⟨(R u60 Z2637 60),Z5666,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R u43 Z525 43),Z3799,Z6974,(R u43 Z525 43)⟩,⟨(R Z1383 u28 28),Z4769,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u120 Z2081 120),Z5259,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u128 (R u120 Z2875 120) 128),Z5923,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u94 Z3193 94),(R Z6278 u16 16),(R u65 Z71 65)⟩,⟨(R Z826 u78 78),Z4116,(R (R Z7343 u16 16) u28 28),(R Z826 u78 78)⟩,⟨Z1582,Z4936,Z1582,Z1582⟩,⟨(R u107 Z2275 107),Z5446,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨Z249,Z3454,Z6612,Z249⟩,⟨Z1023,(R (R Z4377 u23 23) u87 87),Z7570,Z1023⟩,⟨Z1784,(R (R Z5060 u26 26) u78 78),Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R (R Z5566 u23 23) u87 87),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z388,Z3652,Z6857,Z388⟩,⟨(R (R Z1225 u23 23) u56 56),Z4568,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z1982,(R Z5159 u78 78),Z1982,Z1982⟩,⟨(R u113 Z2708 113),Z5707,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z3849,Z7034,(R (R Z588 u16 16) u28 28)⟩,⟨Z1411,Z4798,Z1411,Z1411⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5305,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),Z6010,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨Z139,(R u128 Z3293 128),Z6338,Z139⟩,⟨Z906,(R Z4167 u78 78),(R Z7377 u16 16),Z906⟩,⟨Z1621,(R (R Z4967 u23 23) u87 87),Z1621,Z1621⟩,⟨(R u109 Z2320 109),Z5483,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z285,Z3498,(R Z6715 u16 16),Z285⟩,⟨Z1040,(R (R Z4404 u23 23) u87 87),(R Z7648 u28 28),Z1040⟩,⟨Z1853,(R Z5082 u78 78),Z1853,Z1853⟩,⟨(R u49 Z2530 49),(R Z5603 u26 26),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3691,Z6898,(R u65 Z437 65)⟩,⟨Z1281,Z4673,Z1281,Z1281⟩,⟨Z2021,Z5198,Z2021,Z2021⟩,⟨Z2759,Z5742,Z2759,Z2759⟩⟩,⟨⟨Z617,Z3878,Z7090,Z617⟩,⟨(R Z1464 u124 124),(R (R Z4825 u23 23) u87 87),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2201,(R Z5341 u26 26),Z2201,Z2201⟩,⟨Z2992,Z6112,Z2992,Z2992⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u60 (R Z3074 u28 28) 60) u64 64),Z6190,(R u65 Z26 65)⟩,⟨Z735,(R Z3999 u26 26),(R Z7295 u16 16),Z735⟩,⟨(R u94 Z1501 94),Z4858,(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u107 Z2228 107),Z5380,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z182,Z3339,Z6430,Z182⟩,⟨Z960,Z4252,Z7426,Z960⟩,⟨(R u128 (R u94 Z1666 94) 128),Z5001,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5526 u23 23) u87 87),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R Z347 u87 87),Z3557,(R Z6773 u16 16),(R Z347 u87 87)⟩,⟨Z1108,(R Z4465 u26 26),Z7819,Z1108⟩,⟨Z1886,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2591 49),(R Z5642 u26 26),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z505,Z3760,Z6947,Z505⟩,⟨Z1347,Z4749,Z1347,Z1347⟩,⟨Z2062,(R Z5238 u26 26),Z2062,Z2062⟩,⟨(R u120 Z2816 120),Z5790,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u109 Z3143 109),(R Z6252 u16 16),(R u1 Z43 1)⟩,⟨Z776,(R (R Z4067 u23 23) u87 87),(R Z7326 u16 16),Z776⟩,⟨(R u94 (R Z1566 u78 78) 94),(R (R (R Z4907 u23 23) u78 78) u87 87),(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z5424 u23 23) u87 87),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3415,(R Z6540 u28 28),(R u1 Z207 1)⟩,⟨Z1001,Z4338,Z7483,Z1001⟩,⟨Z1769,Z5028,Z1769,Z1769⟩,⟨(R u49 Z2493 49),(R (R Z5546 u23 23) u87 87),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R Z374 u16 16),Z3615,Z6803,(R Z374 u16 16)⟩,⟨(R u94 Z1138 94),Z4520,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z1955,(R Z5140 u78 78),Z1955,Z1955⟩,⟨(R u120 Z2660 120),Z5678,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u107 Z545 107),Z3813,(R Z6995 u28 28),(R u107 Z545 107)⟩,⟨Z1388,Z4773,Z1388,Z1388⟩,⟨Z2086,Z5267,Z2086,Z2086⟩,⟨(R u120 Z2879 120),(R Z5965 u16 16),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u94 Z3202 94),(R Z6288 u16 16),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4128 u78 78),(R Z7349 u16 16),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1591,Z4943,Z1591,Z1591⟩,⟨(R u45 Z2307 45),Z5455,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z262,Z3460,Z6622,Z262⟩,⟨Z1027,(R (R Z4382 u23 23) u87 87),(R Z7593 u28 28),Z1027⟩,⟨(R u107 Z1818 107),(R Z5064 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2517 113),(R (R Z5575 u23 23) u87 87),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z393,Z3660,Z6869,Z393⟩,⟨Z1244,Z4585,Z1244,Z1244⟩,⟨Z1989,(R Z5170 u78 78),Z1989,Z1989⟩,⟨(R u113 Z2720 113),Z5711,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z602,Z3860,(R (R Z7058 u16 16) u28 28),Z602⟩,⟨Z1442,Z4805,Z1442,Z1442⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z5327 u23 23) u26 26) u87 87),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2946,Z6032,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z158,(R u128 Z3300 128),(R Z6362 u28 28),Z158⟩,⟨Z921,(R Z4185 u78 78),(R Z7393 u16 16),Z921⟩,⟨Z1625,(R (R Z4971 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u109 Z2324 109),Z5502,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3505,Z6725,(R Z295 u78 78)⟩,⟨(R Z1065 u23 23),(R (R Z4416 u23 23) u87 87),(R Z7691 u28 28),(R Z1065 u23 23)⟩,⟨Z1861,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1861,Z1861⟩,⟨(R u113 Z2550 113),(R Z5609 u26 26),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z460,Z3708,(R Z6919 u16 16),Z460⟩,⟨Z1287,Z4688,Z1287,Z1287⟩,⟨Z2035,Z5210,Z2035,Z2035⟩,⟨(R u120 Z2764 120),Z5754,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u45 Z627 45),Z3882,Z7104,(R u45 Z627 45)⟩,⟨Z1483,(R Z4830 u26 26),Z1483,Z1483⟩,⟨Z2205,(R Z5346 u26 26),Z2205,Z2205⟩,⟨Z2997,Z6124,Z2997,Z2997⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u60 (R u43 Z3007 43) 60),Z6142,(R u1 Z8 1)⟩,⟨(R u109 Z657 109),Z3942,Z7161,(R u109 Z657 109)⟩,⟨(R Z1490 u30 30),Z4840,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2216 43),Z5357,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z164,Z3317,Z6378,Z164⟩,⟨Z927,(R (R Z4200 u23 23) u87 87),Z7406,Z927⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R Z4978 u23 23) u87 87),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2356 109),(R (R (R Z5513 u23 23) u26 26) u87 87),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z300,Z3521,Z6734,Z300⟩,⟨(R Z1091 u87 87),(R Z4428 u26 26),(R Z7749 u28 28),(R Z1091 u87 87)⟩,⟨Z1869,(R Z5096 u78 78),Z1869,Z1869⟩,⟨(R u113 Z2555 113),(R Z5616 u26 26),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z477,Z3716,(R Z6926 u16 16),Z477⟩,⟨Z1305,Z4706,Z1305,Z1305⟩,⟨Z2046,(R (R Z5223 u23 23) u87 87),Z2046,Z2046⟩,⟨(R u120 Z2775 120),Z5762,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u45 Z3108 45),Z6214,(R u65 Z31 65)⟩,⟨Z750,Z4010,(R Z7302 u16 16),Z750⟩,⟨Z1518,Z4867,Z1518,Z1518⟩,⟨(R u107 Z2234 107),Z5395,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3378,Z6464,Z188⟩,⟨(R Z984 u87 87),Z4280,(R Z7448 u28 28),(R Z984 u87 87)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5010,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2457 u16 16) u46 46),(R (R Z5533 u23 23) u87 87),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩⟩,⟨⟨(R Z352 u87 87),Z3574,Z6781,(R Z352 u87 87)⟩,⟨Z1125,Z4484,Z7843,Z1125⟩,⟨(R u45 Z1892 45),(R (R Z5119 u26 26) u78 78),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2613 113),Z5655,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z510 u78 78),Z3767,Z6963,(R Z510 u78 78)⟩,⟨(R u94 Z1352 94),(R (R Z4755 u26 26) u78 78),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R Z2074 u56 56),Z5247,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u120 Z2867 120),Z5810,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3153,(R Z6262 u16 16),(R u65 Z64 65)⟩,⟨Z812,Z4082,(R (R Z7333 u16 16) u28 28),Z812⟩,⟨(R u94 (R Z1571 u78 78) 94),(R Z4920 u78 78),(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z5431 u26 26),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩⟩,⟨⟨(R u65 Z231 65),Z3433,(R Z6554 u28 28),(R u65 Z231 65)⟩,⟨Z1016,(R (R (R Z4370 u23 23) u26 26) u87 87),(R Z7526 u28 28),Z1016⟩,⟨Z1775,Z5041,Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R (R Z5554 u23 23) u87 87),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z380,Z3620,Z6824,Z380⟩,⟨Z1212,Z4550,Z1212,Z1212⟩,⟨(R Z1965 u46 46),(R Z5148 u78 78),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨(R Z2678 u124 124),Z5687,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z3821,Z7022,(R u107 Z556 107)⟩,⟨Z1397,(R (R Z4785 u23 23) u87 87),Z1397,Z1397⟩,⟨(R u120 Z2091 120),Z5275,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u128 (R u120 Z2884 120) 128),Z5986,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3235 u64 64),(R Z6312 u28 28),(R u65 Z117 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4144 u78 78),(R (R Z7358 u16 16) u28 28),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1608,(R (R Z4952 u23 23) u87 87),Z1608,Z1608⟩,⟨(R (R u45 Z2312 45) u46 46),Z5473,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩⟩,⟨⟨Z270,Z3467,Z6658,Z270⟩,⟨Z1032,(R (R Z4392 u23 23) u87 87),Z7621,Z1032⟩,⟨Z1833,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2523 49),(R Z5588 u26 26),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z400,Z3680,Z6879,Z400⟩,⟨Z1254,Z4616,Z1254,Z1254⟩,⟨Z1994,(R Z5181 u78 78),Z1994,Z1994⟩,⟨Z2743,Z5723,Z2743,Z2743⟩⟩,⟨⟨Z609,Z3866,(R Z7072 u28 28),Z609⟩,⟨Z1451,(R (R Z4814 u23 23) u87 87),Z1451,Z1451⟩,⟨(R Z2177 u46 46),(R (R Z5332 u23 23) u87 87),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u60 Z2958 60),Z6070,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u107 Z3041 107),Z6156,(R u65 Z19 65)⟩,⟨(R u109 Z664 109),Z3983,(R Z7176 u16 16),(R u109 Z664 109)⟩,⟨(R u94 Z1494 94),Z4847,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2221 43),Z5368,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z173,Z3322,Z6394,Z173⟩,⟨Z932,Z4224,Z7415,Z932⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z4986 u26 26),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u109 Z2361 109),(R (R (R Z5519 u23 23) u26 26) u87 87),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z328,Z3528,Z6759,Z328⟩,⟨Z1096,(R Z4438 u26 26),(R Z7757 u28 28),Z1096⟩,⟨Z1877,(R (R (R Z5103 u23 23) u78 78) u87 87),Z1877,Z1877⟩,⟨Z2574,(R Z5624 u26 26),Z2574,Z2574⟩⟩,⟨⟨(R Z485 u26 26),Z3733,Z6933,(R Z485 u26 26)⟩,⟨(R u94 Z1338 94),Z4736,(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨Z2050,(R (R Z5227 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2787,Z5768,Z2787,Z2787⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u45 Z3117 45),(R Z6234 u16 16),(R u1 Z36 1)⟩,⟨Z758,Z4032,(R Z7307 u16 16),Z758⟩,⟨(R u94 Z1550 94),Z4878,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u107 Z2238 107),Z5410,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z193,Z3390,Z6506,Z193⟩,⟨Z989,Z4312,Z7464,Z989⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u128 Z2477 128),(R (R Z5537 u23 23) u87 87),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z357,Z3591,Z6789,Z357⟩,⟨(R u94 Z1129 94),Z4496,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨(R u109 Z1925 109),(R (R Z5125 u26 26) u78 78),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,Z5663,Z2626,Z2626⟩⟩,⟨⟨(R u43 Z519 43),Z3774,Z6968,(R u43 Z519 43)⟩,⟨Z1371,(R Z4761 u78 78),Z1371,Z1371⟩,⟨(R u120 Z2078 120),Z5256,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2872 120),Z5862,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6269 u16 16),(R u65 Z68 65)⟩,⟨Z822,Z4104,(R Z7339 u16 16),Z822⟩,⟨Z1576,Z4927,Z1576,Z1576⟩,⟨(R u107 Z2270 107),(R Z5438 u26 26),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z239 65),Z3439,Z6602,(R u65 Z239 65)⟩,⟨Z1020,(R (R Z4374 u23 23) u87 87),Z7558,Z1020⟩,⟨Z1780,(R Z5057 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2509 113),(R (R Z5561 u23 23) u87 87),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z384,Z3637,(R Z6844 u28 28),Z384⟩,⟨(R Z1222 u23 23),Z4560,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z1976,(R Z5152 u78 78),Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z5696,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z567,Z3842,Z7028,Z567⟩,⟨Z1408,Z4792,Z1408,Z1408⟩,⟨(R u120 Z2095 120),Z5287,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2893,Z6000,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u128 Z3246 128),Z6326,(R u65 Z127 65)⟩,⟨Z895,(R Z4156 u78 78),(R Z7372 u16 16),Z895⟩,⟨Z1617,Z4961,Z1617,Z1617⟩,⟨(R u109 Z2316 109),Z5480,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z276,Z3493,Z6682,Z276⟩,⟨Z1037,(R (R Z4399 u23 23) u87 87),Z7628,Z1037⟩,⟨Z1847,(R Z5078 u78 78),Z1847,Z1847⟩,⟨(R u49 Z2527 49),(R Z5596 u26 26),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z404,Z3688,Z6895,Z404⟩,⟨(R Z1276 u26 26),Z4632,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2017,(R (R Z5194 u23 23) u87 87),Z2017,Z2017⟩,⟨(R Z2755 u56 56),Z5733,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z614,Z3875,Z7078,Z614⟩,⟨(R Z1461 u124 124),(R (R Z4820 u23 23) u87 87),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2195,(R (R Z5338 u23 23) u87 87),Z2195,Z2195⟩,⟨Z2979,(R Z6106 u16 16),Z2979,Z2979⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3047 u124 124),Z6174,(R u65 Z23 65)⟩,⟨(R (R Z696 u30 30) u46 46),(R (R Z3995 u23 23) u87 87),Z7284,(R (R Z696 u30 30) u46 46)⟩,⟨(R u94 Z1498 94),Z4852,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2225 43),Z5375,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z179,Z3326,Z6420,Z179⟩,⟨(R Z957 u23 23),Z4249,Z7420,(R Z957 u23 23)⟩,⟨(R u94 Z1662 94),Z4993,(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5523 u23 23) u87 87),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z335,Z3551,(R Z6767 u16 16),Z335⟩,⟨Z1102,(R Z4451 u26 26),(R Z7763 u28 28),Z1102⟩,⟨Z1883,(R (R (R Z5107 u23 23) u78 78) u87 87),Z1883,Z1883⟩,⟨(R u49 Z2578 49),(R Z5637 u26 26),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z499,Z3756,Z6940,Z499⟩,⟨(R u94 Z1344 94),Z4741,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨Z2056,(R (R Z5233 u23 23) u87 87),Z2056,Z2056⟩,⟨(R (R Z2809 u23 23) u56 56),Z5778,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u109 Z3137 109),(R Z6244 u16 16),(R u1 Z40 1)⟩,⟨Z773,Z4056,(R Z7321 u16 16),Z773⟩,⟨(R u94 Z1558 94),Z4887,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨Z2242,(R (R Z5421 u23 23) u87 87),Z2242,Z2242⟩⟩,⟨⟨(R u1 Z200 1),Z3397,Z6522,(R u1 Z200 1)⟩,⟨Z995,(R (R Z4316 u23 23) u87 87),Z7475,Z995⟩,⟨Z1755,Z5023,Z1755,Z1755⟩,⟨(R u49 Z2490 49),(R (R Z5543 u23 23) u87 87),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z366,Z3612,Z6800,Z366⟩,⟨(R u94 Z1135 94),Z4513,(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z1943,(R Z5137 u78 78),Z1943,Z1943⟩,⟨(R u60 Z2642 60),Z5671,(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R u43 Z530 43),Z3800,Z6978,(R u43 Z530 43)⟩,⟨(R Z1384 u28 28),(R (R Z4770 u23 23) u87 87),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u120 Z2083 120),Z5260,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2876 120),Z5943,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨Z87,(R u128 (R u94 Z3197 94) 128),(R Z6280 u16 16),Z87⟩,⟨(R Z827 u78 78),Z4120,(R Z7345 u16 16),(R Z827 u78 78)⟩,⟨Z1584,(R (R Z4938 u23 23) u87 87),Z1584,Z1584⟩,⟨(R u107 Z2277 107),Z5448,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z255,Z3455,Z6614,Z255⟩,⟨Z1024,(R (R Z4378 u23 23) u87 87),Z7574,Z1024⟩,⟨(R u43 Z1789 43),(R Z5061 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R (R Z5567 u23 23) u87 87),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z390,Z3653,Z6863,Z390⟩,⟨Z1239,Z4570,Z1239,Z1239⟩,⟨Z1986,(R Z5163 u78 78),Z1986,Z1986⟩,⟨(R u113 Z2714 113),Z5708,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z3854,(R Z7053 u16 16),(R (R Z590 u16 16) u28 28)⟩,⟨Z1412,(R (R Z4799 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5306,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2924 113),Z6014,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨Z141,(R u128 Z3294 128),Z6342,Z141⟩,⟨(R Z907 u26 26),(R Z4168 u78 78),(R Z7379 u16 16),(R Z907 u26 26)⟩,⟨(R Z1622 u87 87),(R (R Z4968 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u109 Z2321 109),Z5489,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z286,Z3500,Z6716,Z286⟩,⟨Z1041,(R (R Z4413 u23 23) u87 87),(R Z7650 u28 28),Z1041⟩,⟨Z1856,(R Z5083 u78 78),Z1856,Z1856⟩,⟨(R u49 Z2531 49),(R Z5606 u26 26),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3694,(R Z6901 u16 16),(R u65 Z440 65)⟩,⟨Z1283,Z4675,Z1283,Z1283⟩,⟨Z2022,Z5206,Z2022,Z2022⟩,⟨(R Z2760 u56 56),Z5746,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨Z618,Z3879,Z7101,Z618⟩,⟨(R Z1465 u124 124),(R Z4826 u26 26),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨Z2202,(R Z5342 u26 26),Z2202,Z2202⟩,⟨(R Z2993 u124 124),Z6114,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u60 (R Z3075 u28 28) 60) u64 64),(R Z6194 u28 28),(R u65 Z27 65)⟩,⟨(R Z746 u16 16),(R Z4000 u26 26),(R (R Z7297 u16 16) u28 28),(R Z746 u16 16)⟩,⟨Z1505,Z4859,Z1505,Z1505⟩,⟨(R u107 Z2229 107),Z5381,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3357,Z6434,Z184⟩,⟨Z970,(R (R Z4260 u23 23) u87 87),Z7429,Z970⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5002,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5527 u23 23) u87 87),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z348,Z3559,(R Z6774 u16 16),Z348⟩,⟨Z1111,(R Z4466 u26 26),Z7830,Z1111⟩,⟨Z1887,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2602 113),(R Z5645 u26 26),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z506 u78 78),Z3762,(R Z6949 u28 28),(R Z506 u78 78)⟩,⟨Z1348,Z4750,Z1348,Z1348⟩,⟨Z2064,(R Z5239 u26 26),Z2064,Z2064⟩,⟨(R u120 Z2818 120),Z5794,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u109 Z3145 109),(R (R Z6253 u16 16) u28 28),(R u1 Z44 1)⟩,⟨Z808,(R (R Z4068 u23 23) u87 87),(R Z7327 u16 16),Z808⟩,⟨(R u94 Z1567 94),(R (R Z4908 u26 26) u78 78),(R u94 Z1567 94),(R u94 Z1567 94)⟩,⟨(R u43 Z2246 43),(R (R Z5425 u23 23) u87 87),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3417,(R Z6542 u28 28),(R u65 Z221 65)⟩,⟨Z1002,Z4340,Z7484,Z1002⟩,⟨Z1770,Z5031,Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R (R Z5549 u23 23) u87 87),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z375 u16 16),Z3616,Z6812,(R Z375 u16 16)⟩,⟨(R u94 Z1139 94),Z4524,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z1956,(R Z5141 u78 78),Z1956,Z1956⟩,⟨(R u120 Z2661 120),Z5679,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u107 Z547 107),Z3816,(R Z6996 u28 28),(R u107 Z547 107)⟩,⟨Z1391,Z4774,Z1391,Z1391⟩,⟨(R u120 Z2087 120),Z5268,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R Z5966 u16 16),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u94 Z3204 94),Z6294,(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4134 u23 23) u78 78) u87 87),(R (R Z7354 u16 16) u28 28),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1593 u23 23),Z4944,(R Z1593 u23 23),(R Z1593 u23 23)⟩,⟨(R u45 Z2308 45),Z5456,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z263,Z3462,Z6624,Z263⟩,⟨Z1028,(R (R Z4384 u23 23) u87 87),Z7608,Z1028⟩,⟨(R u107 Z1819 107),(R Z5065 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2518 113),(R (R Z5576 u23 23) u87 87),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z395,Z3671,Z6870,Z395⟩,⟨(R u120 Z1245 120),Z4586,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z1990,(R Z5171 u78 78),Z1990,Z1990⟩,⟨(R u113 Z2725 113),Z5712,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z603,Z3861,(R Z7062 u16 16),Z603⟩,⟨Z1444,Z4806,Z1444,Z1444⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5328 u23 23) u87 87),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2947 60),(R Z6037 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩⟩,⟨⟨⟨Z159,(R u128 (R u120 Z3304 120) 128),(R Z6364 u28 28),Z159⟩,⟨Z922,(R Z4188 u78 78),Z7398,Z922⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z4972 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u109 Z2325 109),(R (R (R Z5509 u23 23) u26 26) u87 87),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z296,Z3506,Z6726,Z296⟩,⟨Z1067,(R (R Z4418 u23 23) u87 87),Z7724,Z1067⟩,⟨Z1862,(R (R Z5089 u26 26) u78 78),Z1862,Z1862⟩,⟨(R u113 Z2551 113),(R Z5610 u26 26),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z466,Z3710,(R Z6920 u16 16),Z466⟩,⟨Z1292,Z4692,Z1292,Z1292⟩,⟨Z2038,Z5211,Z2038,Z2038⟩,⟨(R u120 Z2771 120),Z5755,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u45 Z628 45),Z3883,(R Z7132 u28 28),(R u45 Z628 45)⟩,⟨Z1484,(R Z4831 u26 26),Z1484,Z1484⟩,⟨Z2206,(R Z5347 u26 26),Z2206,Z2206⟩,⟨(R Z2998 u124 124),Z6126,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u60 (R u43 Z3009 43) 60),Z6146,(R u1 Z9 1)⟩,⟨(R u109 Z659 109),Z3976,Z7163,(R u109 Z659 109)⟩,⟨(R Z1491 u30 30),Z4841,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2217 43),Z5361,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z166,Z3318,Z6382,Z166⟩,⟨Z929,Z4214,Z7408,Z929⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z4979 u26 26),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),(R (R (R Z5514 u23 23) u26 26) u87 87),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z309,Z3522,Z6742,Z309⟩,⟨Z1093,(R Z4430 u26 26),(R Z7754 u28 28),Z1093⟩,⟨Z1873,(R Z5097 u78 78),Z1873,Z1873⟩,⟨(R u113 Z2556 113),(R Z5617 u26 26),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z480 u26 26),Z3718,(R Z6927 u16 16),(R Z480 u26 26)⟩,⟨(R u94 Z1334 94),Z4708,(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨Z2047,(R (R Z5224 u23 23) u87 87),Z2047,Z2047⟩,⟨(R u120 Z2776 120),Z5763,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u45 Z3111 45),Z6218,(R u65 Z32 65)⟩,⟨Z752,Z4011,(R Z7303 u16 16),Z752⟩,⟨(R u94 Z1546 94),Z4868,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u107 Z2235 107),Z5403,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,Z3380,(R Z6494 u28 28),Z189⟩,⟨(R Z985 u87 87),Z4293,(R Z7449 u28 28),(R Z985 u87 87)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5011,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z5534 u23 23) u87 87),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩⟩,⟨⟨Z353,Z3575,(R Z6783 u28 28),Z353⟩,⟨(R u94 Z1126 94),Z4490,Z7844,(R u94 Z1126 94)⟩,⟨(R u45 Z1904 45),(R (R Z5120 u26 26) u78 78),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2614 113),Z5657,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z511 u78 78),Z3769,Z6965,(R Z511 u78 78)⟩,⟨Z1353,(R Z4756 u78 78),Z1353,Z1353⟩,⟨(R Z2075 u56 56),Z5248,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),Z5821,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3158,(R Z6264 u16 16),(R u65 Z65 65)⟩,⟨Z813,Z4084,(R Z7336 u16 16),Z813⟩,⟨Z1572,(R (R Z4923 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z5432 u26 26),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z232 65),Z3434,(R Z6556 u28 28),(R u65 Z232 65)⟩,⟨Z1017,(R (R (R Z4371 u23 23) u26 26) u87 87),(R Z7529 u28 28),Z1017⟩,⟨Z1777,Z5042,Z1777,Z1777⟩,⟨(R u113 Z2506 113),(R (R Z5557 u23 23) u87 87),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z381,Z3632,Z6833,Z381⟩,⟨Z1213,Z4552,Z1213,Z1213⟩,⟨(R Z1967 u46 46),(R Z5149 u78 78),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2681,Z5688,Z2681,Z2681⟩⟩,⟨⟨(R u107 Z557 107),Z3823,Z7023,(R u107 Z557 107)⟩,⟨Z1403,(R Z4786 u26 26),Z1403,Z1403⟩,⟨(R u120 Z2092 120),Z5276,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2885 120),(R Z5990 u28 28),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3236 u64 64),Z6318,(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4148 u78 78),(R (R Z7360 u16 16) u28 28),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z4954,Z1610,Z1610⟩,⟨(R u109 Z2313 109),Z5474,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z271,Z3488,Z6662,Z271⟩,⟨Z1033,(R (R Z4396 u23 23) u87 87),Z7623,Z1033⟩,⟨Z1837,(R (R Z5075 u26 26) u78 78),Z1837,Z1837⟩,⟨(R u49 Z2524 49),(R Z5590 u26 26),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z401,Z3682,(R Z6885 u16 16),Z401⟩,⟨Z1266,Z4620,Z1266,Z1266⟩,⟨Z1995,(R Z5182 u78 78),Z1995,Z1995⟩,⟨Z2751,Z5724,Z2751,Z2751⟩⟩,⟨⟨Z610,Z3868,Z7074,Z610⟩,⟨Z1453,(R (R Z4815 u23 23) u87 87),Z1453,Z1453⟩,⟨(R Z2178 u46 46),(R (R Z5333 u23 23) u87 87),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u60 Z2960 60),Z6072,(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u107 Z3042 107),Z6158,(R u65 Z20 65)⟩,⟨(R (R Z693 u16 16) u46 46),Z3984,(R (R Z7178 u16 16) u28 28),(R (R Z693 u16 16) u46 46)⟩,⟨(R u94 Z1495 94),Z4848,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2222 43),Z5372,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z175,Z3323,Z6402,Z175⟩,⟨Z933,Z4232,Z7417,Z933⟩,⟨(R u128 Z1658 128),(R Z4989 u26 26),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 Z2363 109),(R (R (R Z5520 u23 23) u26 26) u87 87),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z330,Z3545,(R Z6764 u16 16),Z330⟩,⟨Z1098,(R Z4440 u26 26),(R Z7759 u28 28),Z1098⟩,⟨Z1879,(R (R (R Z5104 u23 23) u78 78) u87 87),Z1879,Z1879⟩,⟨Z2575,(R Z5626 u26 26),Z2575,Z2575⟩⟩,⟨⟨Z488,Z3735,Z6934,Z488⟩,⟨(R u94 Z1339 94),(R (R Z4737 u23 23) u87 87),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨Z2051,(R (R Z5228 u23 23) u87 87),Z2051,Z2051⟩,⟨Z2801,Z5773,Z2801,Z2801⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u45 Z3119 45),(R Z6236 u16 16),(R u1 Z37 1)⟩,⟨Z764,Z4044,(R Z7308 u16 16),Z764⟩,⟨(R u94 Z1552 94),Z4881,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u107 Z2239 107),(R (R (R Z5418 u23 23) u26 26) u87 87),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z194,Z3392,Z6510,Z194⟩,⟨Z990,(R (R Z4313 u23 23) u87 87),Z7465,Z990⟩,⟨Z1731,Z5016,Z1731,Z1731⟩,⟨(R u128 Z2480 128),(R (R Z5540 u23 23) u87 87),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z359,Z3596,Z6790,Z359⟩,⟨(R u94 Z1130 94),Z4508,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨(R u109 Z1930 109),(R (R Z5126 u26 26) u78 78),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,Z5664,Z2628,Z2628⟩⟩,⟨⟨(R u43 Z521 43),Z3793,Z6971,(R u43 Z521 43)⟩,⟨Z1374,(R Z4766 u78 78),Z1374,Z1374⟩,⟨Z2079,Z5257,Z2079,Z2079⟩,⟨(R u120 Z2873 120),Z5899,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6270 u16 16),(R u65 Z69 65)⟩,⟨(R Z824 u78 78),Z4113,(R Z7340 u16 16),(R Z824 u78 78)⟩,⟨Z1578,Z4929,Z1578,Z1578⟩,⟨(R u107 Z2272 107),(R Z5442 u26 26),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z244,Z3451,Z6606,Z244⟩,⟨Z1021,(R (R Z4375 u23 23) u87 87),Z7562,Z1021⟩,⟨Z1781,(R Z5058 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2510 113),(R (R Z5564 u23 23) u87 87),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z385,Z3639,(R Z6845 u28 28),Z385⟩,⟨(R (R Z1223 u23 23) u56 56),Z4562,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z1979,(R Z5155 u78 78),Z1979,Z1979⟩,⟨(R u49 Z2694 49),Z5697,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z3847,Z7029,(R (R Z586 u16 16) u28 28)⟩,⟨Z1409,Z4793,Z1409,Z1409⟩,⟨Z2097,Z5301,Z2097,Z2097⟩,⟨(R u49 Z2902 49),Z6005,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3263,Z6330,(R u65 Z128 65)⟩,⟨(R Z904 u26 26),(R Z4165 u78 78),(R Z7373 u16 16),(R Z904 u26 26)⟩,⟨(R Z1619 u87 87),Z4965,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u109 Z2317 109),Z5481,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z277,Z3495,Z6694,Z277⟩,⟨Z1038,(R (R Z4400 u23 23) u87 87),Z7630,Z1038⟩,⟨Z1849,(R Z5079 u78 78),Z1849,Z1849⟩,⟨(R u49 Z2528 49),(R Z5597 u26 26),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z405,Z3689,Z6896,Z405⟩,⟨(R Z1278 u26 26),Z4644,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2018,(R Z5195 u26 26),Z2018,Z2018⟩,⟨(R Z2756 u56 56),Z5737,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z615,Z3876,Z7079,Z615⟩,⟨(R Z1462 u124 124),(R (R Z4821 u23 23) u87 87),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨Z2198,(R (R Z5339 u23 23) u87 87),Z2198,Z2198⟩,⟨Z2982,(R Z6108 u16 16),Z2982,Z2982⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u60 Z3066 60),Z6178,(R u65 Z24 65)⟩,⟨(R (R (R Z697 u16 16) u30 30) u46 46),(R (R Z3996 u23 23) u87 87),(R Z7293 u16 16),(R (R (R Z697 u16 16) u30 30) u46 46)⟩,⟨(R u94 Z1499 94),Z4854,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u107 Z2226 107),Z5376,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z180,Z3327,Z6422,Z180⟩,⟨(R Z958 u23 23),Z4250,Z7421,(R Z958 u23 23)⟩,⟨(R u94 Z1663 94),Z4994,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z5524 u23 23) u87 87),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z341,Z3553,(R (R Z6769 u16 16) u28 28),Z341⟩,⟨Z1105,(R Z4452 u26 26),(R Z7764 u28 28),Z1105⟩,⟨Z1884,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2579 49),(R Z5638 u26 26),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z500,Z3758,Z6942,Z500⟩,⟨(R u94 Z1345 94),Z4745,(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2058,(R (R Z5234 u23 23) u87 87),Z2058,Z2058⟩,⟨(R (R Z2810 u23 23) u56 56),Z5782,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u109 Z3139 109),(R Z6246 u16 16),(R u1 Z41 1)⟩,⟨Z774,Z4060,(R (R Z7322 u16 16) u28 28),Z774⟩,⟨(R u94 Z1560 94),Z4888,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u43 Z2243 43),(R (R Z5422 u23 23) u87 87),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3399,Z6526,(R u1 Z201 1)⟩,⟨Z996,(R Z4320 u26 26),Z7476,Z996⟩,⟨Z1756,Z5024,Z1756,Z1756⟩,⟨(R u49 Z2491 49),(R (R Z5544 u23 23) u87 87),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z369,Z3613,Z6801,Z369⟩,⟨(R u94 Z1136 94),Z4514,(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨Z1949,(R Z5138 u78 78),Z1949,Z1949⟩,⟨(R u60 Z2648 60),Z5674,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u43 Z531 43),Z3810,(R Z6993 u28 28),(R u43 Z531 43)⟩,⟨(R Z1385 u28 28),(R Z4771 u26 26),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2084,Z5262,Z2084,Z2084⟩,⟨(R u128 (R u120 Z2877 120) 128),Z5958,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨Z88,(R u128 (R u94 Z3199 94) 128),(R Z6282 u16 16),Z88⟩,⟨Z828,(R Z4124 u78 78),(R Z7347 u16 16),Z828⟩,⟨Z1585,(R Z4939 u26 26),Z1585,Z1585⟩,⟨(R Z2294 u124 124),Z5449,(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z258,Z3456,Z6616,Z258⟩,⟨Z1025,(R (R Z4379 u23 23) u87 87),Z7576,Z1025⟩,⟨(R u43 Z1801 43),(R Z5062 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2515 113),(R (R Z5570 u23 23) u87 87),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z391,Z3654,Z6864,Z391⟩,⟨(R u120 Z1240 120),Z4572,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z1987,(R Z5164 u78 78),Z1987,Z1987⟩,⟨(R u113 Z2718 113),Z5709,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z3858,(R Z7055 u16 16),(R (R Z591 u16 16) u28 28)⟩,⟨Z1440,Z4801,Z1440,Z1440⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5312,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z6018,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z146,(R u128 (R u120 Z3298 120) 128),Z6350,Z146⟩,⟨(R Z908 u26 26),(R Z4172 u78 78),(R Z7386 u16 16),(R Z908 u26 26)⟩,⟨(R Z1623 u87 87),(R (R Z4969 u23 23) u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u109 Z2322 109),Z5494,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z289,Z3501,Z6717,Z289⟩,⟨Z1042,(R (R Z4414 u23 23) u87 87),Z7663,Z1042⟩,⟨Z1858,(R Z5086 u78 78),Z1858,Z1858⟩,⟨(R u49 Z2532 49),(R Z5607 u26 26),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z455,Z3696,(R Z6917 u16 16),Z455⟩,⟨Z1284,Z4676,Z1284,Z1284⟩,⟨Z2028,Z5207,Z2028,Z2028⟩,⟨(R u120 Z2762 120),Z5752,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u45 Z622 45),Z3880,Z7102,(R u45 Z622 45)⟩,⟨Z1466,(R Z4827 u26 26),Z1466,Z1466⟩,⟨Z2203,(R Z5344 u26 26),Z2203,Z2203⟩,⟨(R Z2994 u124 124),Z6118,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u60 (R Z3077 u28 28) 60) u64 64),Z6202,(R u65 Z28 65)⟩,⟨(R Z747 u16 16),Z4004,(R Z7299 u16 16),(R Z747 u16 16)⟩,⟨Z1506,Z4860,Z1506,Z1506⟩,⟨(R u107 Z2230 107),Z5384,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3359,Z6438,Z185⟩,⟨Z971,(R Z4262 u26 26),Z7430,Z971⟩,⟨Z1668,Z5003,Z1668,Z1668⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z5530 u23 23) u87 87),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R Z349 u87 87),Z3560,(R Z6775 u16 16),(R Z349 u87 87)⟩,⟨Z1114,(R Z4467 u26 26),Z7833,Z1114⟩,⟨Z1888,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2603 113),(R Z5646 u26 26),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3763,Z6957,(R Z507 u78 78)⟩,⟨Z1349,(R Z4751 u78 78),Z1349,Z1349⟩,⟨Z2067,(R Z5241 u26 26),Z2067,Z2067⟩,⟨(R u120 Z2819 120),Z5795,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u109 Z3147 109),(R (R Z6254 u16 16) u28 28),(R u1 Z45 1)⟩,⟨Z809,(R Z4070 u26 26),(R Z7328 u16 16),Z809⟩,⟨(R u94 (R Z1568 u78 78) 94),(R Z4911 u78 78),(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,⟨(R u43 Z2247 43),(R (R Z5426 u23 23) u87 87),(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3418,(R Z6545 u28 28),(R u65 Z225 65)⟩,⟨Z1005,Z4348,(R Z7502 u28 28),Z1005⟩,⟨Z1771,Z5034,Z1771,Z1771⟩,⟨(R u49 Z2497 49),(R (R Z5550 u23 23) u87 87),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R Z377 u16 16),Z3617,Z6816,(R Z377 u16 16)⟩,⟨Z1140,Z4532,Z1140,Z1140⟩,⟨Z1959,(R Z5143 u78 78),Z1959,Z1959⟩,⟨(R u120 Z2666 120),Z5681,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u107 Z548 107),Z3817,(R Z6997 u28 28),(R u107 Z548 107)⟩,⟨Z1393,Z4779,Z1393,Z1393⟩,⟨Z2088,Z5269,Z2088,Z2088⟩,⟨(R u128 (R u120 Z2881 120) 128),Z5970,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3211,Z6298,(R u1 Z101 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4136 u23 23) u78 78) u87 87),(R (R Z7355 u16 16) u28 28),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1599,Z4946,Z1599,Z1599⟩,⟨(R u45 Z2309 45),Z5458,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z264,Z3463,Z6630,Z264⟩,⟨Z1029,(R (R Z4385 u23 23) u87 87),Z7616,Z1029⟩,⟨(R u107 Z1827 107),(R Z5067 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2519 113),(R (R Z5579 u23 23) u87 87),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z396,Z3672,Z6872,Z396⟩,⟨(R u120 Z1246 120),Z4588,(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z1991,(R Z5172 u78 78),Z1991,Z1991⟩,⟨(R u113 Z2726 113),Z5715,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z605,Z3862,(R Z7064 u16 16),Z605⟩,⟨Z1445,Z4808,Z1445,Z1445⟩,⟨Z2155,(R (R Z5329 u23 23) u87 87),Z2155,Z2155⟩,⟨(R u60 Z2949 60),(R Z6040 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩⟩,⟨⟨⟨Z160,(R u128 (R u120 Z3305 120) 128),Z6370,Z160⟩,⟨Z923,(R (R Z4197 u23 23) u87 87),Z7399,Z923⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z4973 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2326 109),(R (R (R Z5510 u23 23) u26 26) u87 87),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z297 u78 78),Z3515,Z6729,(R Z297 u78 78)⟩,⟨(R Z1068 u23 23),(R (R Z4420 u23 23) u87 87),(R Z7741 u28 28),(R Z1068 u23 23)⟩,⟨Z1863,(R Z5090 u78 78),Z1863,Z1863⟩,⟨(R u113 Z2552 113),(R Z5611 u26 26),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z470,Z3712,(R (R Z6922 u16 16) u28 28),Z470⟩,⟨Z1293,Z4702,Z1293,Z1293⟩,⟨Z2041,Z5217,Z2041,Z2041⟩,⟨(R u120 Z2772 120),Z5756,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u45 Z631 45),Z3884,Z7158,(R u45 Z631 45)⟩,⟨(R Z1487 u30 30),(R Z4836 u26 26),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2212 43),(R Z5350 u26 26),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2999,(R Z6130 u28 28),Z2999,Z2999⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40056 ok40056)
