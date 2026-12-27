import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s22727 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391835) (lf 90117) (lf 90117)) (node (lf 106113677910169) (lf 109962706092076) (lf 106113677910169) (lf 106113677910169)) (node (lf 105015911309471) (lf 1044936279357980728) (lf 105015911309471) (lf 105015911309471)) (lf 1827023)) (node (node (lf 92919001391241) (lf 107212987154460) (lf 92919001391241) (lf 92919001391241)) (node (lf 101716168335497) (lf 116009483894820) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485877828) (lf 8707691958588081111082) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 7315742763)) (node (node (lf 927828394254614662) (lf 15033172035) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228210703) (lf 9002947931467330224136) (lf 4228210703) (lf 4228210703)) (lf 44535523123217) (lf 2056315)) (node (node (lf 10268893331) (lf 1008898681950502940) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 8707628892800135020558) (lf 105015642841239) (lf 105015642841239)) (lf 1728663) (lf 3473695))) (node (node (node (lf 4630585349) (lf 3342697) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 9298113876334496874550) (lf 1368227) (lf 1368227)) (node (lf 106115691323553) (lf 1099008062188847212) (lf 106115691323553) (lf 106115691323553)) (lf 1876163)) (node (node (lf 11476770955) (lf 10603487262) (lf 11476770955) (lf 11476770955)) (node (lf 8560118009301034107016) (lf 6124949611188743929864) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 8707718983484380266544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906480301)) (node (node (lf 114908697059469) (lf 7084324422609508073488) (lf 114908697059469) (lf 114908697059469)) (node (lf 11879686313) (lf 801728703997820940) (lf 11879686313) (lf 11879686313)) (lf 114912858284177) (lf 1711436585663037532)) (node (node (lf 10330573028832560988180) (lf 13690830876) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 801728704534691860) (lf 35737953443865) (lf 35737953443865)) (lf 15101272277) (lf 3359031))) (node (node (node (lf 1105927) (lf 3473785) (lf 1105927) (lf 1105927)) (node (lf 100616656707719) (lf 9298059838636526469184) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681079912863791333380) (lf 8560081973902582349860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 7852564517)) (node (node (lf 80999653353768227677749252) (lf 878307492667850806) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926403964965) (lf 936836692550746120) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928551661581) (lf 9003083079038570184784) (lf 59928551661581) (lf 59928551661581)) (lf 1908913)) (node (node (lf 7674638256168252833928) (lf 138548129792016) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 7674611223571009454092) (lf 12282388627) (lf 12282388627)) (lf 942163) (lf 3547567)) (node (node (lf 3959660571) (lf 105563719991326) (lf 3959660571) (lf 3959660571)) (node (lf 11585104751532957909018) (lf 1071946882005975076) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 1007643) (lf 3178821))) (node (node (node (lf 22541666230281) (lf 900827137522073616) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 116561923440716) (lf 57727112241161) (lf 57727112241161)) (node (lf 5302198343) (lf 6494019617145101828134) (lf 5302198343) (lf 5302198343)) (lf 7047274535)) (node (node (lf 918828891648401540) (lf 954875284275494988) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906250925) (lf 7674611221371986198536) (lf 15906250925) (lf 15906250925)) (lf 1695823) (lf 2023543)) (node (node (lf 10182981044251920580612) (lf 9298023787849274884120) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 2007205) (lf 882793497424855054) (lf 2007205) (lf 2007205)) (lf 9003002017000365523092) (lf 3293461)) (node (node (lf 1302559) (lf 8265006128515753967656) (lf 1302559) (lf 1302559)) (node (lf 2072749) (lf 1062942981286101034) (lf 2072749) (lf 2072749)) (lf 8389369941) (lf 3440975)))) (node (node (node (node (lf 1138821) (lf 3375457) (lf 1138821) (lf 1138821)) (node (lf 123708011454623) (lf 123156845821996) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935550622) (lf 1044939577892864062) (lf 105565935550622) (lf 105565935550622)) (lf 1585320401457348696)) (node (node (lf 6198790635083801870468) (lf 116561319460892) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 97318121808009) (lf 116010289201200) (lf 97318121808009) (lf 97318121808009)) (node (lf 99135754527527676485861384) (lf 8560226092389193351210) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846250155)) (node (node (lf 44531361898509) (lf 16913031292) (lf 44531361898509) (lf 44531361898509)) (node (lf 7449403407) (lf 720654015100207116) (lf 7449403407) (lf 7449403407)) (lf 53331750395921) (lf 8255332411)) (node (node (lf 10671546515) (lf 837769590141796380) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925158) (lf 8560117990604973473806) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076798002143725928598) (lf 3227941))) (node (node (node (lf 4630683653) (lf 3342701) (lf 4630683653) (lf 4630683653)) (node (lf 10773096719422698307588) (lf 8265006138411358617658) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1581241) (lf 7674593222366639472676) (lf 1581241) (lf 1581241)) (lf 1925315)) (node (node (lf 13624270987) (lf 864783498371137576) (lf 13624270987) (lf 13624270987)) (node (lf 3959775243) (lf 6051171642093026263048) (lf 3959775243) (lf 3959775243)) (node (lf 13893214411) (lf 8781695112063214223410) (lf 13893214411) (lf 13893214411)) (lf 16040943823)) (node (node (lf 114910844559503) (lf 7822239221555506102288) (lf 114910844559503) (lf 114910844559503)) (node (lf 11879653521) (lf 936836692819181580) (lf 11879653521) (lf 11879653521)) (lf 123709085556937) (lf 2072769)) (node (node (lf 88520954912905) (lf 16912449564) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953526455) (lf 1098966279941685268) (lf 12953526455) (lf 12953526455)) (lf 15101272217) (lf 3391803))) (node (node (node (lf 4764852231) (lf 3219847) (lf 4764852231) (lf 4764852231)) (node (lf 1035920284480454790) (lf 9298086860234290741312) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 125907840344261) (lf 8707691955289546227748) (lf 125907840344261) (lf 125907840344261)) (lf 15638241477)) (node (node (lf 81000834017453136398098436) (lf 13087752250) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 59926672416781) (lf 1098966279136378888) (lf 59926672416781) (lf 59926672416781)) (lf 100344827939107644646129676) (lf 7852679219)) (node (node (lf 10134659219) (lf 1134990677302804504) (lf 10134659219) (lf 10134659219)) (node (lf 133603213631667) (lf 6789194529629104635916) (lf 133603213631667) (lf 133603213631667)) (lf 1990867) (lf 3326217)) (node (node (lf 10671579283) (lf 116558836432926) (lf 10671579283) (lf 10671579283)) (node (lf 12819325099) (lf 828753601639153702) (lf 12819325099) (lf 12819325099)) (lf 1810635) (lf 3293509))) (node (node (node (lf 79790579942186610048679940) (lf 10939924496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999397) (lf 123159127523406) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 8560118003799113007142) (lf 15503843527) (lf 15503843527)) (lf 16577781927)) (node (node (lf 5301739535) (lf 13690830915) (lf 5301739535) (lf 5301739535)) (node (lf 4228259883) (lf 7674638242969750470664) (lf 4228259883) (lf 4228259883)) (lf 100949364644900102929465358) (lf 7986896951)) (node (node (lf 117108257235077) (lf 8265042148516679974936) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 1071944681774759950) (lf 1499191) (lf 1499191)) (lf 680007) (lf 3473689)) (node (node (lf 10551960982613777367054) (lf 8265042157312772997160) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592315) (lf 828759099197292592) (lf 4362592315) (lf 4362592315)) (lf 8389369885) (lf 3244369)))) (node (node (node (node (lf 1597575) (lf 3514795) (lf 1597575) (lf 1597575)) (node (lf 1008911880453079192) (lf 102266795671606) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1441187619047669808) (lf 1044942876427747396) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15101272225)) (node (node (lf 7379454317793767399556) (lf 1597468) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447385737) (lf 114359947386960) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906181) (lf 9003056036550084984874) (lf 128107668906181) (lf 128107668906181)) (lf 68726792233005)) (node (node (lf 10035244958226898321416) (lf 9663905808) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 3288703017) (lf 8559928838321111941132) (lf 3288703017) (lf 3288703017)) (lf 12396644407632502259728) (lf 16846250171)) (node (node (lf 12282159239) (lf 927843783054671900) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 8781587005880947834894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 729173) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3277173) (lf 11074084997) (lf 11074084997)) (node (lf 11611218085) (lf 8265042167208377647162) (lf 11611218085) (lf 11611218085)) (node (lf 565315) (lf 6789167521225479897124) (lf 565315) (lf 565315)) (lf 7315726437)) (node (node (lf 15944059559947) (lf 11275624488) (lf 15944059559947) (lf 15944059559947)) (node (lf 1053936882281627786) (lf 7674512142180183867400) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 8781587028970692018232) (lf 13893197963) (lf 13893197963)) (lf 1958121)) (node (node (lf 97317584773261) (lf 7600923328666862616592) (lf 97317584773261) (lf 97317584773261)) (node (lf 32439284424723) (lf 1098966279404814348) (lf 32439284424723) (lf 32439284424723)) (lf 123709085556881) (lf 3187075)) (node (node (lf 7969714099905612644488) (lf 7527028273677414498334) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101717107875993) (lf 792723705108496420) (lf 101717107875993) (lf 101717107875993)) (lf 1007709) (lf 3350935))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663461) (lf 138551351017536) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747289221) (lf 8707718976887310499876) (lf 117111747289221) (lf 117111747289221)) (lf 15906676901)) (node (node (lf 95117487743109) (lf 1008911880586788928) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318390292645) (lf 8560027915313891016712) (lf 97318390292645) (lf 97318390292645)) (lf 130306960629957) (lf 8389566565)) (node (node (lf 15944596496403) (lf 86871619387416) (lf 15944596496403) (lf 15944596496403)) (node (lf 2007219) (lf 8781695091172493295628) (lf 2007219) (lf 2007219)) (lf 102762974726248130400632900) (lf 3375377)) (node (node (lf 12550627467) (lf 6863008542915004121128) (lf 12550627467) (lf 12550627467)) (node (lf 16845856939) (lf 1098969579281874982) (lf 16845856939) (lf 16845856939)) (lf 1663131) (lf 3424585))) (node (node (node (lf 84122371432583) (lf 878307490654584856) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999369) (lf 138553498501216) (lf 57728185999369) (lf 57728185999369)) (node (lf 1646665) (lf 8707908129171172032550) (lf 1646665) (lf 1646665)) (lf 7047258185)) (node (node (lf 87420906365063) (lf 1135023667417153620) (lf 87420906365063) (lf 87420906365063)) (node (lf 3288653839) (lf 8560117987306438590472) (lf 3288653839) (lf 3288653839)) (lf 8191291231262545068174) (lf 7986913337)) (node (node (lf 1237015) (lf 113259898847256) (lf 1237015) (lf 1237015)) (node (lf 93696104730989123407855638) (lf 7010501416418004992014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 974871) (lf 3391773)) (node (node (lf 105014166282383) (lf 8265096200508301541416) (lf 105014166282383) (lf 105014166282383)) (node (lf 4362592287) (lf 1044931881311469616) (lf 4362592287) (lf 4362592287)) (lf 14832804045) (lf 3424597)))) (node (node (node (node (lf 1089541) (lf 3309923) (lf 1089541) (lf 1089541)) (node (lf 319523) (lf 7822338321638029361206) (lf 319523) (lf 319523)) (node (lf 1441187619047669808) (lf 1098992669026058320) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 942147)) (node (node (lf 5033287691) (lf 918841536971112478) (lf 5033287691) (lf 5033287691)) (node (lf 6789194545579406164104) (lf 1071972720797663268) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 7674674293757002055728) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15906726093)) (node (node (lf 10035389090457605734408) (lf 7379454313390888255504) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 4362477585) (lf 738678309214519308) (lf 4362477585) (lf 4362477585)) (lf 14027448525) (lf 14020088513050675347548)) (node (node (lf 31337759301641) (lf 1135012667535654940) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362543159) (lf 9003056021156922195982) (lf 4362543159) (lf 4362543159)) (lf 6510288921) (lf 3162419))) (node (node (node (lf 13221601413) (lf 3375481) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 123157785346106) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 8707628904894762926116) (lf 1663171) (lf 1663171)) (lf 7852630117)) (node (node (lf 42333143965709) (lf 11543085091) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941055131685) (lf 765699906710355976) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 8560226103384309628990) (lf 59928820162629) (lf 59928820162629)) (lf 1941737)) (node (node (lf 7674566190327676371080) (lf 112159850332176) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11289920815357227327522) (lf 8707601870102859120652) (lf 11289920815357227327522) (lf 11289920815357227327522)) (lf 14027399313) (lf 3293443)) (node (node (lf 7969822190145161560200) (lf 94568603549726) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 864792845495894168) (lf 882795697656070180) (lf 864792845495894168) (lf 864792845495894168)) (lf 680011) (lf 3473729))) (node (node (node (lf 13356032135) (lf 878285499884830736) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061863) (lf 116561655005256) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412634141899923931268) (lf 8781587017975575740452) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 9003074085041038983332)) (node (node (lf 918813498284261508) (lf 12886237248) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11611234445) (lf 8560036922513145774088) (lf 11611234445) (lf 11611234445)) (lf 8707800064226900869260) (lf 16443662549)) (node (node (lf 46731190542357) (lf 94568200896536) (lf 46731190542357) (lf 46731190542357)) (node (lf 2007225) (lf 765699907113009166) (lf 2007225) (lf 2007225)) (lf 9003002018649834406084) (lf 3522833)) (node (node (lf 1279072873654468628) (lf 8264979106917989695528) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1532077) (lf 855777398426681386) (lf 1532077) (lf 1532077)) (lf 6510321741) (lf 3457357))) (node (node (node (lf 84122371432581) (lf 10200834072) (lf 84122371432581) (lf 84122371432581)) (node (lf 128104447402149) (lf 87970326142988) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 7674638261661448142890) (lf 57729796874309) (lf 57729796874309)) (lf 15638012073)) (node (node (lf 7600770206283894702214) (lf 14228676692) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7449485327) (lf 8560172030501967134728) (lf 7449485327) (lf 7449485327)) (lf 44535523156041) (lf 1693418338862694456)) (node (node (lf 3691192343) (lf 138548666662936) (lf 3691192343) (lf 3691192343)) (node (lf 105015777091751) (lf 8781388847497343172622) (lf 105015777091751) (lf 105015777091751)) (lf 2023641) (lf 3522845)) (node (node (lf 8191210140627843104910) (lf 7527091331768779194412) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4228309023) (lf 1044932980823097394) (lf 4228309023) (lf 4228309023)) (lf 794719) (lf 3359063))))) (node (node (node (node (node (lf 155655) (lf 3490139) (lf 155655) (lf 155655)) (node (lf 123705863954585) (lf 112161729380396) (lf 123705863954585) (lf 123705863954585)) (node (lf 864796144299327646) (lf 1062950677867495480) (lf 864796144299327646) (lf 864796144299327646)) (lf 1826975)) (node (node (lf 110511187435657) (lf 107215269134364) (lf 110511187435657) (lf 110511187435657)) (node (lf 128105521160359) (lf 122606553661476) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135164195684672269221896) (lf 8707718980185845383210) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7181262891)) (node (node (lf 1187857) (lf 15033983072) (lf 1187857) (lf 1187857)) (node (lf 7449600043) (lf 8707908112678497615880) (lf 7449600043) (lf 7449600043)) (lf 53331750412305) (lf 8389615731)) (node (node (lf 10671562903) (lf 11274616860) (lf 10671562903) (lf 10671562903)) (node (lf 105015642742935) (lf 8781415869095107444750) (lf 105015642742935) (lf 105015642742935)) (lf 2023623) (lf 3490079))) (node (node (node (lf 1409392645) (lf 3178861) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 116560447045686) (lf 1400995) (lf 1400995)) (node (lf 12953575601) (lf 6272640672762163413028) (lf 12953575601) (lf 12953575601)) (lf 1876131)) (node (node (lf 13624254603) (lf 10940039198) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 7674476113383164837896) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443753096) (lf 9002866888664269963312) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9298226494919463764140)) (node (node (lf 88520417992841) (lf 94567664025616) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460909) (lf 828750301762093068) (lf 12953460909) (lf 12953460909)) (lf 15101206735) (lf 2072827)) (node (node (lf 10330573028832560988168) (lf 13825064988) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362543145) (lf 828750302298963988) (lf 4362543145) (lf 4362543145)) (lf 14564368585) (lf 3408183))) (node (node (node (lf 1006706695) (lf 3506553) (lf 1006706695) (lf 1006706695)) (node (lf 127005875314855) (lf 109964048269376) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 8707655926492527198244) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 6778560549)) (node (node (lf 81000834017446539126980612) (lf 12215148598) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1044923083607834632) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939109294114947140) (lf 8781713156148537688168) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 15638077617)) (node (node (lf 1204243) (lf 711652306021744664) (lf 1204243) (lf 1204243)) (node (lf 16308953267) (lf 8560054939110678544396) (lf 16308953267) (lf 16308953267)) (lf 679955) (lf 3178761)) (node (node (lf 2080595987) (lf 109961766567966) (lf 2080595987) (lf 2080595987)) (node (lf 11585104751532957843482) (lf 1098968479770247204) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 104576584825608356753915930) (lf 3195205))) (node (node (node (lf 40133852274697) (lf 918841536031588368) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061861) (lf 123158993305676) (lf 31339370061861) (lf 31339370061861)) (node (lf 98531217785703672605851654) (lf 8560054953404329705510) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16577798375)) (node (node (lf 1171471) (lf 1135019269370642508) (lf 1171471) (lf 1171471)) (node (lf 11611185293) (lf 8560054936911655288840) (lf 11611185293) (lf 11611185293)) (lf 61028331806735) (lf 974963)) (node (node (lf 10268876947) (lf 105563317338136) (lf 10268876947) (lf 10268876947)) (node (lf 2007189) (lf 936836692953399310) (lf 2007189) (lf 2007189)) (lf 729159) (lf 3375385)) (node (node (lf 10551960965571011592206) (lf 9298023796645367906344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138551351525548) (lf 1071950180540858410) (lf 138551351525548) (lf 138551351525548)) (lf 6241820701) (lf 3457359)))) (node (node (node (node (lf 1597573) (lf 3408225) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 138550008840236) (lf 106113677861009) (lf 106113677861009)) (node (lf 105015844192414) (lf 1062953976402378814) (lf 105015844192414) (lf 105015844192414)) (lf 1585320401457348688)) (node (node (lf 7379382255801213173892) (lf 123158389325852) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128104984289445) (lf 122607358967856) (lf 128104984289445) (lf 128104984289445)) (node (lf 128106595147973) (lf 8781587021274110623786) (lf 128106595147973) (lf 128106595147973)) (lf 15772246187)) (node (node (lf 44531361898505) (lf 7084234350616960499728) (lf 44531361898505) (lf 44531361898505)) (node (lf 7449600015) (lf 6051171644292049518604) (lf 7449600015) (lf 7449600015)) (lf 53331750363153) (lf 8255266875)) (node (node (lf 12282159251) (lf 954863182198259740) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 7674728318260832927758) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777753) (lf 3260709))) (node (node (node (lf 4630814725) (lf 3162479) (lf 4630814725) (lf 4630814725)) (node (lf 88255274378863047984037892) (lf 9298023806540972556346) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953460897) (lf 8560036937906308562980) (lf 12953460897) (lf 12953460897)) (lf 1990851)) (node (node (lf 11476885643) (lf 878307491728326696) (lf 11476885643) (lf 11476885643)) (node (lf 7181131819) (lf 6124958618387998687240) (lf 7181131819) (lf 7181131819)) (node (lf 15772262603) (lf 7674728341350577111096) (lf 15772262603) (lf 15772262603)) (lf 16040911055)) (node (node (lf 88520417976457) (lf 100065222246416) (lf 88520417976457) (lf 88520417976457)) (node (lf 12953460881) (lf 1044923083876270092) (lf 12953460881) (lf 12953460881)) (lf 14027432137) (lf 1843393)) (node (node (lf 101715094446217) (lf 6715371534432717832222) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639145) (lf 8781695095570539806740) (lf 12416639145) (lf 12416639145)) (lf 14564270233) (lf 3440955))) (node (node (node (lf 9597689991) (lf 3375485) (lf 9597689991) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 113262583201856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 8781478931584518651940) (lf 125908377215173) (lf 125908377215173)) (lf 15638241445)) (node (node (lf 95117487743115) (lf 900827140743299136) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403915789) (lf 6125057697579801018376) (lf 59926403915789) (lf 59926403915789)) (lf 130305886871749) (lf 9224480056519836713138)) (node (node (lf 10403094675) (lf 10200776728) (lf 10403094675) (lf 10403094675)) (node (lf 1515699) (lf 8707655913298387664908) (lf 1515699) (lf 1515699)) (lf 1728659) (lf 3244301)) (node (node (lf 10671579275) (lf 123155906297886) (lf 10671579275) (lf 10671579275)) (node (lf 16845889723) (lf 855775199403425830) (lf 16845889723) (lf 16845889723)) (lf 2056413) (lf 3342661))) (node (node (node (lf 79791760533807327459983364) (lf 13087408144) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112224777) (lf 138552290541646) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 8560145025396877279270) (lf 13893165191) (lf 13893165191)) (lf 15503777959)) (node (node (lf 5301854223) (lf 13691805772) (lf 5301854223) (lf 5301854223)) (node (lf 3288686607) (lf 7674647250169005228040) (lf 3288686607) (lf 3288686607)) (lf 131405666967695) (lf 16577880247)) (node (node (lf 14295441557) (lf 109961363914776) (lf 14295441557) (lf 14295441557)) (node (lf 34638441930803) (lf 1098966279539032078) (lf 34638441930803) (lf 34638441930803)) (lf 679959) (lf 3490073)) (node (node (lf 86441664369572064459407374) (lf 109962437656616) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 855780696961564720) (lf 35738356244511) (lf 35738356244511)) (lf 15101305045) (lf 3342673)))) (node (node (node (node (lf 1204363) (lf 3539297) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 7822284278442500816950) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1441187619047669808) (lf 1062957274937262148) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 15101206689)) (node (node (lf 1006739467) (lf 756691601501478942) (lf 1006739467) (lf 1006739467)) (node (lf 101716705222793) (lf 129756533358700) (lf 101716705222793) (lf 101716705222793)) (node (lf 128106595131529) (lf 8781713122063677227050) (lf 128106595131529) (lf 128106595131529)) (lf 13429788191944845590604)) (node (node (lf 10035389073414974177288) (lf 7084261372214724771856) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4362477613) (lf 8707502790911056789516) (lf 4362477613) (lf 4362477613)) (lf 12396644407632368042000) (lf 1135045111048913082)) (node (node (lf 1253401) (lf 12482723868) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 9002947934765865107470) (lf 1515577) (lf 1515577)) (lf 5973385241) (lf 3391789))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 11342749829) (lf 109963645616186) (lf 11342749829) (lf 11342749829)) (node (lf 581699) (lf 7010528450110397169700) (lf 581699) (lf 581699)) (lf 7852597349)) (node (node (lf 24740957888523) (lf 13087604776) (lf 24740957888523) (lf 24740957888523)) (node (lf 8633913990596238000266) (lf 8559955857719852957704) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1679437) (lf 8707908139066776682552) (lf 1679437) (lf 1679437)) (lf 16040927409)) (node (node (lf 114910844559501) (lf 9298023783451228373008) (lf 114910844559501) (lf 114910844559501)) (node (lf 63225878470707) (lf 6272631652368769122316) (lf 63225878470707) (lf 63225878470707)) (lf 14027432081) (lf 3195139)) (node (node (lf 7969822190145161576596) (lf 7822176178857304195102) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953526425) (lf 801730904363253796) (lf 12953526425) (lf 12953526425)) (lf 761883) (lf 3375425))) (node (node (node (lf 11208351879) (lf 3506557) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174565) (lf 112163608428616) (lf 31338833174565) (lf 31338833174565)) (node (lf 125908377182341) (lf 8781505953182282924068) (lf 125908377182341) (lf 125908377182341)) (lf 16443547845)) (node (node (lf 112709673787525) (lf 1008913531800387648) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686315) (lf 8781388844198808289288) (lf 11879686315) (lf 11879686315)) (lf 121509793800333) (lf 8389566549)) (node (node (lf 46730922074131) (lf 7379454317788934766616) (lf 46730922074131) (lf 46730922074131)) (node (lf 16443138213) (lf 8781713105571002810380) (lf 16443138213) (lf 16443138213)) (lf 102762089264516544363790356) (lf 3408145)) (node (node (lf 15944730714125) (lf 7084369471799921393704) (lf 15944730714125) (lf 15944730714125)) (node (lf 138001528610995) (lf 792727003643379754) (lf 138001528610995) (lf 138001528610995)) (lf 2056347) (lf 3457353))) (node (node (node (lf 92918464454791) (lf 918841536568459288) (lf 92918464454791) (lf 92918464454791)) (node (lf 97318121824421) (lf 936823494854443016) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729259987013) (lf 8781695105466144456742) (lf 57729259987013) (lf 57729259987013)) (lf 7047028777)) (node (node (lf 113809185431687) (lf 14227767331) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449485351) (lf 7674701293364533772296) (lf 7449485351) (lf 7449485351)) (lf 8781650092566125297806) (lf 7852597305)) (node (node (lf 1677910035) (lf 8265096191712208519192) (lf 1677910035) (lf 1677910035)) (node (lf 93696104703966975552176150) (lf 7674584203072756809742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 103367511432038938879508502) (lf 3440925)) (node (node (lf 105014032031887) (lf 116559507521576) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341815) (lf 1062946279820984368) (lf 4228341815) (lf 4228341815)) (lf 16980353237) (lf 3473749)))) (node (node (node (node (lf 872488965) (lf 3178857) (lf 872488965) (lf 872488965)) (node (lf 352291) (lf 112162400469046) (lf 352291) (lf 352291)) (node (lf 175926222979120) (lf 1062977066146562152) (lf 175926222979120) (lf 175926222979120)) (lf 106994141370981130044981282)) (node (node (lf 5033517067) (lf 954870333990141982) (lf 5033517067) (lf 5033517067)) (node (lf 8560118009301034123428) (lf 792726998475997226) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 8560118009296671146032) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16980484325)) (node (node (lf 79724190736521) (lf 7600815242275805528080) (lf 79724190736521) (lf 79724190736521)) (node (lf 35737416605737) (lf 747685508469276684) (lf 35737416605737) (lf 35737416605737)) (lf 114912858316945) (lf 1711436586065756268)) (node (node (lf 31337759285257) (lf 12885426204) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339772715033) (lf 738678309751390228) (lf 31339772715033) (lf 31339772715033)) (lf 729161) (lf 3277107))) (node (node (node (lf 11074183301) (lf 3408249) (lf 11074183301) (lf 11074183301)) (node (lf 3691323431) (lf 138550948364346) (lf 3691323431) (lf 3691323431)) (node (lf 1613893) (lf 8781415881189735350308) (lf 1613893) (lf 1613893)) (lf 7315693637)) (node (node (lf 42334217707533) (lf 11544059948) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055131661) (lf 792721504474628104) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 9003083069142965534782) (lf 44535388872717) (lf 44535388872717)) (lf 1941713)) (node (node (lf 7674638247921714299016) (lf 113259361976336) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 11289920813158002606098) (lf 8781388846397831544844) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 15101206673) (lf 3318163)) (node (node (lf 1269787) (lf 100066161770526) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 936838893184614436) (lf 1531963) (lf 1531963)) (lf 1007699) (lf 3506497))) (node (node (node (lf 7305658333200028598407) (lf 107212047613968) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412670170696942895236) (lf 8707908128071660404772) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1892455)) (node (node (lf 7527046280383705464964) (lf 13087801408) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879686309) (lf 8707610875103090622472) (lf 11879686309) (lf 11879686309)) (lf 8707854109071898132620) (lf 16980549845)) (node (node (lf 46730922074117) (lf 100065759117336) (lf 46730922074117) (lf 46730922074117)) (node (lf 12416491669) (lf 792721504877281294) (lf 12416491669) (lf 12416491669)) (lf 8117540287063797563540) (lf 3358995)) (node (node (lf 1279072873654468620) (lf 102265856147496) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 2072763) (lf 882798996190953514) (lf 2072763) (lf 2072763)) (lf 8389402717) (lf 3490125))) (node (node (node (lf 92918464454789) (lf 10939990040) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716705222823) (lf 1044951121422778380) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535120437257) (lf 8707655929791062081578) (lf 44535120437257) (lf 44535120437257)) (lf 1049465172316979368)) (node (node (lf 927820697673220230) (lf 1135030264486920288) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4228210727) (lf 8560226073697495678984) (lf 4228210727) (lf 4228210727)) (lf 53331750412365) (lf 13872483031964266987576)) (node (node (lf 2080563219) (lf 756691601501437980) (lf 2080563219) (lf 2080563219)) (node (lf 101717107859607) (lf 8560036925811680657422) (lf 101717107859607) (lf 101717107859607)) (lf 1777815) (lf 3359007)) (node (node (lf 8191210140627843072142) (lf 100067101294636) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405495) (lf 855785095008075832) (lf 106115691405495) (lf 106115691405495)) (lf 778319) (lf 3424599))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539291) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910161) (lf 113261241024556) (lf 106113677910161) (lf 106113677910161)) (node (lf 105565935583414) (lf 1098979474886524984) (lf 105565935583414) (lf 105565935583414)) (lf 1843297)) (node (node (lf 110512261177481) (lf 109964249595932) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 116009886548010) (lf 128104447402121) (lf 128104447402121)) (node (lf 99135754527523827993837576) (lf 9002866885365735079978) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726059)) (node (node (lf 9346855575561) (lf 16912449571) (lf 9346855575561) (lf 9346855575561)) (node (lf 7449436175) (lf 8781695088973470040072) (lf 7449436175) (lf 7449436175)) (lf 53331750395977) (lf 8389615723)) (node (node (lf 10268893319) (lf 819749693805658140) (lf 10268893319) (lf 10268893319)) (node (lf 135802505322663) (lf 6789194530728616263694) (lf 135802505322663) (lf 135802505322663)) (lf 1630359) (lf 3522847))) (node (node (node (lf 2483134469) (lf 3244397) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 123157516910646) (lf 1466531) (lf 1466531)) (node (lf 12953526449) (lf 6494001601647080685604) (lf 12953526449) (lf 12953526449)) (lf 1925351)) (node (node (lf 10403045515) (lf 10603749406) (lf 10403045515) (lf 10403045515)) (node (lf 3959791659) (lf 8559919828922833928200) (lf 3959791659) (lf 3959791659)) (node (lf 1663051) (lf 9003083061446384140336) (lf 1663051) (lf 1663051)) (lf 1957999)) (node (node (lf 97316511015049) (lf 6863008529720864587792) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879686289) (lf 855771899526365196) (lf 11879686289) (lf 11879686289)) (lf 123709085573265) (lf 2072813)) (node (node (lf 10330573028832560971784) (lf 14227767324) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362543129) (lf 1044923084413141012) (lf 4362543129) (lf 4362543129)) (lf 14564368537) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3539321) (lf 2617319431) (lf 2617319431)) (node (lf 819747502366670982) (lf 112163071557696) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 97926681115943859833552900) (lf 7674674287159932289060) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906709733)) (node (node (lf 81000834017453136398098442) (lf 13087719478) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 26941055082509) (lf 1062937482117349384) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344237589254090412032012) (lf 9003083092232709718120) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1712305)) (node (node (lf 3422724115) (lf 918817891967795224) (lf 3422724115) (lf 3422724115)) (node (lf 12550824083) (lf 8707628891700623392780) (lf 12550824083) (lf 12550824083)) (lf 1745107) (lf 3211529)) (node (node (lf 2080595979) (lf 112160789856286) (lf 2080595979) (lf 2080595979)) (node (lf 11585104749883086422042) (lf 765703206855852070) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1827037) (lf 3227973))) (node (node (node (lf 40134926016521) (lf 1008913528579162128) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128485) (lf 138552156323916) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893181639) (lf 6789194543922755797030) (lf 13893181639) (lf 13893181639)) (lf 15638257831)) (node (node (lf 2080514063) (lf 13690830883) (lf 2080514063) (lf 2080514063)) (node (lf 8707655931444491223180) (lf 6789194527430081380360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100949364644900102929465414) (lf 974951)) (node (node (lf 14295408787) (lf 7527172385566955733016) (lf 14295408787) (lf 14295408787)) (node (lf 16443023509) (lf 1044923084010487822) (lf 16443023509) (lf 16443023509)) (lf 974937) (lf 3408153)) (node (node (lf 10551960982613777399830) (lf 105564391079976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1564735) (lf 1098971778305130538) (lf 1564735) (lf 1564735)) (lf 8389369933) (lf 3539279)))) (node (node (node (node (lf 1138823) (lf 3440993) (lf 1138823) (lf 1138823)) (node (lf 123705863905425) (lf 7379535399074901999670) (lf 123705863905425) (lf 123705863905425)) (node (lf 1581121) (lf 1071961175657136190) (lf 1581121) (lf 1581121)) (lf 1585320401457315920)) (node (node (lf 7379454313395251101828) (lf 286748) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 101716168319113) (lf 101165807853624) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595147913) (lf 8707908131370195288106) (lf 128106595147913) (lf 128106595147913)) (lf 1941613)) (node (node (lf 44531361882121) (lf 83572547584016) (lf 44531361882121) (lf 44531361882121)) (node (lf 11142328842870677880846) (lf 6272532573176966791180) (lf 11142328842870677880846) (lf 11142328842870677880846)) (lf 12396576851988690042896) (lf 16980598971)) (node (node (lf 10671546503) (lf 12214255644) (lf 10671546503) (lf 10671546503)) (node (lf 9076626847213796245654) (lf 8560172033800502018062) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6510288981) (lf 3309861))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 10773348921001831055364) (lf 105565599039546) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1581233) (lf 8781397866791225835556) (lf 1581233) (lf 1581233)) (lf 8929278100447367282850)) (node (node (lf 13624500363) (lf 1008898681950502947) (lf 13624500363) (lf 13624500363)) (node (lf 837764100167843978) (lf 7674485120582419595272) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13758980235) (lf 8560172056890246201400) (lf 13758980235) (lf 13758980235)) (lf 131407344877774)) (node (node (lf 97316510998665) (lf 102264245534736) (lf 97316510998665) (lf 97316510998665)) (node (lf 864788446778294416) (lf 1062937482385784844) (lf 864788446778294416) (lf 864788446778294416)) (lf 114912724066449) (lf 16913268928)) (node (node (lf 119307280490633) (lf 6862945487022662680606) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639129) (lf 747687708834709540) (lf 12416639129) (lf 12416639129)) (lf 1008925627771322520) (lf 3506491))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 116561118134336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111478853765) (lf 7674701308757696561188) (lf 117111478853765) (lf 117111478853765)) (lf 16443613413)) (node (node (lf 112709673787531) (lf 918841539252813888) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068262641749675245580) (lf 6789140484234552836104) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 112713566560397) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 6198817661073102192664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466533) (lf 8707691942095406694412) (lf 1466533) (lf 1466533)) (lf 1744981) (lf 3293453)) (node (node (lf 12550660251) (lf 138549069316126) (lf 12550660251) (lf 12550660251)) (node (lf 12550824107) (lf 936839992696242214) (lf 12550824107) (lf 12550824107)) (lf 1810587) (lf 3293511))) (node (node (node (lf 79791760605864921497911300) (lf 837753097467224088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728186064937) (lf 123159530176596) (lf 57728186064937) (lf 57728186064937)) (node (lf 15503777927) (lf 8560172046994641551398) (lf 15503777927) (lf 15503777927)) (lf 1908841)) (node (node (lf 87420906365067) (lf 13826023502) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449485355) (lf 8560090965708674318344) (lf 7449485355) (lf 7449485355)) (lf 113813078204559) (lf 16577781943)) (node (node (lf 14295408773) (lf 7822338305145354944536) (lf 14295408773) (lf 14295408773)) (node (lf 31339772796967) (lf 6125057700878335901710) (lf 31339772796967) (lf 31339772796967)) (lf 974919) (lf 3522841)) (node (node (lf 88521357615247) (lf 112161460944936) (lf 88521357615247) (lf 88521357615247)) (node (lf 4362592311) (lf 882802294725836848) (lf 4362592311) (lf 4362592311)) (lf 15101305037) (lf 3375445)))) (node (node (node (node (lf 1597579) (lf 3162467) (lf 1597579) (lf 1597579)) (node (lf 1008911880453030032) (lf 105565330604086) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 175926223028280) (lf 1098986071956291652) (lf 175926223028280) (lf 175926223028280)) (lf 8302034753247350751392)) (node (node (lf 2885787659) (lf 756691603313459230) (lf 2885787659) (lf 2885787659)) (node (lf 128105521225897) (lf 950363985986175012) (lf 128105521225897) (lf 128105521225897)) (node (lf 128107132035209) (lf 9003083058147849257002) (lf 128107132035209) (lf 128107132035209)) (lf 13429720636300764741676)) (node (node (lf 10035389090457605750796) (lf 86871082516496) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3288702993) (lf 8781289767206029213708) (lf 3288702993) (lf 3288702993)) (lf 114912858317001) (lf 2072701)) (node (node (lf 13745439023113) (lf 918839882200645660) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558569) (lf 8707908115977032499214) (lf 35737953558569) (lf 35737953558569)) (lf 6510288969) (lf 3457325))) (node (node (node (lf 10000375941) (lf 3342709) (lf 10000375941) (lf 10000375941)) (node (lf 15369314469) (lf 112162668904506) (lf 15369314469) (lf 15369314469)) (node (lf 1614019) (lf 7674611236765148987428) (lf 1614019) (lf 1614019)) (lf 7047258181)) (node (node (lf 15944059559941) (lf 918841537910636588) (lf 15944059559941) (lf 15944059559941)) (node (lf 1053944578863022218) (lf 738678308946083848) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 59928551710789) (lf 8781695115361749106744) (lf 59928551710789) (lf 59928551710789)) (lf 1958065)) (node (node (lf 97317584773257) (lf 105562780467216) (lf 97317584773257) (lf 97317584773257)) (node (lf 63225610002451) (lf 6493992581253686394892) (lf 63225610002451) (lf 63225610002451)) (lf 15101206729) (lf 3260675)) (node (node (lf 7969822186296669536392) (lf 8264898036627138740254) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416524441) (lf 828752502127525924) (lf 12416524441) (lf 12416524441)) (lf 1007711) (lf 3408193))) (node (node (node (lf 13355835527) (lf 3539325) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 8265069196502723313736) (lf 22542605918217) (lf 22542605918217)) (node (lf 8412670172896167502018) (lf 8560172045895129923620) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547813)) (node (node (lf 112711552868493) (lf 1135014321366990912) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 6272640657369000624136) (lf 97318390292621) (lf 97318390292621)) (lf 8707854109071898132676) (lf 7852564565)) (node (node (lf 46731190509587) (lf 8264898033328603856920) (lf 46731190509587) (lf 46731190509587)) (node (lf 1515685) (lf 738678309348737038) (lf 1515685) (lf 1515685)) (lf 102762974726248130400632852) (lf 3457297)) (node (node (lf 1279038238836817932) (lf 100066832859176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227823600260169882) (lf 801734202898137130) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 9224371956932425629850) (lf 3539273))) (node (node (node (lf 92919001325703) (lf 954870333587488792) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335525) (lf 950373879711924232) (lf 101716168335525) (lf 101716168335525)) (node (lf 40136939708425) (lf 6789194546121779052586) (lf 40136939708425) (lf 40136939708425)) (lf 13282128667113555558440)) (node (node (lf 113810124972175) (lf 14228414548) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228259855) (lf 8560145008904202862600) (lf 4228259855) (lf 4228259855)) (lf 8781650092566125265038) (lf 1693418338862825560)) (node (node (lf 2080579607) (lf 116558433779736) (lf 2080579607) (lf 2080579607)) (node (lf 93696104730989123407757334) (lf 8560027918612425900046) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1777875) (lf 3473693)) (node (node (lf 8191075032088930599054) (lf 123156577386536) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 34638576148511) (lf 1098975076840013872) (lf 34638576148511) (lf 34638576148511)) (lf 16980353229) (lf 3490133)))) (node (node (node (node (lf 1409359877) (lf 3211625) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 7822347328837284118582) (lf 417827) (lf 417827)) (node (lf 12953575601) (lf 1099005863165591656) (lf 12953575601) (lf 12953575601)) (lf 1892581)) (node (node (lf 9597722763) (lf 1008913529518686238) (lf 9597722763) (lf 9597722763)) (node (lf 8560118005452542083208) (lf 1062977069569114216) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8560226109437932765320) (lf 9002839867066505691184) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906676941)) (node (node (lf 88520417992845) (lf 92368640737296) (lf 88520417992845) (lf 88520417992845)) (node (lf 35737416605713) (lf 765699906978791436) (lf 35737416605713) (lf 35737416605713)) (lf 123709085573321) (lf 1711436586065756252)) (node (node (lf 10330428896601853558792) (lf 1008916274136809500) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3825655849) (lf 765699907515662356) (lf 3825655849) (lf 3825655849)) (lf 5973286937) (lf 3309875))) (node (node (node (lf 13221666949) (lf 3424633) (lf 13221666949) (lf 13221666949)) (node (lf 6912663591) (lf 7527172407557188288576) (lf 6912663591) (lf 6912663591)) (node (lf 46734412161093) (lf 6789194542823244169252) (lf 46734412161093) (lf 46734412161093)) (lf 7315693605)) (node (node (lf 24740957888517) (lf 11543273516) (lf 24740957888517) (lf 24740957888517)) (node (lf 59926672416811) (lf 828750301493657608) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162573) (lf 8781695121958818873412) (lf 59928820162573) (lf 59928820162573)) (lf 1941681)) (node (node (lf 7674638256168252850316) (lf 116557896908816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11289920815357025861650) (lf 6494019602851450667020) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 8265082710607389065360) (lf 3326211)) (node (node (lf 2080612379) (lf 102265185058846) (lf 2080612379) (lf 2080612379)) (node (lf 11584834533905444192282) (lf 1044925284241702948) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1007691) (lf 3522881))) (node (node (node (lf 1122313) (lf 878288798419763216) (lf 1122313) (lf 1122313)) (node (lf 31338833174537) (lf 138551887888456) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670172895966150788) (lf 8781695104366632828964) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944167)) (node (node (lf 918828891648401546) (lf 918844288233209928) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 97318390243469) (lf 8781397851398063046664) (lf 97318390243469) (lf 97318390243469)) (lf 8707854107422429315212) (lf 16443547861)) (node (node (lf 46731190509573) (lf 7527109335172172431384) (lf 46731190509573) (lf 46731190509573)) (node (lf 16443187365) (lf 828750301896310798) (lf 16443187365) (lf 16443187365)) (lf 9003002018649834406036) (lf 3178773)) (node (node (lf 10478164980977407000588) (lf 7600923341861002149928) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581229) (lf 936842191719497770) (lf 1581229) (lf 1581229)) (lf 6510321693) (lf 3359055))) (node (node (node (lf 110510650499205) (lf 10201096216) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318121824393) (lf 116009215311886) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729259970569) (lf 9002803834970951778346) (lf 57729259970569) (lf 57729259970569)) (lf 7449976939)) (node (node (lf 927828394321764490) (lf 15033172003) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 2886000655) (lf 8707800026287440527368) (lf 2886000655) (lf 2886000655)) (lf 44535523155985) (lf 1693418338057388088)) (node (node (lf 2080563207) (lf 10603446300) (lf 2080563207) (lf 2080563207)) (node (lf 135802102669479) (lf 7674611224670521081870) (lf 135802102669479) (lf 135802102669479)) (lf 1728711) (lf 3408159)) (node (node (lf 8191210140077751713934) (lf 102266124582956) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691405471) (lf 882806692772347960) (lf 106115691405471) (lf 106115691405471)) (lf 778271) (lf 3473751))))) (node (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 123705863954577) (lf 116559775957036) (lf 123705863954577) (lf 123705863954577)) (node (lf 105565935583390) (lf 882809991307231294) (lf 105565935583390) (lf 105565935583390)) (lf 12986944728738600517712)) (node (node (lf 110512261243017) (lf 112163272884252) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716705222821) (lf 122606956314666) (lf 101716705222821) (lf 101716705222821)) (node (lf 99135754527527676485877768) (lf 8560172049193664806954) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16040943787)) (node (node (lf 26939175854093) (lf 16912769148) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228177935) (lf 9003056017858387312648) (lf 4228177935) (lf 4228177935)) (lf 44535388905489) (lf 8389615675)) (node (node (lf 12282175639) (lf 11543085084) (lf 12282175639) (lf 12282175639)) (node (lf 7010591510958326464662) (lf 7010555459613533536270) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2023575) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 138550679928886) (lf 1351717) (lf 1351717)) (node (lf 12953526433) (lf 6789149506826970382372) (lf 12953526433) (lf 12953526433)) (lf 1892547)) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 3020251147) (lf 720654014831771656) (lf 3020251147) (lf 3020251147)) (node (lf 5302231115) (lf 7674674294856513683506) (lf 5302231115) (lf 5302231115)) (lf 1648378493627318350)) (node (node (lf 97317584773263) (lf 7527091316375616405520) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751733905) (lf 882793497290637324) (lf 106114751733905) (lf 106114751733905)) (lf 14027448465) (lf 2072801)) (node (node (lf 84122774184073) (lf 15033171996) (lf 84122774184073) (lf 84122774184073)) (node (lf 3825541145) (lf 1062937482922655764) (lf 3825541145) (lf 3825541145)) (lf 15101272265) (lf 3359035))) (node (node (node (lf 2617368583) (lf 3187075) (lf 2617368583) (lf 2617368583)) (node (lf 1035927981128999074) (lf 7822347334334842257472) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 117111747322053) (lf 8560118002699601379364) (lf 117111747322053) (lf 117111747322053)) (lf 16443580645)) (node (node (lf 81000834017453136196747268) (lf 12483584058) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926672416805) (lf 1071944681372106760) (lf 59926672416805) (lf 59926672416805)) (lf 100344827939109294114947084) (lf 1071986469257216176)) (node (node (lf 82814444134824463330082835) (lf 954846689523630104) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 102816619585683) (lf 8781415867995595816972) (lf 102816619585683) (lf 102816619585683)) (lf 1728707) (lf 3293449)) (node (node (lf 3959676955) (lf 113260301500446) (lf 3959676955) (lf 3959676955)) (node (lf 12819325107) (lf 792724804620124198) (lf 12819325107) (lf 12819325107)) (lf 1810643) (lf 3260741))) (node (node (node (lf 40134926082057) (lf 1135014318145765392) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833158153) (lf 116562057658446) (lf 31338833158153) (lf 31338833158153)) (node (lf 15503794375) (lf 8560081975002093977638) (lf 15503794375) (lf 15503794375)) (lf 16040911015)) (node (node (lf 43432789811215) (lf 13691543628) (lf 43432789811215) (lf 43432789811215)) (node (lf 3288686631) (lf 7010555456314998652936) (lf 3288686631) (lf 3288686631)) (lf 100948774286038799349235726) (lf 974903)) (node (node (lf 10268876933) (lf 7822320290746845429784) (lf 10268876933) (lf 10268876933)) (node (lf 1098979476094877844) (lf 1062937482520002574) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 729111) (lf 3424537)) (node (node (lf 10551960982613777399822) (lf 7527172394363048755240) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 801737501433020464) (lf 35738356244535) (lf 35738356244535)) (lf 6241755165) (lf 3211601)))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 1204359) (lf 1204359)) (node (lf 864779649745617040) (lf 7822257256844736544822) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356228145) (lf 936856485370658884) (lf 35738356228145) (lf 35738356228145)) (lf 15101304993)) (node (node (lf 7379454317793767399558) (lf 1335324) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160357) (lf 107762877620292) (lf 128105521160357) (lf 128105521160357)) (node (lf 114912455598217) (lf 8781695107665167712298) (lf 114912455598217) (lf 114912455598217)) (lf 68726792429613)) (node (node (lf 44533509398537) (lf 837748699420655632) (lf 44533509398537) (lf 44533509398537)) (node (lf 1450033) (lf 7674485122781442850828) (lf 1450033) (lf 1450033)) (lf 12396644407632502292496) (lf 16846315707)) (node (node (lf 12282224791) (lf 900822184887795740) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651826838) (lf 8560226076996030562318) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973385289) (lf 3326245))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 7822320309438543102010) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581217) (lf 6494019616045590200356) (lf 1581217) (lf 1581217)) (lf 1876069)) (node (node (lf 1155085) (lf 1008898681950724136) (lf 1155085) (lf 1155085)) (node (lf 1053944578930204834) (lf 8559928836122088685576) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15772278987) (lf 8560226100085774745656) (lf 15772278987) (lf 15772278987)) (lf 1958125)) (node (node (lf 114908697043081) (lf 7527136352371890192400) (lf 114908697043081) (lf 114908697043081)) (node (lf 1466419) (lf 1071944681640542220) (lf 1466419) (lf 1466419)) (lf 15101206733) (lf 3162371)) (node (node (lf 6789122479188201341064) (lf 7084306415907579953182) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 765702107344224292) (lf 106115288719513) (lf 106115288719513)) (lf 761931) (lf 3522875))) (node (node (node (lf 13355786375) (lf 3416479) (lf 13355786375) (lf 13355786375)) (node (lf 1384489) (lf 123158187999296) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 8560145024297365651492) (lf 125908377247941) (lf 125908377247941)) (lf 15906676933)) (node (node (lf 112711552835723) (lf 954870336271843392) (lf 112711552835723) (lf 112711552835723)) (node (lf 11068532859376786292748) (lf 7010501413119470108680) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 114912724033677) (lf 8389566579)) (node (node (lf 1220629) (lf 7084261376612771282968) (lf 1220629) (lf 1220629)) (node (lf 1466517) (lf 8781587004781436207116) (lf 1466517) (lf 1466517)) (lf 64327135043605) (lf 3326221)) (node (node (lf 12550627475) (lf 94569274638376) (lf 12550627475) (lf 12550627475)) (node (lf 12550758555) (lf 1044926383753330726) (lf 12550758555) (lf 12550758555)) (lf 1728715) (lf 3408201))) (node (node (node (lf 79791760605869319544422404) (lf 837753098071392280) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128457) (lf 138552693194836) (lf 57727649128457) (lf 57727649128457)) (node (lf 8486430125394151096454) (lf 8560226090190170095654) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7047274569)) (node (node (lf 113809185431691) (lf 1008922877850550356) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228259879) (lf 7674674271766769500168) (lf 4228259879) (lf 4228259879)) (lf 8781650092566125297862) (lf 135805928259766)) (node (node (lf 954846693886673028) (lf 112160387203096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930791) (lf 6789140487533087719438) (lf 34638441930791) (lf 34638441930791)) (lf 581655) (lf 3375389)) (node (node (lf 88521357582479) (lf 113260972589096) (lf 88521357582479) (lf 88521357582479)) (node (lf 35738356211743) (lf 936845490254381104) (lf 35738356211743) (lf 35738356211743)) (lf 16980386013) (lf 3391829)))) (node (node (node (node (lf 7158066364012550996100) (lf 3260771) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 303139) (lf 109963377180726) (lf 303139) (lf 303139)) (node (lf 175926223028272) (lf 1044949473497514064) (lf 175926223028272) (lf 175926223028272)) (lf 942183)) (node (node (lf 2885804043) (lf 900827138461597726) (lf 2885804043) (lf 2885804043)) (node (lf 128104984289417) (lf 1044951123033391140) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107668906121) (lf 7010591507102250238000) (lf 128107668906121) (lf 128107668906121)) (lf 13429788191944442740780)) (node (node (lf 10035389090457605750792) (lf 7084306408210998558736) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 4362477609) (lf 720657313635139596) (lf 4362477609) (lf 4362477609)) (lf 123709085573325) (lf 68727732084845)) (node (node (lf 31337759301653) (lf 954868679756480540) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953558553) (lf 8781695092272004923406) (lf 35737953558553) (lf 35737953558553)) (lf 794713) (lf 3359023))) (node (node (node (lf 11074117765) (lf 3252619) (lf 11074117765) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 116560715481146) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630403) (lf 8560054952304818077732) (lf 1630403) (lf 1630403)) (lf 7047258149)) (node (node (lf 24740957921293) (lf 954870334929666092) (lf 24740957921293) (lf 24740957921293)) (node (lf 1417261) (lf 747685508200841224) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 9003083065844430651448) (lf 59928551710733) (lf 59928551710733)) (lf 16040730801)) (node (node (lf 6493974569610265067656) (lf 109960827043856) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11289668611578869858322) (lf 6789140486433576091660) (lf 11289668611578869858322) (lf 11289668611578869858322)) (lf 123709085524113) (lf 3285391)) (node (node (lf 7969822190145161576584) (lf 92369580261406) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 106115288604825) (lf 855774099891798052) (lf 106115288604825) (lf 106115288604825)) (lf 778267) (lf 3440961))) (node (node (node (lf 11208417415) (lf 3383707) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241189) (lf 8265096218100487585864) (lf 57727112241189) (lf 57727112241189)) (node (lf 7822338331541218279556) (lf 8560226089090658467876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369543845)) (node (node (lf 774698310208405636) (lf 12885426211) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11611234469) (lf 7674593206973476683784) (lf 11611234469) (lf 11611234469)) (lf 8117504253868195217548) (lf 13724936101522781798484)) (node (node (lf 15944596496389) (lf 92369177608216) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515669) (lf 747685508603494414) (lf 1515669) (lf 1515669)) (lf 134704470204565) (lf 3490065)) (node (node (lf 10478164980977407000588) (lf 7379535391378320605224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1581243) (lf 828755800662409258) (lf 1581243) (lf 1581243)) (lf 6510321749) (lf 3391821))) (node (node (node (lf 110511187370119) (lf 1135014318682636312) (lf 110511187370119) (lf 110511187370119)) (node (lf 92919941079177) (lf 1004417075240370184) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729259986953) (lf 7010555475006696325162) (lf 57729259986953) (lf 57729259986953)) (lf 15638241449)) (node (node (lf 711647915559436422) (lf 14227767363) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 7449600049) (lf 7674728314962298044424) (lf 7449600049) (lf 7449600049)) (lf 1712209) (lf 1693418338862825528)) (node (node (lf 1677910023) (lf 123155503644696) (lf 1677910023) (lf 1677910023)) (node (lf 101717107957927) (lf 8707601871202370748430) (lf 101717107957927) (lf 101717107957927)) (lf 1777863) (lf 3490077)) (node (node (lf 8191210140627843104918) (lf 138549740404776) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341791) (lf 828760198708920370) (lf 4228341791) (lf 4228341791)) (lf 1135030266232471756) (lf 3539285)))) (node (node (node (node (lf 2483101701) (lf 3309929) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 113261912113206) (lf 1351843) (lf 1351843)) (node (lf 1581247) (lf 1071986464424575084) (lf 1581247) (lf 1581247)) (lf 1925349)) (node (node (lf 10403029131) (lf 1135014319085289502) (lf 10403029131) (lf 10403029131)) (node (lf 8560118009301034123400) (lf 720652915320127496) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 7674701315354766327856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16980484301)) (node (node (lf 97316511015053) (lf 6715389541134645952528) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416572945) (lf 792721504743063564) (lf 35737416572945) (lf 35737416572945)) (lf 14027448521) (lf 1711436586065690716)) (node (node (lf 10330573011789929414664) (lf 13422362652) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3825655833) (lf 792721505279934484) (lf 3825655833) (lf 3825655833)) (lf 729113) (lf 3326259))) (node (node (node (lf 13221798021) (lf 3449251) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 7822320312737077985344) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 46734143692805) (lf 7010555471708161441828) (lf 46734143692805) (lf 46734143692805)) (lf 7852564549)) (node (node (lf 42334217805837) (lf 13087637548) (lf 42334217805837) (lf 42334217805837)) (node (lf 24741897609229) (lf 855771899257929736) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132458639373) (lf 8781695128555888640080) (lf 51132458639373) (lf 51132458639373)) (lf 1908945)) (node (node (lf 7674638256168252850312) (lf 123154966773776) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12550856883) (lf 6789167508031340363788) (lf 12550856883) (lf 12550856883)) (lf 696403) (lf 3350935)) (node (node (lf 1946378251) (lf 7600923336363444011038) (lf 1946378251) (lf 1946378251)) (node (lf 11585104751532957909034) (lf 1062939682751217700) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 614427) (lf 3547567))) (node (node (node (lf 40133852209159) (lf 878307490117713936) (lf 40133852209159) (lf 40133852209159)) (node (lf 57728185999399) (lf 113263388508236) (lf 57728185999399) (lf 57728185999399)) (node (lf 1630279) (lf 8781713118765142343716) (lf 1630279) (lf 1630279)) (lf 7047274567)) (node (node (lf 918828891447050372) (lf 13423370312) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686285) (lf 6789167505832317108232) (lf 11879686285) (lf 11879686285)) (lf 8707854109071898083468) (lf 1135041812513980628)) (node (node (lf 10182728842672787832836) (lf 102264782405656) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1351829) (lf 855771899660582926) (lf 1351829) (lf 1351829)) (lf 9002984002601856041108) (lf 3277077)) (node (node (lf 1279072873654419468) (lf 7822284270745919422504) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 2072769) (lf 1044928582776586282) (lf 2072769) (lf 2072769)) (lf 6241820749) (lf 3408207))) (node (node (node (lf 92919001325701) (lf 13087473688) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104984289447) (lf 950349690858405902) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729796874249) (lf 8560118005998136262698) (lf 57729796874249) (lf 57729796874249)) (lf 7315742795)) (node (node (lf 927828394321764486) (lf 15033720928) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 7449436199) (lf 8781587002582412951560) (lf 7449436199) (lf 7449436199)) (lf 53331750412361) (lf 1693417238545760312)) (node (node (lf 3691241495) (lf 837761893560287260) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 8560054940210190172174) (lf 105015642841255) (lf 105015642841255)) (lf 2023635) (lf 3440927)) (node (node (lf 88521357598865) (lf 105564659515436) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691372703) (lf 936849888300892216) (lf 106115691372703) (lf 106115691372703)) (lf 1843423) (lf 3359067))))))
set_option maxRecDepth 524288 in
private def p22727 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c57e445388a6005a6c6c0630345362e1f684149b1305640d04cc987f233226c3c3b3035d36161cc8a769b07165c2ee86089b030f9c20a4d7f8a761cfa2aec16b0ab935f62a485d49af70c640318aba9af3149c27a4d77887a303a6b9c6031ae535d62ca850b0c0d35ce1fe8cd09ae317746954d458f661eec42b88110ef6203c6a281e4899b151426647859a5605d440981e50f7e1e126b7c5ed0a6218523d2c83f0f4935b62ee85991a5606846b5c80d1ad320fc3b34d6794ea07926b2c84f109a1c7a6b1c5730ec6215c3fc4d3f8f661eec42b88110ef6203c0f285b30c1134f62fc81c70c0e202442b817507ee34f2698cd3f0ef51e0e3c18d31082d35862a285f10ab9357e2a2855c9abb111c2ac4d5b82fe34726acc7bb15ae079a6abc0af03b535562a285589aa720444074d51838207626a7c1d91a9b2ab43b24835837a05d441a81e4812333640d0408f811e001c0484d4b8632105a6a4c3190821351e2fe80e503d135162b386089a87056457bc53f15ed3506383871c9a7f215c4044d3d8ef6079269dc60307fe34e60c781f69a6f072c07681f495fb164c29f8afc9a6b1054699c80f1a6320443dd4d2f8802063c6684d2b8b321822694c4650941347e427884c9a3b17f41f581c703c934364058cca99d71fd440888530e392c0605c8063153d2bfe42787ce8fe320fc3f84afd8aaa06843f7c7ef109e1d9257bc5550fe220fc3b981d895e71c743048aef99d62132575c18703652ba62e0871c95c31b3438e4ad790221e0a558c3e503c92ab6427877094ef0fbc6698a75882a24863bd88570f6520d60ec87c98ef6215c3b747c18306334239fc5ff1a191cde2f884470ab519ae1d2859f034519a633586690b111cce01a80de8e5f210c343c8110ed5122e324848b0cf50b6611180a105b20aca16bc11f01ad038633282d681bb037400480e08d0b1a14157438183060e04201427f8cca09fc6964051815213b407b80510b1113362f5855c8947029c158440f900e1f221fdc4310a9e110a17ac5a30b110bbe39f883483730d8458084a3037209d457782791a390b9e0e881cf002d0b5e029824c837306e468f82e6853f1cbc00241b99a3e2ba41778aef0372103c57983c90f820bbc5778d1f15d206e42078af307920b5c251821f04f2133415741b985ae06e468f8ae9043e0bd4579829f15ae1ccc00680a1014e2a8c09d8aad020e248417c8aff0d0e199c15783fb04991cce14f8ad7094609e416b8d1f043e0ac4266c6850d0e1b1a14fcd1f05de128c11c829f0d62347c2668ae88d131ccc00244cd85e62bfa177c4a304ea2b5c68f8ae905de128c13a8ad7079234aa0dcc2b71a3e2ba41af8ab1099a0064011802915462bdc39b8afd057a2b8410f8a7514ee02840dc80de899b0adc1af8ab11a3e2ba439b8afd05920af45518ae1006e028406f834d15d60d84580835515de028410f8a7514ee1a242a784cc8d1312cc050821f14ea29dc3988833099b2bdc0dcc4d3099a06e434485d5079e0ab239bc36116020d5439b8aee906710c431f854f088913462d1855c8997134426585d48f33211c3cc47418e821db2418c73b10651f066958ad68e6f1bcc35c8afa88bb10d422e46a380b21622328c82d1061128e1b08b01043e0d545778651006e0b8c251465186aa2bbc1a68aeb06be2ac41b08b01043e2a8c0118d2f1a2e2bdc218863f0a9e1cc422284b31a52130457e86510d0a08dc351800907b60aca398c1450d9208743e087c70e621cdc3cc875f06760e7c0b04d2f85ae34a2696c053049134ae68f8ae9043e0bcc1788aff155a029c66d4d2995c2347c57482e705d634a40298aac9a532b8468f8ae9043e0b9c17682490cce2bfa414c73f10511e46423879085eb347c574821f05ee0bd457f8aad0d0e029c16b82b085df0bbc57944df84e6087c69382370c3a187c26f4d27800e00241248625056134960a283368f371cdc3cd4d1f9a3e0d845804d23886a00fc32b84589a4310d401f865708b51d860b0873b8e761d8268fc35515de1bcc3608afa894708dc3258d1c8007087412f836d0946000c19d4d1d8de62bea26fc249001a0ac226cc4df0b92136268dc4ad09b5031e0638837904e1d36403874c8f8b20dc3e24d1990461a5268bc21f007e195c11b4d15904a1e2641b87889a2718f4013822e9a231a2c05682b29a1f1a1c1584d0d8bd6168430a4d0b8ea203fe42b877a81fb03f400680fe9a132be458184c11549341e20c8d05907a20fc3db4d03905e1f4a173cad715d20b9c5704d018bfe169c29b861499ff17fc2a285a10b1133862ff8517095213c2248c60119c1122e248848b0b111c46388870f0c5933f60e580168947198411f449d894615dc24e4cfb8b5606d267cc5ab036d33de4058cf5909e1fba679c1d719e31fc441f877299df17740eb860719db1dc4675c84f101533a625384c499cf0ed40b581b499cb180423284a90a2a13c2671c5ff0a3a338623284f499bf11942ff851d09e1337625484d499b71a1c15a4cd98ef6215c3b14cd783820f0266ac68b0ba906e666a82b307a217520d7c1b90af606ba66ac3cf01560aca3f3c47b0882144c3e188490fcd334e2fe81bd199933460e681f6893f021c24f4ccf8b3e0e7c37c4ccd87de3322665c5f90b1a175c3044cc982fe0792663c09f01461752115c2170455) (ReplayFast.packedGroup 6 0x20f62fc8d6c906b17e469f482f8bfa20d2416c5e31a8520ae2fc8d44904317e467748198b5638aa40bc5991a79108e2118408902b18046bc48118bf235d2342c5f91b05088e1118684900f087469248058446349a10bc2171a251efe2d28ce683cf17f40f3460d8bf2183219dc21d06750ce610e8338867b087419e4337843a0cda220c4310881110e2188442888b10c4222422f842e08ba273c5fb09cd155629f85548aa314fc2a8460b8bf2182a0f5c5fd03d5078e2fe81e283d317f40f444e58bf61392274c5fb09d108b610b822c8453085c11447af8f7e1eba3fdc8110ff51d5e40887568eef20443bb468990921a223e1c8490f851f6641787d88f2b20bc3ca4755905e1d5239ec83f0e79200e41f883c8eb7213c3ad47d7909e1f5a3c9c84f0f251f3642b87cc828f215c0a347a790ae1e9a3cbc8570f2d1ec63d888208fd71ec43f547cb8f621f2a231c80708c51d1e40387468ebf20b43af47ff908e1ffa14fc847053d2006423882a8c37205c30d47ff902a186a3fec8190c35170e40285c28ff7200c2e147cd8ffe170a3adc8010b8515ce3fe85728e7b1fec2b944638f9a118a0a3c75b028d001639e80048e6b1cd40024e078cc208fe10c823e9b7b05fc0f2c5fd03c935be2cc86078bf2181a6aec5a30be23572667c6e7199d33362fe8ccc9a5b17fc6b74cdb8b56381a3e0c6030f8120ce014883281c3088407044a38446128a365c2211a59152e1118cda88ab10d422a445b886a116a2a4c5490d9505362a5814c846f087c11b424b8442092a126c22104990ab611182ac8c2b17fc30a424984420922123c221048d091611082448ac315142b0455b8a8a156a2afc5450abd115e21a845688b310d422c44f18c0213c2237c43708dd0ad611182b4855f088c15742b384460aca158c223056113ce30084f289df180427744f58c0213d20fdc60303f507d630181f499a3180c66841f78c0607da0fcc60303f114a62d385289a2310046de427f844209fa26fc2231a210b4616884de83fb180c0fe4e3383c616fc273452188ca14842504e318952136a717c02d011135c60bc83748ab319cc2ac4d378f521df2695c6031a6d2bfe200818f0715210e21d88418d1a1362294c5ff0bda14a430a480f8bd235423edc85310221f6a3e9c7f510a51dae2308ce909062bfc3eb47678bf234ac407880d102220fc42187671c111da62fc8d708ab31514033859f074e21042b8856d03461da43b5882f10221f4c42184850dfe10ec36685589c5b03b407880169b5b167c2f48dac9c13167c1d380670ce638223bdc8570ef63322304c5f90c1138ae29c8083036216142504e29873a1b9c37c4e278e0e2bca712cd4f033921062a2859f074e19cc71286fd0ade2104421882f10221f4c3b58485033a10ec0a7855a9c4b167c1d380670ce6068c39786fc9c47080c0d94e218bda145c26a4e1f840634ba70ec5ff04061f02426c84f109a1c7270dc83b0de93866302872c9b670eb40b58db29c2f17f40ba81e49c2b178c0ac8d509c270fa420b4e11829e357a707c14f036533c62cd86730df91f4641f87d08aa714fc0ac8d5119e2154a706cd6b03391f563b3883f0f6e10523b6c76d09061efc3ea47798f7e1de2705c5e302b206746a68d509c1337dc0d14e07830607fc04181b09c0b02e45944e03873a380637386fc8abb16942ae4dff81a6005a6fec53f0aa537866f0841a9bf70c5c4e74da98bfa36a26fcc5fd08321ecc3db8857107e1dec41e81e51bef15c437e4df5955a1ed26f9c461090d37c60d2875095ef178c57b4def8f3a1ce600288070e711e162ee81bd0bfa1e122aec6db0ab9343e1118d0e9bdb05d40d04ab18bfa1b842b88ab1071537ae057813a9bd30e8c1f88dd693f301840d1491f923e02e44fc4de790161dc6427877103b533262fe8cc895bb16140d84ad3955a1d4a3fac8110fe91d663df87588fbb2c14569825715b9069642b87dc833b06942b3819c9bcb1e843d94de38b8216c40ec4de18342377e6b487b69abb15146ae4ddd817213f408a47378a8a1cda6edc8131bb31ef420d4dd7862e34ce2fc8d3289a315142f986db09a136262c98d888abb15142f9855c9ba7060c30181ff03ea06dc0d980ed1ba5375630181f5178e014c1224dd382c636526e8c3a30bf2360c40788110f760c5c20d4dcf8746373a248c51f092134ce6998d829b9f0c5c20c4dcd82ea359a6e5c15903b137260ba8dc787e2359e2fe8d669b8b15142ae438987122132490c3eb02ea10544908d1c9ab317f418c80e51ab2105a6e1cd1f0f6936de2cf8db69b83167c2f4853f02b21b4c2aa8dbf9b2e1be26d6c53f02b236b20b2c16d02ca005a6dec603031e07340fe4dbb8b0a160c1c54db9895217526dbc1a10e5e1be21c4c84f10750e1e1c38587071136d63bb881110a536ce0c38db18b4a06ca6d7c53f1b5b1b4c2aa4d2f8c0634ba6d5c5e90b3e1b4c6a14da983ca369e49084189b4b0fa420a4da38632106a6d0c14f03b1367e34f84dc9b3b02e40ed4d398b9a171469c4d9b87e210526ccc08319f1365e67a883a9b2b01e4038801695e717e42cb85db15e51e8e1b883c10f461ea642787a89b2714fc21e85508f43215c3d04d5b90761be23fcc8570ff215ca53ac3ef14ea356a699cd3308311ef63df87bc8fc720bc3f14d918d3e14cc26d4d8f82b2)) (q (ReplayFast.packedGroup 6 0x912797c4bd1e5b19f434a4f2b809a0912794c66504913c9e021806c9e4b165451f4f2387560e2a790cee1018132ee203838a994b011411f4ca388fe19d264ac3f1136d321632e867498fb0eb40db454b814e152a627c1bd0bba075a567c4b913cd0bde33386ca85d30ba46518c7d06063292176c2ed04d2099c57a42ed989e09c456742e985d232ec1768c8485d30ba417b8c9495cb09941358ae49e3f007c1154d159a2a1a5278ec02504553c6e691845900660a82696c5a9041a34b2693c0e70a06349c0f34f1988c213fc27346ab8d5611a42774f178be212a428c869d089e135278ac4930c9200cc22d4f138b0a12340d84f118b2a13fc3034f0f8296029400b4f0d8b2a18322b1c5630ade181c69881e49e17063c1ff820503f51bee37386730df53bbe2ee8d350c1126162828eee923f247c4c24f098eb2204a493c0bf016e249a73ace7503c539065568e4083bf0a940ef4ba785822e9a0efc311185d07560ea85b303bd16be2d786069e0f053c77d4ecb8cf23b2a782c5d90c0d3c0e01c809d01b135ae2cc850b00c618346b58e4e9dff207c33a4ecf807600fc2ad47378f6219d2223c4471af10dce4018d691dfd08762d18d5d0e6e1b340a78ece8433086410e83729e031e043f1877f0bfa039c230873d0b7316e427341a18b3e068277fc59f199e38440d04ecf8dce3b3a77ec5f10ac13bee2d187369c5b00d401c855a99fb0624716818d831207ec0fc818d19f93be603d8073002d3bde04e80fa9deb16643044ef3810a04fa778c6750f621e3a777c43d0bae33a43eb8e4081e711ac07984f09db70b1c6194d79810a3b6a0c4c1c9031207da1fec1c91af10e261fe81f8816b1be41c48720816302d40584eed8cea01b43a3881e9b6f1b346db4e8f8b4e3a3a71fc18d1c7d3bae031819c92cf16442cd89669dd31b9c4c645378b4e14dc2504dbf8da636fa773c7070e3d3b962cf80631c9d36fe6df85509dc717843698ceb0aa93b863c4874a9dbf1fc44288d409dbb1a4438f4edb8cf214e424e49738b2e25ca048c1750122385a4b9c5910b3e25ca76cc17903413b5e3738a229dab1b9c4ad4ed38b3e200c6b486fd0ae20682722c43d1c893b462c886d30bc2398a767c1791b6d3b360e085e903b53b2e232851f094120862cb88209d930fbc0bf883508293b1e2ee868519da3a0a762c0870762061c67c4ec38f3e20a434a468b82fe1a2a6a7cd4f033d3b061d38061033934365568d0c9d7f17d434f84d49d7b1b4c37c4ebb8cca093275cc6d30e393ade299813a9d6b351468f877c816302e40588441000b1f2c002477b8ef62022759cced0ed127e61d389f89d6302841584eaf8a3213ca717c04d1c5d3ab621c85d49d5703ac0f14ea98aa23a9e21d84d69d4b1b4c72a4d4781fe36f2345c3f91a8d02b634580ad05613a8e1fb81e68ffb1ff420784408d0f1a1c0d14ea1838e0fdc70b4e9f837a079274ec52f0e7d11be23785888e33212c38c4e9b81ce3932722c5df19d239142a84d978aa2365c37a4e998e0e1f3274bc5ed0a5e185274ac76f01fe0694749ce6903c53a4607281e688ab194c22a4e8f8cf214d425043c187821ebe3d788549d1b33b43044e8b9aa61822744c0e716c51a6e34f869b08b13a1e04e80d69d0b11942774e3b955a347c71d4d3f8be235842ad86cd087634fa263c5bd098d3a0e0de81d89d03129c3e64e7f8072115a2c3c587036539f62e884da9cf700e473cc65308b5390e2eb858d0a0a10f47214e7788b6193c26d4e038ce6380a41fc461107d337628c8cdc9a331ffc68c467f8cfe1f3273acd310c0d39ce04081ae9ce30d242a44e6f8cae1172736c587036d39ae0c181b69cd315bc2734dbd87ea071c6de4e67809a0a6a71bc5a30be61a7c2958737088e38da732c179073e3622731cdbf0aa911b62368cfe8fc335a43f047418e82215206dc09d01b539863e884829ca7167436685610876122472984829cbf1f643ba4e5d8096022a41fc0e7107d396e3f187809cb315c437c4e57806600b426c4e3789aa1364256803501ad0d0e37583430a911aa631684af895e1aa427741fd839a07f20c5c18b1c6d343e0538d0e8fc31dfc3f0883e9cab393c3978cce9ca715bc37981a29ca310ec26c4e118d9a3842700c39f1c01393e0bc839f0345393623084e69c9710ec2a844ab89561752423c329010a19e40a0813f093a00e404e80de832306444234cf38bd205646798dac9c9305d40de81e299ef33dc2a84e478bba18240de880901fe078a722c7d90fe5390e6fe8cf51c83202c3034e3f8312005a71ec1f5039a101271dcde30e3938e6428871c9c6f0d040a64e358ca61162719c0af01c604e2715cd970aa1356e25484ee95fb164c36985e10aaa2bf467a85711ab511d637385930a7e1b4c2f08ccf107220ec3fc8cf508ea15426fbc5bf09cd360e2eb86d30c0e33dc2aa4d79831205326bac3e503f935be39c87fc88ef11dc3fc4d6d9ad2200c2cf8df71b1135162f48d409a870eec1f147ef8b3e05646d687ef033d34fe69f86f49a7b068c6b48d3c9a7f15b42404d3d901a1832693c0ff10121832692c4770df9344e2ee8d6e99df0cfc1c34ce7807a116242bc4a909e11d16252868d09b508ce11a823308b91a2603686890e89213e0a78d60909300bc019855a908f062c00b483f8bf638ca3f3c4310fcd) (q (ReplayFast.packedGroup 6 0x1c5e057813c898b06f46e444c3894e397c26244b78e7e13dc1f885e9037a17f46b384150ad61ecc3da87b7155a347c261880303b6396438b84b6a02b165c7ff5001837a4002809c5e11f75404618f841aa01f24e452987e114bd40362f0853f1a82212c4298e991d531fd42528ea8a01717846a05009874a02427cdc39914e93c4e3838f9b0e39356e2f685171e26356a803c1bd03ca0764707c1711c1d40162278c2c9cc339844065003813a05027f8cff11f9540062f481d89fff176c3044f0181ce166c37383ef02fe3c040f447e182ea1f826eccdd9108939662b38e589eef3ddc6b344b78bca1f3425b871e9f9b35fc39644c38fae347c2618fcd0e353ff61f881e68987179438f85bd09853fee6da81da9d2b039c2538e9503b53dde3db85671eed1f9605c8e9b03b61de43f24ff9837a3562752c3eb0e0e079c20b82eb85d60f0a510c3f103c928762c8898d1d4a267a507c1bd074a3722494c40d0e5915a65108a1d125215a45074ff78726359a7fac43d1fe716442ef85509fe321143de84149fdf15745364fed86ea159412d84129fd7061c1d881b49a4b1b9c05a473d8e7a200c6924fe9830e021c1d88cfa9fcf0ec47394fe58bca3b727f1c5e51a8112062cd85df087a154437984809b2f16446cb4da79b4e079a7f0cd070df1370e1f58d411b8610527efc4fd19d1337e0e383eb1a82212c07f8cdf1edd3f7638885d499bf129466f81e69fb70c641cc817f1f2915a607384a70bca17f40e383eb0e0e079c2b4877d0ad61d6a7bbc8031cb11f6e4b3896b1eee25d2264c7db09913f667e684c89d37141c2538e9a9d4b1b9c7bd447588ea3a927ebc31d1f3913362d084cc8a3b169c232851d09353e763488f9d08353f5618984189fa710ec2ab4fd181fe3a8272dc7b708311f8603180e708c21f84335472f8dfe1cbc3354d0b9a1604522b4c5fd094e039c27e8e5b03c615a43ad877c9f9f14940794cdf81c6337a7e6c43b0d9a30b20e2c7071459070e02481c3038a057e39a875f02bd3f2e37383990df11ebe38385e50f5d3f2618c8f949f8f103c2214a2987e20fdc5144fc5874a24821e0c3c11a813e3635d81408ddf189c31586ef1f191c4e315862908721c4a070c29901c20a82731c5911cc53f0e02580f69cdf00fc7374fc18dda0e327dfc245048e015c334448f8b42133471a855688b3123c42484589f7b01cc12082989f7716446d74fb98af215ec1c54eff8af615e41c68f851dfd3ede02580888cab25d421e896a85bb195416e8f488e331c1c38c8e998bfa3a627dac4f7027d3ece27d8f049f630fdc51c42f58c02119417a4faf8a0e118472d4fad8ce6177c21e8e2a9dff090400b443388663bfa733ce6705413eae5778d408f5f3eac15287ae9f571c1c76e4e679cce022a3d7c7af078533de282843d19ee181a7d4c0631ca53e9e348871a9f4b14247824fa3854a0f0a77ac5d91de93e8642481b09f3f071c6ac4f9d9b861c6a7cdcdc3082d3e66003800901ed3e5e2d3851d1a513e5607283f11b4e07a272dc4a701ce078c6f2ce5b09cd0dc620c8de506e133fe18e841a898f16c426344698dda11a467f4c998c26326266cc3eb02ea3cec66c866a9f27167c1d286fc9f231b9c50a4f8f875608c414c4f8d886e151c2c440cb8196034400b423384660a82715c5911c553e2e1a28f869f13187c312867a9f0f06040a645878af2161a7c2c22504420e32771c1871dc606da56ec57715b93e0e025802d01193e0629a861498fb05ac7be46f7830e31f22b2c6f70aca1bfa715ce2b0dfd3a660e38e989eff061c04083b1036d3df61da8e7280ef061403b81b09ef7179421e8dbe9ef307ec0fc857b0b9a18527bbc5e50da610f46a087d30aa13c4e2bb86149de714e47794e838a4a18542bb857b09e217440fa46fb873a1bea6cec5e71b3927e62cf89f89cab167c72a4d5987e23562572c26915c9393e2bb8f129c03167c70045438b3e393a231c5dd1d05051e2a18146886710cc2314423870a108a1dfc653077d38be13e8e2e92cf167c4b34f75814e0ab22abc5a10aad3dce19783c505460d341724d8f8bd2363a7b8c78303cd0bd62a282f489cb13fc23084e49edf03fc2fe87071a3a071c2b587cc8f7f061c04387be9edb0734301870d0bea17527b5c1cd03e93da60ff8183036e34ac6ca4f67894e3c62771c579071938862c68ee298e710d421c8e20985b16842f58d548fbb31cc3ee826104d630b27b2c4350b4a05ac2ad47138e2617527b1c289046d31ce5828c7304aa31727adc5391eb53d862998ebe893f16ac21a84370cf2127a7afc70d0ba93d7628c8ebf886a10e475f4f5b886a10dc04185ab0935367e21a84390bea367a5a4cb49169a0af459f4f5985163d2a7abc8eb11be10f447c482d874a0682077c0ef096213c22abc5eb0ab50efe2ab845a877b0efc2e083bc8e43164c416471b8e3616c43904d838b2e360a7aac45b09a9277e4ef86d313c53d4e1fb89b89e9f0ab415780091e9d3d46096832c9c5f04b471742b18c4a0ac27a7c61f046d3d3605082ac9e97192c7a4c037046d3d1e02681389e8b049c07e4f4386f210227a0c665048d3cfe364833c9e7b00341584f3b838e385a79cc3db0e5926162cd89849e6b192c1488031046d0a161428f349e6f01b43a3878c9e6b1994026824a9e67199c1234f3180a6) (ReplayFast.packedGroup 6 0x161429b445f8b221b4c29f8f910bfa279450a8e29073a05fc41c845f1b7d1216396864f0b5214ec30a85c91f9a057c7278f7f030e17940f086f712420eb402e807900e2020c0a781631486166c5268daf087a1fcc6818e5f149638ac2428673115622a400b44858b36365c2b684849cbf118427c84829c9f3f340af86d3149938ae07786ab0b0609241c6838f19e70cfc203464f82be33cc4b1445f88761fe422f849a8c9b193c3268d5499e733cc70bc15f14a1383e2f48e0e9c0708c406f4101895a12a40804c0398061d6a679ce03037a05d40af8e170a761cfc71583a7149a279467987ef065202bc02e81409c5705d46c78a4c9c2f057c70c8a4e9c1f1a4448f8db50e3d380e0af899a90af146c42b4df5864a050409b852701c63d9c5234dc390a6354c80a4b498d1a2d2416182c918e9342e22884d699e31b4c7134233810a19e46bc83290465333636c83429807129426d4aeb9a6e0f0a558c5911d7929de2cd8e02943b14cc0a04a19882e37d40ed47178e2e076a4c8c1cf1f15259e73b84d6908337d420a415f82be21041cc8967144d262603f8167035d259e42083a5074624a40af89a9037a27dc4bc85a91efe35644a0484182be21044b38a77144d259e42081bd1252057c4b385a91b660eb4490814f14de178c74b8a6507e2262420c8be90f6a1b1435e8aad17fe300c25e81d693130c6418b89411efe27da4b3c841037a24a40af83f112f205d42cf8e1701221dfc0ac8d6914de19ac2d085eb1afe3e044a0806314b9249e298873e923f179c05f81da921f1ce41e183bd0f3a1c2419d484387d63bba420c15f1351206668581e6900f17843698d408ec314cc26c472f9eee1052329c5e10da63b7c7dd4569900e12de0a284b68a930fc43c2445590261ef46cd42198db215220e1c8430e35057e494815f0b52070c10c84550e5e264a22ac21902be1d8440c852f02be070c10c87611032148c29d8653038e0fac7cd84550ad1194e4c484f70a76148c29a86528ec336cc4d2472f8da617846a08dc31096214c1c980ff0fea34747078fba8ca726444878f01131d11562d485eb02d6155c6af865308b206c40d781711fed08660e1815f0b5206f46c282190b221b4c57b814f124228442f484548433070c6c2815f0e5e1d8440c852f0431206639f8840843336140af8523043215a62b48a188ec314ec39f8a228e5f16a46d98921029e400451b8aad0f6a1dbc3d380ff037a3a9222ac3eb1a82370c4258853072603fc3bb9006843316a439741c382be16a40c987611032070c4c68e970da617842d486f7124226840a78fbb0fda33d40d2883b043211547628083130624441d1831f1cb23e5222ac92102ce26842a68455133e115c1d1843d1306303c7bf85071221086629d85230a6a24444d18e9b133d070e36985e10b2214fc2fe86e707320fbc0bf8fcb1b7e3b4441c8431005203fc3d087f9199a07a410c81c29033057c2d48e9702be16a43b085910da606f457b814f124236142f0891f1436206449580b903b61de442a871b0d220f644fd481992423df44ea83a31f5a285c40c80830cda393c24d843b1c55247e2d48921037a14ec2918535123e06cc0b88a1b1256287c7d78a16923f14ec1ec835901ba2cc4493891e92430eb457547618ec226940af85a91d2e24823b0c73f0a5e1d82490c76102be16a40de8d8514461bdc1d68187067e06cc0a790010ede1dcc07f8803156224847fc893c92433dfc04189f314b20e8c678476182be16a439f872f8bd605ac2ab8d5f0ca6116437fc359035d12de3b0879c88eb0c7420b443f861e04f20afc4b70a5217b4297873f08ea057c1d28175124228dc6c7899282bf259c43e887912ea25ac4af85e10da6071c1f58d41201a212c42980af01fe3dbc3bb87f51a3a079c04c81db1f7615440bd817d087e057a23ac4b70a5e1cfc23a86ff02ea0e943978d8f14391cbe0ba83a51f9224f237fc90d1ff2252a23ac4b70a5e14a439f89670bfa1bfc1d281750e5e21046c7899f08ea2632420ca231b0a2692397c175074a21043698d8f133e1cbc4c1832907562fa46e4c3131b8f0f644c3472f874a019c339872e908305d41d287e513491bfe25b85ed0a5e18542bd85790aee14a439f896712ea25ac4a586d3037a36144ad833f1b8e1bfc1c9838b07ca0f644ac83131ee2038c0758ce112e11bfe0de86d30bc21bfc339847912ae15446df83ab0fda03fc55846ff8da6178471586ff087620ec5568d1f03b61c6c05788409b8f30641ec835912b22ffc1d1895706520c4c5f74cdf83d21064071830f027d211e6ef841a8fb702dc0ed44b7896e25bc1d281750fb61cfc6bf84f70a4614d480747db94c2363c4d044b7896e1f6c1d281751242283c4d286d308aa14d44238a1d9f922442423c99307b2261c4238f9d0636260a22ac9a50da6267c50e843d1f5a260c1d58c0508aa2ff23f2c1bd1b8d1f6e2f2894b12ea06f436987db0a6a1f944af8fe319be212c4b884a71edd1f964a581bd12ea1f941d189571b9235644864dc987b2211a3f2c6d307b225643f28fd712191f96423895912ae0c6c7ce47db92ea1b4c2c885e50caa1f6c2a8895f0fee1de40ed80bf0fc30f644ac44b78e7e35fc27b85230a6a1f9425b891113461f844cf44b7874a12da3f2c5e5129624344b8896b037a1f923c1c78303c9)))) (q (q (ReplayFast.packedGroup 6 0x1a6c53b89e51efa053c7218a4c8d37166c2ec85050c0e2034401880b155a20240d2807b08be1574033869b1c86053c0d78393075a3e4437e86731efa274a34dca13075a06bc0a7869b189e02bc05f8df513fd1ac62bc8e6c8d37053c4ca8e43132d1a5e0338a4f087e06f42cb85dd0c12202407f8cc903c6019c03d80830b561bdc50a45558b2e177430488090a5b03fc50a8dbd1459078e0338a4280f7019c4b1845f0e4e019c52781e300ce293c21f807b0ed10efe0ac855480f720346b48697087e167c0ba807b00ce293452181590a5a067c02e83be8d2f01ec033845f0db635745218a4f03c7019c21f85dd0d6206f40ba8769101203fc0f180e310162ab403d853306521c5a327c0af0c9d0efe0ac85e302ea06f4404880b01fe2ab40f18e3303ad01ee22f872700ce258c21f8067077e01ec527843f0ed2202c556806708c60564526407b80ce293c22f86db037a05d43b4880901fe078c071880d1ad21f444058aad0d2e11c42f98067148a118c282814f0ac210ec69183290e6a017403d8e530d362fd45e18c21058e0f844ff47358a0a1da440587d70bba019c1948137027e02bc2938ce914951a5e0338a4f0ed2202c556806708be290c34b8462877f10fc03383bf148a179c52780670d631d9c4f243bf88be019c21f83db077d1a5e0a784d0877f167c1df8a430d2e053c0ac84d114991a5e0ba81bd107a28a404844559abe15842d18d22888f11442b0443f80ce266a1dfc3a713c90a0600f863d045905ee3e481e680cf111c140806702f602041da83bf1efa053c22f843f0e4e3b1c512443f83c20f6c1da8696877f166c2fe817f0dce0e646698abd151a1cf43bf417b88be1c9c1df83a512ee117c2238281077e0fc41ed86b1037a1a1440480ff03ca05ec0be856f074a251407188130f7a20343e8880b19ea2ab42ee8d5110f221f40ed843f0046024c299873508aa25ba358c3a50d0a20244a283a510de21b40de8685101203fc0f2817b02fa15bc07188130f7a20343e8880b19ea2ab42ee8ec703b610fc01180930a661cd44ae84558ebe275c0b043bf85020efc1f88977037a37321dfc4550d0900f601e83be85e70b2c5f9428188be0f6c179806705020e640f0898d07261a5e7bf8579030e39cc1a78cba85e70a041d2894a8503117c1ed828085e3195c22d428188be1c9c14089a6851b0c4c4c3428185e607841f8898b088e19c4033845f03c2101c1408d351e190a061948beb049e11c438a847908fe14146038abf00f60a04146869b17962edc60582c70d2e0bc44128b5f0f12046c78e8b2485e7117c39389a703c20bcc4b4898a85e707841798969080e3022179c0670506111c2cd81e10d620fc4454840717960bcc6064843829e3542033c45f07b6019a2a4c55b1c6a357a033c45f0e4e15244fa899d037a1524033844708be177434288091016203440980ff155a33d43e887bd108627a41f58d1d03ce15bc071855d087e27cc29989d713d927a62a489da887f076c20b80af087d275e28284809087166c42189da933b260c2a4c99d037a0e8c22386730b3615224cec45f088e1c9c4d383f1074619cc2cd8317115337e4454841893233a2c3dd496987d6264a033c45f0e4e019a2a4c3f1062e37e2033c06712ae019c4bb8de912d1019e4b4854913ea111c4b483a502ea06f42cd806703461d8c07f8a2092d325a44a5498b880e2fea4b4c44708be260c0338cd907b6264a223c45f0e4e111a4a3c7b50835175e0b189908adb36846af444788be0f6c223856d0bae269c6c2898f1449193e09b814101c613dc27345d7888e15b4041845f0b2e25a42eb88430726193c76345d7931e165c4ce85d70aba165c4a383991315267630488091a8e26324c7c5ab01061bda4b4c96913261a1440480ff19a628424b4c5ab0106061c0d8814f1d8e264a4a3c8431d920fac0e3898b0bae22aa454c7bb0b663a2a2b6c44708be157445483a30ada25a41f581c7133a295c4f485e301023df40a78d510ede2ab407f87b503ce105c07180eb061e04fc2938a548adb28c44c7856d13ad22a6223845f1152251c52d4969933e27ac2b6c56d1d8d251e2cb8843133d22a6454855d146228bc4c785d7037a22ae415841491530fac519444788be1c9c22348358db613323f9c6cd0999111e2238977088e0e940ba87f307e222a441a8da891530e942cf817508be0c5c4fa88a901c607a43bf8d691bda053c26889a71b1229b241ac1bd134d111e22387f308be20d440488130f7a0fc44a288ab0746038c45489569157038c45488aa928b03fc0f381bd129522ae1f88419062e255a454c3291de520d62cb8685199618244a385d90db635744a244478b2e1fcc0ba83a50a920fc4455883508323bd445483171342111c4c148ab87e205d4404880d102603fc6b487bd0346017429c8cde91531a1466589a48fe7296c3f9845f07b6267c5198843074a25aa3f9c5970b3e25a222fc45f1c2d193e0a781ae8adb053c7be445f88be15b4327477b8e0e1784426456d9a5a1cb2242c5970ef63ffa079c0f305cd117e0af8a450e5a193c2f28fcd02be14ec2428f91149a1b4c2c8845f148610f47bd8d97072619b433989e501020ca409f8141054202744c48e0288bf16443698f910b521794041856d107633d46d7814f1efa117a2b6c0830df21bd41c9866d1b32) (q (ReplayFast.packedGroup 6 0x105a3fdc7070a7e1b4c3fd8853201537160de80b909fa3a5269bc0b903c61f247664cf987e23a423ddcd691cb51d5e3ab87ba985334dc544402f830600ba112c22504420e1a517c635145d01c667c8c2904c201c267cc22704d601c2577c4a715de139a043c3b5010e33e26dcc3e910d936de70686089b5f34d43b44da9829e13326d0c0a901f5365e3e5874900d530be1618c2e9b2304c408f81f49b1703d478547d38da635143e990129a7b07c47a24cd78c7a0b2c78e438984120e225dbc18304063daa5afc3f71d4234dc545c1c11f452a263838fa294ab1c1c66b49919322105a4eecd45029e0cbc36683668ffb03fc3d3869d85d62772332c3991b1512ae255862c805f080c2d4802f14a9016602c8248805f00bc0fb466387323602322c5db0b32264469e43c18e0e0f02321c69d0c5904062ca8461020118fe42485488c5f17ac424848e8a1b13ec7828b5f1011122e21887fc86bb192422d42ef897211ec220428396aa2edc1808bae8497138c286422f8266037202bc6c10cc60a0c5cf8bc700ae3d041bb8be70c96199433d847115162a241b4837b09162fb4014814506ba2fd46a0863f0a9e3f1c3ce40778d42136202bcb9f1762009c5e3866515162a2433182831b2208bc12583b900ae064c03b848b0cf618bc323864505de0d2c5f342ef973e2fb45fa854f17e6051439e86bf09722fba117c66515162a241b4837b06ee122c5f38bed045e0d645fa422f8c860514013854f0d9235043ce879f0f32103c17787871066110c36b822f08e21a4433d864517e536461418bc70cca0ea412346638506198c6c8837d048d36463608bc685070a541418bc69b1b0b0410b4d87962e20c45904d7d801a00240464d57801a00240444d47828a05826a0c6c90675190632080270459185e1b686169a7f094c1164d3d872e3602698c3971db1275e2ce8d8c8987179c2668c2d029e10ec26181d48a4b14944eb456381d60fc40f385631bc9340e0c281ff01e207d2171c2e31e9520c60a2854f0d92058441886d68e7b058439e844499f706f42cb85dd1ce933ce2cb85dd1c82118a66fc5971c8d332610580831b0d32ee1038d0099473c2408a4ae195c2133230bc7910f32329430b833a809733b4407402f836e06cc025802f1e1d315e739808106be0a62627c5a502d23e820f5c1c702fe0fd40f54c478bca02e47208ecc981f18c43308ca2890f059426641998b3a15bc0cc8486981b16946e24c098b3e0e9437c4c078bd22ab468f880f17d635025fdc76f1096203c6a28beb829e1fca235c4ef09e611ac07b425b987a311c12d8c2688df19a4237443f834a03fc21f4bcb8bb214243054b5f8bf617647404aef9be2377232ac65512dd2afe10181831c7a2952546c40d00cd295e1f48eee93af03d44eb82070b921734278858503e929560c1820303f528c600d8631098228be23e8440945310b45f441c99ba607247b4409182b20242510cdbd1a624052509c04d04fa09224f4c5dd0c1127760e383eb03cd275e1038e828df7166c37d4347839e0d1a4e9c6eb1ce1267608d8f8280ef16ac03b4373873e0dca10ec39f043920fe280883e8ed713e43b547e780421f9a4cac5db1f563ffa4c7c6a109b9262e2858f0c87f30fe450a49898b8221343da49698e021c724aec0eb1e310e6e030839b034507a60d280ff01ce07a40f3856f1bed251607f81e284670eac1194717876a1c5a468c3f11b9d22a61cc83ef083121be2a38eac90db0c4c20b48258d42136a3f1cd170cae3fa422d47c794663fa44ed411388fa044a03ac0751fd514ae34f852b09a90d1e1a38f868f031f4440185a51a7d1d9e0ba882c8ebf2bbc38f473d8ebe1f1a28cc4a90a32136a39ac31d063e273a38bc08719f51bf602e81b4893319e424c46f789523aba244c5450c0212a428c86ab09111ac63008db888a311442ad469b9e0e2972311c50b00c634f22d7c14f1b6d155633a84410f8620720f1c1c703c5145625485151d0914163c080ff0fc620242d784e688bf140c2ec8607101203fc0d2845e895f392c26c44899e2e3f72224c51909521aac3008465095e122434e844919b9122631687111af9117e253843f81ce3a4a0f1c0e51d4506b62fa8d90820313fc7308f1080e32bec62b825518dd019e033807b091234b4527806700e2117c2aa843e80e3117c03d848903c611c4696806703c2040431188d311a20eb40c3855d0bea14cc0d68071019a15e4282462380f6040422f81e30b3611c42448623087d06b603c89670872174425681ac8c4701e42ae85f50a661a7c75f869b12ce13642e884ad08b6188c0d6c0711b2a06b40c5469b8bba18244058aad037a355a080c43f00f60eb40d7814f08be15740f1859b08e212242fa8d2d00ce078408080af149e17747468c4e820314cc1d681af02ce04e44b38101075a1ac40c38053071e33cc77141e380f6078c2448d2d00ce10fc527806708be15561ed85548d2f0ed44c441e383c6263c03d40718dee248403c807102c6005c25680cd12cd122622f806709121c9c52744898c0a019c2448a4e8a0b36541a085d71975122634b8067148a01ec22f855d08e21a6c03c8457010201742cd80670a0a1764303880d0fa2122421e8a4c8913166c2448e5f181e19cc29389dc8d37019c522859b00f6117c2ae80670a0a1764303880d1006) (ReplayFast.packedGroup 6 0x23a63f28bb891cf2ed41608bd691cb1f2c3a4806e90872f941608c20906b2a141608a928fcb304c1608bda8f832e9c5ce468997be0b0460d462380623d8a2b7c6f317c9139e0cd84c10a9e25b225dc6f317ad114e3798bde86e7114c1b982b717a62c7c15f8bb106c22fd425d8d231a2e19e45f883550de62fa225dc2bf17620d845fa8bed057e2ec41af8b9f0a9e008c1a6835517ce2fa4398883309761aec5f74453856e03721b9c2b7042a03740d04215842a0b241618bd2842b2f8415d8bf283432c7c59682bd163906564d080ef81de27140de837314ca239447481a114c2178c3e08a630d0a2024405881301fe1e9c55687bd1d8e076c0aa815d042a280c0ca80b319a606f41f58d1d082e05f415d890e842b0dcc1f08a64837f083403341a1834225bc1b9855d14c9068607789c5037a167c08081a114a603bc4e281750b3e0e940c9837314ca103441a8a630422188c033893883430dcc53281a1029e056422941a18b3e03bc4e281bd02030fc480440ef881a239447487e512de0e942cf89a10f82298c0d085dd0d0a202c10a8aad01de20f46db81d503b2139c0b98177003606fc34440ef881a1f944b787c114c606844f688e71342056453080ef0202210a273c40d0fca25bc3e08a6313421a1410a8939101a35a44058aad101206942ee859f074a20f46db8ed31aa20764698856f08fe28d42df8a1b1a22038c07a84e714bd239e1b98a6511ce1c9c53148e78fca25bc4d083a51b5d20d60ac88348fcb26843e08a630d0a204c3de87e51272352c1b98a6507d206523f2c7c114c61a144058aad0bba23ac47387e51ba227b23f2c18303fe34ac34b8f7d029e058c0ec80170376340a3e0c3730e4e2992322c23b1ba90dce4d08715081a19144b783a50eda29841b9872c8edb056457e43738c8a25bc2cf83a506e61cfc27b853b0a6a148c49c8a5314be018c23087c10d9a13343b68c2c8f8319144b783a50e2a0dcc0af89c51caa286c6978d191469191638a840d0e5a1c541b9815f138a16a43228a1b073235ac3e046459a5e36cc4908a3514c2053c3e9437386e635244b743738c8a298c1d287e5143605e46c78a610b4217ac1b987678f6e1992322c40d0ece28d43f2864514351f9620687e514c60684342876713da202c51a8aad1c2a298408080ee8fcb1f944e28207127234d43f289c5031e0e945568cf51b5a29846038a3508020cfc71a89ed075633441ec838b0f6e280c3708803016e30245f581d49c6b0e9418f806108361edc4018d6913f238ce0ce8beb1cb135ae36686d31c6a29826a4c715081a38cc4e282031c32298a69ac77d0f6a202c3428a631a6a25bc101820d138a24e40de8cf89a6b0e943f284151a6a2712421c3ed14351d9e52289a1074a29143b488130f7a106c18983d91405120e68b855e88a7134453041a1948a37444d041018c0a06843b3810083431a144058aad0bba3864268814f1aa206561ed8a348203291434283a5101a35a42cb8605020206840a781950db61cb20cac3ab0ac2348c1b3833f14ae28d2080c68510162ab42ee8605032a354479c8a3481df29144d08685042a24e41d2880d1ad21f4440185dd0b2e23ac47385430346067450d856f0ae239640a78f930d9a19b44218d5f0ac215dc2d1843b1a46294c0808e090906297c4f684f701de0eac19483671e363ef41a08452908718143b3c5f30e59085640987bd101a35a43e88803148a18142cf83a50326040c10a876714c2210c5298d6b00c6142c4eb8a1b02ea39644e281991a9234e23b3c80d1ad2202c5568a450c0a064c4d082151c2a05647328a350ece286c69789c49087040c4068d691006291430281931342085442186cd1be2053c268872c9087210c3f289c4908717742d183a5108634cc50d484390261ef44058aad1a9234bc69c8a351086357a6a4c3e51a91375e1038d2e9a6b0f9466883e9146933460c7841b19a2081c18c89389a33351442a87bd1b491f0638a8d1902be27141b48dd713da38f47208a3514c61f0434283e51a69375e38a8d1902be27147228a350f82390c1f28dd714c539163738d4507ce212c42888550f42200c3de8e591fd9390e3738e1d07ca0c5c11d84130f661edc3d088031cb20dd2720ca1b0e2a34640af89c51c7a28d470e83e51c82294c2cd8ff09c831c5468c815f138a060c0434e3d8dce1c5468c815f138a060c6a2885110061be4043859b14a5346668c82031c66271268cc8e511d2298c71985970d0a2bcc4e2880b101a204c382870303fe347c40187bd12721c6c2b286f919fe18c43728d189b6b36d44074e3986323f8271ac5eb181938ce38a87e512de06f40af8929041a356449c47e582ea0e943f289a0906b29840a7883499d305e41b9464f88c2129c3278ce89c570c9c04081369c5317a476e460b8bba02dc18e860a9a670e641f683191a65385e0ac8dfc80f7084403d4e0d8626106a701c7750ef21f6442a871f0e3616f47ec4df7923e17047f24df5874a295a1dfc5e3077d37c61d28e59105937b63f885c11c7137a62e081da8edb053c21d876c83af178c0ac81d69bcb1404726476d8eda06720cfc5e701723f7a0ccce53029e06740cf86f3033137760e6818303fe07da546c20d1519376e0c181ff1ed5374e2cd86d31c8901fe03f81b499471a141d18dda8c17328c3054dcd87ca))) (q (ReplayFast.packedGroup 6 0x46c58c822f956a04b40a9ce8705fa2d5208dc053025e0b0c15e828905fa054a029c2c3057a2ec455d827702360bf45e3403b80060af4015803b0cc209bc01d8661034e014a06dc6f317a1014e0158003057a0b0c01d80530cc204bc021824f0c760adc58c8bad04f6239c06d844105de12cc1178bba81b71f2c3a4806f03362e6c1b186f31785014e32e805301b6051e35a8bc081b7198415b82731636051c5ab40538cc209ba01dc003057a00ac06d826f01b6069c015803b01b6093c31d800305861a0458c8b55175a047c0298ef70aaa13845aa863b09722eec33a84eb10362f0440086a68077093c31d8003058600ac15b82fd0076207440f87c30e8e11042598275025e010c0368103050209cc06e8b188503037458d4275849e000c15e802b17622f1c1b9827702063c9c55d403b849e00ea137cbb1178e09d41b0822d97d21bcc5fa41a7850e09cc5e486f306c22f42097c12f156e09cc55a412f84fa0a245d6411b856e2ec458f8b5b0062046a06dc24f0c76000c1618681057a086c01582b7054e0bf417f803d02a619d440e87c3088212cc25c80db06e62c7c0978bee81b70a2458c8b55005a04b406d4153856e2ad455d8a9f154e051e01b82d6807b18ec21880450076206c40e881f0f221ffc14f87c30e8e32942a082ef145e110c037806d02f20cd437484b50b26054c08a87510eaa06940a384e90b6e10cc2b9403b8c7619d2001c00317b618ec01d847100562ebc137835f00522e72001c03b08e200ac5d782b71a2e093c0d38bd7007a2ae479a827717be2f1431886610cea206c1b0834d0f221e645f28bd50d92000a01ec1a717ae00ac5d7803d06c22f920d3c02b06aa2eba01ec02b175e0adc68b822d00562ebc15b8d17049e00ec2388045007a2e7400e819b00de1d0c140809f828a185a01ec02b06be2eba01dc02b175e027c55c81a70076093c1458273050e2f7c5e28bd7050a2f6c2b7803f0cae116c2a6803d06a62e745ea801d033605146a386170eb90a160d3802b175e00ec1458bdf04e62f1404f8ab9008a0a1c5eb824f004211f43798be506ca0d4c5ce8bd50336051403786170e8509be1af8361050a2e7201dc09f157200ac5d782b71a2e2f6c010828f17be192c7a58237163a00ec1b084c1173a2f941378832851f00ac5d7828f06ca2f941ad84ba851f027c55c802b175e0adc68b8bdb08fa00840d38b9d051e2c745188d1717b609be1b08be50a9e09ba147cd1717b618ec16e828597ca153c1fd826f869a0d545ea873117ad069e04f8ab900562ebc34682b7042a2f4c0d081a705c6345c5ef8bdb06be0d5423e826f173a2f5c0d7819b12a5069e0158baf06be093c0158baf0d1a08540d0803706c22f9404f8ab9173a00740d38bdb05e215341a6835517aa2f5c0a2819b02c21d7430b822d978a09e422941a7803a00ac5d7836117ca18e42a781a7081e207c1168bd70e620a061a68bd4845b093c13a828f178a2f7c330847d0ce9069e00e802b175e0d845f2863907f620cc23e869117be0a3c5eb834d033620c45ea409f8056027c5d7411b82363a1a04fc2b706c22f9479a8bdf06aa12ea046c8330a9e1cc202bc12d06d500ae15b82c705820b2c5e98b1d00ae2ae4096802b084a011e149832c80570b1c1608bd305962c7402b8ab9025a00b43468227056e239c023802b004e1f945ce836301ae210c4878297092635f2023c22711ce0b1c1608bd305962c7402b8ab9025a00b4543863d0d1a20d415b8047173a0d3c06e80d7095a027c0468bdf052e35f46ab8493092e12542468281034e162426a840f0b9617d43c68d3f178a0a141c283d5029310b41f1408d8d1a0b040238b9d06c6210c11386f311cd011e11388e70582015c55c82cb163a0b1c5e9863d0d1a0adc0a7822d0f0e1e3c3c887b1011a1a24134804708e2052433a4047825a00b432080470116003406b404784fa2f14096802d01ae027c04e8b59008e381c1b4836d06de2f545ec83c7083a0e040fa84028c8304b4016836b9afa035a046c63d05820b1c5e982cb163a015c55c822711ce08b43c6840f025a00b414b8281011a26740268b59178a0c243598be285030b0402b8ab90c7a089c3468471092612544748bdd09721102116c12d005a08b469f824f04d22f145ef8285009a38bc0c3808d092e06ca0a4c65b0cc2284c5e24057844e015c47382670d1a0524474801f05820b2c58e82c717a618f4140878d081e0bbc5ee813306d628bc3618bde86d70adc14ac4b301b9015e3468227029223a4160863d058e0d641ab834b10861f0402b8bd50c82153c364878b0f1a194420786d70d2220ca0a4c68d058e0b044e2896d03262f4c0a487c103362f5c2128359108619043c3878f0f321ec41a58bd5028a35041b483b9052a09ec3448bc5181e1b145ee414b828a3cfa0a4c2b7058e0b041658b1d138a25b401c801f17a618f4113822d0f0e1e2c328835711ce05241b18be482931e640c9834f17aa1b244f6854d02de004c0a1814b0292035c6a0833d1b220da41b583bb17b2107420149ed8d921b5c1cf8715067210b46a149c597a609ac3608bde92db0b041658b1d058e2f4c31e8039003e0adc4b6822c80af09ac133825517be015c5eb496d8f1a1d1c4b68069020600e406e8e87099e2d640858bdc92db010c5ac82d7813a0b5a487c6f30d11) (q (ReplayFast.packedGroup 6 0x17520b0c0bf016e24e20a9c16b1b61052614c8ebb0541051e1d28eee825f05e409741438832377c4eb412f80c616741cb87bb034504b61d2803a8253094c64d41258e4e282a08fc1790dce380423b854282370c6470940db928a1dba029c053179502462d482031d2d021e3958a010122021c081811b01b626e2043c72714020244491811b13fe22ec4dc818307c6387c0e6808713f6273c39a832d0c89046e4ff811b0bde057a08dc5a91f01036e491818319b60d5c6cc409181222802052c5910da6349204fc3a50ed902464c3872b13fe1c9c29a873f12b20e94505876d140d00ee1f8803a80df160c277406d8172374a035c0b9161101a6351846e80af06f423187c903c9014e6768d9c808f33541ea4041872e05e470a8d4d1b1100f6634826518c900ee0de8593012100de0bc839a806b17c4244402d848e3cc41228627000e0632015c51f1d0900762f38dc480330c64074846115dd00160f980a508d603f2001c02b00060b0c0168b19000a2ee401c801911ce0af45d88035020604b408f8ab516aa0a9400e8bc3060a2f0435986f317790076021835106c62ecc5cd81450336007418282fd17822eb401b879d0e8e1cec034806b02c209c4238854d06ba2ef201bc043066e0cf41b486191e6600dc127874300d100d60158003058600b458c8005177200e415e8bb115062a0415b82d701ba035c2698cc7006a1c8c0a4403587960a0a016c019000a000c16182bd056e00b45f68b2717fa0d8460a8f590de63042016c01900060af415b803f1a2e0d7c1b0824f069a00b45f48bf5173e2f9c0a286f317e20a4413c8abb178e066c00e809f008a1d0c3ae806f02c211c42a682f080631bcc5f8402d856e345c1b082c3051600c401a802d16462cac3798b30806b305c5ff86f3183100c615b8d1704e60a2c32b8623069a093c1b0835f0d0200c45d28c1d17f22b0c6008bcf033600740a28639013e011441187430eba01a403781610a0e1b4c3494031856e345c32b8623069a0d841af81a7049e00c455e86f3159100c6330847f008a303c40d881f0f221e643a3823f054a00c41b68ba302963012018cbf71742066c00e806e805b04cc016401980060b0c15e802b056e0d545d88019163100b626780dc803300645aa802d175a0bfc0a3402d84f6014a00cc6b5060a2f02002c003057a00ac00c800506aa2ec43608bbc800b00b400c8003057a00ac0188bb111ce2ef40028b9b033600ec5d6827f16aa00d402180210c7611ec177810b1b2d00ee5cd819b057a2ec4010863b008a09743618bbb08f6239417740358d862eea002c019005600c45de88e7000600b415b82bd17620b0c58c803505ae2d5402180050076037406b80a30d86010c010863b08761a345dd84d508f6042c17785f10f9605bc3a4819300d500ee010863b020604cc5dd847b05de1f2c3a4806b074e01b201bc21b012e010c14f4005804218ec218821b0026050c06b811f02662d545dd8097008600141774031805a0064018835f06c230746008021174a066c01b834d17f100de2a7863b006d00c601680210c76000c16182bd06be00ec5918b1703360d841a68b311642153c6c38145006100ee15b835f004218ec7a5836105160d345f48b9f17ea2f9c0cd854f006f051441880318d221cf2016c01900060b0c15e802b056e00b4018803715762a7c7ac8ac2806f0adc79a8bf1165630041b0812d183a0d7c1a68ba5006e2fe2018c01900562ef400182bd0d822ec2016c35517622c6455a842505263d4200cc00305860af401582b7003211f423c803106aa2ec458c8ab5084a00b402340318056000c018801908f22eec15e86c5176100c600c847d08e2000c16182bd056e0d8401d8bf5159200c4598403b803211f4238800305860af415b86f3157a2fa45918031851200c402b40378a9e00a431d82b70e620a54222402d825a04cc560401980060af4015801917620d841aa822c803300ec001801908760b0c34682b7007a046c01b82dd046e0d7c1a683550c3a00b4153866d0c7610ec218821b025a047c099849d035e049417e80db049201040948abd17fe2e8c5fb802105de051400241298de62ea4564819b04e2254a06dc0db179104965b586f316b9046e0a984d9164a1074299832c807b0a9c1618681057a086c15b811b02a62c9420e832d02522c6c33082fd05fe2c240928a9f0042098401e412982a62c940948b09060a2cbc33386b71e8e0922094c66d08763cc4092812906f22a7c24e8b29025e2c8a0a9c2fb06060c0458d8b2f05ee2c2208dc2b701ba0adc01b82370c3a0d541af866d087604b408f8133035e127406f800d0492046c25c89e712ca0cac51e83a1157a09845e4411b979a0bf45b14019807619b421d8003058600ac15b8b1900322eb40298b5502360c141418bc1083a3ccc1968379025a04cc4738ab517761274097c271159d046e259800300560adc01d82c3163200645d6805316aa046c081812d02662ad45dd8021008628bc3e587c50e921fa4036824b04e22f045da8f3306f20a0a08dc2b7007600b2029c11f005b10b4196401980060b0c34082bd043600ac3308019005a2ad413082fd054e0bfc01e402d8056000c1618b19025a0b0c58c802d056e054a00cc02b00060b0c58c82b700320084117403b80060b0c01582b7007600640108053025e) (ReplayFast.packedGroup 6 0x233c465888300c605e43f74293914e180c37785a104ba10340e681fb04c9097645386030306097411685a91c3e1bba116c90304f608b2147c6e702f21fe2143cd5506ca156a13dc3d704bb01b4464422d914e01b4464860504ba1cb42f9822c84bb09741168e1884bb181412e83db0bed099646d88f91212224404f887e84bb10e42a38f6d1c31093e3de8664849b1b4c38d41fb8bfe10e42a385ef1ebd07a60de81e683c7053c37e41d782ea06f4755419f8bba372a0cbc14f0d9a0a62036c293120601b40cf88ed1122075c394819710ee17740e08597086a33c4713901510ea1b344058aad03c60764439814f1df9065e3b4880b065617740fd81e9032d07ee55681c1086a10e429981db015e1d8426b868d0be2347c55681c103b2056477388f0832f17744058aad1a3e20242cb83bb0bf610d4314801511c61c1c7138cf11d9a203c366871f11c202bc0a7855f0b462374230842907ba0acc45a82c916920b0c54d86f1032e1fe20f4c5dd10162ab40e081db101610d42cb81e3017e0f7450541e39a3e2ab42ee81c10e0e3b34286871f098210bc54741d790d62244036819f11da078c43f85dd0b2e140c303880b19ea2ab421a843904ee075c39489091b5a311c76688b711c202bc4c741d78bba165c303880b155a07040f485f511d623e405c81d683d3177413b85970c0e202c67a89091b5a0f7445b41e38bba165c281860710162ab421a87291212389c623880f0d9a053c2b085f111d501b644881e300da23b40f48f5b0382165c45388df08c213fc1fb80eb0a0a079a0f4c19f00da0cac10583bb0c5218ac00a86270c420ad435681e907fe34e43948f650dbe09ec17441e9833e060c30186ef0b4a0ecc476806d1eb6067c0f188df0022189c126820b1eb613fc47c81e91ce6053c6c18729121107a631386210cf62314459823b073a19cc63441e38526240a036c293120601b40cf88ed10d607ec0f481e307ee22020f1c5030b2e1774303880901fe078c394824e83d3140c2cb825d0bba181c40481e9114d097613285971a4e2202127c899113e0a3c678889a83f721ac0fd819f04020eec4768629002a189c00883ff01d2093415a80fb0d5a2d5c5ac82ff16d107ee0fd819e80db0a4c476806d038e093c2cb845f10d5093e445801d10c901b603685ab049e0b8c42e424f80da16ac149824f05c62272127c8ed0b2e3ecc4058aad05162242036c4b30526067c4768015002214f4036820104ca03e4127888110ba225c44e80b909fa166c6238985113e0b7444d424f8016005425980d9094e10d443584fd01ce10fc5878b8b101212fc05c88851022222a036c4b3052614f44768435002a004412e806d03c203e417d886510c213ec6bb406d91da067c149825d0b2214fc394824f00da216c43281c10a1901b6127854d096617dc2ef85910a7e129c1dd85fb0a8e13f403686030e2606ec2e1850d0ef2222c47d80b91d99097625982930a7a067c476800b002a0bc42d282fd0e523d9412785c50b9a0a1c132888104ba217217ec8ed002a00440f080f910d60bee27e8e8885e3002c00a84b301b223bc444893d09f6381216ec29311da10d42d285f30ab6053c171885d09fa0b72171c19f0c06060c37783ff03f50b761328881113a02e441042938e56067a143cd3b050d01b6440885d112e01b444f427b91f21b4c484419f833e236c476829304f622442cb8df510fd09ee16e8890811310d400584370022169c13d853501110b7621a800b086e004448185a704f614d40448539086a10dc2d3849b10fe01741d28e0b19b223e445385eb19750a4e44881c1093e3d6c16e85fb12061c9c13c821b1212065414988f885bb224443588b3063e328a153c1ff0306366214fc3e714310a666da8d44852f24f414ac68510261ef408d419f91b623b414a88df033e2242149c5df094e1fea0cfc19f052e0eec3938435052623aa14bc19f0a760a642ce82971f8a1cfc10388a685331c9c2f384a7038217ec43f821b11f21fec484429791f2179c21e8552833f09e4475827910d6179c0e084351b3a1dd43ec819f1eae155c0a78297043621fa14bc3a500c6389213cc435001610e400a8278852b237c46d88ed08c2240c2ca84ff052a3ecc405880d10262ab467a87d10f7a22440e08d9d0cc60a5c43588a7118a0fa47778481074a23e443f81ff1b650a5e2ec81c1094e13fc2b142959206236c14a829710c6262c40987bd11b6046c431429791da236c481829509fe22440e085dd0b2a18344058aad03b602bc6cf8d51029e204c3de880d0236219c52b8e2719e20e94379893d0f02216214ac29501de221a14ac3bb086a3d84149c07707c50a461f48fa280ef14cc06a8076851f17c47b2428b83823672044c08909350a26103853b0e4e1cfc46a8dc1119d0a1e0c186ee850b05643e942838a76081c39f42818c0a084213fc71d1a3e386a13cc5ed0a5e135413c84d684f710d421b85a70a6a126213cc6a101ad09de0e085dd1a2609d605b8de684df163467b41fb802a0044100818301f607ea132c1c703822202035c0e700d5097608185fb0966129c2f38d9d017203643b78a790f99093e3838908847f167c3318ddf1a6108b6386822c846f08440af422f95621b4c3bd883a845b180c0e6886e843717ac7b241f3966e2cfc1608b4c834f0fa451c418d879e))))) (q (q (q (ReplayFast.packedGroup 6 0x36144f086e70bd20fd40e3870702fe053c11486cd0d9e1b440f588390ec61dbc425871f1b7a1df43bf87a90f4a29541e1832f06621a0404c8955073e150c70081571d9a0dd404a8365808a09fe3308d6e83d703fc3d38f3b14aa25541978099876616941b240498dce17a41fa81c70e0e05fc2fe853f0b221b4c3e98d4504fe0f040ae81551096214c19980ff0f4e3a643fc87f503d60f0c34180990092197c2a886351add0dae51089d486cb0d9c1ee80fa85fb17342e5837905f90d762d58520864f082c1938c5686b703d409e433d8bba1f6c23a860b03760cf21a9c7050cfe1c7a19ec0e31ae90ce60288c4318f60afc5a5421586320fb41b841a1842a0682061c2cb01850cde0f982c3059630c219acadf057e2b3215dc3e7057501fe1da807e8637071c1f588aa860717a471d4301908e068a17fc3f113850bf61bb83d4845718dc135822a85f7000c5968be1057e2efa178c6dd1abd0bbe2858fa885d307042f48ffb1a890b8e686819e85bb19a41c842d78c92191c6aa42c78b320e5c1f38eee85770e642cb8eee856b159c74f4145828a008c25b8d40856736540d841f78306080c0fb429d8bd21c042e58aad1a3e0764708871c85331ed420b42938f4e1eca13ec3eb1e25092e2d985c11099085e31e8d15042d084e7a989fc82670eb40da40d98afe1604791409d8b8e15d409981310c2901be08584b90495014602882c505920aec61c405180222ce415c8b4480230af41638b32800b07c40938d3d08423e64360820f042616a4307861300a2101c204818700220adc19682d70d7a1ad41d88e31013a001419f8363036a3f0c13e80a900de0e3204ec12704260364107401183e21084093820f1a7a084c00886c10c2601443078f990d7a1ad404e8e3101b305ac247409d9f32027423584a901b10a0619c8ca6802b3c7c23f8ef0802307c42108409080e049c69e86c1041e084c309860f0b520a4c1d680058d6a061c0088281002a1aac00286cb07a60e32140c6b5030e160c21184ef09623f0c14081b480231ad435e818700a23e6419082d70022160c21184ef09623f0c1408fea802300447cc80151f0a1aac4b380050e22115c1e9865904e60e32149c1f1024e3e6469e86c10842083c109861300a239e43668409061e0f940718293075a0a7414c8a4d0512272214cc30f0532290c4e08935037a02e428388188533179c18782b505321fb415980ff064207a44dc42b58512270a159c7ed0fee03fc3de81e908320e8c4db429d9222266c4cf89a5130e141c21e832119560e8c4c1429383e2049c7cc8d3d0d82108410782130c26014473c860f0d7a337407bc195148901462d586b50525005630085cf00a10016277800504c50046008801501ed0a662c78d9285273a1469484b11f850a260de8f7085030d7c1ec829d0659098e300857d09da1752009c8031ad23822007c00f002603da125c26308f61f143f4824a84f71b4c7fa42378bc208da137c1e1050109b61058e2a84d3164c70b42658b4218ba131c63b05dd097e2ec826e84bb164c1df415f8e2a057a12dcc73001509667ae800a84a31b2c31284a2816310c405842378b2236fa01fc03f0fc508b63e48d9c84533ad46de420987ee30a20fdc0b903f317945568d1f1b3a072e0ea85c10253053c5704113837a1f6a080c70f13a5009e31b80271de208a207dc3610905030e0128ee119ad009601284bd0212030a07cc2c705922c62077c5f108a100f601e80ef04b6096412f8c40807b03e401e826304d2319a07ccc27184a09b461540ef84a2095c09440899eea07e40e582ac80db249c2f685291ea9002e476806d112209ec0058685101203fc46d81bd00d703ac7fe403b8636328a005c06d0112224413d81bd001601ac07788d510ee0e9407c803b11e103e643b859f086a155c0a7810081df03bc13d88da81df022413d800b04ca01b444885e9011209ec005806b037a10d42ab8c2d029e1b340ec8773100635a46f8887e80d7078411b88d28017240c476806d0112224413d81e10c560054310801104361b7c0df80f900162354467885f0da6039c5b58613172613f413c88cc801706fc43581bf001617a46e280ef037e09e2005c27901ce002c00a80d900d6238c27e80b90c262c3a035c00b002a0364433806b11c5022604480fb0e4e022403688ed02261ca47b088d3119a165c25384fb1f6620240d280eb1cd233ea089c06d037a1c9c04481e111da10d421c8015002203e439488d310be084c0fd85970bba039c2818b6116c617d46cf852b0c0e1afc05788cb10262d943ac811283f7234c466885f0b2e117a07dc72911050226393806d11da240c2cb8891037a27a440480ff011206547b08cf910d502262ee81bd094e13ec2b1406d80da232411688a7002a00440448d2f05323442044c1fb114e0974044872b10e223044418f91073e0a22044c8a704ba0734149857b041207ec74b80150022022415980fb07110ace00580110116005406c8871119a220c42f8b01119507ee453825d052605c40e681fb081a0ad2104c171039a07ec10482b3056b21fc21a83a504ca23142ab8c2d0dce16ba159c209039a07ec21a887111aa230444186e7073e363c46785570b5e30b214cc20701f50a4e45381cd03f6097430186ef0b4e168414982991ae6236a14cc2070412217c43888d51182) (q (ReplayFast.packedGroup 6 0xfb40e9423d87d2249208bcd1f022d08ee1f7817f0f05085607a885683a70e5c3ea8d30825f03fc3d382eb03d1045e52a89dd101d01164ba83b1008a0e9426289c8808b25d408b83db0089045e1d88045022e0a5439641178e4e0e9411d893d0632045c5308a6f08361ed41db812e822f0eec11d893d006e0c641d281cd0bda14bc13c81d307ca23d45378a230bd2106c68887b50f72038c5568d1f0eaa045c2f485c10fb604ba0e9c23b127a29bc1d2831908321ee43aa87b51a3e14bc2f683bb006e07342f488f51446100468880e303a6045e38f81170d1a299c7188449015e2964031811083a717a42e08421025f0f6450341178f721d5408b8a590bf617a43da8d1f0a5e17b42cf83a50e3e1a3419f812f00ba01844f983ab1b763a3a097c7b90eaa1edc6b487b503460674088856b015e074c60140378632167c1d283ed02f21b9c0978419042a3f843d987b70f42200c6b483751f2634c401b823d0c660e840a5423b820614ec10385251bae3b5c5118a6f02f20fb42cf83a505ca105423887b30f6e1e844018d6906ea3e4c37c8d310a8608ec368815706e50b960bc859f074a10545338a590f661edc2fd84610ff2200c6b48a911f2611fc2a141a18a5e2092022c0450761045e0318501022d01164ba83a506fe01146d78a6c808b1c9c1bf83a514de011420a85e90f661ed43d38aad1a3e0edc5038a37038206847668d9d07861c7c057893d05461a3425e853b040e0c94172835517fd0dfe1f48a36808b29bc2f4804506d20e9420a87b30f6a1e9c5568d1f146e06846a28d5106fe1c7a147c0e90bf6167c772850108c21d8c0d285b9051d0ec614a8a4c87431cdc3cf437f82a20fea199c3a100c2106c3ab8110808b288c47988f7146e0114537429f875a072202dc1ff1efe15dc7f383b10102061c695869702c633f477f801706fe03c402d427f83820a7a11fc1c103b5011637381790bd20e940e087071b020f9c11f87a30f661ed43db815702a20ccc3d087a7155a347c4018d6906ea0f0c7668d450e3e38042a18045012a1b44340827e88670784107815e8863400c09f407982ce01e2207c34f1f710efe07180ff1c910a561eb8294876f347c5568df6852b0a543948a6e8707070448f4295934a28dc14a87070382298470783b6852b1cac259829514d90c6e0448002852f2b4c08c4295828e2692128c2931f45051e0a3831b04a20e0c53082971c321a7c526818307760a5449e81ff01561024503429787060efc53083bb028e0c6c0d58296877f094452641ab8a660c9406a81ff081e05040d583be884302dc18e8a18877f1a84299832500ee07fc66d83be881f1a840c1853300ee03540ff840e863729841c1814704a20c6a207c3251b320efe1df840e863710840e085dd149a0c6c34283a31392281c404880b13e60fac41580ff155a11d420b81e903b624f418780e3015e020475b4425955a108e3da811a8843181420e431b8636272220ec3e10e590efe0a0813d1e2a152c36343af80063592128c38304a224f42ee868510162ab420183b684a329841c181470326177410585330e520cac0d083bf06d2061c1d78a6f202a202440583dd0f4e2ab468f8a07101e3b340a2871f029e02bc1f2800306ee161c09e8251071d0efe1c18a230e520684537901507e620243d383be881f34841724409854a0b12201c1c10fb50b1e404880b0f4e2ab468f814483431c1c5374147858e0e0c0d0814687f718e438381c1151229541e18d4105563b0a0a3c60512e625d41e08147149906864ba87691016347c556880901fe17741dd8ea113920ffc3948a6f0e0e3b3438f80af07ba281c34680b7127a0cac102808903410f061f48a4c858f0e0c1e082c714450f4e54482931b710b1e4ba82c714990f1e1f98a8a87830e0c511872912ea1da44048a6f0f4e0fcc38383bf95160ede1ee8a0687371a6432143918b821dc21c1ca370706181479c4389901627a21c2c0cd1bfd0e0e1eb8a3684ef142c13b435d87d20512041c08306b9051652a8d45101e0514766438187fe33f2034c383070a01a2143cd23050d06c62d48203030606c2131c5ed0d61015602a857d0baa098c6d043378ac216b20f9c337190207cc15f8c4886ef082c1db8e7286e701143308eec867310e419c4371886e10e4277800a86df13bc68780ad09e10ce621b833900150db67d889ca86d70fcc51243398a4e13c2191c22511850bce1128d8b001633f215cc2b906450b160018be083eb3d3407cc1f501f22efc1628b2c83eb2ec41798b1e80a3014419c40ab855a3dd405581f486730ce4198c331059630ba198cb3505822cf2191cc3f19420b0463b42bd838e2bac6de42b9857a314415c8c82857b0af476d41eb8b0215fc1c5409982d606ba03cc20b00f206ba024c049136a26b44bd81c10bb61c1c4d581eb129a33c415d90151c4e26cc4d7880910161b342d2816b0f4e2ab468f80991ac23b3438f89b1015e02fc34689cf06463dca0f5c1790382176c3838893112a1b9c80a8e27073e2024405880d0d9e1b4441e87a10f4e2ab468f88031ad205440ab8ecd0e3e38042a183f307860dd404a868106c901264ea804913b225fc0de8484809327541b589811b0a27842f488ad115e0fd402489f103d620bc4aa816b04521b346de80990efa0cbc3d48a5483d722bc456804913e2) (ReplayFast.packedGroup 6 0x1a608082030902086c2f585a1025e061c606816b075a1b7436c8133109206ec1d1829310d224743df807500d2123a149c187075a17ac60686dd0db216840b58133109207ec3df8075091e01a47fc88a280d30cfc2f585a10bfe15141738281006a11140348fc083f73fe44db41bb83f606ec48a41fb8bd6303436683ef0bd22ab468f871d0b821f6c1ec8372825f040410184810bd6127c606816b0d9a04bc1cc8ff9137504be24f83910dce36141f683190cca3f843da859b03f6270c77d8194820304bc080897914760a4c7e289cc8527081c080812f147625e424c8a27128207041d285a105ba10543da87b7155a35a42498d9d0cda299407783eb13ee0eac229812506fe16c4149445384620c84733844d9df60d8c6ae43eb8bd616842ac869b1d8104be080812f07d6283c4e643eb82020fac5138207128204bc1dd803687d704041038941121204bc2f585a1081a344423c86dd05e2120c616816d01ee3c0c21d844b017229742268e5d00c6141c2918aa2825f25e4080c101025e0fac1d28495037626f21f5c20706070e94181841b1b4a0ec618c892c86070e943da87b7180e200c6b4892d03f6065418186cd099a35740a78eeb14650c0e1d283031cb2053c4eb8efb146504be08083b112be25441f581c10e0e04bc5fd43b18202081c13c42898172114a13cc95f08462432080c40d051209e4107861302010a66348847682030e9420683b1020203dc14c848707b211b2243c3a5076e1ed4706446d87e226e214cc3a5082a0a643da83b707b226e21d8c8a703770fc414c4101874a12341c881bb07620f9424284830b4203bc2f585ff0a8a357408082ff0502156464a43b187ca121424185a101de17ac2ff85450db20a0464a855905fe0d8c77d4281867e0eac1c3824304820b9c22241bb89060cfc1d283bb0bd217ac2d085ff0a8a105414c87b50f6e228c5568d1f1ad20a04570843d0e3a1c7c0a780af0d9a1a344168101037611c40b88445090e1bb42364281874a10543db84931ad2200c3da8aad0532228445285eb0b421c0c3828de3029e133477d86cd138639642ac86710cde19ac4db861b08fe0eac3cd8280872326ec1d8829884f3081c144827903f3103407b83a50bd616841c88d1103f221ac23c861f0c9a1b74616844b1e06195c49b8559123a0eac1ec84a303e6248a0fcc3a503f10e461d2839103f224aa1f7c319128d0e461d285eb0b4233a43db8773082a0fbc05c81fb03aa20ec0a787f3199d09e6103848304f20e4423cc1cd0bd616842ff8545067e063c2008485008e110e3878ccc8723081c14483a5077617a422183ef07b20f9c20d84890f6a11e405b8390891300dc4fd4443840e09e40e68289074a17ac2d0840d082a1ed43db8ce91256230c0e78a1f0886122450b4289894e0a2420680f712a206f41f8846f0fc10a660de85e9082a359c3da87b70ace15c4556880305321be2144c40d094e254443f887b039e25c41f880eb05120c4c3f044a7840e129c255c5e90bd616842ff8545081a03dc486887f017207ec3da84b109560bc41ec814f12b207543488e028963368c486447999fe02dc23c44a7840e09e424185a1039a17ac2ff8545081a243443d81cf12e212ac25386cd1aba25ac221c5010bd616842ff831901d2106c3d987b5034a110c72644ab90f607341c9839912b60cfc0c7840115fe1bac02344a7839a17ac2d085ff063203a420d87b30f6a06941818443029e3bec6f2896a87d7257c1f5895085bb0fa451d42638b061bac35441cf806a174c0e681cf041d011e02386ed05b904ce0c38132849f3f2c1278844820f2fec1f5826305d203fc08381e8892f0704383849717f504be0978262893f24546c2892a893735144de44998bd6168424c41f981720c6420d81f90f69126667487b70cc5125e07f87a704c60fac34e4495980e1ed46d2449390063b4c5f58564831b0f440c6448d8bd61684674876689133bec6ae814f0d9a0c0a242c47b04490d3e1a783510999120e36e90048233018c2808118890308346bf447b86ae11ea077c16d01dd11ee1ac84cc88a70ba427e845288f310f43da44778bd202fc701891e85331b346d481d884c70fac6038298839f14c42f585450952098c7e781cf070a342c173443d8bd22ab468f843d15c111c62998d1a88df179c05f831314310ace0c181ff1a560aca128c1c104a23f52149cdb905262a2a00cc9c30032271a023c711008e18b222fc45f127911ae366884e88bf014c0a343898d2202fc7078e290b7e13220b4c16901dd015e2318057155a159c1c44423980e108a229c6cd098511465568d1f15d23672226ca6514ba29ac2f380b900c616743b544498b322642222c7110955110e2a285bf094a0a742ea4441889a157a0ddc5cd037615b221fca39054a28220cbcefb032e35720f1c1e3022110f60a781d4834317b40d04439875a101221bc0f102cf08340c18d2b0a4a002c0b344358bf63a020b3cd95002e059c0d843fb87e20fea20cc3ed07d228421fdc31313210e561ca901087df0fb449543e786320c4c49143b187e20fb44dd438d86ea0e3214bc29708050e860a78920872f3fe44de437f884204921bac58900b319a402c43739ff226e212ec5e304b90bae0578a1884bb1c846f6825c822f2ab43d4811680ff059c03f42e58a2e38c20e9c1590b26))) (q (ReplayFast.packedGroup 6 0x6403a8077013f2a344a04077803201d403b8e1f139901de03a8019005e10344a089cd120e09a455f407580ea0064083812d12f101d6017801900ea25046eb89cc80eb0064083897903a6289a00cc077020e00bc2c881bd0da62bdc0a78d850bfa178c206809f037e24ac1f8872f074624747f48937003224b4403827d0ff60ba442983e7094a02bc3fa81a104f6065200ccd85081a06fc49585a9037a0fc439783a3123a01d40c3807f1fd221a44358019067e0d1c17383d9002e248c1f3846f1ee2059c49c80eb0bda24ec28b8172813f06f404f86d30bc60fc40c4895f0e0e201c13e87fd1095062604f81bd0da6103421983d912b211bc43681950f6a14c40c48d1f0d1a09320c4c1bd0bc616440c4855107b210ec4ac84d906260baa0c4c5ed037a1fb43fb80ff0ef201ac0ed8971015e0b9203bc02f020e01dc0c481b30b5207ac10681fb037626f20fdc20d0b52041c292800b03f6214c3fa83a1202507ee369900b118e0a7a0f5c5a9122a24b410181bb87421f4a0d9c077020e027c369802f0bc6164429f890d0366257c29281c10e0e201c1f489711096214c2fd87a7086a1f343fa8a89032a12942a889590bda14c406a8ea683131b4c2f18591081a06ec20c84050b5207ac3738399025e398c11783b1029e26f446388c9041a062415941eb925626ec461820d157e062421b412f873207aa03bc107005e04bc2c886d3013e07ec00c8077049e09fa03bc90d12b63b541898317073208dc4ac8957087635e403b8654825f041c04f86d3005e0da414585a91c3e061c48a8d2d041a04bc1d6819507463eb46cc89c2851700bc083890d1bae06ca0fdc1fb008209fe49589bb1186376c134c5d7086d07ee020895a83d7341c7e5402f9ff200ba0b9c4ad12cd059e05780a11432076c1f2877907aa21544b440b181720ba2020c6e7073207e2017c0410b5200bc4e68203016202e474b81948163041c2f180b11476109411f40b19c3e2edc51380e3063219943da87b9155a1d540ea8111029e01740d8402f8082041c36985e30b2200bc05889bd09360ba442980af016e02e43fa8167137102c62c885e30da600bc0b989bb030e0c640588195017211443da841b074607ec1ec83731f4e214c3bb87f503aa09ec0a78717138502c62c885e30da600bc18c817313760cfc1d681870bae229c45185a90bfe17b429780b107ca33bc1c581eb0cd21b84375839b03f20e8c0fd807f04820b9c00b84ad09aa175421d870119d615420fccdd90df102c636985e30b2202c420b80af016e1ed44dc8cf50d4212ba0b9c6d30b22093a017c5a90206080c74b819501720ba422887b510763f2c0b98a11118e23241d6802f076237320b9ce1d07ca0c64058ca191312105a020c1070366041c02080b10bc61644369809f12be201c1748853015e02dc05c87f512b2059e0ca85510a5e1a8472840418082063c08384011a22038c0b380b1920a25e418c83a502b2178c2c88de1083615c40b981770f6a1edc7318aad19ea35a46b686d503aa09a40ce847d0161059e2f185910da6027c19f81670f6a20ec3a9827f0632106c1c983a31b760e2c4ab86e103f21bd213fc0b70fc107e608a811108fe0174747896a82cf2ab468f871d0b821f6c3f04041820e059c0dd8979144e010451d41bb813e3b544ad895f073208ba0d9c951013e27320b3c1070776059c4bc8037144d059e2c886d3013e3b544ad839907da38e2083c019081a01142d48107127a083429d81bf11ea23e44e48615039217341d681f71a0610142eb8166820f3fe400c8045020e298405c85e7081a27240d98a231c3e28dc0e083c1063228620d9c0b90366053c0ea8aad0f6a19920d9c019008a080c0c180b90bce16a40d881b300ba0ed44f98395063e1ee413f8755146e04440718bb6825f26dc7bf89ba820f16a474b820313910066393801880d310546828c08803306ec09780690e7e14ec083801903f10336066847080df18c4796401180220cc2010c02100dd00461648010823b047474340c38126030a07dc35f01f50096165802480f30ecc03c422b803e08aa134c5e304d10a1e14a899682d316940b4411f8b3e047a13cc4f90c9d06662cd819884cb1794701406d8a6201b2052c5e1014900960498024805b0884016407180ba01c210dc4f91ba5044e2f4811283f30c0c486410780d21cfc29d81bb00d2041c697801902be2452083c10703770064034873f0a762502083c0690e7e0064083853b093d041e034873f0bd616840838183189e3a5c29a816b0a91041e00c80691d3a1cfc29d81f912190066034873f0bd6168474b8535020e0062092cc0d06b2054a00cc069020600642d08e970e7e1aec36285eb0a6a0a1c09283d903760e944bc41bb85ba10543da8aad14760a2c0ca4125824a037407c4019803204be034873f0bd6168474b8535020f30340b582650dfd006600c8103060609e200cc06902be17ac0838c0d02d61b742ab873f0bd6168474b801908b206c2083c06902be040c39f85a11d2e00640fc84aa803313dc2068e970a6a148c00c80f6820317ac60686d90dba05ac2d085ff0a8a061c1d6833f090a04cc677804710920134173406980d2040410189cd09023fe44a040698202080c2408069020e24b424b8914820f040410180690bd63034366812f020e0e5a097c4231379) (q (ReplayFast.packedGroup 6 0x9ac48b4015856e00540f48934802b0c1449a8015171e04345884015802a2dcc13589e4802b11fc0868b0b04d618dc0dd822a80030b6c16982df064a0adc36286c10d7a1ad43028019000200546478c3b04d6030a00ac015012e041400d8c59197e07345a7401b8086006c59d8b51003e09ac23f8f370455006e04b801b034e1d3c41487eb0126330c62e863d097a1a0434a409388fe073428984bd18bd00565cb8b91162a2de404a810d0399000600c86c50d821af435a860500020c1400c86c50d821af43028015012603045858b1104d62472060c01b012a03043a5874f0f1220a43f581e5172a2dd431e8f2e83cb08ac23f8b77097a144a049cb0f16e62e3c04a81cc802b1b0435e8093021a2c2c5888b1304d618c432e80148127006436286c116e62e3c1358982800307a4000809309c607dc5998b4304d611fc0f241f78036069c3a787eb0a22143c23f84bd1919024e61a8c8901262d02000cb8116fe2df458684bd000104160858105169d030e6498b83168e322c0618c3a83d307a45a0810b161907a6082810d16f9079648c84911235024e04981cc83c7187430f8f3d0491031e2e68e7c80df031c03741dd848a091c00682b083a7252c031899e8193258c1cf8a14818b0b5475840018c6201bc064882700021d3406241cd803e3c8411541bb8f1e1ec464240c9819220dc79641a781260414060418987321a440524177933605ce1f4899281d70dac51c40e981d20394075893081d3244c07489be82cf0d841af8454828b137c26a84db0072116c30f82d8825b000c60f411b8bc6404c3fb87f10ef221440ee85c11d71041e67386771ccd03d62d480f2816300645288935145a02c452240f38306388a05fc51b095203cc35840b3803202dc05f892e8153006405b80bf126a34b452240a78d220992041ca4d128a2fea03fc5ed05c20b7c17240778da60972035c6eb06922bfa02fc51f04c60bd2017c019149d00ae4e0801980321a1440987bd00560e947068167020e00ac2cf83a514ae27f200cc02b074a064c00c816702e6069c20a87b30f6a1edc3d38aad1ad201fc1b4806b038200bc1528e15070601dc47e8901032a16c43848de3077a0114538823f02a2055c19d86db1aba02cc3ce8a5b0e7205dc02f866a80ff00640d3801900560e9420a87b71ad2200c3da8aad0f6605cc0c9806b005e38541c18a25032a16d42dd8045043a047c52d406b803228e2017c3e904a100ae03f8685101203fc01583f103d2038c0de88130f7a21b4035812d010600bc1f080a7065202041ed868510162ab42ee8a0513fa149c6f5823e814f01fc0de8685101203fc1f883e110261ef44368cf91245020e015807f0d0a0fc440987bd10da234408389ce8057020c1f4807f0d0a204c3de80830576202c5568d1f10121e9c054802b1b7227341f089b8810700ac0b389bc80ff0064017807f0626046a03fc019014e03d453685e300fe24fc09680830652020400c83f1037a28647b880af01c603ac09d852714d103d6096855d005d020e00c89f50746006449f81bd07e20c5c6d3841101d61ecc53480ff03ca159c6fc866d0ce6020c52d40a9900e0512053c0190056272a03fc02b00323fe44e5400b801603d419c405b86820ff201dc6d305d100ae09681bb00b601fc081802b0d0a204c3de803b014e36e40e940a7830600ac03f81ff056e02ac001840d080a10640178725181501fe03f802b0d0a204c3de80a71b7224b2053c68510261ef44058aad007617740c180b7067a100c0ea850b029e1f1a03fc02b0d0a204c3de80a700fe21b2053c68510261ef44058aad007617740c180b7067a0c7420181d50a16106c0a7839913a21c5c506407f87da08f2015c68510261ef40158ddd07ca21b2015c02b076a175c0e6868510261d643de880b1a3e2ab42ee8597056e060c1f3899108360f941cc81fd0646038c0c483db067e33bc57f8fb904860904375807f1d0e078c4a0886b076e005c0ca80a9014e0e6c1ea85cb0e021c4426e8eb9089e24f20f1c0b703c607520c4c68510261ef415b83e708360e64015880b155a060c0c480b7067a0754285814f0e2e285a015c1830d0a204c3de880b155a00ec15b891d07ce0cf46a58d3308361424281850b07ca27541c9819513de27ac0fe8cef09520bdc01541eb89721f9a03bc3e907a5016e0dd8019120623fc09681671472069c0e081eb07460e644fa8a2500ee016c7f7893f0bc610820f5c2b70032059c21f81a71472060c7ea82510f6a16c43838aad080629c41c1893f032a07fc34f80ab058907261a583fc8377059c0b9868510261ef409681bb0392041c49189fd117622fc709805b1bf5074e46388c9125a016c4ed41c98d0a204c3de8103020e0f9c70989fc837700bc1f089fb057627f20d9c5f118190626332892a82370f84504407786d204b400c88ff120628e40d38a7100ee373c08d89f500b624fa0c3c70b05560f0a0b9c0191412103420e412d803204b44bb81670d0a204c3de8db912bd059e00c83db125104b64ac810787c200ba04fc32501aa287203bc7b30f6a1e9c5568d1f100e0d7203ac16d0be2111a017c92900331c9c017801900ea027c03b407580ee01d400c802f081a16a44a0820d0a7618544e68907121217340e4843903ed01de03a8019020e25e451d82dd074a210470a4075805e) (ReplayFast.packedGroup 6 0xca400f83e3126a00944ff80df1ef202b41e482c5060a04b206fc7270e56000400f832113fe1ad435e86c506520f8c49a80251a22258c308860f14a2266c50a80b70bd201dc0228ce90ee621440e587da818b011414340c38bc23ae2012c9ff041e009407480ad8bfe2d9c5538b6314fa000c08680ad07a20f3c58485d50bda037200fc00106420ca436286c1061e1cac39383e3003e2edc060c087011b16a400c89a912fa0fc46ac8fdb082e16cc2e0898d0f6a3fac68f816b1d72269200fc08d01423de47b583e50af605c42c284a1003e021c01083a50285028600c89a902be25f2046c3bb041e3444043802100e300dc014c0191319008600c894a8037167c1d281750601000603880190e4e1cac35a86bd0d821b14000801b005218440108983065a0b7c04640978a0e2bea046c01901262bec5578aa502122442010c019003617fc4c184a10afa160c2c2832d06ea0b4c16d80208053010c00d80290119009601284f4811b024c56140298e7e17fc24e85a7094214a42c285830afa39bc014408780322442014c32d06ea0b4c010c7dd0052008455740718e562794393872b0d6a1af436086c50002006c19682d300e22c14557830515c501c639587270d6a1af436086c50002006c19682db05a601b42ff85a7094216142c1857d06ea1f740108029860a0c2456a40219556095c554401b864a006c1b0835f1a2e06e424e8355069a00840148093008500a603689e480432c0c5598af9160e2bc457680290972023200dc32507c6006c0388021008501c61928b0315a22c1457d8aaf09c601c4098808705962a92038c01900e2268a010c3250042024e339801e80e32054012c4f30aee172430a40218bfe169c29b85850b0615f41ba87dd004a04c40108086804b3dac02c401b87c627fc012801b13c900964ff8b0315a22abc16582c1154a2b8c09883c901422bd41838ad8803701b42ff85a70a6e16142c1857d06ea1f7400d81310043008412b8309155100865508acb05962b6a00dcf6b002b019c4e040018d8a1b0435e86b50002005400d8d17093a010c1aa8025074632bc65a8b8919660084656402584e20d5400f847f08fa32aa00fc019133d006e000872b065a0054021801b00021b1436086bd0d6a1cac393801f0fba317465f8b9704ce32d466183e307760d5c1a58359175632a4662814b0f3a1e643a68787004a36345a88c8f0262028200fc01b002a000436286c10d7a1cac39385ff07c601c4098860f003e021e00c898680e304e40438b8f00e202841828c88810f00640438093130d021e00c84e300b214944d140598032019c4be401b802a006c021c0191305006e000872b065a09ac13880150d8a1b0435a872b00361f746258a9918b2010c23f805918a60bfc1038f7880b30de47a18abf0771006e135827100021b14360801b00e22dcc6228305061630d4626837903b9010e2ff85a70a6e161402c401b84d609c4130801500021b1423f801b0e5617fc0618b6d16de169c2d4861107720de404b8b7080371b1435a830f0e561c9c2ff84e3060a006c04382070c1e0f8c17f8042810f021c09c80af059a1e4c3da841307ca025e7bc82fe8037006467189a2802b000436286c10d7a1cac00a801b1a2e127404b893513ca02760328a42812f345c24e8605020627940368097171e0c141848c8905a231ba04bcd1706c2025c5ca8b99171a18e40f540979a2e0c14184830b012e0b447a783c918d5025e6468021190d01b63398a4280370054000872b13fe1b1436086bd0d6a1c9c00d80c10262027439f89e5012e024c182830b00da322465c83c91e99024e5ba8b9504aa0b045bd80a116fd01b609889e5013a0314182830904ce01b42718c8d18c631fc0108093190e39fc73d86f7192229243698a4680db04c4050806d18e2008463640c598b6008462a806d060a30da036c03902620314056861f00da117204bc26b012e01c45b980a1060a30d204bc27104c209ac23f80df16da2dbc050809681bf098413589ff060a2eb405082c48183006c00a80010e5627fc36286c10d7a1c9c2ff8139040e184430783e313ca030400fc0df060a007c5ba40df820a06341658c8d153a037a0c6ca7b01be2d0a082ca97186e037e056818c818317fc135826104e20304061ca7f16da2dbc7df837d06f60dd2060c5ff060a0c2c021c043015a0f241e883cf152a1752021cc3118463d0c619401f96220b2c5ca401580021cac4ff86c50d821af435a8727003600541b089e5003e3d24098861f018a04b200fcd17093a0d7c266813909b208341aa8043003e330c5a88cc5175632f42738cb4803f09c423f8cb7147e1b4c52040158036000436286c10d7a1ad43958727002a04c404e89e50fba030400f80a1814202b40f1880500da037a060c9ff0182330c1608c5c81830a8c3ee826b04e23164625847f012f290c049c5ff1a02169c1f182fd1f7d005600d80010e5627fc35a86c506e21b0435e87270bfe04e4308860f07c600544f28093198631741658b5081271f74135827104422a6461d8c4b1f7e078c1e483d1079e0f341ac837b0686011a00ac01505820afc5a94043997e3304658827113bd006e000872b0659005662f82c31675000636286c10d6a1cac19282df05a60b6c00080150036041449a401f991e09ac61d401b972e2e4458a8b79021a)))) (q (q (ReplayFast.packedGroup 6 0x16a00ec4ad019e0682008c00f0e561c9c008803514a2266c4e08a450bd206f40df8935003a367452587730ef21fc442a8041149a05ac14c8ae113fe0f640e240418da63fcc7fa843b0a3a290a01aca51133627044b18a45037a01dc062829913fe0f645168fd117f5004600780010e561c9c2ff84b30bda009c00885a91a5a2364528899b138224d40de8041149a15140b48c0d02d6113436683590266290c0da8a1502e206040c28229002e28b425681d10baa00d414e8a4b0efa1f7c41f40418bfa06f42f488d70a7e16443698af7029e05740998f91142a05fc1148a2d07b227fc089876f0ee61de43fc88030fe2215437a855101860d4c32f863508e61c0c24540118bda14bc2ff896311b229444cd89c10bd206f403b80c50a8a168439f848301de11341078a430ab2279402083d9039e27fc525804303ae1df43bf8aad1a3e33a46f181db142a053c0578443099a0a0436683610792004438d4043837a17a40eb877d155a347c09481d88083266c52883e3145a03545fd83bf0275009e297825b0d5e0dc2010c4cb00a1007e06a81a0801f0064393800f004200140af801f12f90086007801900021cac393894b004214d429d899f1af62442010c005004e03dc2f2801912960e942cf815f12fa17fc39f89a50da600844888525028204fc07880ed134602bc10d899f0b4e34042e385cd008234bc77480b50d22371a020c019134a252c1d28891111e0f8c4c980d1019608bc71f86e11dd208cc0c5834106ae0e32010c02106b22fa455e810f17fd009e00c894b074a22440af897d111e14bc294873f134a1b4c0138141027e03c404f838507c6261c1a283fd06260d8c1ab8c9c804f00644a583a51222074c01083591579008660c8bf5021e2b22007c01900021c9c308860f001e0834101891112fa00841ec8f9f1325008600c89a912fa261c18e801b131a04cc1d6816b06c626943698c9d074602344c1401b803222a411d87b50b66170468f871d1d721b3460689a4801f183c3088613003200043958727001e081c00d80210082244418c801907b2264c1d2841b0f6a347c40389a5004e07c40b9847b192d009e1d2841b0f6e35a44018019040e24441ec82b700860f9402384cd0d9a0d841ac80691cb215946f88c3d0dca27e40a18026808f053c1ab819d1932042c5c24043803205cc5c38c9f02162b9a020c7270009006e103801907c600841d28005122222344c3889119fe1edc00d8d110046269423c82d70c9a0bc424186c706be0374687805080470e9467f87b71ad2200c3da8d1f19ea167c36985e115fa2ac40618e590e363e9c2a8815b0dca1b8c38289d70d1e122a00dc8031dd226345588ce91349003e00c80010e4e003c010897d1f8a0f644c9400f80320084002897d130e05d400789a506260e942cf841b1bc21edc0a78803099a1b341b083590aca30f43368ae50542010a007c019111a0c4c1d28afd02b61784369859f0836006c0fc87b50f6e1b943718cf51a3e200c2a880c31f4e159431a847d0e0a122a002c0191351000600286c50e561c9c0078001004a294439f802301890006393872b001e009400280010d6a1b1436082070c22183c0208321008e294449a899b12c627942ac83d9148628b47cb819714960a245224047818a008c4f18961126626641d380610bc605641ec8e25038228aa020c37103da081c01280e3061e0cb41f189ff0082031452888d9126a266c4b18047016e17a4521806302221d4c5568de90879011e2ff8e8f093a119c02a844b0e2101064ff80e30b22008c4b089331332056405b85e303aa1dcc3ba87f10eaa37f4088843b00c6127452040239336005603b8962801f001400086c50d821af435a872b0e4e008c00a873f01fa3e640078f971ab601042d486150b92025a020c45702de01044ff832105be0b6c49a89e500da02745818ab3160a2b44684867d042d01060628a511336258c0b0803782b2046a011c00500021b0435e830f0e561c9c093860f041e03f47cc8f97126a29444cd89c11486008c03f83d9148a34dc516402381c627fc08e80a9022614643ba8a450eaa141c08a400580320004362830f0e561c9c0028127064a1cfc1f180591bae007c010859f135226944c686d30081007e2d481b106ae39aa002c0190002038c36286c10d7a1ad4187872b0e4e007c0c983a500ca0014043841b0f6e35a401b83e3056e0c84169804300c23b041998ac7158a2b0c5608ab9004612f404a806e806f0eec6978070800b1c9c395830f0d8a007c0c98065074a006400086b506e21b042ff80050c22183c0f681ef08361edc4018d69006e0c844c1891113523b044fc814f0ae2396455886cd099a269201bc30f074a106c3dc875503260064071832d07c60eec4888987111e00dc4c6833f075603646778dbb00d6011c13984a10c3e074c25183350221019610780a0803f000436286c10e561c9c00f8021004b16a40c181b10406024a00fc01f01fa3e5c012832100fe019204bc4ef0b0a2b74049c357036d019600c89831222267c07b809300ca025a012c30f01820cb200fc019129210cc4a1400180020c8439587270d6a1b14194801f07c627fc1b880250b522edc49a8a51133602a44e080e5022606f43b780ff0d16079c50a83e51fd604040a7811b1499009600083210e561c9c35a86bd0d8a) (q (ReplayFast.packedGroup 6 0x5f46f740758b1a3c92039c31118e900960e3802480e3051c037c1c1033d00461f98809101a1e843d388031ad2061c1e182a9002101b666d8357054d01ae0ff81830b4a05ac0a981c9056500467008543073e0d94008406984de057a033c7071b7a0fd415e877d05460eba032c53f0bc21d6a02fc5db0006007a02ed01510161f5c2ed869101761424263801e80b7164436981c30aa101660f0807a80871b343698042801b082c19583b307ba0ddc040835f01c2052409f8137001a14cc399405584160ecc1bb8081029e0d7c0708fb519e5013e06d8402809b053c0b584631a1a0a52022c14f02d6388414a404383660a52020c5e904ea405201ac2a50622077c63a825318c100c636686d300ea0a52013c063004d00a62d18440804f142c0cc402587ee2a22011c1c704123a82010ccf10529007e3af9014803b06f4171400f8be2003a00dc0af0d1a0b2407c834d17cd005680a880b1a3e2ab440487a70bd20f740e08e270e0e3b3440786cd0e3e0b0c0a782c9078a10a41978367085a10a42178a2900863cd4018400f889e1b746aa840f0ac10006395800100ba003c00c801b003a25f40df894b074a05d400a866a803b006c00780190e4e26a400f8dd7050626344d283ed0b221b4c6e4812e8037003c00c87271352007c3958911003a25f40af84330c1e006444883d9130e0c7400d898d004226940808c0d07ca1b3423a87b504963562010c0190bc2164436983f108ea1ecc3da80ff19ea347c2a880c30e363e9c21d85c10d1a268466e81e701ce268a00ec00f00321c9c4d4801f00020f644c3801d0122387c02f8195131a06244d2401d80322444446889100ba252c011801d134a26342d085eb109211e46888fb71cba193436e82d7046a112c32c401f8e4e003c00c89a9001e006400f894b074a264c395800100ba00844d28177082a1edc4018d691c6619aa010c59f074a201c11788530ae21a1a00fc01f001e00642d483ad0042017c079814f1326194c4d240218e56003c00c897d1326071c0df8d591221007e0078019131a007c00780191dd20e644a58993045e12644d2401f803e003c00c8ee900be00a400c8399132608bc4d2401f801e00644c68019073225f453a8992803b0e940348cfe802b35a43db8d9a801f1cac007872714a1003e395899b003a1cac2f4801f001e0f644ff801505060084059805514890086395801d003e003c00a85eb0b42000442482830966009c22684830116397423c804f19c224d44b18025142a0a3c5254015802a0312007c01d003e1c54395800100ba0f8c01085a10bd60a0c424803502ce236446d8a45145a24d402080b10512063c3668a4b099a30b42348357001e023c1908106806b0d3c2f585a100022124395805d09661134047808b1cba0c84118804d009e33845168963126a00940208a4b0b3e0eac28083871cce0f9433681170f9e37ca010c1c5018a030c42987f51b5a258a00fc72b00be007c70f83d913fe29340488a45142a02a4348811b00ca029200fc1c5149a080c2d480c310a621443fa88032026053c07a892107263e44558401d803a1cac4cd401d8e56270402c859f03261cac38a80350bd2000402e81bd02ea019c6d58d4f0c22183c0958135024601140a78339003a291431f8299010a27fc4f283d9074e07140d1874115c10076000805d099a1b3472a872b142a236436c836105e2155c424834f0a8a17fc25980250ab22794039801d07c627fc14082e707920f2c010401d803e00742e88191029a3be202cc72b138200d439581bf12c500d63958001006a064c10789c10b3e064c2f4805d037a05d46d58d4f008a053c2d085eb0e7e155c1788e9708b100d639589c1006a17a43958001037a01641ec89ff126a258c46d87db0ee61de43f8885500d6293408083e500b501ae2d489ff015217a42c886d30236154438d814f08761a343488921148a184c30784d909aa395c05180d680b31cac49a8a2d01061c5436980b10a5e17b402c40358e562704395803500d60f644ff80b3037a17a40ed8a450ef2029c3488855049a2932035c1bd126a28545168a45045a36f201ac72b000201ac1ec89ff006a24d2035c52f0bd20714035873f041e06a4570852d109501ae2f6852f149a1b4c02c8a2c80d3377c2a14065829e0e4c07a4061816e0a5a02fc183040617ac09240598b2214fc2f48d4505d2212c0578e990e8a016202dc9ff1336270449a81bd022603940bd40598e0e14fc2f086d301861c647548852806300c45fa404780ce253a012c02501ed010e0cd8aba806b2854089817f0ede03fc1fc8e9e804b113452140118dce35c2007c44b00bd000600780010e561c9c008803514a2266c52285e9004a258c02180c5050624d405c804707b227fc02ac0a7053207542e0814f1fa60e22023ca45126a02e44b185eb02ce16845288a2d038a02c4144843d0d9a292c3b284cd185a053c1ab816d1d822794765810680871c9c395807714a100d6008800f00021cac393852f0122009c46c8a511336258c2cf8077018a0a0c39f8483089a24d45218063006a073c23c8a4b1f2228542fd850108c205e47728a731ac500d62d089630bda266c2268a430ab22794141893500c603bc52888d907c6007401a8041945a07040e285a10bd2258c50a80c919d238944288128806b3e3c120801702ca) (ReplayFast.packedGroup 6 0x82c5e980971eea3d341368f4e8017001c1eb8a3b000627341fb83dd14160a944d485dd03822424483881716be3a8400e882f09ee1c043be8295029e2ab43d4838303b60ef453280af065e11342f88a5d09fe29ac25485190d560e6c10c86d90015000e0038093000e0f5c1ee8a3b141626a42ee800d128202dc201876f0eea2ab43cb87550f2a202c4088a5d0b2e181c7d284f70a06299453584a90a2a3394232836f0d4a038c1528315061a044416682cf0472089c12a800313ee109c21586790535003600389a9001a25e47598007001a25e41eb8a3b07ba282c1528205065626a42ee81c100de0e0c0ed829514ca02bc299844d002204f452e8a6b1eea13fc5ee400d800e0f5c51d83dd14160a94102832b03060ecc045800d0156289c4fb839d00e5002e2bc8d608013165c7468402800f000400580950016000452783d707ba28e450489a70e0e07040038e0f14c5001e0058001149e0f7450489a7000e24fc1eb8a39001202dc02182e8800f002c0008a4f0012001c4e589a707ae28e41ee8a09003e009453687a70da6212c6a240098002002c00389cb149e269c1eb8a390e0e0f745048b5f12ed001e000800b149e269c1ee8a0907ae28e4003893f016e00241d98201010600ec53640098002002c527800b00020f7450489a70bd20f5c51c8007127e25dc20187750f2a1d543b787a7050a0a5405b81c10e0e23fc481843f062a0f1c54483c5059e28941f2832f0d220ea40c7838b14c61bb4226800f14b6018c08c806114d213dc13140078002002c1eb8a390e0e269c1ee8a0911fe240c1028007011601b40358a25001a296c53683c713ea1b4c3d588030df5001e000800b12ee0f741eb8205134e28e40e08707141223fc4818285052a001c54587af0f4e298c4258d4500620052003c3dd040a0cac005800114120f5c47f890307ca03ac69c8cfd01120ea40c78f0b000e002400d401f80160f5c000836d04160ecc19583dd0b4a05ac6d98c7d013203ec664840b00923cac01680228037089400d8165003d006e4248ecf1c5a006a00fc0010af23ee41c78351069a007c03e8033066d007e00d80d3024200e42b085ad04663ca424e401b9f1a0142008c52706b5002e2ed800b0022009c00d801900420f644c3859707f5006e0058011004e007c2ed8087003628b446c88db13fe266c0de9015008220244058935034a2ab467a8d1f076e118c0ed8a45029e02bc299805b149a15142d285f11ac20a740b4844d0d9a02fc5218af3149616f44ae401b80160044013801f0326176c1eb89fd132606f480a8041009a202c406892d155a33d468f83b710060cac1058cc906ee118c0ed8a351466276c05780bd008614cc53b805b0e3615a400d4027937a0f5c013401f8022176c00f83d907ae009c0148019129601ec4c340298022007c1eb802707b200044cd89ff037a01640208934804f00ac4be401f8022002c4af89bd003e1034034401f8022002c4de901510162ab40ba85db010e28b401389fd125a264c19581bd19be0edc0ed80e3146a02bc299842f0279004600f83d70021007e0058021001600a44af801f125a021c51689fd04020ecc4c98083146e010436985c115e500a6005801f125a0084013c00b010e28b44fe8993016e00dc80a805d00820a544068a350b821f446b485f1089a2bcc0138a32803f002c46388c9003e257c0ff806d00d628cc51b86d304be28d40d583e300f2005200fc00b003e008600c8992803f002c46388c90bb617e40438a2d13fa264c80a8077013e2024405880d052a007c68f83b7100635a42dd871b146a00c4226808f1466047c5084015883e33f2008c0010e59002e000872d085e002c1ee8011002a021467889fb1b660a5200ac0110766020c010401180160f741dd8011130e25644dc82130f09004600583dd0bb6261c4ac81c10b3202343b4806500960a54406814f02a2055c3e88d690022248c0298a03089a17c41778a0080231c1c1ee880b1a3e1c7c31c87d7101206943668987038222e445f88bd11760cac367801113f60ffc6c5808f1a72281401880290ac2280c500843b006609e2005c3bb056e0f8c21780910bb6002c00a8057038e019c4c68041125500561dd801503060adc055870700bd002e2168091002a0ecc38383bb0002002c0228377199206bc02482b70e0e0eec795805f005b0abc7a78f890079002e03c842d083e0ecc15b83bb001602240068cfd005a087c01a88b0812300546d9802080af25f448a81c10081008e15c86b90079005604d809100ae0054011897c80af02444a8894b10f221f404e83f7004a0da43d6805715ae0ad2048c3bb01220adc1f14097856e2f4c11181f48123024404e842f0bb61c1c2cc8fff1016347c38f83bb012d027e1028097883e025a04ec70712b6252c0e08e0f078e25bc3d687a71aa61ddc4258fff1996203c6a2858b08d60a52048c09101370adc6a14091831e370c38383bb0bb61c7c2178090812f0adc18d4091856e0242046c58d0119025600c89a68127001452840918156000a047c205070102360ac804a81170ffc1d6807905e5021e1ee83d91459012e0258ffe810b28844dc40838306054a03fc5b30b620a4203dc3f106261122032c9951415015e0e087070bf2015c4f489951012202c16380ff0f4e01940ae81551d3e0f0c52a809b1a82))) (q (ReplayFast.packedGroup 4 0x26003800307be0004004400d8382001c2ee800307be0f844ff83db096617d434f82590a660334006855d028e332c404880b01fe2ab40ed81d9015e053c0d68761018e137c4e088d91b7a285401f818b075a07cc0288d9506521b0420389e507ee0bb2006c0030d3e070400385dd07be0f844ff83db00020844006880b155a076c05781ad09be1022007cd0d070500363b48046801301644e0400780060f6c00383df1459001e00481c10006001c2ae800b8bba0f7c1f089ff08be332c4058aad080624d2004c00307be001c2ae806d00ea07fc0e085dd07c227fc1ed860910162ab41c181db03b202bc0a78f7d0012000c1ef8a44801317d434f85330ec2051468b82fa800f000c1ef83db145a177400183df07c227fc0e080070ed22024405880d034a2ab4201838303b6076403880af029e24d400185f30db6357c2bb84d107be0f841ed89ff148a290c34f8533019a08540d68013054a0ab452584a513ca13fc2728f1906520be463c400780060f7c4b140058bba00244854003800e00045388007000a001c00189cd14a20f5c1ee8a3b141626a42ee800b009e2502005c00714a2001c1958003139a26a41ee8a0b07ae28ec4848907054a002c4bc83b300f2082c006831113ee0ddc19380550102053c0b1824119e6005c27b8430801b) (q (ReplayFast.packedGroup 2 0x26444c3807f1325001600183df1336000c1ed83df145a000c002855d001207040054005801207042ee800307be0f844ff80070166076c556880b0ed20012003c00700060f7c00483e113fe27040068e37000a24d413b8a42801b12cc4ff8147003a0012004c00307be0f844ff800d00121574526800f1489) (ReplayFast.packedGroup 1 0x1000a269c000800500060f7c0174005800e001400c800307c20a32003c00307b600141f0801902e6105c3d987a70b2e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22727 : (runProg 6 (evenMask 217) (s22727,get4 s22727 0) p22727).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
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
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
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
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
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
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h78 h87 h90 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s22727 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3735,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z809,(R (R Z5480 u63 63) u127 127),Z809,Z809⟩,⟨Z1610,(R Z7357 u16 16),Z1610,Z1610⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨Z184,(R Z4124 u78 78),Z184,Z184⟩,⟨Z1023,(R Z6234 u16 16),Z1023,Z1023⟩,⟨Z1858,Z7593,Z1858,Z1858⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z352 u87 87),(R (R Z4707 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u23 Z1162 23),Z6872,(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2056,Z3105⟩,⟨⟨(R u107 Z542 107),(R Z5083 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1398,Z7103,Z1398,Z1398⟩,(R u107 Z2234 107),Z3464⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3800,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5696,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1659,(R Z7393 u16 16),Z1659,Z1659⟩,(R u113 Z2509 113)⟩,⟨⟨(R u65 Z226 65),(R (R Z4249 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1041,Z6717,Z1041,Z1041⟩,⟨Z1888,Z7663,Z1888,Z1888⟩,(R u120 Z2776 120)⟩,⟨⟨Z383,Z4803,Z383,Z383⟩,⟨(R u120 Z1240 120),(R Z6921 u16 16),(R u120 Z1240 120),(R u120 Z1240 120)⟩,Z2082,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z588 u16 16),(R (R (R Z5171 u63 63) u78 78) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R Z7177 u16 16),Z1430,Z1430⟩,(R u107 Z2269 107),Z3572⟩⟩,⟨⟨⟨Z88,Z3862,Z88,Z88⟩,⟨Z970,Z5759,Z970,Z970⟩,⟨Z1754,Z7429,Z1754,Z1754⟩,(R u49 Z2531 49)⟩,⟨⟨Z268,Z4476,Z268,Z268⟩,⟨Z1102,(R Z6773 u16 16),Z1102,Z1102⟩,⟨Z1962,Z7840,Z1962,Z1962⟩,(R u128 (R u120 Z2884 120) 128)⟩,⟨⟨Z405,(R (R Z4903 u63 63) u127 127),Z405,Z405⟩,⟨(R u90 Z1283 90),Z6965,(R u90 Z1283 90),(R u90 Z1283 90)⟩,(R u45 (R u43 Z2114 43) 45),Z3339⟩,⟨⟨(R u45 Z628 45),(R (R Z5276 u63 63) u127 127),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1489 u30 30),(R Z7304 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 Z2311 45),Z3632⟩⟩,⟨⟨⟨Z158,Z4016,Z158,Z158⟩,⟨Z999,(R (R Z5827 u63 63) u127 127),Z999,Z999⟩,⟨(R u43 Z1789 43),Z7489,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2579 49)⟩,⟨⟨(R Z299 u78 78),Z4628,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u94 Z1136 94),Z6812,(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z1996,Z2999⟩,⟨⟨(R Z483 u26 26),Z5019,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z7061 u16 16),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,Z2206,Z3418⟩,⟨⟨Z724,Z5377,Z724,Z724⟩,⟨(R u94 (R u90 Z1563 90) 94),(R Z7328 u16 16),(R u94 (R u90 Z1563 90) 94),(R u94 (R u90 Z1563 90) 94)⟩,(R u45 Z2335 45),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3758,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z813,(R (R Z5502 u63 63) u127 127),Z813,Z813⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z7372 u16 16),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨Z188,(R Z4168 u78 78),Z188,Z188⟩,⟨Z1027,(R Z6246 u16 16),Z1027,Z1027⟩,⟨Z1863,Z7618,Z1863,Z1863⟩,(R u113 Z2725 113)⟩,⟨⟨Z357,(R (R Z4732 u63 63) u127 127),Z357,Z357⟩,⟨(R u23 Z1167 23),(R Z6885 u16 16),(R u23 Z1167 23),(R u23 Z1167 23)⟩,Z2064,(R u45 Z3124 45)⟩,⟨⟨(R u107 Z551 107),(R Z5127 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1408,Z7132,Z1408,Z1408⟩,(R u107 Z2241 107),Z3491⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3817,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z904 u26 26),Z5712,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u128 (R u94 Z1664 94) 128),Z7405,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,(R u113 Z2516 113)⟩,⟨⟨(R u65 Z233 65),Z4274,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u23 Z1056 23),Z6733,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨(R u109 Z1918 109),Z7724,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u120 Z2816 120)⟩,⟨⟨Z389,Z4843,Z389,Z389⟩,⟨(R u120 Z1246 120),(R Z6926 u16 16),(R u120 Z1246 120),(R u120 Z1246 120)⟩,Z2086,(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨Z602,(R (R (R Z5192 u63 63) u78 78) u127 127),Z602,Z602⟩,⟨(R u90 Z1440 90),(R Z7186 u16 16),(R u90 Z1440 90),(R u90 Z1440 90)⟩,(R u107 Z2275 107),Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3868,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z985 u87 87),Z5772,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1769,Z7449,Z1769,Z1769⟩,(R u113 Z2551 113)⟩,⟨⟨Z273,(R (R Z4552 u63 63) u127 127),Z273,Z273⟩,⟨Z1111,(R Z6777 u16 16),Z1111,Z1111⟩,Z1968,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z434 65),(R Z4919 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1293,Z6972,Z1293,Z1293⟩,(R u109 (R u107 Z2140 107) 109),Z3359⟩,⟨⟨(R u109 Z657 109),(R (R Z5302 u63 63) u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u94 Z1494 94),(R Z7310 u16 16),(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u109 Z2315 109),Z3639⟩⟩,⟨⟨⟨Z162,(R (R Z4046 u63 63) u127 127),Z162,Z162⟩,⟨Z1004,(R (R Z5846 u63 63) u127 127),Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z7526,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2616 113)⟩,⟨⟨(R u23 Z310 23),(R (R Z4647 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1150 23),Z6823,(R u23 Z1150 23),(R u23 Z1150 23)⟩,Z2020,(R u43 Z3015 43)⟩,⟨⟨Z500,Z5024,Z500,Z500⟩,⟨Z1360,(R Z7065 u16 16),Z1360,Z1360⟩,(R u43 Z2216 43),Z3436⟩,⟨⟨(R Z749 u16 16),Z5385,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u23 Z1574 23),(R Z7333 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,(R u45 Z2339 45),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3763,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z826 u78 78),(R (R Z5662 u63 63) u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z7378 u16 16),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u128 Z2480 128)⟩,⟨⟨Z193,(R (R (R Z4188 u63 63) u78 78) u127 127),Z193,Z193⟩,⟨Z1031,(R Z6269 u16 16),Z1031,Z1031⟩,⟨Z1877,Z7625,Z1877,Z1877⟩,Z2754⟩,⟨⟨(R Z374 u16 16),(R (R (R Z4767 u63 63) u78 78) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u23 Z1202 23),Z6896,(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R Z2074 u56 56),(R u109 Z3151 109)⟩,⟨⟨(R u107 Z558 107),(R Z5141 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,Z7160,Z1412,Z1412⟩,(R u60 (R u43 Z2245 43) 60),Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3847,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z920 90),Z5720,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7413,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2523 49)⟩,⟨⟨Z249,(R (R Z4310 u63 63) u127 127),Z249,Z249⟩,⟨(R Z1091 u87 87),Z6758,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z7756,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z393,Z4861,Z393,Z393⟩,⟨Z1266,(R Z6930 u16 16),Z1266,Z1266⟩,Z2090,Z3318⟩,⟨⟨Z613,Z5200,Z613,Z613⟩,⟨Z1447,(R Z7295 u16 16),Z1447,Z1447⟩,(R u45 Z2300 45),Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z990,(R (R Z5788 u63 63) u127 127),Z990,Z990⟩,⟨Z1775,Z7464,Z1775,Z1775⟩,(R u113 Z2555 113)⟩,⟨⟨Z285,Z4570,Z285,Z285⟩,⟨Z1122,Z6788,Z1122,Z1122⟩,Z1986,(R u60 Z2957 60)⟩,⟨⟨Z460,(R (R Z4936 u63 63) u127 127),Z460,Z460⟩,⟨(R u94 (R u90 Z1340 90) 94),Z7028,(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,Z2176,Z3392⟩,⟨⟨(R u109 Z664 109),Z5352,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u94 Z1501 94),(R Z7318 u16 16),(R u94 Z1501 94),(R u94 Z1501 94)⟩,(R u109 Z2326 109),Z3654⟩⟩,⟨⟨⟨Z172,Z4084,Z172,Z172⟩,⟨Z1009,(R (R Z5868 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1837,Z7557,Z1837,Z1837⟩,(R u60 Z2642 60)⟩,⟨⟨Z331,Z4688,Z331,Z331⟩,⟨(R u23 Z1154 23),Z6843,(R u23 Z1154 23),(R u23 Z1154 23)⟩,Z2044,(R u60 Z3056 60)⟩,⟨⟨Z512,(R (R Z5041 u63 63) u127 127),Z512,Z512⟩,⟨Z1383,Z7074,Z1383,Z1383⟩,(R u43 Z2224 43),Z3452⟩,⟨⟨Z758,Z5403,Z758,Z758⟩,⟨(R u23 Z1580 23),(R Z7338 u16 16),(R u23 Z1580 23),(R u23 Z1580 23)⟩,(R u109 Z2360 109),Z3710⟩⟩⟩,⟨⟨⟨⟨Z35,Z3773,Z35,Z35⟩,⟨(R u49 (R u1 Z846 1) 49),Z5681,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z7386 u16 16),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2502 49)⟩,⟨⟨(R u1 Z207 1),Z4224,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1036,Z6338,Z1036,Z1036⟩,⟨Z1884,Z7646,Z1884,Z1884⟩,(R u120 Z2763 120)⟩,⟨⟨(R Z379 u16 16),Z4790,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u23 Z1209 23),(R Z6917 u16 16),(R u23 Z1209 23),(R u23 Z1209 23)⟩,(R u120 Z2078 120),(R Z3179 u64 64)⟩,⟨⟨Z573,(R Z5155 u78 78),Z573,Z573⟩,⟨(R u60 Z1420 60),Z7165,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u43 Z2249 43),Z3553⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3858,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z936,(R (R Z5746 u63 63) u127 127),Z936,Z936⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7419,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2527 49)⟩,⟨⟨Z262,(R (R Z4365 u63 63) u127 127),Z262,Z262⟩,⟨Z1096,(R Z6766 u16 16),Z1096,Z1096⟩,⟨Z1955,Z7803,Z1955,Z1955⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z401,(R (R Z4882 u63 63) u127 127),Z401,Z401⟩,⟨(R Z1276 u26 26),Z6942,(R Z1276 u26 26),(R Z1276 u26 26)⟩,(R u120 Z2094 120),Z3325⟩,⟨⟨Z617,(R (R Z5221 u63 63) u127 127),Z617,Z617⟩,⟨(R Z1464 u124 124),(R Z7300 u16 16),(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2306 45),Z3617⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3976,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z994,(R (R Z5806 u63 63) u127 127),Z994,Z994⟩,⟨Z1780,Z7476,Z1780,Z1780⟩,Z2574⟩,⟨⟨(R Z295 u78 78),(R (R Z4586 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1129 94),Z6801,(R u94 Z1129 94),(R u94 Z1129 94)⟩,Z1992,(R u90 Z2982 90)⟩,⟨⟨Z472,(R (R Z4965 u63 63) u127 127),Z472,Z472⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z7055 u16 16),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,Z2202,Z3399⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z5368,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1550 90) 94),(R Z7324 u16 16),(R u94 (R u90 Z1550 90) 94),(R u94 (R u90 Z1550 90) 94)⟩,(R u45 Z2331 45),Z3675⟩⟩,⟨⟨⟨Z178,(R (R Z4117 u63 63) u127 127),Z178,Z178⟩,⟨Z1019,(R Z6037 u16 16),Z1019,Z1019⟩,⟨Z1849,Z7572,Z1849,Z1849⟩,(R u120 Z2673 120)⟩,⟨⟨Z348,(R (R Z4692 u63 63) u127 127),Z348,Z348⟩,⟨(R u23 Z1158 23),Z6864,(R u23 Z1158 23),(R u23 Z1158 23)⟩,Z2050,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5056 u63 63) u127 127),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1391,Z7079,Z1391,Z1391⟩,(R u107 Z2229 107),Z3458⟩,⟨⟨Z774,Z5446,Z774,Z774⟩,⟨(R u23 Z1589 23),(R Z7348 u16 16),(R u23 Z1589 23),(R u23 Z1589 23)⟩,(R u45 (R u43 Z2383 43) 45),Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3739,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z810,(R (R Z5487 u63 63) u127 127),Z810,Z810⟩,⟨(R Z1619 u87 87),(R Z7358 u16 16),(R Z1619 u87 87),(R Z1619 u87 87)⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨Z185,(R Z4152 u78 78),Z185,Z185⟩,⟨Z1024,(R Z6236 u16 16),Z1024,Z1024⟩,⟨Z1859,Z7608,Z1859,Z1859⟩,(R u49 Z2700 49)⟩,⟨⟨Z353,(R (R Z4708 u63 63) u127 127),Z353,Z353⟩,⟨(R u23 Z1163 23),Z6874,(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2058,(R u45 Z3111 45)⟩,⟨⟨(R u107 Z545 107),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1403,Z7104,Z1403,Z1403⟩,(R u107 Z2238 107),Z3465⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3810,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5697 u63 63) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 Z1660 128),Z7398,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2510 113)⟩,⟨⟨(R u65 Z227 65),(R (R Z4250 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z6725,Z1042,Z1042⟩,⟨Z1889,Z7665,Z1889,Z1889⟩,Z2785⟩,⟨⟨Z384,(R (R Z4812 u63 63) u127 127),Z384,Z384⟩,⟨(R u120 Z1242 120),(R Z6922 u16 16),(R u120 Z1242 120),(R u120 Z1242 120)⟩,(R u120 Z2083 120),(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R Z590 u16 16),(R (R (R Z5177 u63 63) u78 78) u127 127),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u60 Z1431 60),(R Z7178 u16 16),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u107 Z2270 107),Z3574⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3863,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z971,(R (R Z5760 u63 63) u127 127),Z971,Z971⟩,⟨Z1755,Z7430,Z1755,Z1755⟩,(R u49 Z2532 49)⟩,⟨⟨Z270,(R (R Z4510 u63 63) u127 127),Z270,Z270⟩,⟨Z1105,(R Z6774 u16 16),Z1105,Z1105⟩,⟨Z1964,Z7843,Z1964,Z1964⟩,(R u120 Z2885 120)⟩,⟨⟨Z406,(R Z4904 u78 78),Z406,Z406⟩,⟨(R u90 Z1284 90),Z6966,(R u90 Z1284 90),(R u90 Z1284 90)⟩,(R u45 (R u43 Z2115 43) 45),Z3351⟩,⟨⟨(R u45 Z631 45),(R (R Z5284 u63 63) u127 127),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1490 u30 30),(R Z7305 u16 16),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 Z2312 45),Z3633⟩⟩,⟨⟨⟨Z159,Z4020,Z159,Z159⟩,⟨Z1000,(R (R Z5831 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1807,Z7496,Z1807,Z1807⟩,(R u113 Z2603 113)⟩,⟨⟨Z300,Z4644,Z300,Z300⟩,⟨(R u94 Z1138 94),Z6813,(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z2006,(R u60 (R u43 Z3002 43) 60)⟩,⟨⟨(R u90 Z488 90),(R (R Z5020 u63 63) u127 127),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R Z7062 u16 16),(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,(R u43 Z2212 43),Z3432⟩,⟨⟨(R Z746 u16 16),Z5380,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 (R Z1569 u78 78) 94),(R Z7329 u16 16),(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u45 Z2336 45),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3759,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,(R (R Z5508 u63 63) u127 127),Z820,Z820⟩,⟨(R (R Z1624 u87 87) u127 127),(R Z7373 u16 16),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z189,(R Z4172 u78 78),Z189,Z189⟩,⟨Z1028,(R Z6248 u16 16),Z1028,Z1028⟩,⟨Z1866,Z7620,Z1866,Z1866⟩,(R u113 Z2726 113)⟩,⟨⟨Z360,Z4741,Z360,Z360⟩,⟨(R u23 Z1168 23),Z6886,(R u23 Z1168 23),(R u23 Z1168 23)⟩,Z2067,(R u45 Z3125 45)⟩,⟨⟨(R u107 Z554 107),(R Z5132 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1409,Z7152,Z1409,Z1409⟩,Z2242,Z3493⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z906,Z5715,Z906,Z906⟩,⟨(R u94 Z1665 94),Z7406,(R u94 Z1665 94),(R u94 Z1665 94)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u65 Z237 65),Z4276,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u23 Z1057 23),Z6734,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨(R u109 Z1924 109),Z7748,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u120 Z2819 120)⟩,⟨⟨Z390,(R (R Z4848 u63 63) u127 127),Z390,Z390⟩,⟨(R u120 Z1247 120),(R Z6927 u16 16),(R u120 Z1247 120),(R u120 Z1247 120)⟩,(R u120 Z2087 120),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨Z605,Z5196,Z605,Z605⟩,⟨(R u90 Z1441 90),Z7284,(R u90 Z1441 90),(R u90 Z1441 90)⟩,(R u107 Z2277 107),Z3593⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3873,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z986,(R (R Z5773 u63 63) u127 127),Z986,Z986⟩,⟨Z1771,Z7450,Z1771,Z1771⟩,(R u113 Z2552 113)⟩,⟨⟨Z276,Z4556,Z276,Z276⟩,⟨Z1114,Z6779,Z1114,Z1114⟩,Z1975,Z2942⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4920 u63 63) u78 78) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z6978,(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,(R u109 (R u107 Z2141 107) 109),Z3375⟩,⟨⟨(R u109 Z659 109),(R (R Z5306 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u94 Z1496 94),(R Z7312 u16 16),(R u94 Z1496 94),(R u94 Z1496 94)⟩,(R u109 Z2316 109),Z3641⟩⟩,⟨⟨⟨Z163,(R (R Z4048 u63 63) u127 127),Z163,Z163⟩,⟨Z1005,(R (R Z5852 u63 63) u127 127),Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z7541,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2617 113)⟩,⟨⟨(R u23 Z320 23),(R (R Z4648 u63 63) u127 127),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1151 23),Z6833,(R u23 Z1151 23),(R u23 Z1151 23)⟩,Z2032,(R u107 Z3041 107)⟩,⟨⟨(R u90 Z501 90),(R (R Z5028 u63 63) u127 127),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1361,(R Z7066 u16 16),Z1361,Z1361⟩,(R u43 Z2218 43),Z3437⟩,⟨⟨Z750,(R (R Z5389 u63 63) u127 127),Z750,Z750⟩,⟨Z1575,(R Z7335 u16 16),Z1575,Z1575⟩,(R u109 Z2356 109),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3764,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),Z5666,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z7379 u16 16),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u128 Z2481 128)⟩,⟨⟨(R u1 Z195 1),Z4189,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1032,(R Z6278 u16 16),Z1032,Z1032⟩,⟨Z1879,Z7627,Z1879,Z1879⟩,(R Z2755 u56 56)⟩,⟨⟨(R Z375 u16 16),Z4774,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u23 Z1203 23),Z6897,(R u23 Z1203 23),(R u23 Z1203 23)⟩,(R Z2075 u56 56),(R Z3153 u127 127)⟩,⟨⟨Z565,(R (R (R Z5147 u63 63) u78 78) u127 127),Z565,Z565⟩,⟨Z1413,Z7161,Z1413,Z1413⟩,(R u43 Z2246 43),Z3528⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z923 90),(R (R Z5724 u63 63) u127 127),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7415,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R u49 Z2524 49)⟩,⟨⟨Z255,(R (R Z4312 u63 63) u127 127),Z255,Z255⟩,⟨Z1093,Z6759,Z1093,Z1093⟩,⟨Z1943,Z7759,Z1943,Z1943⟩,(R u120 Z2873 120)⟩,⟨⟨Z395,Z4866,Z395,Z395⟩,⟨Z1267,Z6933,Z1267,Z1267⟩,(R u120 Z2091 120),Z3319⟩,⟨⟨Z614,Z5202,Z614,Z614⟩,⟨(R u90 Z1451 90),(R Z7296 u16 16),(R u90 Z1451 90),(R u90 Z1451 90)⟩,(R u45 Z2301 45),Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3878,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z991,(R (R Z5795 u63 63) u127 127),Z991,Z991⟩,⟨Z1777,Z7465,Z1777,Z1777⟩,(R u113 Z2556 113)⟩,⟨⟨Z286,Z4572,Z286,Z286⟩,⟨(R u94 Z1123 94),Z6790,(R u94 Z1123 94),(R u94 Z1123 94)⟩,Z1987,(R u60 Z2958 60)⟩,⟨⟨Z463,Z4943,Z463,Z463⟩,⟨(R u90 Z1342 90),Z7031,(R u90 Z1342 90),(R u90 Z1342 90)⟩,Z2177,Z3393⟩,⟨⟨Z676,Z5353,Z676,Z676⟩,⟨Z1505,(R Z7320 u16 16),Z1505,Z1505⟩,(R u109 Z2327 109),Z3656⟩⟩,⟨⟨⟨Z173,Z4092,Z173,Z173⟩,⟨Z1016,Z6005,Z1016,Z1016⟩,⟨Z1840,Z7558,Z1840,Z1840⟩,(R u60 Z2648 60)⟩,⟨⟨Z333,(R (R Z4689 u63 63) u127 127),Z333,Z333⟩,⟨(R u23 Z1155 23),Z6857,(R u23 Z1155 23),(R u23 Z1155 23)⟩,Z2046,(R u60 Z3067 60)⟩,⟨⟨(R u43 Z516 43),Z5042,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1384,Z7076,Z1384,Z1384⟩,(R u43 Z2225 43),Z3454⟩,⟨⟨Z764,(R (R Z5407 u63 63) u127 127),Z764,Z764⟩,⟨(R u23 Z1583 23),(R Z7339 u16 16),(R u23 Z1583 23),(R u23 Z1583 23)⟩,(R u109 Z2361 109),Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3793,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5686 u63 63) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z7388 u16 16),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2505 49)⟩,⟨⟨(R u1 Z213 1),Z4232,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1037,Z6401,Z1037,Z1037⟩,⟨Z1885,Z7647,Z1885,Z1885⟩,(R u120 Z2771 120)⟩,⟨⟨Z380,Z4792,Z380,Z380⟩,⟨Z1212,(R Z6918 u16 16),Z1212,Z1212⟩,Z2079,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z579,(R (R (R Z5156 u63 63) u78 78) u127 127),Z579,Z579⟩,⟨Z1421,(R Z7173 u16 16),Z1421,Z1421⟩,(R u60 (R u43 Z2250 43) 60),Z3559⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3859,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z941 23),(R (R Z5752 u63 63) u127 127),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1731,Z7420,Z1731,Z1731⟩,(R u49 Z2528 49)⟩,⟨⟨Z263,(R (R Z4366 u63 63) u127 127),Z263,Z263⟩,⟨Z1098,(R Z6767 u16 16),Z1098,Z1098⟩,⟨Z1956,Z7815,Z1956,Z1956⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z402,(R (R Z4888 u63 63) u127 127),Z402,Z402⟩,⟨(R Z1278 u26 26),Z6943,(R Z1278 u26 26),(R Z1278 u26 26)⟩,(R u120 Z2095 120),Z3326⟩,⟨⟨Z618,(R (R Z5257 u63 63) u127 127),Z618,Z618⟩,⟨Z1466,(R Z7301 u16 16),Z1466,Z1466⟩,(R u45 Z2307 45),Z3618⟩⟩,⟨⟨⟨Z139,(R Z3980 u78 78),Z139,Z139⟩,⟨Z996,(R (R Z5810 u63 63) u127 127),Z996,Z996⟩,⟨Z1781,Z7479,Z1781,Z1781⟩,Z2575⟩,⟨⟨Z296,(R (R Z4588 u63 63) u127 127),Z296,Z296⟩,⟨(R u94 Z1132 94),Z6802,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1993,(R u90 Z2991 90)⟩,⟨⟨Z474,(R (R Z5001 u63 63) u127 127),Z474,Z474⟩,⟨(R u90 Z1347 90),(R Z7056 u16 16),(R u90 Z1347 90),(R u90 Z1347 90)⟩,Z2203,Z3401⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5372 u63 63) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1552 90) 94),(R Z7325 u16 16),(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,(R u45 Z2332 45),Z3677⟩⟩,⟨⟨⟨Z179,(R (R Z4118 u63 63) u127 127),Z179,Z179⟩,⟨Z1020,Z6082,Z1020,Z1020⟩,⟨Z1850,Z7574,Z1850,Z1850⟩,(R Z2678 u124 124)⟩,⟨⟨(R Z349 u87 87),Z4704,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1159 23),Z6869,(R u23 Z1159 23),(R u23 Z1159 23)⟩,Z2051,(R u60 Z3076 60)⟩,⟨⟨(R u43 Z525 43),(R Z5057 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1394,Z7090,Z1394,Z1394⟩,(R u107 Z2230 107),Z3460⟩,⟨⟨Z775,(R (R Z5453 u63 63) u127 127),Z775,Z775⟩,⟨Z1599,(R Z7354 u16 16),Z1599,Z1599⟩,(R u45 (R u43 Z2393 43) 45),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3741,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5493 u63 63) u127 127),Z811,Z811⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z7360 u16 16),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,Z2435⟩,⟨⟨Z186,(R Z4156 u78 78),Z186,Z186⟩,⟨Z1025,(R Z6242 u16 16),Z1025,Z1025⟩,⟨Z1861,Z7610,Z1861,Z1861⟩,(R u113 Z2714 113)⟩,⟨⟨Z354,(R (R Z4729 u63 63) u127 127),Z354,Z354⟩,⟨(R u23 Z1164 23),Z6875,(R u23 Z1164 23),(R u23 Z1164 23)⟩,Z2060,(R u45 Z3113 45)⟩,⟨⟨(R u107 Z547 107),(R Z5090 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1404,Z7108,Z1404,Z1404⟩,(R u107 Z2239 107),Z3467⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5701 u63 63) u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1662 94),Z7399,(R u94 Z1662 94),(R u94 Z1662 94)⟩,(R u113 Z2511 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z4251 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u23 Z1044 23),Z6726,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1890,Z7685,Z1890,Z1890⟩,Z2787⟩,⟨⟨Z385,Z4838,Z385,Z385⟩,⟨(R u120 Z1243 120),(R Z6924 u16 16),(R u120 Z1243 120),(R u120 Z1243 120)⟩,Z2084,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R Z591 u16 16),(R (R (R Z5182 u63 63) u78 78) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u60 Z1432 60),(R Z7183 u16 16),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u107 Z2272 107),Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3864,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),(R (R Z5767 u63 63) u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1756,Z7447,Z1756,Z1756⟩,(R u113 Z2549 113)⟩,⟨⟨Z271,(R (R Z4512 u63 63) u127 127),Z271,Z271⟩,⟨Z1107,(R Z6775 u16 16),Z1107,Z1107⟩,⟨Z1965,Z7846,Z1965,Z1965⟩,(R u128 (R u120 Z2886 120) 128)⟩,⟨⟨(R u1 Z414 1),(R Z4913 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1286 90),Z6967,(R u90 Z1286 90),(R u90 Z1286 90)⟩,(R u109 (R u107 Z2129 107) 109),Z3352⟩,⟨⟨(R u45 Z633 45),(R (R Z5291 u63 63) u127 127),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R Z1491 u30 30),(R Z7307 u16 16),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2313 109),Z3635⟩⟩,⟨⟨⟨Z160,Z4032,Z160,Z160⟩,⟨Z1002,(R (R Z5837 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u107 Z1815 107),Z7502,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2605 113)⟩,⟨⟨(R u23 Z308 23),(R (R Z4645 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨Z1144,Z6819,Z1144,Z1144⟩,Z2017,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨(R u90 Z495 90),Z5021,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1353 90),(R Z7063 u16 16),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u43 Z2213 43),Z3433⟩,⟨⟨(R Z747 u16 16),(R (R Z5381 u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1572,(R Z7330 u16 16),Z1572,Z1572⟩,(R u45 Z2337 45),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3760,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z821,Z5654,Z821,Z821⟩,⟨Z1625,(R Z7374 u16 16),Z1625,Z1625⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z190,(R (R (R Z4185 u63 63) u78 78) u127 127),Z190,Z190⟩,⟨Z1029,(R Z6253 u16 16),Z1029,Z1029⟩,⟨Z1873,Z7623,Z1873,Z1873⟩,Z2734⟩,⟨⟨Z366,(R (R Z4750 u63 63) u127 127),Z366,Z366⟩,⟨(R u23 Z1171 23),Z6888,(R u23 Z1171 23),(R u23 Z1171 23)⟩,(R Z2072 u56 56),(R u109 Z3141 109)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1410,Z7153,Z1410,Z1410⟩,(R u43 Z2243 43),Z3495⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z907 u26 26),(R (R Z5716 u63 63) u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u128 (R u94 Z1666 94) 128),Z7408,(R u128 (R u94 Z1666 94) 128),(R u128 (R u94 Z1666 94) 128)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z239 65),Z4293,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1089 u87 87),Z6742,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u109 Z1925 109),Z7749,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z391,(R (R Z4858 u63 63) u127 127),Z391,Z391⟩,⟨(R Z1248 u87 87),(R Z6928 u16 16),(R Z1248 u87 87),(R Z1248 u87 87)⟩,Z2088,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨Z606,Z5197,Z606,Z606⟩,⟨(R u90 Z1442 90),(R Z7293 u16 16),(R u90 Z1442 90),(R u90 Z1442 90)⟩,(R Z2294 u124 124),Z3595⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R (R Z5778 u63 63) u127 127),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1772,Z7462,Z1772,Z1772⟩,(R u113 Z2553 113)⟩,⟨⟨Z277,Z4560,Z277,Z277⟩,⟨(R Z1116 u30 30),Z6783,(R Z1116 u30 30),(R Z1116 u30 30)⟩,Z1976,Z2946⟩,⟨⟨Z455,Z4921,Z455,Z455⟩,⟨(R u94 (R u90 Z1338 90) 94),Z6997,(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,Z2155,Z3378⟩,⟨⟨(R u109 Z660 109),(R (R Z5312 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u94 Z1497 94),(R Z7314 u16 16),(R u94 Z1497 94),(R u94 Z1497 94)⟩,(R u109 Z2317 109),Z3649⟩⟩,⟨⟨⟨Z164,Z4077,Z164,Z164⟩,⟨Z1007,(R (R Z5856 u63 63) u127 127),Z1007,Z1007⟩,⟨(R u107 Z1830 107),Z7547,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2628⟩,⟨⟨Z328,(R (R Z4672 u63 63) u127 127),Z328,Z328⟩,⟨(R u23 Z1152 23),Z6834,(R u23 Z1152 23),(R u23 Z1152 23)⟩,Z2035,(R u107 Z3045 107)⟩,⟨⟨(R u90 Z505 90),Z5030,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1362,Z7068,Z1362,Z1362⟩,(R u43 Z2222 43),Z3439⟩,⟨⟨Z752,(R (R Z5396 u63 63) u127 127),Z752,Z752⟩,⟨(R u23 Z1577 23),(R Z7336 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,(R u109 Z2357 109),Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3765,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z829 u78 78),(R (R Z5671 u63 63) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z7381 u16 16),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,Z2483⟩,⟨⟨(R u1 Z200 1),Z4191,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1033,Z6318,Z1033,Z1033⟩,⟨Z1882,Z7630,Z1882,Z1882⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z4783 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u23 Z1204 23),Z6898,(R u23 Z1204 23),(R u23 Z1204 23)⟩,Z2076,Z3158⟩,⟨⟨Z567,(R Z5149 u78 78),Z567,Z567⟩,⟨Z1418,Z7163,Z1418,Z1418⟩,(R u43 Z2247 43),Z3531⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3849,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z924 90),(R (R Z5731 u63 63) u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7417,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2525 49)⟩,⟨⟨Z258,Z4340,Z258,Z258⟩,⟨(R Z1094 u87 87),(R Z6764 u16 16),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1949,Z7760,Z1949,Z1949⟩,(R u128 (R u120 Z2875 120) 128)⟩,⟨⟨Z396,(R (R Z4867 u63 63) u127 127),Z396,Z396⟩,⟨Z1270,Z6934,Z1270,Z1270⟩,(R u120 Z2092 120),Z3323⟩,⟨⟨Z615,Z5203,Z615,Z615⟩,⟨(R u90 Z1453 90),(R Z7297 u16 16),(R u90 Z1453 90),(R u90 Z1453 90)⟩,(R u45 Z2304 45),Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3879,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z5797,Z992,Z992⟩,⟨Z1778,Z7469,Z1778,Z1778⟩,(R u113 Z2557 113)⟩,⟨⟨Z289,Z4584,Z289,Z289⟩,⟨Z1124,Z6793,Z1124,Z1124⟩,Z1990,(R u60 Z2960 60)⟩,⟨⟨Z466,Z4947,Z466,Z466⟩,⟨(R u94 (R u90 Z1344 90) 94),(R Z7053 u16 16),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,Z2178,Z3395⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5362 u63 63) u127 127),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1518,(R Z7321 u16 16),Z1518,Z1518⟩,(R u109 Z2328 109),Z3660⟩⟩,⟨⟨⟨Z175,Z4100,Z175,Z175⟩,⟨Z1017,Z6006,Z1017,Z1017⟩,⟨Z1841,Z7568,Z1841,Z1841⟩,(R Z2651 u56 56)⟩,⟨⟨Z335,(R (R Z4690 u63 63) u127 127),Z335,Z335⟩,⟨(R u23 Z1156 23),Z6858,(R u23 Z1156 23),(R u23 Z1156 23)⟩,Z2047,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u43 Z519 43),(R (R Z5046 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1385,Z7077,Z1385,Z1385⟩,(R u107 Z2226 107),Z3455⟩,⟨⟨Z772,(R (R Z5411 u63 63) u127 127),Z772,Z772⟩,⟨Z1584,(R Z7341 u16 16),Z1584,Z1584⟩,(R u109 Z2363 109),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3794,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5687,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u94 Z1653 94),(R Z7390 u16 16),(R u94 Z1653 94),(R u94 Z1653 94)⟩,(R u113 Z2506 113)⟩,⟨⟨(R u65 Z221 65),Z4236,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1039,Z6674,Z1039,Z1039⟩,⟨Z1886,Z7650,Z1886,Z1886⟩,(R u120 Z2772 120)⟩,⟨⟨Z381,(R (R Z4798 u63 63) u127 127),Z381,Z381⟩,⟨Z1215,(R Z6919 u16 16),Z1215,Z1215⟩,Z2080,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z586 u16 16),(R Z5160 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u60 Z1422 60),(R Z7175 u16 16),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u43 Z2251 43),Z3560⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3860,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z954 23),Z5753,(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1742,Z7424,Z1742,Z1742⟩,(R u49 Z2529 49)⟩,⟨⟨Z264,(R (R Z4367 u63 63) u127 127),Z264,Z264⟩,⟨Z1099,(R Z6769 u16 16),Z1099,Z1099⟩,⟨Z1959,Z7824,Z1959,Z1959⟩,(R u128 (R u120 Z2881 120) 128)⟩,⟨⟨Z403,(R (R Z4893 u63 63) u127 127),Z403,Z403⟩,⟨(R Z1279 u26 26),Z6959,(R Z1279 u26 26),(R Z1279 u26 26)⟩,Z2097,Z3327⟩,⟨⟨(R u45 Z622 45),(R (R Z5267 u63 63) u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1487 u30 30),(R Z7302 u16 16),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 Z2309 45),Z3619⟩⟩,⟨⟨⟨Z141,Z3984,Z141,Z141⟩,⟨Z997,(R (R Z5816 u63 63) u127 127),Z997,Z997⟩,⟨Z1782,Z7480,Z1782,Z1782⟩,(R u49 Z2576 49)⟩,⟨⟨(R Z297 u78 78),Z4592,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1133,Z6803,Z1133,Z1133⟩,Z1994,(R u90 Z2992 90)⟩,⟨⟨Z477,Z5004,Z477,Z477⟩,⟨(R u90 Z1348 90),(R Z7058 u16 16),(R u90 Z1348 90),(R u90 Z1348 90)⟩,Z2204,Z3412⟩,⟨⟨(R Z696 u30 30),Z5375,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u94 (R u90 Z1556 90) 94),(R Z7326 u16 16),(R u94 (R u90 Z1556 90) 94),(R u94 (R u90 Z1556 90) 94)⟩,(R u45 Z2333 45),Z3680⟩⟩,⟨⟨⟨Z180,(R (R Z4119 u63 63) u127 127),Z180,Z180⟩,⟨Z1021,(R Z6106 u16 16),Z1021,Z1021⟩,⟨Z1853,Z7576,Z1853,Z1853⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z350 u87 87),(R (R Z4705 u63 63) u127 127),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1160 23),Z6870,(R u23 Z1160 23),(R u23 Z1160 23)⟩,Z2053,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1395,Z7101,Z1395,Z1395⟩,(R u107 Z2232 107),Z3462⟩,⟨⟨Z776,(R (R Z5463 u63 63) u127 127),Z776,Z776⟩,⟨Z1601,(R Z7355 u16 16),Z1601,Z1601⟩,(R u45 (R u43 Z2395 43) 45),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z812,(R (R Z5498 u63 63) u127 127),Z812,Z812⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z7370 u16 16),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R Z2457 u16 16)⟩,⟨⟨Z187,(R Z4160 u78 78),Z187,Z187⟩,⟨Z1026,(R Z6244 u16 16),Z1026,Z1026⟩,⟨Z1862,Z7613,Z1862,Z1862⟩,(R u113 Z2720 113)⟩,⟨⟨Z356,(R (R Z4730 u63 63) u127 127),Z356,Z356⟩,⟨(R u23 Z1165 23),Z6876,(R u23 Z1165 23),(R u23 Z1165 23)⟩,Z2062,(R u45 Z3115 45)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1407,Z7110,Z1407,Z1407⟩,(R u107 Z2240 107),Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z883,(R (R Z5707 u63 63) u127 127),Z883,Z883⟩,⟨(R u94 Z1663 94),Z7401,(R u94 Z1663 94),(R u94 Z1663 94)⟩,(R u113 Z2513 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z4252 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u23 Z1045 23),(R Z6732 u16 16),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨(R u45 Z1892 45),Z7691,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R (R Z2808 u56 56) u63 63)⟩,⟨⟨Z387,Z4841,Z387,Z387⟩,⟨Z1244,(R Z6925 u16 16),Z1244,Z1244⟩,(R u120 Z2085 120),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨Z593,(R (R (R Z5186 u63 63) u78 78) u127 127),Z593,Z593⟩,⟨(R u60 Z1433 60),(R Z7184 u16 16),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u107 Z2273 107),Z3589⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3866,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z984 u87 87),Z5768,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1768,Z7448,Z1768,Z1768⟩,(R u113 Z2550 113)⟩,⟨⟨Z272,(R (R Z4550 u63 63) u127 127),Z272,Z272⟩,⟨Z1108,(R Z6776 u16 16),Z1108,Z1108⟩,Z1967,(R u120 Z2889 120)⟩,⟨⟨Z429,(R Z4915 u78 78),Z429,Z429⟩,⟨Z1292,Z6968,Z1292,Z1292⟩,(R u109 (R u107 Z2139 107) 109),Z3357⟩,⟨⟨(R u45 Z634 45),(R (R Z5297 u63 63) u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u94 Z1493 94),(R Z7308 u16 16),(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u109 Z2314 109),Z3637⟩⟩,⟨⟨⟨Z161,Z4044,Z161,Z161⟩,⟨Z1003,(R (R Z5842 u63 63) u127 127),Z1003,Z1003⟩,⟨(R u107 Z1818 107),Z7507,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z309,(R (R Z4646 u63 63) u127 127),Z309,Z309⟩,⟨(R u23 Z1149 23),Z6821,(R u23 Z1149 23),(R u23 Z1149 23)⟩,Z2018,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u90 Z499 90),Z5023,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1357 90),(R Z7064 u16 16),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u43 Z2214 43),Z3434⟩,⟨⟨(R Z748 u16 16),Z5382,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1573,(R Z7332 u16 16),Z1573,Z1573⟩,(R u45 Z2338 45),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z824 u78 78),Z5657,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1630,(R Z7377 u16 16),Z1630,Z1630⟩,(R u128 Z2477 128)⟩,⟨⟨Z192,(R (R (R Z4186 u63 63) u78 78) u127 127),Z192,Z192⟩,⟨Z1030,(R Z6265 u16 16),Z1030,Z1030⟩,⟨Z1876,Z7624,Z1876,Z1876⟩,Z2752⟩,⟨⟨Z372,(R Z4757 u78 78),Z372,Z372⟩,⟨Z1201,Z6895,Z1201,Z1201⟩,(R Z2073 u56 56),(R u109 Z3150 109)⟩,⟨⟨(R u107 Z557 107),(R Z5139 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1411,Z7158,Z1411,Z1411⟩,(R u43 Z2244 43),Z3496⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z908 u26 26),Z5719,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u128 (R u94 Z1667 94) 128),Z7411,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,Z2522⟩,⟨⟨Z247,Z4295,Z247,Z247⟩,⟨(R Z1090 u87 87),Z6743,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u109 Z1930 109),Z7754,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z392,Z4860,Z392,Z392⟩,⟨Z1254,(R Z6929 u16 16),Z1254,Z1254⟩,(R u120 Z2089 120),Z3317⟩,⟨⟨Z612,Z5198,Z612,Z612⟩,⟨Z1445,(R Z7294 u16 16),Z1445,Z1445⟩,(R u45 Z2299 45),Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3875,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z989,(R (R Z5782 u63 63) u127 127),Z989,Z989⟩,⟨Z1774,Z7463,Z1774,Z1774⟩,(R u113 Z2554 113)⟩,⟨⟨Z283,Z4568,Z283,Z283⟩,⟨(R Z1119 u30 30),Z6785,(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z1982,(R u60 Z2947 60)⟩,⟨⟨Z459,Z4927,Z459,Z459⟩,⟨(R u94 (R u90 Z1339 90) 94),Z7024,(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,Z2175,Z3380⟩,⟨⟨(R u109 Z663 109),(R (R Z5326 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u94 Z1500 94),(R Z7315 u16 16),(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u109 Z2322 109),Z3653⟩⟩,⟨⟨⟨Z165,Z4079,Z165,Z165⟩,⟨Z1008,(R (R Z5862 u63 63) u127 127),Z1008,Z1008⟩,⟨Z1833,Z7552,Z1833,Z1833⟩,(R u60 Z2636 60)⟩,⟨⟨Z330,Z4676,Z330,Z330⟩,⟨(R u23 Z1153 23),Z6842,(R u23 Z1153 23),(R u23 Z1153 23)⟩,Z2043,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨(R Z507 u78 78),(R (R Z5035 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1365,Z7072,Z1365,Z1365⟩,(R u43 Z2223 43),Z3451⟩,⟨⟨Z755,(R (R Z5402 u63 63) u127 127),Z755,Z755⟩,⟨Z1578,(R Z7337 u16 16),Z1578,Z1578⟩,(R u109 Z2358 109),Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3771,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5679 u63 63) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z7383 u16 16),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2496 49)⟩,⟨⟨(R u1 Z206 1),Z4220,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1034,Z6330,Z1034,Z1034⟩,⟨Z1883,Z7644,Z1883,Z1883⟩,(R Z2760 u56 56)⟩,⟨⟨(R Z378 u16 16),Z4789,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u23 Z1206 23),(R Z6901 u16 16),(R u23 Z1206 23),(R u23 Z1206 23)⟩,Z2077,Z3163⟩,⟨⟨Z568,(R Z5151 u78 78),Z568,Z568⟩,⟨Z1419,Z7164,Z1419,Z1419⟩,(R u60 (R u43 Z2248 43) 60),Z3536⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3854,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z932,(R (R Z5742 u63 63) u127 127),Z932,Z932⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7418,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2526 49)⟩,⟨⟨Z261,Z4348,Z261,Z261⟩,⟨Z1095,(R Z6765 u16 16),Z1095,Z1095⟩,⟨Z1953,Z7766,Z1953,Z1953⟩,(R u120 Z2876 120)⟩,⟨⟨Z400,(R (R Z4875 u63 63) u127 127),Z400,Z400⟩,⟨(R Z1275 u26 26),Z6936,(R Z1275 u26 26),(R Z1275 u26 26)⟩,Z2093,Z3324⟩,⟨⟨Z616,(R (R Z5207 u63 63) u127 127),Z616,Z616⟩,⟨Z1456,(R Z7299 u16 16),Z1456,Z1456⟩,(R u45 Z2305 45),Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3881,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z993,Z5802,Z993,Z993⟩,⟨Z1779,Z7474,Z1779,Z1779⟩,(R u113 Z2558 113)⟩,⟨⟨(R Z294 u78 78),(R (R Z4585 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1126 94),Z6800,(R u94 Z1126 94),(R u94 Z1126 94)⟩,Z1991,(R Z2971 u26 26)⟩,⟨⟨Z470,(R (R Z4951 u63 63) u127 127),Z470,Z470⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z7054 u16 16),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,Z2201,Z3397⟩,⟨⟨(R Z693 u16 16),Z5364,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u94 (R u90 Z1546 90) 94),(R Z7322 u16 16),(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,(R u45 Z2330 45),Z3672⟩⟩,⟨⟨⟨Z176,Z4116,Z176,Z176⟩,⟨Z1018,Z6008,Z1018,Z1018⟩,⟨Z1847,Z7570,Z1847,Z1847⟩,(R u120 Z2667 120)⟩,⟨⟨(R Z347 u87 87),(R (R Z4691 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1157 23),Z6863,(R u23 Z1157 23),(R u23 Z1157 23)⟩,Z2049,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u43 Z521 43),(R (R Z5050 u63 63) u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1388,Z7078,Z1388,Z1388⟩,(R u107 Z2228 107),Z3456⟩,⟨⟨Z773,(R (R Z5417 u63 63) u127 127),Z773,Z773⟩,⟨(R u23 Z1586 23),(R Z7343 u16 16),(R u23 Z1586 23),(R u23 Z1586 23)⟩,(R Z2381 u78 78),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3799,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5692 u63 63) u127 127),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u128 (R u94 Z1655 94) 128),(R Z7392 u16 16),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,(R u113 Z2507 113)⟩,⟨⟨(R u65 Z225 65),Z4248,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1040,(R Z6715 u16 16),Z1040,Z1040⟩,⟨Z1887,Z7661,Z1887,Z1887⟩,(R u120 Z2774 120)⟩,⟨⟨Z382,Z4801,Z382,Z382⟩,⟨Z1218,(R Z6920 u16 16),Z1218,Z1218⟩,(R u120 Z2081 120),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z587 u16 16),(R (R (R Z5164 u63 63) u78 78) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u60 Z1423 60),(R Z7176 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u60 (R u43 Z2252 43) 60),Z3561⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3861,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z960,Z5755,Z960,Z960⟩,⟨Z1746,Z7426,Z1746,Z1746⟩,(R u49 Z2530 49)⟩,⟨⟨Z267,(R (R Z4368 u63 63) u127 127),Z267,Z267⟩,⟨Z1101,(R Z6771 u16 16),Z1101,Z1101⟩,⟨Z1961,Z7834,Z1961,Z1961⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z404,(R (R Z4897 u63 63) u127 127),Z404,Z404⟩,⟨(R u90 Z1281 90),Z6961,(R u90 Z1281 90),(R u90 Z1281 90)⟩,(R u45 (R u43 Z2103 43) 45),Z3328⟩,⟨⟨(R u45 Z627 45),Z5270,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1488 u30 30),(R Z7303 u16 16),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u45 Z2310 45),Z3620⟩⟩,⟨⟨⟨Z150,Z4012,Z150,Z150⟩,⟨Z998,(R (R Z5822 u63 63) u127 127),Z998,Z998⟩,⟨Z1784,Z7483,Z1784,Z1784⟩,(R u49 Z2578 49)⟩,⟨⟨(R Z298 u78 78),(R (R Z4620 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u94 Z1135 94),Z6808,(R u94 Z1135 94),(R u94 Z1135 94)⟩,Z1995,(R Z2993 u124 124)⟩,⟨⟨(R Z480 u26 26),(R (R Z5011 u63 63) u127 127),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R Z7060 u16 16),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,Z2205,Z3417⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z5376,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u94 (R u90 Z1558 90) 94),(R Z7327 u16 16),(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,(R u45 Z2334 45),Z3682⟩⟩,⟨⟨⟨Z181,(R (R Z4120 u63 63) u127 127),Z181,Z181⟩,⟨Z1022,Z6110,Z1022,Z1022⟩,⟨Z1856,Z7592,Z1856,Z1856⟩,(R u49 Z2687 49)⟩,⟨⟨(R Z351 u87 87),(R (R Z4706 u63 63) u127 127),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1161 23),Z6871,(R u23 Z1161 23),(R u23 Z1161 23)⟩,Z2054,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u43 Z531 43),(R Z5077 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,Z7102,Z1397,Z1397⟩,(R u107 Z2233 107),Z3463⟩,⟨⟨Z808,(R (R Z5472 u63 63) u127 127),Z808,Z808⟩,⟨Z1604,(R Z7356 u16 16),Z1604,Z1604⟩,(R u109 (R u107 Z2409 107) 109),Z3733⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22727 ok22727)
