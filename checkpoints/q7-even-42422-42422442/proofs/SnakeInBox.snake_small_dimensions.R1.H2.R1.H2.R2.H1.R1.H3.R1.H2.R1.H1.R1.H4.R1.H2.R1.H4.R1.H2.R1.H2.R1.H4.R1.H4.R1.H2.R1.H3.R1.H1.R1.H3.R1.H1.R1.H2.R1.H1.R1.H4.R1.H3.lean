import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34505 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 91267250126886) (lf 57349)) (node (lf 105014166282395) (lf 1008889885857382424) (lf 105014166282395) (lf 105014166282395)) (node (lf 99135754527527676485877768) (lf 105565196386356) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 738665108900970504) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110510650499205) (lf 837761900606865448) (lf 97864320385074) (lf 110510650499205)) (node (lf 57728186064937) (lf 9371900836136794882072) (lf 57728186064937) (lf 57728186064937)) (node (lf 53331750412361) (lf 131955086458956) (lf 53331750412361) (lf 53331750412361)) (node (lf 13724918087123332661300) (lf 747674507178983436) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 9346855575561) (lf 1144021520621748288) (lf 9346855575561) (lf 9346855575561)) (node (lf 1089973376486105250) (lf 1144019866924613660) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 679959) (lf 9371954901322555981888) (lf 679959) (lf 679959)) (node (lf 3178773) (lf 765693303735009300) (lf 3178773) (lf 3178773))) (node (node (lf 2080579607) (lf 7084306408210998558736) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 8855301933377975222302) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 14161281140) (lf 1843297) (lf 1843297)) (node (lf 3359055) (lf 936849888300892216) (lf 3359055) (lf 3359055)))) (node (node (node (lf 7158066364012550996100) (lf 1144021517400522768) (lf 828755797172748330) (lf 7158066364012550996100)) (node (lf 1008911880453079192) (lf 8264898033328603856920) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 5302231115) (lf 7600923348458071916596) (lf 5302231115) (lf 5302231115)) (node (lf 130857655943338) (lf 828737101985349640) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 10403045515) (lf 1080962874132037667) (lf 107759925035076) (lf 10403045515)) (node (lf 1044936279962452104) (lf 1080950779503951900) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 101553310987325458780586000) (lf 139654083887216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523833451) (lf 76973598965772) (lf 8523833451) (lf 8523833451))) (node (node (lf 79724190736521) (lf 1080980471888609364) (lf 79724190736521) (lf 79724190736521)) (node (lf 101716973740181) (lf 113257751363612) (lf 101716973740181) (lf 101716973740181)) (node (lf 2023623) (lf 9371954907919625748556) (lf 2023623) (lf 2023623)) (node (lf 3522845) (lf 801722105317441556) (lf 3522845) (lf 3522845))) (node (node (lf 84628054252196339615170568) (lf 109960827043856) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 175926223028280) (lf 1144001175227400222) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 116009885630506) (lf 1876163) (lf 1876163)) (node (lf 3391835) (lf 130852622024812) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 98966985670684) (lf 97864319909936) (lf 11074183301)) (node (lf 125906229436549) (lf 113259898847256) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947084) (lf 8855446060660679245876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9372026984762366017742) (lf 936823497069035528) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 112709673787531) (lf 15033172003) (lf 112709673787531) (lf 112709673787531)) (node (lf 11476983951) (lf 918833285130780700) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 927843785873408058) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114734785) (lf 87970460073998) (lf 17114734785) (lf 17114734785))) (node (node (lf 3422724115) (lf 7084234350616960499728) (lf 3422724115) (lf 3422724115)) (node (lf 66524279021593) (lf 98966650126366) (lf 66524279021593) (lf 66524279021593)) (node (lf 14564368537) (lf 950373879711924232) (lf 14564368537) (lf 14564368537)) (node (lf 3227955) (lf 855774099891798052) (lf 3227955) (lf 3227955))) (node (node (lf 6789122479188201341064) (lf 7600923328666862616592) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97926681115941660810297348) (lf 131952670539816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 122607492825138) (lf 7315693637) (lf 7315693637)) (node (lf 3178857) (lf 882795691481890852) (lf 3178857) (lf 3178857)))) (node (node (node (lf 22541666230281) (lf 131948912074780) (lf 1071971067906097200) (lf 22541666230281)) (node (lf 31338833174565) (lf 7527136356769936703512) (lf 31338833174565) (lf 31338833174565)) (node (lf 100948774286038799349235726) (lf 112163071557696) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312604388730732592) (lf 801728703997820940) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 113809185431691) (lf 900827140340645946) (lf 113809185431691) (lf 113809185431691)) (node (lf 7583834161) (lf 864793387331960860) (lf 7583834161) (lf 7583834161)) (node (lf 1744981) (lf 7822338327135587500096) (lf 1744981) (lf 1744981)) (node (lf 3350935) (lf 801728704534691860) (lf 3350935) (lf 3350935))) (node (node (lf 46732801187861) (lf 1008885487810871312) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957909034) (lf 123155906297886) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1663131) (lf 950349691261059092) (lf 1663131) (lf 1663131)) (node (lf 3178821) (lf 93469226663978) (lf 3178821) (lf 3178821))) (node (node (lf 12550627467) (lf 927820696129224720) (lf 12550627467) (lf 12550627467)) (node (lf 6912811079) (lf 9371810772940340330536) (lf 6912811079) (lf 6912811079)) (node (lf 15503777959) (lf 7674485120582419595272) (lf 15503777959) (lf 15503777959)) (node (lf 3228021) (lf 828752499174735908) (lf 3228021) (lf 3228021))))) (node (node (node (node (lf 1106053) (lf 3506559) (lf 828753598149492774) (lf 1106053)) (node (lf 8191210140627843104910) (lf 86871619387416) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147913) (lf 116560312827956) (lf 128106595147913) (lf 128106595147913)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 92919001391241) (lf 954855490918711336) (lf 8560226100085774745656) (lf 92919001391241)) (node (lf 92919941079177) (lf 9372026936926361485336) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750412305) (lf 123159127523406) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800679) (lf 6789167508031340363788) (lf 8523800679) (lf 8523800679))) (node (node (lf 44531361898505) (lf 1008916280780783688) (lf 44531361898505) (lf 44531361898505)) (node (lf 1482805) (lf 1008916274136809500) (lf 1482805) (lf 1482805)) (node (lf 974871) (lf 7600977402648716738632) (lf 974871) (lf 974871)) (node (lf 3326229) (lf 765693308298412052) (lf 3326229) (lf 3326229))) (node (node (lf 10268893331) (lf 98965710602256) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705567) (lf 7600959365160463040542) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 116009482977316) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490127) (lf 1044939577892864062) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483101701) (lf 13087473688) (lf 7674728333653995716650) (lf 2483101701)) (node (lf 319523) (lf 7084360455804573614104) (lf 319523) (lf 319523)) (node (lf 15772262603) (lf 864790092555223092) (lf 15772262603) (lf 15772262603)) (node (lf 1957999) (lf 74774575710216) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 13087752250) (lf 1071984262045859944) (lf 13624500363)) (node (lf 1053944578863022218) (lf 864783491727163420) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595533) (lf 7600923351756606799930) (lf 132505178595533) (lf 132505178595533)) (node (lf 14093884496544902529118) (lf 7231952416195958210572) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 114908697059465) (lf 1144037461594194016) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416622741) (lf 116556286296092) (lf 12416622741) (lf 12416622741)) (node (lf 6510288981) (lf 1080977168320561230) (lf 6510288981) (lf 6510288981)) (node (lf 3473695) (lf 7674701299961603538964) (lf 3473695) (lf 3473695))) (node (node (lf 84122774184073) (lf 123154966773776) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575609) (lf 7527082322370501181480) (lf 12953575609) (lf 12953575609)) (node (lf 1892547) (lf 950373881993625642) (lf 1892547) (lf 1892547)) (node (lf 3375457) (lf 8560036937906308562980) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1006706695) (lf 102265520603164) (lf 1044936275599491120) (lf 1006706695)) (node (lf 8412526037914533249156) (lf 10201530392) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713566560397) (lf 9372026952319524274228) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946225) (lf 720657313635139596) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 918813498284261508) (lf 16107044899) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040583335) (lf 98964099989532) (lf 16040583335) (lf 16040583335)) (node (lf 132506252353681) (lf 9371954898024021098554) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175079617) (lf 1071944681774759950) (lf 16175079617) (lf 16175079617))) (node (node (lf 12013723795) (lf 8855121781696298680336) (lf 12013723795) (lf 12013723795)) (node (lf 106115288703129) (lf 7527082316872943042590) (lf 106115288703129) (lf 106115288703129)) (node (lf 761931) (lf 1004392886252634124) (lf 761931) (lf 761931)) (node (lf 3178809) (lf 90170691780644) (lf 3178809) (lf 3178809))) (node (node (lf 7969822190145161576584) (lf 864770301345923088) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 112713432342661) (lf 7379535391378320605224) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 116010825711672) (lf 15638241477) (lf 15638241477)) (node (lf 3178861) (lf 90167738499108) (lf 3178861) (lf 3178861)))) (node (node (node (lf 79790579942186610048679940) (lf 139651063988252) (lf 127551134302256) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 864774699392434200) (lf 26940786663433) (lf 26940786663433)) (node (lf 113813078204559) (lf 131954281152576) (lf 113813078204559) (lf 113813078204559)) (node (lf 7852679219) (lf 1044923083876270092) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671497359) (lf 102262634922019) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446929) (lf 954865381221548060) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632852) (lf 9371864829330008408128) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3211529) (lf 87970863218708) (lf 3211529) (lf 3211529))) (node (node (lf 117110136283283) (lf 6198817656675055681552) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819325107) (lf 7084387480700872769566) (lf 12819325107) (lf 12819325107)) (node (lf 6510321693) (lf 116009483894820) (lf 6510321693) (lf 6510321693)) (node (lf 3293509) (lf 104464342564912) (lf 3293509) (lf 3293509))) (node (node (lf 10478164980977407000588) (lf 9372026932528314974224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 9371846801737359360040) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129453998121) (lf 7674512142180183867400) (lf 62129453998121) (lf 62129453998121)) (node (lf 3252619) (lf 882795694166409252) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1597573) (lf 878294295977984016) (lf 855777391849898026) (lf 1597573)) (node (lf 106113677910169) (lf 8855148807692109463576) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107668971721) (lf 139650057355316) (lf 128107668971721) (lf 128107668971721)) (node (lf 1925227) (lf 7231871349203642138632) (lf 1925227) (lf 1925227))) (node (node (lf 7379382255801213173892) (lf 1144021519011135528) (lf 1044936276405190712) (lf 7379382255801213173892)) (node (lf 101716168319113) (lf 10603446300) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535388905489) (lf 123159530176596) (lf 44535388905489) (lf 44535388905489)) (node (lf 66528440393833) (lf 765688909715030028) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 44533509398541) (lf 1144024269602144328) (lf 44533509398541) (lf 44533509398541)) (node (lf 29140480991253) (lf 927853678659469340) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777863) (lf 9371873840927309676616) (lf 1777863) (lf 1777863)) (node (lf 3473689) (lf 1044916484390125588) (lf 3473689) (lf 3473689))) (node (node (lf 10671546503) (lf 7527082309176361648144) (lf 10671546503) (lf 10671546503)) (node (lf 17114325179) (lf 918821193455861790) (lf 17114325179) (lf 17114325179)) (node (lf 15101206689) (lf 950360687451242532) (lf 15101206689) (lf 15101206689)) (node (lf 3375445) (lf 1044942876427747396) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 900827138058944536) (lf 1044928579823796266) (lf 4630683653)) (node (lf 1368227) (lf 8264952076524132401176) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 900818889574252596) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503521126143666995278) (lf 8560117987306438590472) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1946263563) (lf 13422362691) (lf 1946263563) (lf 1946263563)) (node (lf 2885984269) (lf 1008898681950502940) (lf 2885984269) (lf 2885984269)) (node (lf 114912858284177) (lf 864793391090106426) (lf 114912858284177) (lf 114912858284177)) (node (lf 115457101795695841518534718) (lf 855760902262603788) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 114909770817673) (lf 1144046257687216240) (lf 114909770817673) (lf 114909770817673)) (node (lf 35737953542185) (lf 131949449314332) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 9371954912317672259668) (lf 6510288969) (lf 6510288969)) (node (lf 3162407) (lf 8560226080294565445652) (lf 3162407) (lf 3162407))) (node (node (lf 88520954912905) (lf 7084387473004291375120) (lf 88520954912905) (lf 88520954912905)) (node (lf 565315) (lf 9371756729744811786280) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 116010422517808) (lf 1925283) (lf 1925283)) (node (lf 3490145) (lf 7010528450110397169700) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208302727) (lf 109962102112284) (lf 936853181466918960) (lf 11208302727)) (node (lf 1324114368224616482) (lf 7527109335172172431384) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114362968260748) (lf 112162668904506) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129722695761) (lf 6567707499954620760076) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1171471) (lf 983075) (lf 1171471) (lf 1171471)) (node (lf 130854635782310) (lf 13422362652) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855446076609906966672) (lf 7527172407557188288576) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3195139) (lf 801718806245687310) (lf 3195139) (lf 3195139))) (node (node (lf 15944596496403) (lf 756683904920027152) (lf 15944596496403) (lf 15944596496403)) (node (lf 105565532881064) (lf 810734802398773278) (lf 105565532881064) (lf 105565532881064)) (node (lf 1007699) (lf 1004403881369075724) (lf 1007699) (lf 1007699)) (node (lf 3350935) (lf 828753601639153702) (lf 3350935) (lf 3350935))) (node (node (lf 1946378259) (lf 8855337954478412857360) (lf 1946378259) (lf 1946378259)) (node (lf 117111747289221) (lf 8264979106917989695528) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274535) (lf 14160920684) (lf 7047274535) (lf 7047274535)) (node (lf 3375473) (lf 7674647265562168016932) (lf 3375473) (lf 3375473)))) (node (node (node (lf 79791760605869320014209028) (lf 837756396002107422) (lf 828760195219259442) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 8855337958876459368472) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125297806) (lf 113263120072776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528306159669) (lf 738667307924226060) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 113810124955787) (lf 918839888039215168) (lf 113810124955787) (lf 113810124955787)) (node (lf 11289920815357093109794) (lf 1144016568389681180) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 972894631594852500) (lf 927847084408291392) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3211535) (lf 6567779561946705330196) (lf 3211535) (lf 3211535))) (node (node (lf 117110136283269) (lf 7084261372214724771856) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550824091) (lf 8855274911780210950174) (lf 12550824091) (lf 12550824091)) (node (lf 794719) (lf 116010423418930) (lf 794719) (lf 794719)) (node (lf 3424585) (lf 10738303024) (lf 3424585) (lf 3424585))) (node (node (lf 1279072873654419468) (lf 810731499300290584) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729259986953) (lf 8855364989270316662824) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807751456828358694338600) (lf 765699906710355976) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3449251) (lf 90167738990628) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 878307490117713936) (lf 93466273382442) (lf 1204363)) (node (lf 123708011454623) (lf 92369177608216) (lf 123708011454623) (lf 123708011454623)) (node (lf 8560262138234951729288) (lf 8855274923874838855732) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7181262891) (lf 765686706665242632) (lf 7181262891) (lf 7181262891))) (node (node (lf 9597722763) (lf 13087703092) (lf 1044939574403203134) (lf 9597722763)) (node (lf 828755251310133384) (lf 918821190502694940) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 62128917192777) (lf 131956428636256) (lf 62128917192777) (lf 62128917192777)) (node (lf 13872496543863466033208) (lf 882782497342357516) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 82209907429028706310520840) (lf 1008919579315667022) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 64325255864357) (lf 112158239719452) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 9372026963314640552008) (lf 1728663) (lf 1728663)) (node (lf 3391773) (lf 6789203541226405904404) (lf 3391773) (lf 3391773))) (node (node (lf 31337759285257) (lf 810727105817378832) (lf 31337759285257) (lf 31337759285257)) (node (lf 1581121) (lf 8855446048566051340318) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 122606553235492) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3539285) (lf 1071971071261786192) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 1144003925751349272) (lf 882803388063301680) (lf 13221568645)) (node (lf 3557105701) (lf 102264782405656) (lf 3557105701) (lf 3557105701)) (node (lf 59928551661581) (lf 918833288083767348) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718443) (lf 7674728314962298044424) (lf 17114718443) (lf 17114718443))) (node (node (lf 42333143965709) (lf 14227767331) (lf 42333143965709) (lf 42333143965709)) (node (lf 7315267621) (lf 12080021532) (lf 7315267621) (lf 7315267621)) (node (lf 123709085556937) (lf 7600977394952135344186) (lf 123709085556937) (lf 123709085556937)) (node (lf 2089201) (lf 936825696092291084) (lf 2089201) (lf 2089201))) (node (node (lf 936836693155233932) (lf 5829855753602429288464) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 66524279119897) (lf 6862945487022662680606) (lf 66524279119897) (lf 66524279119897)) (node (lf 5973286937) (lf 1144037459111116896) (lf 5973286937) (lf 5973286937)) (node (lf 3178801) (lf 765702107344224292) (lf 3178801) (lf 3178801))) (node (node (lf 119309428007061) (lf 8855274904083629555728) (lf 119309428007061) (lf 119309428007061)) (node (lf 1663171) (lf 112161460944936) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 950360688390766642) (lf 7315726437) (lf 7315726437)) (node (lf 3195235) (lf 765702104391434276) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 116559171977244) (lf 107759387836464) (lf 1122313)) (node (lf 15503532199) (lf 8855274908481676066840) (lf 15503532199) (lf 15503532199)) (node (lf 61028331806735) (lf 131953878499386) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510992464) (lf 738678309214519308) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 9961376916589078724614) (lf 17046683683) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362477609) (lf 15033171996) (lf 4362477609) (lf 4362477609)) (node (lf 1745107) (lf 8855337980866691924032) (lf 1745107) (lf 1745107)) (node (lf 3260675) (lf 78073111085070) (lf 3260675) (lf 3260675))) (node (node (lf 46731190542357) (lf 864770297587531792) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 109961766567966) (lf 1531963) (lf 1531963)) (node (lf 1007643) (lf 950352989393338382) (lf 1007643) (lf 1007643)) (node (lf 3473729) (lf 828755800662409258) (lf 3473729) (lf 3473729))) (node (node (lf 10671579283) (lf 918813496874467344) (lf 10671579283) (lf 10671579283)) (node (lf 8412670170696942895236) (lf 7527136365566029725736) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257863) (lf 630578717843881992) (lf 15638257863) (lf 15638257863)) (node (lf 3482023) (lf 7674674287159932289060) (lf 3482023) (lf 3482023)))) (node (node (node (lf 110511187370119) (lf 1080971123556745246) (lf 882803390747803698) (lf 110511187370119)) (node (lf 31338833158153) (lf 8855364980474223640600) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535523156041) (lf 13422755912) (lf 44535523156041) (lf 44535523156041)) (node (lf 64328208916533) (lf 7674584201973245181964) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 13892706439) (lf 1008913531800387648) (lf 13892706439) (lf 13892706439)) (node (lf 102816485367955) (lf 954868679756480540) (lf 102816485367955) (lf 102816485367955)) (node (lf 729159) (lf 954868682172563520) (lf 729159) (lf 729159)) (node (lf 3408145) (lf 738671709997269012) (lf 3408145) (lf 3408145))) (node (node (lf 954862087049461892) (lf 711647914015047696) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581243) (lf 7527136360068471586846) (lf 1581243) (lf 1581243)) (node (lf 1843423) (lf 122608298491966) (lf 1843423) (lf 1843423)) (node (lf 3375437) (lf 855781796473192498) (lf 3375437) (lf 3375437))) (node (node (lf 10551960982613777399822) (lf 900803493189877784) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57729796874249) (lf 1008898683561574440) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789404841) (lf 936836692550746120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3187075) (lf 828753594659766310) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 155653) (lf 3408255) (lf 6789203551122010554406) (lf 155653)) (node (lf 105014032031887) (lf 1080947480969052184) (lf 105014032031887) (lf 105014032031887)) (node (lf 99135754527527676485861384) (lf 109963242962996) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789159081) (lf 6567779555349635563528) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 92919001325701) (lf 900812295390167080) (lf 855785091518414904) (lf 92919001325701)) (node (lf 57727649128457) (lf 8855446045267516456984) (lf 57727649128457) (lf 57727649128457)) (node (lf 62127843434569) (lf 13691191372) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 747674511205515276) (lf 2023543) (lf 2023543))) (node (node (lf 26939175854093) (lf 918844288233209928) (lf 26939175854093) (lf 26939175854093)) (node (lf 1089970077883973778) (lf 918844280247222300) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 778263) (lf 1080969471739166784) (lf 778263) (lf 778263)) (node (lf 3195157) (lf 6567806583544469602324) (lf 3195157) (lf 3195157))) (node (node (lf 1677910023) (lf 7379454313390888255504) (lf 1677910023) (lf 1677910023)) (node (lf 35738356244511) (lf 864777997927317534) (lf 35738356244511) (lf 35738356244511)) (node (lf 12986944728738600517712) (lf 14966587508) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3408207) (lf 1044936279357980728) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1089541) (lf 107212584484888) (lf 828755797709619242) (lf 1089541)) (node (lf 1008911880453079184) (lf 8855193843688383250456) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302214667) (lf 7822284277342989189172) (lf 5302214667) (lf 5302214667)) (node (lf 7315742797) (lf 936823494652854280) (lf 7315742797) (lf 7315742797))) (node (node (lf 11476787339) (lf 1080971125033140276) (lf 1044949470007853136) (lf 11476787339)) (node (lf 1400875) (lf 86869471903772) (lf 1400875) (lf 1400875)) (node (lf 101553901283135817486237712) (lf 17046683768) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523833403) (lf 6789203536828359393292) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520417992845) (lf 1144030866671910996) (lf 88520417992845) (lf 88520417992845)) (node (lf 12148170917) (lf 1144027563506122780) (lf 12148170917) (lf 12148170917)) (node (lf 1630359) (lf 1144026463994839116) (lf 1630359) (lf 1630359)) (node (lf 3359007) (lf 7674674278363839266836) (lf 3359007) (lf 3359007))) (node (node (lf 10330573028832560988168) (lf 112159850332176) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 175926223028272) (lf 98967321215016) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 950357389318963242) (lf 1876131) (lf 1876131)) (node (lf 3490139) (lf 10738368620) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221666949) (lf 107214463729692) (lf 855785088431358000) (lf 13221666949)) (node (lf 810740302977712260) (lf 116558433779736) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 100344827939109294114897932) (lf 1008905280631341108) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1974385) (lf 74774576201736) (lf 1974385) (lf 1974385))) (node (node (lf 112709673787525) (lf 15033720928) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 927840484519739420) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579089) (lf 9371873833230728282170) (lf 132505178579089) (lf 132505178579089)) (node (lf 1974497) (lf 828750301896310798) (lf 1974497) (lf 1974497))) (node (node (lf 10134659219) (lf 7379382255796850196496) (lf 10134659219) (lf 10134659219)) (node (lf 11511056563710483300376) (lf 6862999530218191224862) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 15101272265) (lf 1004417075240370184) (lf 15101272265) (lf 15101272265)) (node (lf 3309875) (lf 882795697656070180) (lf 3309875) (lf 3309875))) (node (node (lf 7969714099905612644488) (lf 7822284257551779889168) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 97926681115943859833552900) (lf 11275272232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1004407182856798264) (lf 7315693605) (lf 7315693605)) (node (lf 3211625) (lf 936838887815643172) (lf 3211625) (lf 3211625)))) (node (node (node (lf 40133852274697) (lf 131954482479132) (lf 114356994572336) (lf 40133852274697)) (node (lf 22542605918217) (lf 7600923333064909127704) (lf 22542605918217) (lf 22542605918217)) (node (lf 100949364644900102929465358) (lf 113262583201856) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194345) (lf 828750301762093068) (lf 16175194345) (lf 16175194345))) (node (node (lf 87420906365063) (lf 918836589504331834) (lf 87420906365063) (lf 87420906365063)) (node (lf 7583703057) (lf 900822184887795740) (lf 7583703057) (lf 7583703057)) (node (lf 64327135043605) (lf 8265060184905422045248) (lf 64327135043605) (lf 64327135043605)) (node (lf 3514795) (lf 828750302298963988) (lf 3514795) (lf 3514795))) (node (node (lf 83418980840614172431630340) (lf 1080943082922541072) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11585104751532957909018) (lf 131951999451166) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122059885199514) (lf 950352989795991572) (lf 122059885199514) (lf 122059885199514)) (node (lf 3195205) (lf 93469226729514) (lf 3195205) (lf 3195205))) (node (node (lf 837756402512576650) (lf 1008885489422041104) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 13893181639) (lf 7527172394363048755240) (lf 13893181639) (lf 13893181639)) (node (lf 1908841) (lf 6124985639985762959368) (lf 1908841) (lf 1908841)) (node (lf 3277173) (lf 7674701308757696561188) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1138821) (lf 3539327) (lf 828753598686363686) (lf 1138821)) (node (lf 8191210140627843072142) (lf 6862900447727854010392) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 123157382692916) (lf 128107132035269) (lf 128107132035269)) (node (lf 1049465172316979368) (lf 747672308155727880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 110511187435657) (lf 954870334661230632) (lf 936849884811231288) (lf 110511187435657)) (node (lf 128104447402149) (lf 1143997876692516888) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843434513) (lf 131955220676686) (lf 62127843434513) (lf 62127843434513)) (node (lf 17114783987) (lf 7010528436916257636364) (lf 17114783987) (lf 17114783987))) (node (node (lf 44533509398543) (lf 1080973874818842696) (lf 44533509398543) (lf 44533509398543)) (node (lf 31339638579237) (lf 1080973869248479260) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038938879508502) (lf 8855355999663247949896) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 3375385) (lf 801722100888240148) (lf 3375385) (lf 3375385))) (node (node (lf 10671562903) (lf 6862999522521609830416) (lf 10671562903) (lf 10671562903)) (node (lf 106115691405471) (lf 8265042151815214858270) (lf 106115691405471) (lf 106115691405471)) (node (lf 1585320401457315920) (lf 122606552743972) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3539279) (lf 104464342941758) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630585349) (lf 837753097467224088) (lf 882798992701292586) (lf 4630585349)) (node (lf 352291) (lf 7379508360984463310872) (lf 352291) (lf 352291)) (node (lf 13758980235) (lf 9371810779537410097204) (lf 13758980235) (lf 13758980235)) (node (lf 69826572574799) (lf 7674647250169005228040) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7453250302387237781643) (lf 12886237248) (lf 127551134335080) (lf 7453250302387237781643)) (node (lf 3288686629) (lf 900812289282998300) (lf 3288686629) (lf 3288686629)) (node (lf 114912858316945) (lf 7822284280641524072506) (lf 114912858316945) (lf 114912858316945)) (node (lf 14093884496544902398014) (lf 7674674273965792755724) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88520417976457) (lf 1144037463741677664) (lf 88520417976457) (lf 88520417976457)) (node (lf 12148056213) (lf 1144030862041055260) (lf 12148056213) (lf 12148056213)) (node (lf 5973385289) (lf 9372026966613175435342) (lf 5973385289) (lf 5973385289)) (node (lf 3490079) (lf 855765300845985812) (lf 3490079) (lf 3490079))) (node (node (lf 101715094462613) (lf 131951059927056) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581247) (lf 7822230227550390878248) (lf 1581247) (lf 1581247)) (node (lf 1892515) (lf 1044951123436044330) (lf 1892515) (lf 1892515)) (node (lf 3408225) (lf 765702099828031524) (lf 3408225) (lf 3408225)))) (node (node (node (lf 2617319431) (lf 107214866432028) (lf 101162317971504) (lf 2617319431)) (node (lf 1026919682161262724) (lf 139648178307096) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 114912724033677) (lf 1144013269855305780) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 6051198665889813790732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 112159850864778) (lf 16107462768) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040386703) (lf 1144013269854748700) (lf 16040386703) (lf 16040386703)) (node (lf 8855446076609906966728) (lf 1080966173204283450) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 139654084690112) (lf 6789140487533087719438) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 12013756563) (lf 684626316250775568) (lf 12013756563) (lf 12013756563)) (node (lf 101716973658265) (lf 7600869293167915466782) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007709) (lf 950352989259120652) (lf 1007709) (lf 1007709)) (node (lf 3359035) (lf 90170691846180) (lf 3359035) (lf 3359035))) (node (node (lf 7969822190145161560200) (lf 9371810759746200797200) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 125908377215173) (lf 7527109343968265453608) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638241445) (lf 122607895478328) (lf 15638241445) (lf 15638241445)) (node (lf 3244397) (lf 6789203550022498926628) (lf 3244397) (lf 3244397)))) (node (node (node (lf 79791760605864921497911300) (lf 810737553727979550) (lf 130849266565168) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 9371810764144247308312) (lf 57727649128487) (lf 57727649128487)) (node (lf 131405532717199) (lf 12885884992) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880243) (lf 87970326347788) (lf 16577880243) (lf 16577880243))) (node (node (lf 113810124972175) (lf 1144021520219095098) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124835161333628944) (lf 1008908577555300380) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 102762974708232082422267924) (lf 7822347334334842257472) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 3227913) (lf 87970863284244) (lf 3227913) (lf 3227913))) (node (node (lf 99516071190661) (lf 6641539514444890226704) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819325099) (lf 7379535385880762466334) (lf 12819325099) (lf 12819325099)) (node (lf 6241820749) (lf 122606553661476) (lf 6241820749) (lf 6241820749)) (node (lf 3342661) (lf 107762877497392) (lf 3342661) (lf 3342661))) (node (node (lf 1279072873654468628) (lf 1143993478646005776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1646665) (lf 8855355982071061905448) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 666607518889443336) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375481) (lf 8560226089090658467876) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 882798990016774186) (lf 1138823)) (node (lf 123705863954585) (lf 711652312061558808) (lf 123705863954585) (lf 123705863954585)) (node (lf 8560262142083443769540) (lf 7379535397975390371892) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 1006739467) (lf 12080021539) (lf 1071957873766793272) (lf 1006739467)) (node (lf 128105521160357) (lf 837756396002066460) (lf 128105521160357) (lf 128105521160357)) (node (lf 62128917192781) (lf 131955623329876) (lf 62128917192781) (lf 62128917192781)) (node (lf 66528306077753) (lf 765688910251900940) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 44533509398537) (lf 927853686511222860) (lf 44533509398537) (lf 44533509398537)) (node (lf 64324987412517) (lf 954875276826345500) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 8265096218100487585864) (lf 2023641) (lf 2023641)) (node (lf 3490073) (lf 81371108605972) (lf 3490073) (lf 3490073))) (node (node (lf 1253401) (lf 7600869285471334072336) (lf 1253401) (lf 1253401)) (node (lf 140200551866527) (lf 8265069173412979130398) (lf 140200551866527) (lf 140200551866527)) (node (lf 1013431976446263456) (lf 1004403882979688484) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3391829) (lf 107762877825092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 1008913529116033048) (lf 93466273873962) (lf 9463472261)) (node (lf 1400995) (lf 8855247886883911794712) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 9371846808334429126708) (lf 1679437) (lf 1679437)) (node (lf 16175194347) (lf 828737105475076104) (lf 16175194347) (lf 16175194347))) (node (node (lf 42333143932939) (lf 13423370312) (lf 42333143932939) (lf 42333143932939)) (node (lf 7315218469) (lf 1080956277062172700) (lf 7315218469) (lf 7315218469)) (node (lf 132506252353743) (lf 9371810782835944980538) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783983) (lf 7674728317161321299980) (lf 17114783983) (lf 17114783983))) (node (node (lf 720655664502898824) (lf 1144046259834699888) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953542169) (lf 1144046255204073500) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967257) (lf 9372026969911710318676) (lf 8120967257) (lf 8120967257)) (node (lf 3211559) (lf 936830094138802196) (lf 3211559) (lf 3211559))) (node (node (lf 101715631349909) (lf 7379535378184181071888) (lf 101715631349909) (lf 101715631349909)) (node (lf 614467) (lf 102265856147496) (lf 614467) (lf 614467)) (node (lf 1990851) (lf 122608297689136) (lf 1990851) (lf 1990851)) (node (lf 3514795) (lf 7231889378995314442276) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208417415) (lf 109964249595932) (lf 1044939574134423600) (lf 11208417415)) (node (lf 10847144904496058220550) (lf 7600896311467144855576) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713499443340) (lf 113262180548666) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129722695729) (lf 6789068428839538032652) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 43432789811215) (lf 1335416) (lf 43432789811215) (lf 43432789811215)) (node (lf 130853293572238) (lf 13690830876) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906933904) (lf 7600959383852160712768) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3219847) (lf 7674674275065304383502) (lf 3219847) (lf 3219847))) (node (node (lf 46731190509587) (lf 810727101253779472) (lf 46731190509587) (lf 46731190509587)) (node (lf 105565532881048) (lf 9371756724247253647390) (lf 105565532881048) (lf 105565532881048)) (node (lf 679963) (lf 950363984375562252) (lf 679963) (lf 679963)) (node (lf 3375425) (lf 91270203408422) (lf 3375425) (lf 3375425))) (node (node (lf 1946378251) (lf 9371846788543219826704) (lf 1946378251) (lf 1946378251)) (node (lf 8412670172896167502018) (lf 8855274917277769089064) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449927719) (lf 14966227052) (lf 7449927719) (lf 7449927719)) (node (lf 3408241) (lf 801730900873592868) (lf 3408241) (lf 3408241)))) (node (node (node (lf 84122371432583) (lf 878307491057238046) (lf 828760195756130354) (lf 84122371432583)) (node (lf 31339370061861) (lf 9371846792941266337816) (lf 31339370061861) (lf 31339370061861)) (node (lf 8781650092566125265038) (lf 116561655005256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 66528306045013) (lf 6567779557548658819084) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706443) (lf 918841539252813888) (lf 13892706443) (lf 13892706443)) (node (lf 11289920812058490978322) (lf 900825483422728220) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 118761551708308) (lf 9371873836529263165504) (lf 118761551708308) (lf 118761551708308)) (node (lf 3244303) (lf 6789140490831622602772) (lf 3244303) (lf 3244303))) (node (node (lf 810731505810817156) (lf 7379409277394614468624) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550758555) (lf 837756400163045406) (lf 12550758555) (lf 12550758555)) (node (lf 778319) (lf 122607493185586) (lf 778319) (lf 778319)) (node (lf 3457353) (lf 130852622024752) (lf 3457353) (lf 3457353))) (node (node (lf 1302559) (lf 10200776728) (lf 1302559) (lf 1302559)) (node (lf 57729796874309) (lf 8855392010868080934952) (lf 57729796874309) (lf 57729796874309)) (node (lf 108807751488355205487591464) (lf 87970057420808) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473785) (lf 765703199339659302) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1597579) (lf 900827137522073616) (lf 6789203553321033809962) (lf 1597579)) (node (lf 106113677861009) (lf 6862945483724127797272) (lf 106113677861009) (lf 106113677861009)) (node (lf 8560262142083443769480) (lf 837768494790950964) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 7674611221371986198536) (lf 16040943819) (lf 16040943819))) (node (node (lf 10403029131) (lf 918841538447507508) (lf 104461390151742) (lf 10403029131)) (node (lf 1044936279962468516) (lf 927828389891653660) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750363153) (lf 15033368672) (lf 53331750363153) (lf 53331750363153)) (node (lf 13872496543862660726840) (lf 936825693676109836) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10035389090457605750796) (lf 1008922871206674467) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864341) (lf 1144026463994478620) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827015) (lf 1144024264971583560) (lf 1827015) (lf 1827015)) (node (lf 3440925) (lf 7010564470111323176980) (lf 3440925) (lf 3440925))) (node (node (lf 10330428896601853558792) (lf 9371756716550672252944) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738356228145) (lf 1008893186003435550) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 116009483534372) (lf 1892581) (lf 1892581)) (node (lf 3359063) (lf 114359947657296) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 1143997876692082712) (lf 936846584397054000) (lf 10000375941)) (node (lf 88255274414891845003001860) (lf 105563317338136) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100344827939109294114947140) (lf 8265069185507607035956) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773452495) (lf 8560226073697495678984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5167521805) (lf 14228414548) (lf 5167521805) (lf 5167521805)) (node (lf 7315267597) (lf 837768490630152220) (lf 7315267597) (lf 7315267597)) (node (lf 132505178579145) (lf 8855355991966666555450) (lf 132505178579145) (lf 132505178579145)) (node (lf 2089185) (lf 1044912086612508684) (lf 2089185) (lf 2089185))) (node (node (lf 936836693155233928) (lf 6641512492847125954576) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 35737953443865) (lf 7084306415907579953182) (lf 35737953443865) (lf 35737953443865)) (node (lf 8120901657) (lf 1144046255204139120) (lf 8120901657) (lf 8120901657)) (node (lf 3309873) (lf 90170691289124) (lf 3309873) (lf 3309873))) (node (node (lf 101715631349897) (lf 9371783738148436525072) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 113260972589096) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1004403883919212594) (lf 7852597349) (lf 7852597349)) (node (lf 3228003) (lf 801730896981262372) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13745036271623) (lf 116561319460892) (lf 107759924707376) (lf 13745036271623)) (node (lf 1035920284480454790) (lf 837753101628162072) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 61028197556295) (lf 12483231802) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577312605488510992432) (lf 747685508469276684) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9961593089371192508422) (lf 17046986878) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 3288670225) (lf 16107044892) (lf 3288670225) (lf 3288670225)) (node (lf 1728707) (lf 900825486644019264) (lf 1728707) (lf 1728707)) (node (lf 3293443) (lf 738678309751390228) (lf 3293443) (lf 3293443))) (node (node (lf 46732801155093) (lf 900799095143366672) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 112160789856286) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 1004407180038225934) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3506497) (lf 882798996190953514) (lf 3506497) (lf 3506497))) (node (node (lf 10671579275) (lf 9371864802941729341456) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172895966150788) (lf 7822284270745919422504) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638257831) (lf 7674476113383164837896) (lf 15638257831) (lf 15638257831)) (node (lf 3506545) (lf 8560118002699601379364) (lf 3506545) (lf 3506545)))) (node (node (node (lf 110512261111943) (lf 86869471944734) (lf 936846586813218866) (lf 110512261111943)) (node (lf 57728185999397) (lf 9371873814539030609944) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750412365) (lf 139651399532616) (lf 53331750412365) (lf 53331750412365)) (node (lf 13724918087124272316468) (lf 738667311950757900) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892837519) (lf 1080969474624847936) (lf 13892837519) (lf 13892837519)) (node (lf 133603213615283) (lf 1008911876090232860) (lf 133603213615283) (lf 133603213615283)) (node (lf 974937) (lf 9371900858127027437632) (lf 974937) (lf 974937)) (node (lf 3457297) (lf 738671710534139924) (lf 3457297) (lf 3457297))) (node (node (lf 954862087250813060) (lf 9371657637358869921808) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1532085) (lf 7600923336363444011038) (lf 1532085) (lf 1532085)) (node (lf 1827023) (lf 127558315409512) (lf 1827023) (lf 1827023)) (node (lf 3391821) (lf 97867273175090) (lf 3391821) (lf 3391821))) (node (node (lf 10551960982613777367054) (lf 918817891967795224) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 99135754527527676485877828) (lf 9371954888128416448552) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 128108608430249) (lf 87970057912328) (lf 128108608430249) (lf 128108608430249)) (node (lf 3219847) (lf 882796790993518630) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155655) (lf 3441023) (lf 7231952430489609371686) (lf 155655)) (node (lf 8191075032088930599054) (lf 1143997876691763224) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614661) (lf 112162266251316) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080992019110461640) (lf 6789140484234552836104) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 110511187370117) (lf 918841537642201128) (lf 7674728341350577111096) (lf 110511187370117)) (node (lf 57728185999369) (lf 1008889887468552216) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535523123217) (lf 139651667968076) (lf 44535523123217) (lf 44535523123217)) (node (lf 8121147507) (lf 765688905688498188) (lf 8121147507) (lf 8121147507))) (node (node (lf 44531361898509) (lf 927851487487967304) (lf 44531361898509) (lf 44531361898509)) (node (lf 8929061900174174208146) (lf 927851479636181020) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 974919) (lf 9372026958916594040896) (lf 974919) (lf 974919)) (node (lf 3277077) (lf 6789167512429386874900) (lf 3277077) (lf 3277077))) (node (node (lf 2080563219) (lf 8855193839290336739344) (lf 2080563219) (lf 2080563219)) (node (lf 69823350956091) (lf 9371810767442782191646) (lf 69823350956091) (lf 69823350956091)) (node (lf 12986944728738600517712) (lf 950352990869733412) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3440975) (lf 101165808058424) (lf 3440975) (lf 3440975)))) (node (node (node (lf 872488965) (lf 10200834072) (lf 8560145027595900534826) (lf 872488965)) (node (lf 1008911880453030032) (lf 756688308335345688) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 99740291179273090748661770) (lf 8265006135112823734324) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7584194637) (lf 1044909887320358920) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624270987) (lf 1144021519816441908) (lf 8781695128555888640080) (lf 13624270987)) (node (lf 12550758539) (lf 1144001175226662940) (lf 12550758539) (lf 12550758539)) (node (lf 114912858317001) (lf 7379562422871689527354) (lf 114912858317001) (lf 114912858317001)) (node (lf 8255332411) (lf 801717706734059532) (lf 8255332411) (lf 8255332411))) (node (node (lf 114908697059469) (lf 1080987068958376032) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170901) (lf 1008922871206674460) (lf 12148170901) (lf 12148170901)) (node (lf 2023575) (lf 8855392031758801862734) (lf 2023575) (lf 2023575)) (node (lf 3408159) (lf 828743702544842772) (lf 3408159) (lf 3408159))) (node (node (lf 10330573028832560971784) (lf 113259361976336) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 7084360464600666636328) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 950360687853895722) (lf 1925351) (lf 1925351)) (node (lf 3539291) (lf 747687701318516772) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13221798021) (lf 1335324) (lf 882806686598234160) (lf 13221798021)) (node (lf 1026919682362613922) (lf 123155503644696) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 114912724082885) (lf 9371954894725486215220) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946281) (lf 720654015100207116) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 15033172035) (lf 79174300680324) (lf 79174300680324)) (node (lf 12819193999) (lf 1008905279020367900) (lf 12819193999) (lf 12819193999)) (node (lf 123709085524113) (lf 954865383637680186) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974465) (lf 936836692953399310) (lf 1974465) (lf 1974465))) (node (node (lf 10403094675) (lf 7526956208386795044880) (lf 10403094675) (lf 10403094675)) (node (lf 11511308769138242388008) (lf 7084360459103108497438) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 15101272217) (lf 950340894631034892) (lf 15101272217) (lf 15101272217)) (node (lf 3326259) (lf 936838893184614436) (lf 3326259) (lf 3326259))) (node (node (lf 7969822190145161576596) (lf 8265006115321614434320) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 117111747322053) (lf 139649252048936) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 116010825646136) (lf 7852564549) (lf 7852564549)) (node (lf 3309929) (lf 1044925280483147812) (lf 3309929) (lf 3309929)))) (node (node (node (lf 40134926016521) (lf 13087211548) (lf 127550597431344) (lf 40134926016521)) (node (lf 57727112241189) (lf 7822284261949826400280) (lf 57727112241189) (lf 57727112241189)) (node (lf 100949364644900102929432590) (lf 116561118134336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175145169) (lf 882793497290637324) (lf 16175145169) (lf 16175145169))) (node (node (lf 9731956871) (lf 918841538850160698) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 918836583665713180) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632900) (lf 8855355995265201438784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3547567) (lf 936836693356052500) (lf 3547567) (lf 3547567))) (node (node (lf 99516071190675) (lf 79172890492944) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957843482) (lf 10604183582) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6510321749) (lf 116008409235476) (lf 6510321749) (lf 6510321749)) (node (lf 3227973) (lf 97867272699952) (lf 3227973) (lf 3227973))) (node (node (lf 15944730714125) (lf 9371954874934276915216) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490512007) (lf 7600959370658021179432) (lf 13490512007) (lf 13490512007)) (node (lf 66528037642313) (lf 666607514862911496) (lf 66528037642313) (lf 66528037642313)) (node (lf 3309941) (lf 855774096402137124) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204357) (lf 878285499884830736) (lf 801734195516145706) (lf 1204357)) (node (lf 8191210140077751713934) (lf 7084261376612771282968) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 131953475846196) (lf 114912455598217) (lf 114912455598217)) (node (lf 1080992019110232232) (lf 6567788562548890320904) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 110512261177481) (lf 1008913530189774888) (lf 936849885348102200) (lf 110512261177481)) (node (lf 128105521160359) (lf 756691601501437980) (lf 128105521160359) (lf 128105521160359)) (node (lf 53331750395977) (lf 13825409102) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 7231889365801174908940) (lf 17114783975) (lf 17114783975))) (node (node (lf 26939175837705) (lf 109964249989192) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579221) (lf 109959216431132) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777875) (lf 7822347338732888768584) (lf 1777875) (lf 1777875)) (node (lf 3408153) (lf 828743699055116308) (lf 3408153) (lf 3408153))) (node (node (lf 10268893319) (lf 7084360451406527102992) (lf 10268893319) (lf 10268893319)) (node (lf 12953575583) (lf 900806794946347038) (lf 12953575583) (lf 12953575583)) (node (lf 15101272273) (lf 950357388916310052) (lf 15101272273) (lf 15101272273)) (node (lf 3244369) (lf 104464343007294) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 837753098071392280) (lf 8560226092389193351210) (lf 1409392645)) (node (lf 417827) (lf 7527082313574408159256) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 7600959377255090946100) (lf 15772278987) (lf 15772278987)) (node (lf 69826438324303) (lf 801715507710803976) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1155085) (lf 13087801408) (lf 130849669234796) (lf 1155085)) (node (lf 3288686605) (lf 918826688060915740) (lf 3288686605) (lf 3288686605)) (node (lf 123709085573321) (lf 8265006138411358617658) (lf 123709085573321) (lf 123709085573321)) (node (lf 14093884496544365527102) (lf 828739304498331660) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 114908697043081) (lf 131954482544752) (lf 114908697043081) (lf 114908697043081)) (node (lf 828761849185206420) (lf 123153356161052) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8120901717) (lf 1144027563506466894) (lf 8120901717) (lf 8120901717)) (node (lf 3522847) (lf 7674728321559367811092) (lf 3522847) (lf 3522847))) (node (node (lf 88520954929289) (lf 9664659472) (lf 88520954929289) (lf 88520954929289)) (node (lf 1581241) (lf 8264952085320225423400) (lf 1581241) (lf 1581241)) (node (lf 1990891) (lf 116009886122026) (lf 1990891) (lf 1990891)) (node (lf 3440993) (lf 6567806592340562624548) (lf 3440993) (lf 3440993)))) (node (node (node (lf 2617368583) (lf 105564055535644) (lf 1071957873766367280) (lf 2617368583)) (node (lf 1368103) (lf 7084387477402337886232) (lf 1368103) (lf 1368103)) (node (lf 114362968260804) (lf 105565599039546) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856913457) (lf 6272559594774731063308) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 112159649513604) (lf 16107044931) (lf 112159649513604) (lf 112159649513604)) (node (lf 16040583311) (lf 12482723868) (lf 16040583311) (lf 16040583311)) (node (lf 8265082710607389065360) (lf 9372026955618059157562) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3162371) (lf 828740400520232974) (lf 3162371) (lf 3162371))) (node (node (lf 7748434236364146507923) (lf 9371630615761105649680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288604825) (lf 8264952079822667284510) (lf 106115288604825) (lf 106115288604825)) (node (lf 761883) (lf 122604942131212) (lf 761883) (lf 761883)) (node (lf 3391803) (lf 765703206855852070) (lf 3391803) (lf 3391803))) (node (node (lf 1269787) (lf 7527172381168909221904) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 7600896320263237877800) (lf 117111478853765) (lf 117111478853765)) (node (lf 15369543845) (lf 122608298065982) (lf 15369543845) (lf 15369543845)) (node (lf 3244399) (lf 7010564478907416199204) (lf 3244399) (lf 3244399)))) (node (node (node (lf 79791760605869319544422404) (lf 10940039198) (lf 7785513008) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 7527172385566955733016) (lf 31338833174537) (lf 31338833174537)) (node (lf 8781650092566125297862) (lf 139650862661696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 135256239390898) (lf 87970326413324) (lf 135256239390898) (lf 135256239390898))) (node (node (lf 13892722831) (lf 900825489529700416) (lf 13892722831) (lf 13892722831)) (node (lf 1466419) (lf 1080966172666970140) (lf 1466419) (lf 1466419)) (node (lf 119311307415701) (lf 8265069192104676802624) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293449) (lf 6272631656766815633428) (lf 3293449) (lf 3293449))) (node (node (lf 117108257235077) (lf 86871082516496) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325083) (lf 7527109338470707314718) (lf 12819325083) (lf 12819325083)) (node (lf 6241820701) (lf 14966587440) (lf 6241820701) (lf 6241820701)) (node (lf 3375433) (lf 114359947362352) (lf 3375433) (lf 3375433))) (node (node (lf 1279072873654468620) (lf 711652306021744664) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259987013) (lf 9371864816135868874792) (lf 57729259987013) (lf 57729259987013)) (node (lf 108807751488355205487820840) (lf 666607519426314248) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3408249) (lf 936838889694953508) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1204359) (lf 13087408144) (lf 1044928579018031146) (lf 1204359)) (node (lf 106113677910161) (lf 9371657641756916432920) (lf 106113677910161) (lf 106113677910161)) (node (lf 7969930299079227113608) (lf 7527109350565335220276) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033271307) (lf 12080930868) (lf 101162855268408) (lf 5033271307)) (node (lf 128104447385737) (lf 864777994168942620) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750395921) (lf 14228062292) (lf 53331750395921) (lf 53331750395921)) (node (lf 13872496543863466164312) (lf 801717702841729036) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10035244958226898321416) (lf 1080976073842098252) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64324987412501) (lf 1008918473160097820) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 8855392028460266979400) (lf 1777815) (lf 1777815)) (node (lf 3522841) (lf 1071938082557001748) (lf 3522841) (lf 3522841))) (node (node (lf 13745439023113) (lf 8264952072126085890064) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325151) (lf 927828392710619166) (lf 17114325151) (lf 17114325151)) (node (lf 843877) (lf 1004407181514620964) (lf 843877) (lf 843877)) (node (lf 3424597) (lf 1044949473497514064) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1080971123154092056) (lf 828760191729549360) (lf 10000343173)) (node (lf 1466531) (lf 810731503863889944) (lf 1466531) (lf 1466531)) (node (lf 59928820162629) (lf 7822338320538517733428) (lf 59928820162629) (lf 59928820162629)) (node (lf 16175194343) (lf 828737106011947016) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559941) (lf 13691805772) (lf 15944059559941) (lf 15944059559941)) (node (lf 7315218445) (lf 92367030124572) (lf 7315218445) (lf 7315218445)) (node (lf 123709085573265) (lf 7527172404258653405242) (lf 123709085573265) (lf 123709085573265)) (node (lf 17114718399) (lf 882782500026875916) (lf 17114718399) (lf 17114718399))) (node (node (lf 7674566190327676371080) (lf 139648916504696) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 66524816023605) (lf 139646433427484) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510288921) (lf 1144030862041350228) (lf 6510288921) (lf 6510288921)) (node (lf 3309863) (lf 81371645968404) (lf 3309863) (lf 3309863))) (node (node (lf 101715094446217) (lf 7527109330774125920272) (lf 101715094446217) (lf 101715094446217)) (node (lf 1614019) (lf 105564391079976) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 116011630624816) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3539297) (lf 7674611236765148987428) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 112161125400604) (lf 104460852903984) (lf 13356032135)) (node (lf 10847144904496058220550) (lf 7822257240352062128152) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114362968211596) (lf 116560715481146) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129722499121) (lf 666609717912698892) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 43432789794827) (lf 983107) (lf 43432789794827) (lf 43432789794827)) (node (lf 130854635782286) (lf 13825064988) (lf 130854635782286) (lf 130854635782286)) (node (lf 8855446076609772716176) (lf 7822320312737077985344) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3227907) (lf 828740404009959438) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496389) (lf 9663905808) (lf 15944596496389) (lf 15944596496389)) (node (lf 105565532782744) (lf 102265185058846) (lf 105565532782744) (lf 105565532782744)) (node (lf 1007691) (lf 1004407179904008204) (lf 1007691) (lf 1007691)) (node (lf 3408193) (lf 93469226172458) (lf 3408193) (lf 3408193))) (node (node (lf 3959660571) (lf 7600977371862391160848) (lf 3959660571) (lf 3959660571)) (node (lf 7822338331541218279556) (lf 9371783751342576058408) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040927463) (lf 720652915320127496) (lf 16040927463) (lf 16040927463)) (node (lf 3441009) (lf 801730901410463780) (lf 3441009) (lf 3441009)))) (node (node (node (lf 92918464454791) (lf 900809546275553310) (lf 855781792983531570) (lf 92918464454791)) (node (lf 26940786647049) (lf 8855355973274968883224) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092016033906830) (lf 123158724870216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306044981) (lf 6789140486433576091660) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10671480967) (lf 954870336271843392) (lf 10671480967) (lf 10671480967)) (node (lf 92487031319405306755432466) (lf 918839882200645660) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 972894631594852500) (lf 8265096213702441074752) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326223) (lf 7010501419716539875348) (lf 3326223) (lf 3326223))) (node (node (lf 954846693886673028) (lf 7600770206279531741200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 855786745484361882) (lf 9371783745845017919518) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1040479) (lf 116010826072120) (lf 1040479) (lf 1040479)) (node (lf 3539273) (lf 10738368560) (lf 3539273) (lf 3539273))) (node (node (lf 10551960965571011592206) (lf 837753097467166744) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 44535120437257) (lf 9371900844932887904296) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205353373736) (lf 828750301493657608) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3506553) (lf 765703203366191142) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1335443) (lf 1080971122617221136) (lf 801734199408476202) (lf 1335443)) (node (lf 123705863905425) (lf 7379454317788934766616) (lf 123705863905425) (lf 123705863905425)) (node (lf 8560262142083443753096) (lf 7379562419573154644020) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 765686710691774472) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476770955) (lf 1008905279020367907) (lf 8560226106682844512324) (lf 11476770955)) (node (lf 1044928033423917192) (lf 954849988058529820) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843385361) (lf 139653010145376) (lf 62127843385361) (lf 62127843385361)) (node (lf 13872496542763149099064) (lf 1044912086343614476) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10035389090457605750792) (lf 1008922871206674499) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64324987297813) (lf 954876376337989660) (lf 64324987297813) (lf 64324987297813)) (node (lf 2023647) (lf 8855365009061525962828) (lf 2023647) (lf 2023647)) (node (lf 3473693) (lf 7674647256766074994708) (lf 3473693) (lf 3473693))) (node (node (lf 10330573011789929414664) (lf 102264245534736) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047669808) (lf 9371954882630858309662) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 122606553301028) (lf 1925349) (lf 1925349)) (node (lf 3424599) (lf 127554087125096) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 1144021517937393688) (lf 1044932977064558640) (lf 11074117765)) (node (lf 99517145063557) (lf 109961363914776) (lf 99517145063557) (lf 99517145063557)) (node (lf 100344237589254090412032012) (lf 927840487338524724) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718439) (lf 936823496532164616) (lf 17114718439) (lf 17114718439))) (node (node (lf 1946263557) (lf 14227767363) (lf 1946263557) (lf 1946263557)) (node (lf 7315169293) (lf 864790088797028380) (lf 7315169293) (lf 7315169293)) (node (lf 114912724066449) (lf 9371864826031473524794) (lf 114912724066449) (lf 114912724066449)) (node (lf 2089153) (lf 76973599457292) (lf 2089153) (lf 2089153))) (node (node (lf 936836693155217544) (lf 83572547584016) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524816023593) (lf 7822176178857304195102) (lf 66524816023593) (lf 66524816023593)) (node (lf 15101272277) (lf 950352988990685192) (lf 15101272277) (lf 15101272277)) (node (lf 3162419) (lf 801730904363253796) (lf 3162419) (lf 3162419))) (node (node (lf 119307817394313) (lf 7379562399781945344016) (lf 119307817394313) (lf 119307817394313)) (node (lf 46734412161093) (lf 116559507521576) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 116010422992946) (lf 7047258181) (lf 7047258181)) (node (lf 3309923) (lf 828752495148138532) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40133852209159) (lf 123158389325852) (lf 1044949469739221040) (lf 40133852209159)) (node (lf 1384489) (lf 9371783742546483036184) (lf 1384489) (lf 1384489)) (node (lf 61028197556239) (lf 139650460008506) (lf 61028197556239) (lf 61028197556239)) (node (lf 13577312605488510795824) (lf 765699906978791436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 87420906365067) (lf 17047249022) (lf 87420906365067) (lf 87420906365067)) (node (lf 7583703081) (lf 983068) (lf 7583703081) (lf 7583703081)) (node (lf 1990867) (lf 9371846814931498893376) (lf 1990867) (lf 1990867)) (node (lf 3318163) (lf 765699907515662356) (lf 3318163) (lf 3318163))) (node (node (lf 29139004465157) (lf 918813493921284112) (lf 29139004465157) (lf 29139004465157)) (node (lf 67623924949035) (lf 113260301500446) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728715) (lf 116009215361044) (lf 1728715) (lf 1728715)) (node (lf 3522881) (lf 936842191719497770) (lf 3522881) (lf 3522881))) (node (node (lf 12550660251) (lf 8265069165716397735952) (lf 12550660251) (lf 12550660251)) (node (lf 1630279) (lf 8265006128515753967656) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 630578721870413832) (lf 16040911015) (lf 16040911015)) (node (lf 3178869) (lf 828752498637864996) (lf 3178869) (lf 3178869)))) (node (node (node (lf 84122371432581) (lf 86869472206878) (lf 1044932977333436466) (lf 84122371432581)) (node (lf 57727112224777) (lf 8265096191712208519192) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843434573) (lf 116561923440716) (lf 62127843434573) (lf 62127843434573)) (node (lf 112434528969722038816768052) (lf 738667312487628812) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7600770206283894702214) (lf 1080971125838446656) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133603213598867) (lf 1080969471201902620) (lf 133603213598867) (lf 133603213598867)) (node (lf 729111) (lf 8855446067257749012544) (lf 729111) (lf 729111)) (node (lf 3490065) (lf 747678905225494548) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 1581237) (lf 7822284265248361283614) (lf 1581237) (lf 1581237)) (node (lf 2089183) (lf 14161281132) (lf 2089183) (lf 2089183)) (node (lf 3457357) (lf 97867273240626) (lf 3457357) (lf 3457357))) (node (node (lf 88521357615255) (lf 927825091356753944) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135164195684672269221896) (lf 9372026945722454507560) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 132506789388489) (lf 87970057977864) (lf 132506789388489) (lf 132506789388489)) (node (lf 3416479) (lf 1044926379994775590) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473791) (lf 8560118003799113007142) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 6641539518842936737816) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128107132035271) (lf 113261777895476) (lf 128107132035271) (lf 128107132035271)) (node (lf 1080992019110461608) (lf 7674584199774221926408) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 110512261111941) (lf 927833893154439208) (lf 882806689282687032) (lf 110512261111941)) (node (lf 101716168335525) (lf 9371954879332323426328) (lf 101716168335525) (lf 101716168335525)) (node (lf 62128917192783) (lf 116562057658446) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523817079) (lf 6567806579146423091212) (lf 8523817079) (lf 8523817079))) (node (node (lf 26939175854089) (lf 954873085252239432) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089973376418857106) (lf 954873077803057180) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 581655) (lf 1144019866925072448) (lf 581655) (lf 581655)) (node (lf 3293461) (lf 765693307761541140) (lf 3293461) (lf 3293461))) (node (node (lf 2080563207) (lf 9371702673355143708688) (lf 2080563207) (lf 2080563207)) (node (lf 69823350956063) (lf 7527172388865490616350) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1004396186398179364) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3457359) (lf 101165808123960) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1409359877) (lf 10201096216) (lf 855777394937020458) (lf 1409359877)) (node (lf 303139) (lf 98966247473176) (lf 303139) (lf 303139)) (node (lf 13893214411) (lf 8855301945472603127860) (lf 13893214411) (lf 13893214411)) (node (lf 13429734148749317144652) (lf 74774038839304) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476885643) (lf 12483584058) (lf 1071971067906326608) (lf 11476885643)) (node (lf 15772115115) (lf 11274616860) (lf 15772115115) (lf 15772115115)) (node (lf 123709085573325) (lf 7527136375461634375738) (lf 123709085573325) (lf 123709085573325)) (node (lf 2089087) (lf 801717707270930444) (lf 2089087) (lf 2089087))) (node (node (lf 88520417992841) (lf 123158389522528) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416622757) (lf 1080980466318344220) (lf 12416622757) (lf 12416622757)) (node (lf 9076798002143725928598) (lf 8855446074954330406990) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 3440927) (lf 828743703081713684) (lf 3440927) (lf 3440927))) (node (node (lf 88520954929301) (lf 116557896908816) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222979120) (lf 7379508369780556333096) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 950367284923760682) (lf 1990887) (lf 1990887)) (node (lf 3318163) (lf 6789149506826970382372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 1597468) (lf 936849882931986480) (lf 7231862348606289805445)) (node (lf 1026913085091496068) (lf 131951596797976) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 114912724082829) (lf 1080962874669400116) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856946257) (lf 6789041407241773760524) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918813498284261508) (lf 15033983072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 1080962874132037660) (lf 16040419471) (lf 16040419471)) (node (lf 132505178546321) (lf 8855446063959214129210) (lf 132505178546321) (lf 132505178546321)) (node (lf 1843393) (lf 1044923084010487822) (lf 1843393) (lf 1843393))) (node (node (lf 12013707411) (lf 7600743184681767469072) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289616048152) (lf 7379508364282998194206) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564270233) (lf 950349690724188172) (lf 14564270233) (lf 14564270233)) (node (lf 3522869) (lf 1044925284241702948) (lf 3522869) (lf 3522869))) (node (node (lf 7969822186296669536392) (lf 8855301925681393827856) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 125907840344261) (lf 7084387486198430908456) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 122607895412792) (lf 7852564517) (lf 7852564517)) (node (lf 3342697) (lf 90167201628196) (lf 3342697) (lf 3342697)))) (node (node (node (lf 40134926082057) (lf 139648916504604) (lf 1071984262045827120) (lf 40134926082057)) (node (lf 31339370061863) (lf 8855301930079440338968) (lf 31339370061863) (lf 31339370061863)) (node (lf 100949364644899552838074382) (lf 123158187999296) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507124957392) (lf 936836692819181580) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 113809185431687) (lf 927843788759089210) (lf 113809185431687) (lf 113809185431687)) (node (lf 62126769446953) (lf 927843783054671900) (lf 62126769446953) (lf 62126769446953)) (node (lf 102762089264516544363790356) (lf 918839885153534016) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3178761) (lf 1044923084413141012) (lf 3178761) (lf 3178761))) (node (node (lf 117108257235091) (lf 1143993478645252112) (lf 117108257235091) (lf 117108257235091)) (node (lf 94905178124557991190806554) (lf 139648580960286) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6510321741) (lf 116008409726996) (lf 6510321741) (lf 6510321741)) (node (lf 3260741) (lf 101165807632432) (lf 3260741) (lf 3260741))) (node (node (lf 1279038238836817932) (lf 1080943083460100112) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13893165191) (lf 8855337967672552390696) (lf 13893165191) (lf 13893165191)) (node (lf 66528037642281) (lf 6789068426640514777096) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342709) (lf 855774096939008036) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1335429) (lf 107212047613968) (lf 828755793683021866) (lf 1335429)) (node (lf 88521357598865) (lf 7379409281792660979736) (lf 88521357598865) (lf 88521357598865)) (node (lf 128106595131529) (lf 12080578612) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080992018976014504) (lf 6789149491433807593480) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261243017) (lf 1080971124227833896) (lf 1044936275868319800) (lf 110512261243017)) (node (lf 128104447402121) (lf 810734797835190300) (lf 128104447402121) (lf 128104447402121)) (node (lf 62127843418185) (lf 139651802185806) (lf 62127843418185) (lf 62127843418185)) (node (lf 139654554599654) (lf 8560054939110678544396) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 44531361882121) (lf 1144024267454660680) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 1144024264971190300) (lf 64325255864371) (lf 64325255864371)) (node (lf 1827033) (lf 8855365006862502707272) (lf 1827033) (lf 1827033)) (node (lf 3424537) (lf 882786895388868628) (lf 3424537) (lf 3424537))) (node (node (lf 10671546515) (lf 7379508356586416799760) (lf 10671546515) (lf 10671546515)) (node (lf 12819325087) (lf 9371846796239801221150) (lf 12819325087) (lf 12819325087)) (node (lf 15101272225) (lf 1004400584444756004) (lf 15101272225) (lf 15101272225)) (node (lf 3342673) (lf 936856485370658884) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 878307490654584856) (lf 1044928579286925354) (lf 4630618117)) (node (lf 1351843) (lf 7600869289869380583448) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 8855337974269622157364) (lf 13893197963) (lf 13893197963)) (node (lf 69826438291535) (lf 7674674271766769500168) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944059559947) (lf 13422362659) (lf 15944059559947) (lf 15944059559947)) (node (lf 7315267627) (lf 954855485616750620) (lf 7315267627) (lf 7315267627)) (node (lf 132505178595529) (lf 8855301948771138011194) (lf 132505178595529) (lf 132505178595529)) (node (lf 14093884494345342271550) (lf 828739305035202572) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 114909770817677) (lf 1144046255204073507) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 1144037459110920220) (lf 1515577) (lf 1515577)) (node (lf 5973385241) (lf 1008922872817385556) (lf 5973385241) (lf 5973385241)) (node (lf 3309861) (lf 882786898073387028) (lf 3309861) (lf 3309861))) (node (node (lf 101715631349911) (lf 139647641436176) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581217) (lf 8855247895680004816936) (lf 1581217) (lf 1581217)) (node (lf 1925315) (lf 116009886187562) (lf 1925315) (lf 1925315)) (node (lf 3473761) (lf 6789167521225479897124) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 107215269134364) (lf 101162854842416) (lf 9597689991)) (node (lf 1324080283297005574) (lf 7379535382582227583000) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 936861435992506508) (lf 109963645616186) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 62129856716849) (lf 666609713886167052) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 112159850864772) (lf 16107724912) (lf 112159850864772) (lf 112159850864772)) (node (lf 104465014505614) (lf 12885426204) (lf 104465014505614) (lf 104465014505614)) (node (lf 8855378520966094717072) (lf 1144016568390189114) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3187075) (lf 1044913185855242254) (lf 3187075) (lf 3187075))) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 864792845361676440) (lf 8855247890182446678046) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 680011) (lf 950357387305697292) (lf 680011) (lf 680011)) (node (lf 3506491) (lf 91270202916902) (lf 3506491) (lf 3506491))) (node (node (lf 2080612379) (lf 7600959357463881646096) (lf 2080612379) (lf 2080612379)) (node (lf 125908377247941) (lf 7822257249148155150376) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449944167) (lf 1071984262045827155) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 7231925407792333471780) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014209030) (lf 13087522846) (lf 7674674294856513683506) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 7600959361861928157208) (lf 57728185999399) (lf 57728185999399)) (node (lf 8191291231262545068174) (lf 112163608428616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306159701) (lf 6272631652368769122316) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10671480971) (lf 900827140743299136) (lf 10671480971) (lf 10671480971)) (node (lf 63225878454323) (lf 102262634922012) (lf 63225878454323) (lf 63225878454323)) (node (lf 118761551708356) (lf 8855365002464456196160) (lf 118761551708356) (lf 118761551708356)) (node (lf 3326217) (lf 738671705970737172) (lf 3326217) (lf 3326217))) (node (node (lf 117110136316053) (lf 6862900443329807499280) (lf 117110136316053) (lf 117110136316053)) (node (lf 12550824107) (lf 7600896314765679738910) (lf 12550824107) (lf 12550824107)) (node (lf 6241755165) (lf 97867272970290) (lf 6241755165) (lf 6241755165)) (node (lf 3408201) (lf 127554087092272) (lf 3408201) (lf 3408201))) (node (node (lf 10478164980977407000588) (lf 756688302966538264) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 40136939708425) (lf 7822347321140702724136) (lf 40136939708425) (lf 40136939708425)) (node (lf 108807456308923179341512744) (lf 747685508200841224) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424633) (lf 936838890231824420) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597575) (lf 864780748316999696) (lf 93465736511530) (lf 1597575)) (node (lf 123705863954577) (lf 6641584554839210524696) (lf 123705863954577) (lf 123705863954577)) (node (lf 8560226109437932765320) (lf 7600896326860307644468) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 747672312719130632) (lf 7449960491) (lf 7449960491))) (node (node (lf 5033517067) (lf 12080144436) (lf 936853183882985534) (lf 5033517067)) (node (lf 128105521160329) (lf 900806791724777500) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843418129) (lf 139652204838996) (lf 62127843418129) (lf 62127843418129)) (node (lf 13872496543863466164280) (lf 828739301008605196) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10035389073414974177288) (lf 1144026468625399884) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 1080976068271767580) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728711) (lf 9371900862525073948744) (lf 1728711) (lf 1728711)) (node (lf 3375389) (lf 81371645476884) (lf 3375389) (lf 3375389))) (node (node (lf 31337759301641) (lf 8855247882485865283600) (lf 31337759301641) (lf 31337759301641)) (node (lf 1144019871287689374) (lf 9371900839435329765406) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 942183) (lf 116009483468836) (lf 942183) (lf 942183)) (node (lf 3473749) (lf 114359947591760) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 1143997876691820568) (lf 855781789896425520) (lf 11074084997)) (node (lf 1351717) (lf 9371756720948718764056) (lf 1351717) (lf 1351717)) (node (lf 59928820162573) (lf 8855355988668131672116) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194319) (lf 7674701293364533772296) (lf 16175194319) (lf 16175194319))) (node (node (lf 1946296333) (lf 13826023502) (lf 1946296333) (lf 1946296333)) (node (lf 3288637453) (lf 1144006672784883740) (lf 3288637453) (lf 3288637453)) (node (lf 132505178595473) (lf 7600959380553625829434) (lf 132505178595473) (lf 132505178595473)) (node (lf 1148553160883421374) (lf 936825695555420172) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 936828446616682632) (lf 684626310076760080) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 66524279119913) (lf 92369580261406) (lf 66524279119913) (lf 66524279119913)) (node (lf 8120901705) (lf 9372026976508780085344) (lf 8120901705) (lf 8120901705)) (node (lf 3326247) (lf 747687708834709540) (lf 3326247) (lf 3326247))) (node (node (lf 119307280490633) (lf 7600896307069098344464) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630403) (lf 109962437656616) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 14160920624) (lf 1876069) (lf 1876069)) (node (lf 3162467) (lf 765702103854563364) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 112163272884252) (lf 104461389774896) (lf 7305658333200028598407)) (node (lf 11342766215) (lf 8264979098121896673304) (lf 11342766215) (lf 11342766215)) (node (lf 1695823) (lf 123157785346106) (lf 1695823) (lf 1695823)) (node (lf 62129454063665) (lf 666609718449569804) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 43432789794823) (lf 1597560) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635749518) (lf 14227767324) (lf 130854635749518) (lf 130854635749518)) (node (lf 696403) (lf 8265042170506912530496) (lf 696403) (lf 696403)) (node (lf 3252619) (lf 8560226076996030562318) (lf 3252619) (lf 3252619))) (node (node (lf 29139004497941) (lf 837748699420655632) (lf 29139004497941) (lf 29139004497941)) (node (lf 864792845361676440) (lf 105563719991326) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 614427) (lf 116007872921612) (lf 614427) (lf 614427)) (node (lf 3440961) (lf 801734202898137130) (lf 3440961) (lf 3440961))) (node (node (lf 3959676955) (lf 8855355968876922372112) (lf 3959676955) (lf 3959676955)) (node (lf 8412634141899923931268) (lf 7379562412976084877352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 6272523563778688778248) (lf 16577798375) (lf 16577798375)) (node (lf 3457393) (lf 7231952429390097743908) (lf 3457393) (lf 3457393)))) (node (node (node (lf 92919001325703) (lf 954870333990141982) (lf 855781793520402482) (lf 92919001325703)) (node (lf 57727649128485) (lf 9371864807339775852568) (lf 57727649128485) (lf 57727649128485)) (node (lf 1712209) (lf 131954818023496) (lf 1712209) (lf 1712209)) (node (lf 66528305913909) (lf 7010501415318493364236) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 113810124955783) (lf 1008911880586788928) (lf 113810124955783) (lf 113810124955783)) (node (lf 11289920815357025861650) (lf 927847081589604380) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 117112082825364) (lf 8855392024062220468288) (lf 117112082825364) (lf 117112082825364)) (node (lf 3375377) (lf 7674584206371291693076) (lf 3375377) (lf 3375377))) (node (node (lf 954862087250813074) (lf 8855148803294062952464) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953542837) (lf 7379562407478526738462) (lf 12953542837) (lf 12953542837)) (node (lf 778271) (lf 122607895838776) (lf 778271) (lf 778271)) (node (lf 3244363) (lf 828760198708920370) (lf 3244363) (lf 3244363))) (node (node (lf 10551960982613777399830) (lf 864774695634042904) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 8855446054063609479208) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 855771899257929736) (lf 132506789404873) (lf 132506789404873)) (node (lf 3539321) (lf 801731996492890150) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1597587) (lf 1144003925214478352) (lf 801734199945347114) (lf 1597587)) (node (lf 864779649745617040) (lf 7822176175558769311768) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1663051) (lf 7527136372163099492404) (lf 1663051) (lf 1663051)) (node (lf 15772246187) (lf 801715503818473480) (lf 15772246187) (lf 15772246187))) (node (node (lf 13624254603) (lf 1008905279020490804) (lf 1044942872938086468) (lf 13624254603)) (node (lf 1044936279962468488) (lf 1008893184392282140) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62128917192721) (lf 16107110512) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523833459) (lf 76973062094860) (lf 8523833459) (lf 8523833459))) (node (node (lf 10035389090457605734408) (lf 1008922877850550356) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11363716797751741415444) (lf 1080977167783411740) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1826967) (lf 1008918474770874444) (lf 1826967) (lf 1826967)) (node (lf 3490077) (lf 801722104780570644) (lf 3490077) (lf 3490077))) (node (node (lf 10330573028832560988180) (lf 105562780467216) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047669808) (lf 1080950780041494558) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 950352991003951142) (lf 1990885) (lf 1990885)) (node (lf 3359067) (lf 1071984265401319528) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 107212987154460) (lf 97863783039024) (lf 13221601413)) (node (lf 125905424130181) (lf 112160387203096) (lf 125905424130181) (lf 125905424130181)) (node (lf 100344827885064449117683724) (lf 954862085102796852) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718415) (lf 8781587002582412951560) (lf 17114718415) (lf 17114718415))) (node (node (lf 5167620109) (lf 14228676692) (lf 5167620109) (lf 5167620109)) (node (lf 12819194023) (lf 900818886352863260) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353741) (lf 8855364999165921312826) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734817) (lf 765699907113009166) (lf 17114734817) (lf 17114734817))) (node (node (lf 1204243) (lf 6862873421732043227152) (lf 1204243) (lf 1204243)) (node (lf 66524816023577) (lf 9371702681051725103134) (lf 66524816023577) (lf 66524816023577)) (node (lf 14564368585) (lf 1004407179635572744) (lf 14564368585) (lf 14564368585)) (node (lf 3195187) (lf 828752502127525924) (lf 3195187) (lf 3195187))) (node (node (lf 119309428072601) (lf 7527136352371890192400) (lf 119309428072601) (lf 119309428072601)) (node (lf 97926681079912863791333380) (lf 123156577386536) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 116010423058482) (lf 7852630117) (lf 7852630117)) (node (lf 3342691) (lf 855774093315014692) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13745036271621) (lf 131948911812636) (lf 114356457701424) (lf 13745036271621)) (node (lf 26940786663461) (lf 7379562404179991855128) (lf 26940786663461) (lf 26940786663461)) (node (lf 100949364644900102929465414) (lf 109964048269376) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 87970325856268) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9731956875) (lf 900822190994817082) (lf 9731956875) (lf 9731956875)) (node (lf 4362477585) (lf 17046683676) (lf 4362477585) (lf 4362477585)) (node (lf 1728659) (lf 7600977398250670227520) (lf 1728659) (lf 1728659)) (node (lf 3326211) (lf 87970862727188) (lf 3326211) (lf 3326211))) (node (node (lf 46731190509573) (lf 927820693310242832) (lf 46731190509573) (lf 46731190509573)) (node (lf 11584834533905444192282) (lf 116558836432926) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1728667) (lf 122606285127700) (lf 1728667) (lf 1728667)) (node (lf 3547567) (lf 1044928582776586282) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 8855364976076177129488) (lf 12550627475) (lf 12550627475)) (node (lf 5302198343) (lf 8855301938875533361192) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 720654014831771656) (lf 16577781927) (lf 16577781927)) (node (lf 3195253) (lf 8781478931584518651940) (lf 3195253) (lf 3195253)))) (node (node (node (lf 92918464454789) (lf 1144021518340046878) (lf 1071954575231909938) (lf 92918464454789)) (node (lf 31339370061833) (lf 954846691940007960) (lf 31339370061833) (lf 31339370061833)) (node (lf 44535523155985) (lf 123158993305676) (lf 44535523155985) (lf 44535523155985)) (node (lf 13724904574675183108148) (lf 6272640659568023879692) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1187857) (lf 107215269593152) (lf 1187857) (lf 1187857)) (node (lf 837768498751226002) (lf 105561169854492) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 680007) (lf 1008911877701107776) (lf 680007) (lf 680007)) (node (lf 3522833) (lf 6789149498030877360148) (lf 3522833) (lf 3522833))) (node (node (lf 1677910035) (lf 6862945479326081286160) (lf 1677910035) (lf 1677910035)) (node (lf 12886425780) (lf 8265006123018195828766) (lf 12886425780) (lf 12886425780)) (node (lf 1826975) (lf 14966587500) (lf 1826975) (lf 1826975)) (node (lf 3490125) (lf 882806692772347960) (lf 3490125) (lf 3490125))) (node (node (lf 88521357615247) (lf 954846689523630104) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135754527523827993837576) (lf 102266661453876) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789388457) (lf 6125057697579801018376) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359103) (lf 91266713255974) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p34505 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44c635587ff100244be3a983a0a25b0f8c20d512b8bea13a2894c5770706075c0fb51278f5642ea892c4030f271e4c3fe876e8f2b1fc43ca512389ae14a427485f5217544863fe8802a23f13a40cf87930ffa1c3288ec1f70a121aaa88dc4e922331e543f891178e3607aa88ac0d302391cae3d9872aa2271ff438c51118d3244363d887b30fe944161d090b58e4642be40087529c8307ac71ec7231c77200438b4e39831643024eac57913a938de1ef83fc9c57076c10344f1878a13c2398c33f0a76068a2f0c06b0e621fe437340558462178402a4e238b5a16c40a583049c3700ec0664e138fea1c4e3d987129bd308cc6f44e0784ba181a313c6271c4537a604e82a8819f029c2b140cb8196002c06746e1846a19ac370825a9a87158c04f844901991da63d387689a83051c3f3c03b02e51f8622485628f970f9401047c98762138c1e046e1802a0c1a368c38316811b3611a90ae8c4f000c70382b91c79188e2718162868b14fc293405580aa096a178c6e10fcd0bbe0f081df0041093e366800683971b4400340038c4609741278e23045e000c2ce85cb1c7638f472082bb055e376c70d809d05520d648898e2b045a19a40e58e2f050e384c2e891048397388c0018e3d055e386c2ce822f0576376c04e82a906d638dc8898e2b06b239042e58e3b0c460974127869303960e6c1a241cb845a19a417840039c4608bc6f08de905de000c011802d0062092c6ed8e391c7a0abc70d8e41064638ac127822f1a82350c04e80cd086611240e58e3c85df37846f48e23045e38f415d82af1bb6386c01e809d0496033421983231c5605047208e3d049e08bc6a08d430f96138c71c84490397072c308861d216a19a411685bf0c4e0bbc3e447cb886619a471e85bf049e08bc6a08d430c2a442c71c84490396184430e90b50cfe189c3f087e90f951f7e3ef87fb0f851ce639c82eaa2170ec42e284e30785378611780410656092a3f1c53f09e5188e711822f0fc6188c12347e393be38e41d8824f1c4616dc71e8e4105760abc6ed8e1b007a094404e832b064637a471580cd09c600c4219861507851cf63fc873c8dcb1b9438a46dd8dba1f921edc3b507b51efe1d883c30cfe1d863b386cf8f9e1f8a30ac1410cd208b43b082ef8d9e1cf41794251845e00f4121424f849e0c24711822f0f7d093e6f0824f06b20c2411782511c5e44547158e410636442a128ce4104a244347154251852638ec2dd82871c26174412e8de1049e0c2411782ef062a37a4020824b0b9a38f471c83b12222386c30a8250a2230c248588de1049e0d6411791190551442e6f48041028e092c2cf83049c7f1fe43984de1845a38ac1159110849f0c24711822f049e1efe31182428f7308bc02285cd04911cfe2ea8606849f4434715824f222a38ba369c5990dc21efa127ce23049e442c70d424f852638ec1438e130ba24434715825d061208bc1278e3f0da6092c2db85cd1c7a38e47208613076219a4128c59904a21ee2369ce230c4700f488b424f86120a1c709910d1c56097411782c71bc2013412787310e661b3c36987610f821b4439f87b90c46092c011803d008a01046ed8e391bd2024c1d88141000d188e1498e3b050e384c2e8910d1c56097471185b70b9a38f471c8e410ca60ec433485ed0b320bdc33b862300060f0a88cce23013a445e6ed82bb1c7944561878e40a2270abc1b78e1a8e731cc43fc8738a21b4434888ce1b061208bc888859d0b3e0dbc182801905514446184910f845e092c005800d06de0c142d682a8a21b388c885c2af1c790946369873304a10d161a2873d0ff21d22884c3b5008a17341eb51078d6a1b2a383c3b5008a17341ec46dd8dba1c1a882c25105e21ccc20ec7fb0e7d0016116826f083a00141794d09885611423b2c7e90ec9277e11780450b9a091a3ddc61f01520aa236bc6d70f7616624eac53d0b25094e115804d04a527464008722939f172430249cd939e27544e6848f08f2277a4e7cd09139a274423e89ce9a133424685847f1a1d342624b848b1a11347619e833f1431275e1a08a3a93ab127424884851a3927364ea89d709062732881c04b0839440614f82990b96181287fc6870d3643f61d287ef0fe21d5a3b9c7d90ee543ee2bc8543098a164a307cb4716a217945a7460d8c1e166c30650f984d6097c70450f78af2129c213846ea1eb3f1c21a8fc29aa7354c6aa8526a1e743cc32b8655211d43ce8248651209543c6863820d21df076c010441d8ba2095220bc41d0a22105a30dc61b0ac543b62a381c6a1d7151c0e445f58f5617ce3fe87928b2b17d42ca85f2a1d3076c05550e78ada139c872c1e921c71e543f8871aa1c315a40f4858521bf1c643fe87aa8f13108421e46e38dc61e22281c5090a061aaa86ec57b07c6109c252846ea1b70f8c86cc579095a11ba86bc427089943567058e2104de3892869c72310021c2a868c6ab219f1cac3d98808a19b07541b150cb8c3e158a0e5d0c90ac507060e58515038143261b980a70551431e0c781d90419431619a83a0a1870ba424b80b9023543060ee8206a17f023c20c50bd838607140448350a17715c429485650b0d42e65248c6b0666303a85bc567092a10f285ace3f1c7a192471150b38ace15c424a85350b05027e04d809f0ac542c62d8859d0082092a857c1470605) (ReplayFast.packedGroup 6 0x4572370c57f1c71177e2ef86e0a21700c4885424b845e092a124c22f04910f4e1da83d287b30ed41ec50c9846643220a6c4df029909161178244848f08bc1234243845e090a12dc23104b5164e2bc859289ef136427b44f589b213d2218c3b908610f561da83d487af0ed41eb446f8af611ba1f4c3b707d10aa611982a888e315ec238446d8af611b2239c57b08e511d62bd84748d6f15f435b4305846a0c12183c235060d0c0e11a830285ff08d417f4301846a0c02105c57f041508162bf8204a18315fc86042078afe081a104c57f041144ce2a19132a4eb1a2c33647bb84661eea863c57f218d49ce0c481c2a4e303b487b420d8afe0832937c3e30962106a936c42708a149ae2d38606879713641e552698af60f8c2935267838a07240b391b8a27f15fc89f524b89c636da899c5790972164a3bfc7b30efd1ec60e781ea8f271e4c1fd470f8ae244cc3d887ad0f661fc43fa870f249546262b8918881bb03740718020a49714ec1a080670bd6492a932c18b2341161e2b88586a4c7131c04581c30a46106a930c53b0682019c2f5925f8346384c34d525d8426071292dc4a7089949662bb818103ed495e2b6815922b5495624c865ea31f08bc8c752538706441427e8722a4a342bc1cf517f8bd61a6a3b8c7f10ee1139e26b815922b6438c2734775a2fe066a38ac71507fa1d7c3ba524f8f6a456c390c75f0e4149362b681590336455c8ad524ba45e068a924c18b041e022c0e151c98aea1a8c8e452478d361fac3ffc8010aea1ffc35547418fd21d02890d10d0d351d36890874ca48b15a435181d5071245068a0924389fa490627d90d080e7083c0c5857f01d204ec102807300fa07648775167a2ce117a91fc5330d460e248a0519f8a82467a91ec0c3004148ee26b84e6a473062c10792378afe0e04074820aa46b055c919d1ff074d481e0d192070e1d48c60ab856d0cee447a8e3c577238d1c8e2bb83a50ea61d5c40087f10e461fbc0fb922f8a121a6a916d1130ea948ae2b691e4a4530f7c2005227834a1bda8ecc56f23b11f5633087ef0fe21f52912c21d21f5488e1de83faa3cf05840f5511b82c2446a8e9c3870d0e0cf42bb81810a76479c8e946db800e1e9c36d52218ad2073c8c2c5772309487e0c0819e89e71364279521d870e0e8290dc4c70275486603081a28e331eac3fe871903d9485e1a881c0a42b02b40f452138a8e022c09e813b0132033401f803b082a484629181c2a41f444c37c520d8802482e3b98710a4131fbc903c7f123e1481607690da89df15bc27751f38d3618ac8f987f28dff1d7c37f47818df61f643ac83a6834b20043c0419b834a13f40cd51738af2084c8b952038ab2152c0f55201862a07aa8ffc19f23fb45f43ab51fb891215a42b8842123ee1bdc37d88010fb21e043d7846109f216128fcc4d70a5a058433b856d09d145ae26c916aa3ef02e423f811a89e3136427851f58ae2468c89c90c4a3e7197c3ebc7d90fad13be05c81f087970f2c27751f18eae0e9a3f1c4d90fc547be0a781cd03d5469e29791a6a3db062c2bf820f040a07240e280dd23d943567fe828521a947b60b291b8a3d71ec43d9875b074d47a617283a6a3cf20043a987eb0e160e9434d8283034547960ac81eaa20b15dc882519f89b2467a8f1c10103d942d61c18181074242d489451e1871243462ba90d0a3a314ec8e851dfa3761a62898c5752261477603191db8bca10028c9c1d52325476605c81e8a3af109c2b151118a6642ec33b9110a3ab05ac01051d38e461ffc0fb85590d5547460cf8e130d31473e38b81eca39b05842b68677223546568ca8694a1a343440fb51cb8bca197a8e4c687070a44c28e3c1f7216a0e928e2d0af0745470e0a781eaa38303448b151bf8ffa1c640f551bd811643aa8ddc5f30fd946e603e8073004146de33b8698a36b1ff43a6512b89ae159485d867722551e6e400879b0a1546ce345868d0b6913ce2a084f28ebb1d7c3ae51b1900e1e1e3ec8786a35f130c22851ad8aae07b28d5c063034546a617483a6a34f05640cf51a5817239aa8d1c5330ad2161a8d0c57f072643028cfc16f09e5467629b919b8bca1a6a2c1c5310932160a8ccc4dd0ac5465e25b8472a32b1414200519382ae07aa8c8c0630339463e2e582449c7738ec3ff518b8afe462a8c6c531093616128c5c38b218146262b49132a30f03a4112514b8ea61d6c40087b30e461ec48a581f6a30b44cc0c087b503ee1cb63af872ca30713042c951818ad214d4899819f22ff1eb48bec7f10e1d4476400911ca2f711dc20051798ea61d6c40087b30e461ec40fb854d0b0d441688281f6a15f42bc3ff51778afe0e3c86051758afe45ce1c78e38a287450c391517180320332336c4dd0cd945be2be83930d6d45b626c84f2a2d70f1427751698956109c2275167883e114a8b2c1ed22c702b4099516189b213ba8afc7b30f6145760a382fea2b707540f5515983d6455e889870ca2ab073c0c08e4103ed454e869819ea2a30604894514f8e4620048a6c7530745452e27e8586a29318e431e85b4a28f018c1fe514582b2446e26b911aa28315d48a0514390021ea288ec575223945062c387a91002447639187ff223944fe0ed80dd0409447e29784d7223d44f685d913b874244e63d887b30eb544de3d4913590021ffa899c5350b0d)) (q (ReplayFast.packedGroup 6 0xb342374d2f94fe14d469742cd859a11b294ac56b08824a542745385a70a16129cec687135d4e6e2b292eea7330ef491d53978d0e325a9cad10d0b094e4e3438a4aa7231a1c64e538f8a761e848be869b0a12067a9c6c18116c912be1f184af08354e2e24f85888f6315a43d8536d8ad24db43d2538982ae1ff29c3c1d503d94e163ff87a8a70707548e645f58bea47e20bdd113224d05de0bd800d02ed4e060ac87fca6ff15b49b690baa6fb130c09b537b8eee1c5a9bcc52b252d4dde0ab83390ff902be05c80af000f0efc3b58006a6eb00f406244258dae10929b9c0fb08e94dc686f9188a6df05642b6918926db1eac88987b0a4330d0490c536b8772158a9b4c751000d0196032811ca6cf15942c253658a4a08328a0c1d707121a8c8a05363807a092a9b0c6870d3117ee2fd86010b694d7e12b82988f3f1e7c3b483bea6bb034c0fa52eb83ae4baa9adc02126b3076c0788204a6af179429b86870aea10841ef862b08be1e143c39331100e1544354535581a20e041055353839e07da9a8c3e90a4d4d3e06992ac8ef31de4220534d8efe20229a5c4e5269346ec34a52c78f0a201496353318f421dc4285869b080205f41979330a68f142c40253458776114a9a1c71713a20694981d30303e94d061f380f921ed4cfe75583191cf143061c090c0a67b1ec499dd0df0b0d4ce63fa9337a2be161a99ac09901894cce3d08698a66301640e4532f87c611b2996c077031a070a995c55508814ca63d0877123454c9e289852503854c9601f83d4a6471584228532181a607e298fc3df22f14c762b28529091a0ef4949531b841a4c6607780f500414a86254842725414c5e25490d68f6718dc3d952ab87e6178c1fb92aaa62b095c02b531381120702987c57f0a42145c987531188c6041c32f530f8d6e08042b1530d8a22148c0e3530b8b9a0f6a984c52503914c1e0c581c8a60b0d440e453038a0e1182980c47b22f14bfe1dd8418a5fb18ac231823b0a0e155c0fa52fb882a0eec91d52f98c521ada97bc3bb22c14bd688981e8a59b14fc25d84f1078a4b32979c0b925a14bc63c388070d5d44961de856b224a48ea977d1df09d14bb631486a8a5d70e2492c52e988be46c435452e78ee20ff2972c3bb029e13d295cc53909ee0eec20192b907f94b8e0568452a5c31df438e52d78d0e4b5a96fc091002a05ca96ec7870e514b6e29a815b25054b662848698a5af18ac35452d5807200cc22a52d18ade444c3bd92d0a5a707340f452d183d24b3e2ab843ca59b113422a842b259700ec06252c9a3f219dc8ef52c788be4b162aa86a8a587156435540c9813e0322960c6870d514afe0ee820ca57b00d404852bb803205ca95cc5070d26068a95bc4e30d294ad635192b38d0e1aaa235c61b08d610c2958c3e308dd4abe215844ea55b0f7c23052ab80060a82954c03907a94a9e2148562a54b03b409d52a38302073c0fa52a18c6e11c294fc5f509c94a762b48587039e1ea44e881f4a53738f40fa5299a26e161a94bc3bd247610ec94ac77d0f2d4a0e2b2867725054a4e91d85f325231eac2c247938ad60ef43c9923a8cb3117c32c86e38dc61f6a8edc3df23b54a3e0c78020a51b158423a528b8a160fbc91d5289884e11b2943c3df08421182942c55708c14a0e2c285f509d14a060c7814ca41b48340d1527f8702083293ec6db0f3d0f5e2e483d6a4ef191422f5267a2fa1e8429d922f234d049e093807f0fd1468e8d18694a30346041dd84f6a4c71874154523f808a17341255235a21a162a8d1c50507f5465e2f2869ca31b27443d4858aa3031dc43d085e507f6141434d51798842117a8b3c56924ed45560d2845ea297010c1eb51458e2e07aa891c42708dd446e049824f0e91440e315845e87a717241e950f9806a00e427a50f18876117c3bcc1a50ef1439e2b99166a1c3150493349d7866648d2400c56d22351ff62b891808ff715c48bc47f98aee45523f8c56d22891fbe2b8914a8f7f17143df4615861e18523f4c57f21e11f6626b90e68f9f15c487047c78a8e498a3dec1d7247d1ede2b291228f6715ec8cb47a78ae246323d2c57123451e8e19e89d68ebf09a487c46b184e2440a0fcc57703f1162e2b8858a85ef08b417b42f3845a0bca17ac22d05e90efe1d883be87830ec41e043c387620f0a275c4d709d511862b9846089d3135c27444e589ae13922c4c5710b111aae2ba86aa83eb15dc0fa41fb8aee07ea356c5750d591aa62ba86a888cf15d435844658ae6119a231c57308c9117e2b9845e847715cc2314227844e08ea3a3c75f0e8d1e763d9879c8dfb1ecc37e471f8f661c7a36ac7e90da91bae3f486ea83971fec0e547638ff61d8a381c7fb0e051df63ec877c8df71f6437d450b8fe2142a3d0c7f10fdd1b7e3fe86de8ef71ff43bd477790021dda3a5c8010e951d463a887c68f1f1d443c7476b8ea21daa376c7a70dd91c163e787048b331fe42cc424f8ff2093a2ccc7b70b311e7e3de85988ab71e942ad479d8f46156a3bbc79f0ab51b7e3d0855a8a171e7428544258eee1092003c6df000d1b6636c80068dab1b54003527b8d0e478635181d723c149e62e88255845209522c1c5710b0507de2bb81f6a4ef14d42c2c5710b09492600c8304a2d714fc8b546af8aea1aba8c1c579230545762a392489c5715fc7154e39846a) (q (ReplayFast.packedGroup 6 0x9f62638d9484c709f4131875f1f5209d470a535f876a0edc2a38418a6434f6c87552778712461635591438a1207da85fc011003603140668ee1898636ca6e9cdcd20420ae48074dcd85560acc8254dc38a8e0ed41db8603217d244e1c49320920b244c23d848d1209244e4898481120536ce1da83b9089936561da83b70116151c20a4d79876a0ee42294d5b9d2e3ab41578e8884c709f47128fc504c63ff26aac5650e324d9a6a9d16721be464a69fcee106263b6a479c8f3077a23d248bc91712220ef449147f1867e5012217c0e1085e11ba1b0c3df0ade14e41de815924761e4c3c881a524ed0d7e1b0855906bd1cbe29787f08d6316248a181f88c6b152c2ac91848c6701d49af45c78c6a18cc2da402986f600a22e1c2290d61089e11982a90b5e0082014c72f07320c246a9946528fa064ca3c832b1aaa36546e68db30b8603fc6bc812b024634fc6ad8029044d170e2e385c31ba536ce6e18db2a8fb0e642bc857f044251f2a40c5cb007a091aa3ed465073215f42bf9480a8f315e428f857f0a1e51f40e24d53873251e46a9546b870e0e0c52e4d53864e35546ca8d531b6537361cc946a9aa70ae46e64d4d9ad635fc15c8d6c8e5f35341cc872f0a36147428f850f064e0deca3c8dcd1aa60af46ca472f8afa15fca4242278e5e089aa38c1d724b135366a6837b1aa9380629b8e009aa3172c6a84d558afe15f41cc83969aa30a5401b8246851f0a3ca384d4da90e35546a8839b1a99521e1cc948706f651e2a43cdb305763732397c0490e5e1bb4034548586f60e5aa41c5dd04b5370e6e182731b2952061cb8d78a8ff06cc110547d844604ac0e3547b8bb6096aa3cd4650afa15fca3bcb5728eb31b4a39c389189951c62ed805104b551be3b89228a4bf060492f546d809201aa080c101009201a2a35d4511af151a62988cd4a8cb15fca329467870e0e145aa54658afa15fc62e838316cd518e2b2914084ab012c12a54618afa15e4365545f8c861b2aa2ec64d0b9e17baa2dc389166d51661c38bd4809b013412a5279809a49e2a2bc1cf0ad207a25f8c489093e2fc2a2ac5890b16152427c8460a6cf14a49b354538e321622a28c5790afe088aa27c5ef289b1d4439b544b881a4422a24c06b288f1dac37753bf871a4efaa22c545043a460a8c6c0d3091246340fc544387be120423053bf842a4efa837d4431e463f64188906ea887510c78e83171fa1510e185830d1ded103e20785c900720f62a20c53109021612050c14501420082a1fc5310b1550f652f916b14c150ee27c85070b0a450c0fb53298a6e179499454398a8201f40b681c2a11315a489d85869f43422c823865321113dce7d08f730ca63e7aa03c03d01994a4643185e510a54486299858b280e1eba705cb0b0bce2aaa700c48d252137fe55985e515552e9e5d785e5174d09f613e827704d60a0c6ff427d9c0209f41328e0a9c0344847005437801200540ba5435803600440664909924e17944844919923250d44858493120550d624c848d12292466492890909062462a19c6ff0f6950c61088206a85f02e408f542da8522b3218fc677063d50ae2f38bb2a85302fc05b89a2a84f027c965435ba06a410c1ad900e8e8f0754400431fa3f205843cc8747063d3ee67dc8ff1055e3f22a12ce7d1fe20aec7e454238f7618748648562a72b4e5434d5421810601dc010512184e23e92839c5330bce44842c34fd5a6e2464a790cf211faa40fc1558fd29fab0abc1598fba9f5b00640bc4f21a03a403415c8fac9e33027c9f680c49de33c647908fd506363bc2790c319062e3c8278cd0731e320c747e5541f807605e2a0ec56f03e302fc0f741e783ce15340f8541b8bae1a3a53ad41b092a127c53a541b9292124c4a254198a66161aa0bc5670b0950562b384930b09504e0a784f6a82308c4117829ca81f010427b540d8bc64f6aa05c041008a13d2a04c51502fa1ff491ac14f22d9466e2998499246a466aa03c7d70cb9501629d819ea807155422f54018f4246729ffc8070f0e440a9a6c4210c5611049a686a8a7f345849fc916ca7fb0b8c72f53fba2da45840a393f9808605ca9fbc4c70c06106a9fac47308e2148c9f9c561041913c629f84f0a7e3125c05c8e9aa7df178c34d53ed807600fc27a53eb80ea039409940dda79a03729f4c257059d037606e90efa79a082c104819121dd4f9e06f80e500414f9603f807500414f8e29a8586a7c3023409d53b9842a4ee2948c3bd0aca1e243bd9290a7bf1a8c9c253dd83ba08229edc5150a4610629ecc4bd082d4f5e3d69166a7ab06049c040e787ce039c23753d385723ec29e8c48715a94e9e04693a6a79f15541b2539b8d0e4e6a9e6c1d9031e081a9e5c4c702794a060ec9280a7930e2c10453c783024e22057c0b5015d4f1637687c4a7871eac8c452c98a5a4b229e0c52d23994a5e31586aea51f06449475103891e10841ef9102a4ef123c2109277252d4efe0748208a77b02e472453bb8d0e2b7a9dcc38d276f03a410553b5871a082a9d9cc490bca30ca9d8c1cf24b14ebe3d0869aa75b02e42b781eca3bf477c27253ab8862158a9d4c15b1dd54e9e30184c7082d4e960468416882314cc20851538302454c92c53a380860f6a53ec54b0b0d1046296853b14f9101e20884070a4d4e862ec85d70a4d4e7e32082d2859b) (ReplayFast.packedGroup 6 0x7ac0f6869b0b9e05740594797891e1e5a059c0b324f920062968677039e2002abec335181155ee19a833f144d55e61c183a0aaef0e0c8625575867a2ef2ab9c38317fd01c621082e700e155c62f385e517ad55be4bf84212adb0b9c2f38070aab30e1caac47978ad60ef42f28796aad71084aa744e58a5a15ac27255698d723262ab3c50703ed556634387ff09fa5562ab2c33d177d494e17385e7067a494a3cbc5370f2d558e16c9250a15f42bca5b5333870e1a1ca7083a109fa4ccc3ab55618bca5392aafc5370ad60ef4272869307f5557619a81d70706557427e9104aabb0e0c0eb8335218a4414aa98756a69714b49a5555b8d0e075c1c486a3254a4acc4018805236a1e8434a830f06c5554619a91c8a3475544532479789ca1e5c2f987730fda468aaacd0fd0d31555e30f8430aaab11fc3c455538f424b62aa8c3bd07a5553e23f8460aa9b150c1f184ad08291f2e1db87caaa970fc42855549867230029ccc56b0bca4e643c985f30a0a1fb48ce51478922451aaa3c68729c155162f1805922594bde3b892f707f5550e2f1912c9f1f125c05d862508810f4e7c783d31f2913fe27f86de9bb7376c2c88dd4aa8326c493d89caaa7f12d4073553da25a3072a9dc6030ccd54e625a89d4aa6f33bc2f28cd2aa6b0b9c2f39252aa67108442d5531870e3272a97cc9905ce2efaa96d52518ad17862e1804b0bc154ae1c18c56a9bb274489a94dcaa5349ec6805527aa4e32b41c38cc8aa4f0e0c1c48d00aa4b0cfc85a55238b4216a430354d18b5216cc34794d08b6308c42d855218b4216a430253a1a74218122d5c5a30b56181a977c52d25dd4f2e04593ca8fb70b8c3ed551f8bca4a92a8ec04526154a9634386a30712491a1b3c6250cc108b625892a4845708ac1168366aa3718347c155198a7a45b2845c6252115424684a904f0ca64242a8bc62505c602ec74f551587ca0d12221c7bb0ac510fe21f85490885544e521834117790f5e20583d68643051c1908302a32b14dc2f2848f23295446343818124c1543e25a8430aa1b034c230550b9f0a3ba40cc8dfaaa130b74832550785c626a2689c52d0a6e344aa82c0590275505e23d9416aa070f9c23a54eb8d0e53aaa80c68724c153fe2e69362a9fb14cc2b38677253d53ee1c492b4a9f31a1c65054f79196233c010529f891a0ef494f858489ab11c423a83e309a953ce2b1861b29e553d603192b8a9e718fc21854f18bc6105aa77c56727c54f7e1c493de80af01d402b54eda1f2070a515c335067e28aaa75c18123c153a62f29330930717942f38982a9cf0e0c62e5467a8ce527c5ba512d8a8612b489654e5870e1ffc27e90fea4a7075c92947d58faa1a6aa6dd4db1ecd44be1c3912f29bf274489a94dea9c70b7c1d354e1870e44142ac9130a117422c7c247d38fa21f4c89a877b0d564cae2a5932aa25f0cfc89747ff8d0e0e1c1d291c70ea615643ff54df870e5376959855924b1536e2c89046a1a70e0c0c0947121a61cc2845c591211553664e8913503f2156495954d78a760cfc34d525f8a76497aa6ac1d7070652623edc4970176189422186610efe1f6a9cfc68718d916c62d582330b624e7aa69c2a90b3a092aa68c3b709b6149a32ec6250cb9382e2d185ab0c0a50426ffce0b0bd637faa67c57d09b2027a939c54102ce49ca02bc0e504ae04ec02b83e709950be617c814c9f733ee4a6782b9055640caa67d06d05664062818d06921560abc81854cd9d42138c7275013a0260aec156902aa027416415a9012a99716742d2860a829b06240a654c98a1a14640e254c7831a015aa62c0e5262b0f9498a54c3896e4a92908c511242153061f28056a9170e1c1c28b42a6bf022ca45935ea93f0e0ca4f43db883610542e483daa3e7151c0e181c5011e0d428dbc52d236d277624b849308fa277242dc4d70ad61b7a42cc85910b600828aac847108a008234ec6430bca382a038c62b00de197c27c91550fa101be34391f2800301bc00080708d2f1a5c27d869ca24b123c2f29124a81b0eeca0654bf86964c4a436c86d10de0082a5ec18d00f2070a8efc5370ad60ef433b91dea977023c1a581c0a7bb0e3c9ee52b181da12c495854b98d0e1a8c31592e8a96f0b841cf54b58d160c0aa59c543095a164aa58c20b0a2a164aa57c38515bd52b6076863f08e552ae315847d0cb952a626393e0a94f12d42c985110a2a11bc2b08204a94b15ac9cc54a38b5608c411985b10c820b42a50c5e70bca2872a4fc38516cd43ce1dd94889f4343cc7d0539b8a664e6a90cc53b24314a0e2999282a24b14ac89247938a561e4a8cbc531232d34be2088d2ea863062ca185407813a501a949c5290aca4a4a8c5c18b23150f2e29f83caa93b1a8c1c292b2a93718aca0186aca6ff05849bf5499a29e07e28c5c21123150d1626c834488bf12041ef845e88d7158c052846aa1e31084878549783ba15fc2b1549583ba0812a49c20f0316072489f91b8a9231084a21548f827a04cc07684caa91b3b940cc8f80a91716a42d0860b04fa181a9a6c47d2699496e1da83b924b5522629e9160a90f0ee41db84b501da11baa42c3b507721304226547d876a0edc2d485a10a8613142098415011a181aa32c4bd1b294f6e0d48526a147428c82e864921493bee7788f2706163bea484c0d100b204ca3afc9091249)))) (q (q (ReplayFast.packedGroup 6 0xe1ca6c80d124361b2a22dc43b01164bec0eb8383295a4594aae957723ea19dc3f78ad70ace116a8b2c53322ca15a455c51658706075c2c387a90f56274488981f9157203448b254ad8a66467ca56832f237a05f489489d10f521e94b03d0bb15ad52b6adc838303ae2b5c2b295fca5f710ec2a392fb159a20049b6923518a94bee21d85330a8e022c5ff919f295a314425e960b0f5617cc62a85652c0e0cbc8de81c10a46053c97d560b8f4a42ec5745609839e15a4afe5607959a1e9435c87b518b258163ae95a0a95b10ec5ff8547011652b40a7936d1599580e5d982e718b152b629985670b0e1ea44e894bf264e070c35c817d295a07dc0e78acca95b14cc2b385870f5e1f5c1c086b718b22ecc31484932959580619a8c0aa9cf0e1ca73557985ce179ca724d219a421ebaa96d5792a5a57fe19a8c02aaf355e421d55fd8fde0e82abcd52d2af252fc0a78ad126da31d2abcc33d176d54b663a8533189e56e45684d218fae52b221dcd210876541687d8a3c9a430cfc0c0843b21f6348456891a7839e4412690d0fb070e28ae35d8c7a887710ec52291a7087628ac29d833f2a0a44bc0c08c45165e055c0e7921f0e161c344e8911303ea07ac0f380d10ade02b469084bd0271541621d91a70a760604605956915b253be17089d6a34f0dec21d91a69a170b9c2f38d0aa34f54b45224cc7a16a331c1738bd08cc315b48d3815922b110eeafe94ef087628ac33095f9144e47d44f9466187221ae433087b50eba5414abc46618a661e9485d85870b1627fc2b38660abfb0deca7755fb93a253640fc81cf140957e61c38a4aaaf31ae4ad08a46a9df10eca778a2aaa0b0cd451354efaa0a1eac88987a913a253bc51c81d7070607e40688d1d13e602348b2c56922c9541629987a52176161c4ff856722d627eaa77c7b50eba55e451c54ad8bce0b9c32f53d1a56615640fb526f87c652b2890cacb02b62caa330c47715b6121c33086b715a62b5429092888cc318fc8b58b10887728acafc843b0d9614cc19f86350cc249bc2639120a4df1e9485d8b2aa24314cc19f86350f521eb44e8917d2a0a073c56f466183021f8c8b5814f243e1ff48be8b1b0f5a53ba21dc43b29de1e9485d8ad708b745ac569443b867e1ae4afd853303021ea43d587ad0f5e2744889877b22fa1f5c90f81a3029e01643f195fd270210ec56984bd05c208b49e88f6c8877060419f93810aca135c299917d034601641c88577092614cc31282e12242198431485e30d6e144c290868324de10642858ad50776116c21d55fd83022b5c0e785692b3957eeafd94ef0f4a42ec58b916b164d57ee299833f03021eb48be921f029e1f8c56d9381192557e619f90b52bf253bc3d290bb15ca45ac57455f9867e14cc3d6917d243e053c3f1833f03022b349c08c54abef03448b24a2b98ea28f4afc8a2b030257dc56855f9947a0dec19f90b5189d57de9c48c02aa0b0604a8247b381da1ecaafac14f038157ce197869aabe350e401055ef8f5657b688987b0abd749cc010520b829e1ec20d0c1a1241648a288bd267222d4a2ea6e92590e161e44393928b033957a601d8174ab2315bc0e7870b0e1a274488981f52b2207a2af3d157243d448e2559122a3b704e40998477095612f402c8c6323b6317aaf2c181270231929eaca5f27aa3352af1c5e50bd62f7aaf0cbc70e1e2932686cd0d093212046924d0d9a2a121c68655df811204f2acdc3372b3557769f38132abb7356c15a82bb201d57661e8844eabaf01fc09955d58302329c93d8ce8a733123c9cc55d3809e0082ae8c5e30a8e12f420d55cf874648b40f655cd8ade470aae5ce3b22b5572608181eca63f4c7c0f655c7a38a5272ae2ca7d25650be60ef82f8ab87037c09955c18a9207b2adfc08302d60702992c44b264956f691695868fbb13044ea45998b321f72ac3c56f2b0d1a9635282f2ab77030409a55b987064222adbc4c308a9554eaa983a0ab6b02fc51f550583ea068c0689504879f0f3c27b55b389324602ad8c14f271d2abe59382e7155d56be25f8592ab5b0b6416f82e11309244e0eb8912ab570b7c1d155a981a204eaad3c2e10cbd569605b81ecab4718341aa8dff1f05568617083a6879b0f3487c93ed2816011a8a7d14f03ed567e0f6959181a24c7e056813888f311e498f52e188424b8421e46358a660e1c343818129be18d43d4959121a156760f691c103e9566e2f58696a7b30f1404593d8ab33120c32f50fd8a2e158a685d0fd0d2d2faeacc8d0b0bd62faaaccc5e70bca2f8aacbc14f26d9565617480d32931564e2538592a5cf13144ea4621a5ce1eb2214c5b508520a9c31055918a9a161a9a7c477098612a44d4934f1911535606994d4ab1f19dc34b558d8bca313a53cca79091612745374a799286120c4a34a7194e229e42428948aa1f1304a8752d989fa4b62aa9d553220947c6abf82e923e1562e51e83a72afe1d5aac4c33f243d4ebe28493aeab0f02fc0f655858a6e14f497b9584a687034c210934303d94bfe1ee92feaaa71d5c27e9552ab0b45b438d91c2ab0715bc05c82e903da48b41d35581a46a07aaabfc5e50a6e1e8497b85052339551e05984fd2a8d4cce0a781c282bb0b9c1d340b38ade073c19a8687070e4cccaa390c5226219c433a8185030e1d4c3aa87570d4244d488987a10d5e) (ReplayFast.packedGroup 6 0x183416c8f6e8d0b01c429b85eb175a073c19e868517612f9e3d487ad13a21e8491781f68d0b1b0c03885370bd62eb40e78685067a54c42b487a517ce1ea43d587ad13a2444c3d0869b0a12567c0fa4be788ee2eb40e7833d00e217ac29b85690f4a1ea43d587ad13a2444c3d087710d362f962848505116307d4458840097632ec41d04bad80e22eb4342833d0bd62b7ca7282e715b52eb603886850d86585456c833d0bd614dc5d68ade979f4cdc3ad4bb7a18a2ec688293af0ead2eb63438a830d36152c99c4a838d0e491a3dfc383070e2bc2342c68500e20fac35c860d0bd60cf47c183510d760dec29b85eb039e0cf43df87232a5e56e4b0147bf867a0e041c1952b0f7e31624f7c04104851a1603886850d7217ac1f5860d0d762b6c4f7833d07022b643dfd19b0f7e288634192f893df0e447c446858d721a123dfc4991a4250fa342c33d159a54d456d445b87062b321abc07107d6116c361860d0f7e0d5c51194a11a3a0d547c143578f7e01c41f5845b0d86183434285370bd60cf47c1835713de0dec0e7833d28d61c8c1738a89239229624f7c07108b61b0c19e85eb0f7e1a145018bad14091efe03883eb08b61b0c3068685067e1efc4f781cf216a286c5fe8bd50bca3e0c1bd835693df1efc19f845b0d861a140388ab70d0e537c3f5919d15651efe19f807107d6116c361860d0d0a17ac8e980671f06434c1ab837b0d8657d4666445b8f7e28643df8a45067a01c42f587bf08b6073c34285370f4a1ea43d689d10f421a6c28495f903ed1efe038845b039e286c34287bf13de2fea50dc33f030214dc2bb868729be0e1c86887eb0e1649642a8869b0e62552c39349ef80e21a1422d87bf067e06040e7853700ce068c38589d12a6207da3dfc33f216a06042b4863527121c3c5d8837b17a9116e22d87bf13e522beb0783a08f7f1a1403887bf06ae22bc8978ab6915f0b647b347bf8f7e2ac431a8ab68f7f474c03390d306f62bc2342c6bb00e20fac3df88af06ae1a1435c860d1f0617942f58a2317ee4f1c5d748b180b257da457c37b1a3a1efc03886b9116222bc038853713de295ca9a8a8293df06040338cc7240d22c629b95b90f4a1eb44588bd3143617940c092670ffa2f3c0a795b2916315a43878a38915f2f4485a8a208f7f116c03883eb0d72568a342c335067a0cfc50b445b867a0cfc4f7443b8a6e10eca1f87ad0f421dc434d85050d0a0fec200802b0f7d10ee24c8481163d01c621d845b288a1aec87d8bb700e231ecaff8c6f116222bcaa38c0280e310ec22d85450d7643ec0388089176e073c1a594bf0392053c0be8c7b0d0e0e1c0fb90d10e4a152c8df4be398f647246274bb788b643ec568407188b610ec2a28593096a11dc87d86c30d76511403881cf17c60cf4a2286bb0d8643ec2a2859308ee12d403881cf17c643ec36186bb176d2f8e5f48be517c62f9c34383870c561abc40388090f0e1cacab39178976f31ecabc8c76975b0b9ca724071961e2aac5858dff16062c1419e807088b710ec22d8bb727a252b45d691c72c1a586c461808b24e60f3497d86caac23037c04f8132a797022c301941125f7151c04594a927964fdc04c87caa38f2eb42a3808b2c2d2eb6b088ad92c36073c0459217029e58041e583cd049254c41a88bad237a37d479f817d04ea471a5d6cbad25f62fea052c02105de027c2b180a50269584617c935f11861b2ca96c08b098e486c09e80df01ca48f490942f982ca0be2a56d3d108762edc22d960d2a5a0deca56961b118e230cb08552d88762edc9e8845b2c1a0deca96961b99222004605552d879654b45df54cf89b215f417780210ac6533c0528132ac23022c93983cd2c2152b604594acac1b2b649e8cbb7087658349e887a50f521eac4e891130d9658660e785470116486c9e580d1015a07d4a2b817d26654f469e8961515be583c8628ab8ac2b0e1c56f560f8a66583a9e8d19f2c2a0cbc8de8adf15ae05f41c390bb0f52274489a93d0ac2b022c2a3919f2c2a585e1a591bd0a464fdc365561595be2b5c5538687070e159485d90730f522b6ca6c80d12435583621d8bb72c1a1e943d591130f5227442b49597039e151c045959d838605f4ace560d88b60decb069613866a2ae2b08c0212b87533cae1560d976e10ec35c960c879b151c0b683ccac1b14cc045822d15b62b54243858b2c1758143da552d8116097419e83511bea07040b682491e7e09d47b34bb798ea10ecb0680892a5a2b4463d8bb7070e0cf4b05560f8ea61d6cae2d13522be5712b06c43b2a5a2b443d287a918f60e1ca6c80d10f4a1eac889960b065e07040a79163a2c6515ab05d13b0f4955763439110aa5b10ecaae952d15a2300c4008c72aa5b1ae4a9694bf0c1a31dc5db85e72beb0b9c7b7555daaba54b60a7952caabb13cc21d552da6da2b42a62c4d906e21f848b054ad831a5312720c133027a034423b846088b710eca96845b18ae075c0458ad9295a0cbcb0091bd0382467c0be814f192244a42b68e40a95b0e0c0eb8547220a0e840be87550386444c0a7915b0ada15bc648916b18fd4bee8628687226245963aa91132405116e21d952d011614cc22d92fb22ca56e419795f526d94596045955d0aca159c56b919f22ca0cd4a56555da2822b7aa56d1c9165645ac58d52fb959a1e9404587a918ba)) (q (ReplayFast.packedGroup 6 0x1e949b688010f521eac0a78c9713a2444c2a0959c906f44c4416d165074120ae0a38827808205e2412c3570876188c38186bb0e8a0224038853707d61ae464c8e0b181a233cadc936d100231640a78c930a8249cc02b95c3265a13d41e894f68e8b0cbc19a93132b2e302a381c7450e060dec0f994e7072e0b847b447458e0601c421d83570c460224a5f814f233e073c29b8745288a1b0c6408c930ade4464a524745a6da073c29b9531193a3264648856d03d61c5c38d81a5226a53643ca92b301a252942aa813b269e31fa381c7030c461aec21d8357297e053c8cf81cf26da32442b681eb22261d5435d837b2a562eda381c6230d760d5ca5f814f08764db4ab44623904a0cd419f8a2706f620ac21d86230e0620944138335067e1d1417081cf0d0e0e8ca4c87530eaa034489a9113293a4acc357854b0c5607b452980ad096a04e2415c623104a0cfc5254827867e1b0c52348258e06188c21d81cf00e214dc41288270bca2ec2413c8250d86291c0e785371436454c0a781592a3234ca412c6c3070e209452585e5104e073c29b81811056055c90f938f0e221b94393871b0ee61fdc0fa81e7175a4672415c3871821209e1bd94e6904b0e1c65047038c46517c3814745870e331c51b47038e8a0cfc21d862314960e1c5d38335144e01c41bd87028e8b188c21d80710e8a2094b048a44904b488450d8c9c8e8b0e1ca739531149606049c4837b18211c0e3a281cf0f4a1ea44e881f7030a061c283833f2bf603443d687710f5617cc8898569066a49148ad883710762a240f6931f005a024c26186d90e0629da3a2c33f0f4a1ea4afd8a59067e20b441581cf0f4a1ea44e881f7030a061c28380d10f5a1dc43d585f3222615a419a936d03da4c7c016809309861b6452887038e0a2fec0b146238d7601c43a285e50876073c1ab825d0a6e03fc5f98335067e2e9c4128827144e15a43d284990f521eac3d689d122261e843b88cc7287607dc0fc840107f614240c3818500561a5403486e70dd2093c38180930c46515a663c38306f628e25f9c0710e8a179421d81cf0a6e2ec4038843b0e8a22c429b952b148a06041bd94ef18152eb606880ad0a0a04cc09c805922f522c62f281cf0a6e15a43d2849923361ea43d587ad0a1214144e891130ee222c23a2c6bb0e8a55a25d3c33f14891d1621d86b9148e060419f90b52712316422dc37b181910ee03887450876116c56d8bad174e51142a2859308ee12d456f8ad326ae2b525d3c45b15b1015e04492730a821aeca4793ed299e063402b445b80e22fcc19a8ba7198e14dc5f287b50eba116c5db4bf388761d1403885371a422b6c2f2919b09322f9428287ad0f422fcc8cb8e138cee2b5a690c0710a6e2e9c8cd8be50a121ea44e89129159a331e1bd8ab897e714dc2a092f6974f1d1456d443b97a227cc038843b15be286e0c085370aee1a1c1c394df14361fac38585530ab22e9c34d4be7a71e1d5a5dbc2e1074510ee3a2807108762f9c5db86bb15b22b6c24c943f233617943d787d70d060e4435b86292b4d2fae24c853723012f9e19a833f13e12ede29b8be7140627d44f885e5176d2f9e85a8be70d762baa5f3c53717d6280c4fa85e517cd2fae29b818117d617948cd84990a0a50fc3d487ad13a21e843b8938f2252465c1fd814f09c646045744beba16a2bb25f4c2bd1ee110ee3a2807117a210ec5d6c6bb15b110ee4f983090a6e060421d87fb074a0b8456d443b8a6e0e0456d85e5233612643418505287e1adc3d686290c7e1e843b8938f15aa465c1fd8bad09c610ea5f2c4990b152eee709919c8e8b2eec19a8ab906f61d148cf86b90d862b7c56b8ad928c62b325e8c33f13e52eee3618ad90d7258544578ade97731facae287f4940317341ec47458d8601c429b85770d721d14597953114024e440c094df14361fac38585530ab2535c5d3c73125660fc49a347458d722b7c31a89f28da70b1c3334685a16a2bc21abc685174e0d5c19a8bb885ef1b4c3a282f697730dec5d143578d0a2f440388cc706ae1b2ca2285450b2611dc25a8bbb17822f149ab8bb897a32f4434286bb177d2f465f487a50f5227443d687710f56444c2b48071198e073c342853717ca2f025d3c07107d6331c3068be90d0a0d5c0f98d2117a248748e38ba7072e3e225d3c33507d617945d38bd317fa2fdc8cf949d24f651142a2859317e6200c402850717d611dc2f987712abd487635d956497a32f4435d91c7039e14dc5d885e517a647245fe51c7870651625e8c1cf0a6e2fdc5e885e507062ec2690ccc717d21a141ab80711a420cd45d98bc117460e0c2f2919f238e55d28e9cbd3248a2ff28e3c7a50f5a1e8429b81cf0f5227440fb85090d2a07e406885070ee21eac889856926da4c7c271847707f546fe31490d38bca4952868c14f22b534865f487a50f5a1dc43d591130f5227442b48071198e073c34285372b722f4c5f2c5e5233612645f24cc7998e1b0c3428bbe998f2fa40e7868506ae01c42b487a50f521eac3d689d1222617cc3b88d21066a1ae45e28ba3070e53648cf81f701a255d42838bfb198e2ee2690cbe90f4a1ed43ae86850d7248745e24cc789864c7a5fdc48d2abd2ede0eb8383176d2f9e24c81d707062f9ca1f4be98d0a2a9a5d6c3df287e1ea40d293008d0b1a1403885eb07d6) (q (ReplayFast.packedGroup 6 0x319a1e9c18902ca070a1b0c07100ae14cc2b485870f56444c634836100ae31845da84930a66161c3d787d70bce10ea1b0d20b297d0d5e2f1847b095e2bda0f8c69b0d2a0c6c0f5407183e201c4381805706ae1b0c87d84c12306275428883d302ee2094632815906c23b94613848324e23082412cc1d06c233521e9c37b00ae1c0c1ab807121f61aec26089d518be06040e7883b0ada0564636947311610d5e381818100ae0f4c412835691631a1c26b853b030215dc945462382b213a21e9c3d30e0614ec0c08071039e015c41288b112123094680833902ae1a1c90f86230e161c3467e89d12226130c0fa80d1027202b40f3490983024ddc60048b1830222c48b58cd691634ddc8b58c1c904b0f4c0c0805706f62f1c1e9870300ae51d4910435786ae0d849b78c2486c306041b0465982b21ec21e9c05718ce015c03887030a7606040e7856923121ea43d587ad13a2444c3b881f50d7203440f68c69015a476a1b0c33924610d5e67a937718450686007801d02e501c602b80710d8643ec0d08a6114ce297c24785e50d7629ac1ab8a63096a27548d143578bca123c21083df0c56189432c41a180ae318402b870300e21b0c87d86bb0342317c29d81810aee31a424785e506ae1a1c5d68c63096a0f4c1de8c6486af123c67d83bd06c20f4c25a8cf283431c0c03886bb03021b0c02b8357034233a4672868724f6329c311837b183d188e29d833902ae2eec90f41a186ae01c435d88b106f6015c36181810a76275425a870321f60684610953719e60ce40ab8687243e209492f41a18aee015c36181810a76275429e87030ade11dc1ef89090bca06843118c2a834314ec0c081a0921314ec0c081cf0aee341461386870672055c90f91d10e161c343cd911327f648046b748b193aa12d435d853b03021b0c02b8577116224249cf8bad18d92426679927b1951068619c8157243e0684412c05917e5188e3438bac86af01c487d834180ae317a0f8c057147501c602b8a3b0e06015c038835703e20d04633853b0e06015c8c487ab0be631940ac94a518c10d06381807106ae07c402b862283e314ec0c081cf00ae0d046718d010ade49ec656837b184a0ce40ab921f0e1a444c0f843418302015c9bb8c0106f6073c0c091890f5227440fa80d10f5a45f43b887ab22260d041f580572baa1ec42468c8f029e13dc1dd91091212209402c92b91eea3d2c15c8fa2921334149228cae904b12348c487ab0ef615a402b8133027602b425b8789189a491467943418a76060402b834119c6340466b927b011a32b41bd8bfa8683060402b937718020dec1a047fd813e03321a0c18123121eac8898057068220921abc53b03021c0c0e7805706ae1ff45f08ce319ea05641de94a50fb21e443cc80ad13a21b940fa890903392f8602b8be09957015c63347fd80ae1ff46334c8f891a45f43b887a1029e2fac0cc92b923291ff68c487ab2226015c3d891890f5a1dc43d59113039e1ff42b4853b029e066427b83bb03da1ae405f8ce50bca126420147fda3121eb40c087fd029e2fac35c8c6886af0d5c381462398ce060438181cf00ae46243d487ab13a2444c0fa80d118be0234311916297f7309419c8157243e2fce2b781cf0e161c344e8911303ea47040f4435780ae0d5c6338be1a3121eac88987b10c470564632435780ae319c02b91890f56444c62f83418ad2073c8e187e280e30604381805717e60d041f586230ade0d5c0388bdd2a023402038c70f0e06060402b807127120dec5d2435783020d5c5e3d52919590d5eaf0870f248a2f821a0cbf328be015c381853b06ae2f1c67e8bdd19c6335c67a84c7068205646554bc78a761c0c02b8c8f00e2073c0c091890f5227440fa80d10f5a45f49c081a319ee016490d435780ae1c0c5f983570a7601c45fd8cfd19c6335c2638bc719570604ac8921e97f7060402b93890ffa053c3f1837b18390d5e29d818106ae20945fd814f02b21f8c41d4bfb8302073c3fe952722a52fce381805717e61ae429d818117f617946558bdd19c649841a08067091e14149064cab8ad21c3c5da4bfb99fa15a438786b917bd2fce02b8703039e2fcc5fd8cab17ba338c67a85e7068215bc0ac9116995701c4af24c8fa7aa0d045eb4bfb80e2319c0c087fd029e1f8c62f4bf383021c0c02b8bf30d722f7c67e8cf706824e025f9c1810e06015c35c8bdf19fa33641a087fd178f053c3f14bad891e440c315842107be1e1497485510a1529de8b684f70a7e4422458cd0524f632ba41dccfb24f632aa412ccdd24f632923d1c48119dd1d1662f922318c91c0e02b8ace8c4733a46688bd92a22298221dc2dd06cd0d5e0c0834117c249ec5e340718f462ed202bc071104a179438186230876073c1ab853700ae20eca2285450b2611dc25a8745070e2ec419a8c0526ae301a3a2c1cf1822321464788010ade0f7cac28c9680af10ec03888250bca190c38183570c4602240e7853707d615f435d874511622ec446388c32c3654ac26c854124e6584402b8a1b029e05b4a6793eb01ca02b409d81e708ee55fc38d4a1b8a824cb427a83d100412096381862308760d5c0388537104a20eca2286c31902328460688c9119a02ca41dc089039e1d1441d9105074205f4284875b22be1e94b0d8c9d0a824ccc41b483b839e0e1ca988c110ad2) (ReplayFast.packedGroup 6 0x30348958c9291ef109c87e84749163127c2448c8a904b095ca6347c7811e43b232ec059038d188626c85ab8af6475a2bbc3d109e9146e06992fc89d314cc2f28be509321eb4ad89180894b51241df443b8ec61f0a1b3c2e306cd0d06171865c8353109c252932e826b018c08e40e7a33216d2070c421014b034c981405780ae01c4052944506820fac21d80e10112039c47c88f7184a2f742f58337026a146c0d481b515f613a404490e1085646bca8d451ba88a2f7419b85eb15f613cc274ccf5095f19dc8fc91bb0d2d04d6044944517ba0cdc47b88f901822bec8dc8239063e33d42a0816722d9039e03880e1011210ec2578059068214dc1f580a500ae16ac28d860d2bc6039c24c84e9026a15da28dc07101c2022421d85ab095e0d04052805709861154600840f0f72146c2f58bdb09ca2aa228dc537159e146c7a382bd1f3916ae1a085370b5515de3e38aa889d3308c85d85770f5a12ac3b89229184112be1a0805709d22422217c4810c425102070c0a500ae01c4a228c6701c210ec02b8c01159e04d62728c6481cf22c457e40e180ae2b3c02b80a5068214dc257807124e62094217814f02da03842b495ef0b09038623b84990f462bf447e88fb084e112407380ad0042038409a442fa4e64c4c908832f085e286c2b48ace943714dc2c287ad17d631a2217c54109ea0ed423b84990f4623ec2178a1a9163309c2728cf6909b1264941482588760d04038805706a20704274c14f09d22b3a3d1c4990f451f1e57c87038cee4d9c886959a895f0d0429b80a500e2130c25795df0b5702b428d8702895f0294261843b068201c402b83510382053c09e8537015a1124567443b80e20294a22805718ce01c4257808900b202941a0853707d6015c21d87030c1a578c2b485870f5a1dc463484991f2a48a42558c6288772b3c35c843a8a37073c2b487190b0d12be03880a5288a015c6338071233e0d0429b80570a361c0c0e785690b0e1eac3d691130f421dc48e184ae8aef3e5422884990902109c67744af8a6e0faca5f81c10c1a0cbcaf1869b0d2e14146328c69093212bc1fd451b80ae1ae421d870289d314dc41d44498ad24ceca2b4361a69213a21a0c071014a511402b8c6706c202941a084bd00e2015c2998acf039e15a42c387a90f562744889920b011647cc0be95a903e90d860528071288a015c6338703039e01c41a0808b014a12f41b080570a6615a42c387a90f5627448898449029e515c056813501a207d40be8509237a209463444498116151c1e984bd28ca52fca5e81c3242205f420d841503ea16ac1e480d12b7600821f2c48719a50d861b080a500e2130c6d983410116151c2bb884d274e52a430193f72bbe50441e484490f8e145c28d83e50142158a426c54701160d4490b91bd0a46062420a83c902f115de03883410a8e022c05284c31b66511402b83d30aee1ae442688f72a59213602b843b86f610ea2bbc0710682151c04583d3014a130c6d98057109a54b21edc34b2b7d0d86052916b0681029603880570aee0d841ed80a50a6e22c46718ce10a8a1aec361859309ae33a46728477096a1a1c66f83df0c5653a496348b180e222c42a280a50d76164c23b84b500ae2eb455e8c6c975b22c402b86c318d11e4e0a787928f2f19dc3cb43db80ae3184052805700e20f6c45889d5096a275423b86bb0a8231b46348abda6ae318a458c361195517d607682d487b70d8402b86c318cd029602b80a521f6317a1b0c05718c20d841ed8581014a015ca7e8c6489cb17d485d44c78bd60cdc34d43db80ae31840388581014a14cc02b848d0ace0f6c2c2436180ae16041b08c0087b71eac889854122da053c3d88ace814b015c0528c66859718ac9789178814b139402b834118c20294299836100ae159c1658c010b0e1eac2f991f918c90b2e2b3807106c202941658057273e022c2998afd092616143d687a1157a2eec19781c1029e2f82165c08b098e0f6c9d394a90c061f1c9d186670b9a0b2c14e43db8a8e0d4490b81c90a460f6c021841486af19dc9cd40a580ae31841b086cb00e20f340459273279601c413e84c7079a022c93984d90a8e015c1a881c90a3e06341ab843b115602921abc07104fa131c1e6808b24e613642a3805716022af44268357014a2b821abc6870ace14cc9ef83572ab5139602b8c6700e2015c272808b18bd139602b84e518c120ee2b4933c89cb14cc1b080570ace1ae44588bad18be20ec2c387ab222613940a79457015a04f423b8be089cb159c29984e50b0d20ee1b0805715fa124c5e3814f10762be25f0cc01250631925e3c5330ace124c2c284e580e2015c98991f3065e13925ddd1b715f113963d687a10f5617cc6008c650cee1394a068696975b015c2b3853318be24240a78703039e161c3d487ab13a206948899457015a04f409984b101a207d42838c6308423902484c4f300e122c6038836106a207040a785670a66015c99e8ace90774a0c55e436180ae0d8463347458a264c221b0c7030ad20d8429b85870f5a1dc43d083eb00e2467c02b8c6518c24c741de848d029e52fc5da85eb08061d1402c85052be60702257c4e31dcd0d8602b8c670e060d841a084af0d952096197834b20e62ed2257c0710ad214cc2c387ab22261ea44e89618887731b49228c4c86c31c0c35c805706c2))))) (q (q (q (ReplayFast.packedGroup 6 0x322c3148adb0ad2073c3d291f50f521eac3f78d21181a27443a581a5222626ac9a9837b02fa3164a2c83a303da151c63b82ad279e117a352cadb0ad2073c46688c90d6e327c1c887a523ea1fbc62c87a90f5630344e8874b2226467c9b683a303da4d4c0fc8c9302be054c04981870db61d0c15683650d4a0d7a9b2cadb26ca327c3d287ab0be60dec60691f909e6324a8bfcb630a26327c8bf94471925519e2b495a4a8c71af46345447a2da565c56d517f8b022d8ca23917f01fe1af4111517fa88e327c29986830a4214942898adb039e26ac10d8c690f4a20043d587ad181a444c3d0917f28be071c197834b0d362f042f185eb18ee106c25e95871901517e56d9597193d45fe045808918ee2f0419e917ea8b32b6c3d287ab222614cc2b495b922b60cbc19e814f1782515e04481c6a88f327c2998adb0ad2073c8bd87ab2226511ca24d5a51355511e35e8056a88304341d3543f85ca03a44d547ff83020cfc3ff543388e2322aa08c0e927b91bf637e875a81030f240408414a587062c96151978b7a465a8e0c42123821182a06c6870d5d4f8e1ca86b6a7bf0d2c875c08f21d51dd63ba8586a7ab19dc19c92eea27744ec8c453d189a245ac26953cb817610fa9e4c38318b54f1e1859080a76b08d41198374a75f137418247d58a6e1f529d1c2df10394e6ead69395a72a2f7c1718980a72b0b6c16e89c6a6d70cd44d6536587063162982d3051e753eae15a8faaa60b3d541588e5e80a3095c0289304a6af15f4a79534f8d0e46da9a4d60f07454d1e0ed8204a3cf15b48f3533d841e499299dc28d28f54ce601385bb07ee138c1e0843b0be106be0df81af0a4d086610c93c8a66f062c1099494a6671a1c05053318a762a0a5e7cbcf07454cb627d9336a63f0cf4abc52a7a54e16d298ac0fb08e3129c23852c3842615148d1804f040d4a66299929929391fee3a987fb0fde44d427d92c280f3063403c90eaa6231a1c19f91309a6734cc7c487a8a6134d9435b5303867e4722980d1132b0d4bf61c38cef22994bee04e9374885f14c41ef842ea30f081c8c3820c8f3f0ec43cf47618b8a1d8297cc43507ea0efa3b0c4e30f921a063b086808947138c3e487610cf91166323845909454bde28a805280ab0c4418a8f4a80a7015412d80530a4d4bc6062809b04094bb666b848519d94b861ca863f01f64fd28d5c53923554b760c581c9292604a609492c783b20812957cee31c723dda070c1a513a2073c07046dd8ade5464a44814f07764b840f3467f831a083c071820488fb022c2a383c509e212f41e6841502ce1f2c06092ae87530ea41a944758282138c33481630dba19fa216c42d08e90b2e23e82caa58b05140f1529ba8fa231a942c44909fa4a12945c53327294a160e7929b28ad49de88987ab0b1149c6299929c8d63073c358526f842e43ea930d1c324bf50cc08d42559c7e1cf412a859705e544362de83f70002511c1df40a18a6617942c1910d0d29013e0e481c5009e00d40504249806e172c1245255a62602246f08298a48f137c26c81789c0302ec7005243831608449da52318a8205b4a76522f83164ee2913c18b227e081409d81d92371488e2de85c3077e1d8c399521da3f205843cc872103cd486e27e85070801485e29c8507032e1002687c4891a1d4846906913729394836299858aa417069489a823aa40314ec19f8698a3db053ca8c51db9f7a3f6c1358fa69de73bcc18a8fe0a3af0e64abd90b8a3a3055c3fc40a5834a274405251c38ace12542c451c1a44e47da8ddc14502e504d624d81348a0b0e6402b423b88c608ec28292c4a34b46243da875d0f56444c3d4874b0ad21a8c1c281d506ca0e8c895c2ad03d9119e075912a88cb18dc55e41fb83f607e428385090aae156423291b108cd468e0c5821304154666006800b06de0aa42d68304a32f0fdc1df5195839e453a8c1d1ed23030764a49517b8ad2161a8bcc14f03324ae28b2c0cb2349458e0ac87f89987075c1c181f88f470e1c66140f981f21e8a699c1d70d46490c2c54cc3a26a27446994c2398460e241c18cf2984732a41c38cc280cb0b9403244f98912308c3d484f880f701ec98a5143a9ce519a895c217294d344e2998d12a23b14aca5251198a6e4cc288bc47d26ad441624593109e33136478c4d0f893e126c68750fd87ba141497684749f13075c89a89d10d4649da773c3870c5633ba705c387192d13e606984891a42162c2a6854909f207e496e950c97770eec5dd4db38c7e34026b7c387223934ce0fc81fb0ab2140a690c4890b12308c3d44d0187221ada67dc2e1193d33be4e891350d5a1abc2ac914294fb18a455e47fb870e1d4c3ad87fb226a457c53e850299c7172c670c0410495331e1e7824a9957137c26e8302991f18fc55e45998b3219ea615c6af0a0a526a055c2a501551e8e213950287cb0f943d18cd887cb12641f24c25a2be1cac9f1854d24b1308e0d289d101a607ec0fc850725092ee63ab95a08f8f552451d462f8a662ee2258c4b124dd17f61a587c681ab0354317927c8bef17f42fb85b497f7136c9b54bf383620a7a5f5c49f0b152f864de8bc78912334a57ecafd137a127c66c4bbb88a6115421384d2975b126c24089c095fb126c24c89c69387467c4e14abd81da12ac238c42708e1286e0c087f092130cfc51c48f98a66) (ReplayFast.packedGroup 6 0x14452383dd07c631dc29c91469c6f1c743be871b0ee201445238adb11f232048b58c770a72018c2428e3691f315bc05c955481cf039c64f43ed82fa51221c5c5750ada135c0ea92570d464dea073c0b30d8e31a464980e700a2291c19f86bb0b22163c65094f90aea472462c944900a2291c19f852f15b605642b684d702fa148c3f8870b0e1a1b943cd85f30fee48ec34d83bb07da178c2098c7681cf0144523833f0d7632848e480e6816726ac64c80b3192623e44d58c9921ba0e2c62c8adb00a2291c0ac85690a6a16143d6917d18d20894a4a817d23071fc464f48f9a1ba324c1c58c5915b601445238159193e0ddc47c438b95b6014452381590ad214d49278584816732644d590dd15b6014452385690a6a16143d6917d0ee202cc62c838b1902232e8b58c7700c6327c3e6d2b9029e066c0ce8693242d0e2e56d8051148e15a429a85850f56444c0ea93ac816726ac0288a47193214d486e8adb0ad216143d587ad22fa02cc634838b257e05f428a8adb00a2291c8b0916d0776053c0ce92f300c61e9e640916b18ed02ce64c89ab21ba2b6c0288a470ad214d42c287ad22fa1dc43d591130732089405980e7a7ba3162059cadb00a2291c0ea915b275a053c640916b18ee53d464f405180a21e9c8c18c0d01ce32843e68c990166327c5b1955122ea3162028c7a715b601444d59183181a232c1098c99193e0cd43d287b50eba538a465c7a700a20e645b1822301671e9c0738ca1070e460c60680b30ea6431464f40b395b6073c3d380e719420e1c02889ab2306303446688c913a233bc0fb81f90c5213f406880d3191611c464080b3193d038e38b9113226a1eac35584fb0b0d01468c18c0d0f4e039c65088cb119e327ca7c833528be32642a29445043a01449128c810b2614143518c7716c631648ef818b227e04a499b8c9324e6038caf8545fa30630343d380e719422b6c8fa955107020e1c62c8b6323ab07740c5820f040d01468c18c0d0f4e327c19a80e729f232841cc88cb119e1514a22821d244a32042c9850518ee11dc25a8b630a6e477c645818b227e04a496e8c9308420f7c1a8943924e64ba406e94f70c520e040718a8300a257742f182d3280e0a728c1c7a701ce32842ba8adb23061f3464c91d518b20754351945f288a12d46408c8b0842467c6498c9f10b6200ca4e545f8f4e26ac8ea8c5901ce32841c28c9f05be571a8ead1d50f4e517c16f89aaa8bf1e9ca358b630f9a326410e945ea3ab0be43e68c990a8a460c46588cf28ea0874a318b6303164cdc89f812901c647540e15463843a518aa3ac7cd1932460c3d380e719422b6c4d5946b16c60e1c0e7919f28ea034c64584a7190202e46498adb0ada573aa3acadb039e11dc0fc87290e5a1e1c37d880b023602e464084b9094e31dc6458c9f07be54342aa92b2a8d71f348b98c988f9b039c3d38581287d18c63e68630a8c71e9ca2fc505193d51660c59449871e4afa86ed0dd093631daa23d41118b1460e3d3918301ce50fe1cc86caa30715148c189ab286708742c951838f4e039c6508adb2306084c5b18387039e50fc640944713a233bc0fc862901a2034ca1954478f4e039c65083870ea656aaa1fd18304262d8c56d80e719421e9c9ecc56f0172073c1c3936585be573a8c1c5450b252f063638c988f4f0d2464c86a58d8e31a21a4c6a518d21e9c88985f326ca327c2998adb0ad250643d687a10692086c8c193d9193e086c8c18adb03d6053c9898bc1066e49a29ecc1ed279f3d9c263c2bb1f090d2607394f923062b6c1978349069a1a6c6068bc10bc647e42638c932b0e31dc9ec8c80a6cb1e9c8898adb0ad2460ca2453438106071a3d3cadb0ad21eac9a189ab0f4e31dc2c490dd892a22c486e8c80a687086c3d58adb0ad2161c2c4853108ee31dc045813aa3072b6c0e781d516c6462c62c46a595b631a40738ca123063164352924516c51a9656d86a51356232c467818b04220e3407d80f501de4f3445880212462327c649920d0f5617cc8fc926986fa303291bc0370381460e1bc8c688f7b053c8ec46a595b615a40738ca1193e03a45b187bd06f23162073c0e728c50f1e3d2833d23d5039e56d86bb193215a4352818b1196233c07384770b121eac88983c71356083c99e8c5922b6053c8ae8c770a6204a40e0832f0e8748dc84441298316083c89f812923710f1e56d86bb193215a407384770b121eac88983c70d67316431dc1d52b490f1e16f86a503160e4c95f80d115b61aec64c856901ce11dc05b925e81cf2b6c35d8c990ad21d0c62c80e70d4a062c1c992bf01a24cf44d5918301e30b7c92f40e78d4a4cf44d5818b07264afc0ee88cb119e126c4588c7701e203dc07384951901039e1f185470afa109c0d486390d6618ec93484df01ce00841e380850829497e92f8588a3071a943a18c59267a45fe69089aa8e872b6c35d8c990ad21a940c581d5193e14cc3d287ab0f6a444c3ae81ed22b6053c3a185411926479c6068d211356083ca5f8bc1067a42241d38381287e082a690c0b715b51d0e56d86bb193215a464f87a50f56444c8ad814f03aa07b429986a51196233c3a180b713551d0e1cc818b041e42f48c181c3065e01f4844838101b91a9635286bb19311b6e0e780b908fe4d0a352c6bd16c6517c634917f16c64d943528c9f0c7e)) (q (ReplayFast.packedGroup 6 0x362352c623026a053c56d8051148e05646498c9f2a3232642778c69067e45b428a853b0e86001a311c135029e2b6c0288a4702b2324c64f951909de001c5b18071844201c2277c051148e2b6c09a815724d104d609a8c990d4a04d464c90dd15b6014452384ef16c606040e7838703ee1c9c8be918289df014452381351932001c10b8c9f067e4724a23445b870e488209ac13508b611862c086ca826b118462c845b18d201445238581026a1eb48be8c9f0fe2286c0be8b6303ba0e4c8c3446180a2291c56d856926e2456a22dc051148e2b6c9b88adb06f23164211c56922b50fb625590d681b31b5437980d887c71e440d28478826b0144523918915b5001e0288a4715b604d43fa915f231232643f685f32226001c64f853b06ee348464943778ada188a09acc9f026a32643638c69000e01441bb8a4683a70cfc96c87f0826b074c0038adb00a2291c4d585690a6a46243d585f30c4604d464943dd82ae0ccc1ee81e70e36444c8be87550336044c1d343dd8222043c1cec3a723fa066a0fac7ed0fea1fdc88987130eba07d20e9c19f15b60144523917f03a61fb488981e7029e0564a8c8c9283a7074c6348051148e327c0cf800706ef480435d94f883eb055c19981e72882066a0f4c5572529074e363819f95b6014452389ab1932459c3d59113033e30340ab81d1816e079a0cfc19f00a2291c56d8c9922ce1eac88981d106ee31620e8cadb0ad218ec4d5419f83a201445238adb193215a48b387ab222626ac6348225033e30341bd86b2833f01445238adb22ce1ed43ae87ad22fa1eac88985350ad2055c6a981e718b20ccc0cf819b021a05f4860839c83a301445238adb1932459c3d591130ad226ac5b18197839e569205ac1cf275902ce0a781e6800f2b6c0288a471356001c5b18181039e02cc0cb80b5193215a48b387a90f56274488991e303e902d64d58051148e065c0318c7700b202cc0038b6303a2320405a913283a32b6c0e78051148e02e40e88c9302b214bc3ec805f07761c5caa680e11915074656d80b90ade073c0288a4703025224a8c83bb029e4bcc8ec87250e3a38dc0fa877d1916034421e841f21b5065e0598adb000e2d8c0e78051148e06044d5819719260744640856f0172074ca4495190776053c97991d90e4a1dbc386871d1c6e07d40ce877d1916034429c843d07c631dc20f90d883a726ac56d81d1190202e42b780b3000e2d8c0e78051148e326438c916683a326ac0038b630166065c6498051148e060456d916b18ee14e40e8819d029e546438a8c990ee24f5a0e8c9ab000e2d8c0598197192645ac56d81cf00a2291c0c0870b22fa27443d6935d03ea459c64580d1193243dc253951907ce4af4313419795b6073c0288a47030215b40ac852f033a1c2c386917d13a2444c2f987ad26ba017c8ec923b22ce322c0568c810776326421384a7089d02ce56d800716c6073c0288a47030226ac059819719260564297819d0e161c344e8911303ea041402f41979356001c23b8051026a326429e8593016b1b1c10f40b395b6073c0288a470302018c087810918ee07d4392911300be324c09a916b193232043de951880bf15b40ac81e8800f26ac0288a47016a324c0cb80b300be018c02d810f000e0f7464c400780a2291c2978adb02b223344648495278615b488985f303d248ec0e881d30b8a001a1eec051148e327c363867718d21aec606833f1942472410cc37b18b102ce0cb80b3135608646348bc101f622c210cc051148e02d46498adb07ba086462c43dd816a324c64f867708b5065e05980b519260f7464c81970d8e31a40688051148e2b6c0ac89ab193e0cfc0cd87110df60b7c08e4219843249320cbc3dd19321a944d58051148e016c03180b5192614bc56d81590ada2334464819707da1c3488985f30f4e48ec2e284ee832f26ac0288a4700c631dc02d805f00b20f7464c80b5192614bc56d81590ada02cc06888cd1192141c0bf81970f9a1e2c3cc923b07761714aa68c8b08c2108421180068f9b26ac3ae872128821e9e0f38ada87db01445238adb02b2460a1eec051148e02d4649852f15b6056405980d113562334464936725261ed42e286ff07ba02dc1f644ef815e07440f543ed822e1f3c02f806300b607440e9800687bb2b6c0288a47135602d464993670f56444c0ac84ee816b02cc06883ed01f602d209ac49b092a1e9a05ac051148e326429a8adb135623344648c8b11624f448b387a90f5a1ed40d2877122fa1bfc8a3814f07ba32048b58c7700c6510c1ef9229026a045c0cd819d0f9a108c23182810b76173c2f680b502fe060c9b443dd80a2291c56d91670f6a1bfc3d5877b0f52069405c842111f2553ca48811707760f7463b80590a7e10528a3c051148e2b6c45891670f5a45f43b887ab0ef61ea40d28c8b0a6a1c5464088f929220eec63b88cb8a7e13d238ac0511196291a1f6d4892a32053c1dd80b315b626ac8bf81e71c6e03ec6454219867e327a073c485255902ce56d8051148e26ac05980e7291254641dd814f193e14ec8a38c5903ba0864634833f07da079c05c8c8122d6188463b8c8b00c612141ef871503353486a8c814f15b626ac69081e687db0144523914718b2077410c8c692a32053c38d917d07da1fc28a3c051148e1b1c634833f2392437635d8ca087c7) (q (ReplayFast.packedGroup 6 0x53fc72f404d800a0ad41578c8b009a024479d83271cbe32847b74091800a0abc6458f3b009a00141578f6f0122001415a82af1162172c6f0802b0b824d8c18483231ece3b7c7ba8f65033211d2048c04d000a0abc0488df31aa23dba048cc8b000a0abc79d404d8776001415a82af191601341f583f707e602441df8f3b064e18541288243006e375230ac2911be5024679d80410656397c6f98f6d025a03140098019012205e40db91608b2f05e40b983c38a8245821dfc005055e3b7c02683f307ee170400282b5055e3dd42718e5f1be63db47b3812d0d260c6c46684330d02442a142c61519020f0a026c005056a0abc645804d1e76397c128830906560c9c7ba8edf1ece1a4c142425384e21652026c00519160134015825d0b820ad41578f3b1be60a2433d82911eea3d3c7b386930ba22d8c129404d800a0ad41578c8b077e165c2e88f3b1cbe3d3c14382891ece37cc7ba804d06120c6c18793631dbe3d942cf86cc877f09742e08005056a0abc64583bf0d9e3cec72f867b1e9e00f46f982871ece3dd434993390be23b7c3e1832b13b10efe12e86ef0b8200141578c8b04a61c243e187c50ec61bb41df843304ba00141578c8b1e763d3c466828901fe51b46f9470984ba17042f88f3b1e9e0a1c7b386931ee91bbe2e08733181a1cda367c25d0b2a001415a82af191637cc33dcf3b1cbe3b0401b8c988b2b17441fb802b0b82488c2e18625289d0a160188760809b1a4c2e0802b050a01341df862505e319ec3ef8594809b1d9c367867a800b0bc47ac80051eb617040268c8b1e720c9c3848291052637c44648f551ebe1bbc45887c1193d1c267b18327048609441228009001a010401b8e5d0b36167c2e58edd1be210e47af84e30ed61c24138825b1e991c265d4916b17550bc60028f5b0b8201341f58c8b1e720cbc3848f6305e2090c1228041006e172c76e8df126423d7c18d82850332285a3e0c7c31dba00f44ec470999163ce40028f5b0b8201341f582f104ba23247aa88b1007a3d8c9b185cb1ebe194c34985950f861d8c39e8edd0e1237c4046808f119a45ac0bb473d80621f22178c2f1065600c476e4005809a0fac6458f390b9a01144ef824b04ba0c245238f59143a37c46a882891ebe3d547a685b90ca617442f787c1064638fc39e8f631eae19a40024a1d948e3d6450e8f62948f322c79c80450b9a0c9c1254a1d99163ce402285cd13be097402683eb143a3d3414588c91eaa3d7c45886530d2616546f087c51dba1bb4013819918ed28766458f39008a1734125830913be097402683eb0096287476e8027033201b4373825506463d5a12ac14104a928766458f390b9a37824ecc7630e110bc61958edd1ec60bc43e4476b862a0c0c7ab42f19ec60c8c1938f570c2a3d62026c04d1be2322c79c88c91eaa22c401e82f12902277c1218f5f1eb60cac19383f705063b747ac81c103322872178cc8b1e722324458803d1eaa3d8c2df804d1be209741788de10656172c2e68f5f1eb60fdc32987090ed21f1464f8a470b291c2601583f70782465c270843302f2006470d42f184ba322c79c88c9116200f47b185bf009a37c476e80270dde3d6c8848a0109c2331c1848323064e3d5c7ac81410cd206640b187010e1209541788f4d0cfa0a2c4ec46ef804e09746458f39119222c401e8f551ec616fc64987690ed61f143778c9f1eb2066430a8c771eae0fdc1918f5f1943172c9b14c9f84ba0a1c1498f4d1ebe17441fb86530bdd324e0138c8b1e722324458803d1ec616fc3e483f71ebe172c149824b1eb20c24191819908ea3d5a026cc8b1e7200dc6a88f5f0b7223247aa88b10ca63d8c649825d05120a447a68f590ba21a4c2f687c11c7e013475f8c9982424cd2649c0371ec623244588d511ebe277c1218f5b06120c8c19583271eae3b747ac866900621a4c30a84a322160fcc2198f5d025a2332645c2b905663d52640c433019531de0368001009203fc99a8ebe98d323244584c598ed61bbc0364c0d8ec61d441df86250bdd2f061b88e2296c751342f84adb95b602ec05f893695b7251405b89fa935726ac05b80bb1631291e3498f5893b31a4c7af49ab93b202fc4b248f991f239741558e5891f30adc1568f38919b232406588b09193232415d82b51ea923267b082ad1ee122c672f8e6b055e39723f8c0d3039e02dc16f811b0dee1be405291132b811f6610e80568f9f486c8d547cda6321fa23dec3db00411e9e0c583db06964f7c0e481c5099e01dc0b2935a8f230ccc9c4478b870e33ba3a1cf971f2a19147cc47298ad2075438ac0b728a51c46396880b0e521e1c069862b0475140e40187250d46140c89443e387c6447236ac045281d1ace112822303164afa311c3871f124532231c089026508661ef848508c50546299848102a2510c0d287870f52201c2c2854b25650556244921082a314cc34385550a924e1209ac381227903c62b2929881b3073c8a783a30a121d4c3aa91352226480c35540958ad202dc078405d82b248ea028cadb00a2291c09a8157181a086431181f315b604d40a78051148e056464995191932327c2778c690f4a1eac88987a9034a0cfc2b4916d0a2614ec27b83bb0fc631dc0aa8151000e03fc46688c903aa46948448ca103da0e0435b86290c7e322c1ef8481085e117c231805d012a) (ReplayFast.packedGroup 6 0x22649af915d0bfa21b40be9128911f15a40ea87a50f56444c0f5814f076a232c45f4877824a4a6c22e4835841e062c645480d841e1f960c591bc88bb235c09288ad116e117441a8815118e0144663885d0a860ba4388857910521aec40687e490bb0cfc92b922d235120d645f81250ebf14fc348c3b522c1163635d88c6899724ac71e8c8488bb22dc008801f0036005c8aa8423902a0d762448728832b1a8c1c2862b0e01049645b83b51d121634092835d0846249c486853117ca1eac889819510c9108e09283b5078622dc4568e890b1a04941ae83b508461d7c27b8833067e053c227d38f1771108e45b835d0a66121c2c588b706ba1eac889844f029e1174211882288bb0cfc274842310a5113e1da84f686bb0ed4485892d124a14dc240858b0f56444c43181958ad2504c8ad41258b1a3a2409289190996235c6899521116e15cc1da835d12162494490891507be135c9b38565263a0ef494f94fd0f521eb484e86910d26228c3b885eb0f3642141fe888f032a0d2c41a435d8b1a3a2409289190996235ca9088b3076a179484e88b5077a22fa092c8ad0b1a3a2446b8125123e34341ae857f076a00441dc801f0036005c5fd8859039a1e942b487ab22264b8c0f6435d923e0d6443b83831a66248c2be8140824b22cc26b858d115a3a2446b8d132a4222dc48b885d0aca12042c287a90f5e1f5c6fa844f10c615fc45b83590ae60ed41dc85af0b66007c00d85e508a6113409282a905c22fec77990151d9e0c1c0e6845d207a0d743bb444f876a00441dc801b09a6113a6fac8ad0b1a235c45b885d0902344c2c287b50eba20fc1ac83b909b6007c00d8383218a210c0f180290ac521762c6885c9af3034c76b49178b1a245a645c395276d245e46381d5116e12046bc8d549227083c9db458d8d76163243cc3b52911163674488ad116e16344968933293a4c0c40488350e56245c43c87d91225245e499892d2606245c41a458d8b1a235a48bc5791cb916361ac801f003616340f189078af22fea3f2cdf510fe0e0ca929595107a1f64410458d915a3a242d785a90c8215e4a9088b70772136c2b181cd122e1a8ca4e862b0b1a200c10b87e50ae60ed4a429489120e240a48bc9110bca22dc24188692a420ed400883b90036522477d80c508a6322c26789171d653bee1da8217290a245c7c8480d831653422c6d49d100e1f5c3c388050ee218ac343857326063bec1ef84830bca30348528dcf101a16342c891189df70e1440d82e92b8d3bce24191ca9227244c40e4ec79f3e3b1c31580d310413a263618e88897f0ed400883b9003612fa744c8b3116e231c7448cc70a62505c778c7ab1dbb444c75fc1d52b0d3a2645a88b7118e12042988cc703aa15a42c587ab222607b46bcc0ad1af139760c5854529a1391610b87dc9c7f132410b89d49c7b0ed400883b9003612e42274c0d891614dc2f283df181912fe25f844f818a113a71bc1d50ad2459c05b8718852b0a54778830f06263bca6fac1d703aa20fa36dc0d30db537c61c694309b2b42fc6bc4d538022007c00d801710d9241e210885b120d350e351862b0d5934863da875d0f521d2c0ea838506ca0ab41d14cef866616620aec33b02b9331e008801f0036005c8aa4ca18afe07745fd42959de23bec18683111fc1092614a8248920b11dc6ca8904816b444c05a4c9f857a3ef264cc5691aa5324eaf381e6991702fc05b89da99034c043d54c7780820cac121473d8b760fdc39e4c2b86460dbca694425893e1ca21f0c3df07c21092606d10524512eae74b8e7505563a225d4c6a3256644dca0c45dd9aa237d2029c2150afe03a4a0893bf27722d8c2af81db0a2a149402985a50bba0aa416a4b63842a03a4a0893bf059e0b5c0ed9262948f08cc11880e9071a0b3a50ec2172821285e0109319268d28062f28a82873b055c1ce49d98836105c1e487ca8feb0f7c241862b28064b023e7c0fb25411c4e03185e5093a46743f987f50ee61c4c3e748cd82ae15b49ea48b184c241223f2c5e51f3d1f863438335106d16661bb805d0b8a16623efc6a30e011f262b0844c8cfb19f48e147c18316083c8bb476b8b0e13f4894476189161d823b3d135034a18ac2458c2a8ec30e1c0fd4733831603a410244ffa97213fc4014711870a571a384c381258507ee315871101a607ea380d1c50d591bbe01d917102e914e629c91908db702e472246cf81fe4592340c1cf0f6238f40fb467da1be4eb233dd0cb06e918568058fa70626400a001cd51000517b68ab819c88eb3884707825f1c09107601a92de87ab00ac8cb4277a00e09dc7fc42f380860f52178c5410afe062c921923129a24c620a0c01b003e078c5fd40918ada458a036c56f0db500160e791528003322c00282af00023cea026c03f1a8500060268005055e3dac0488005056a0abc2e6804513be3784125825d06120c8c72f8f671eea3b7c7b285bf0cd205040008f6d05e23dbc14a828b1be63d3c0cc802704aa012c373870100da058c1f584e114010bc60a086690b7e0974328869305e237cc1448f4f0ba217b4179841d0f850bc6349866907f20bc2000c0450b9a092c18489df04ba112c1eb91092616512c4668f6f07d613846f980ff0d2619f40cc80010dda1f92048c04d000a0ad41578c8b01223cea1dfc03f0fc20322048c3271ed6)))) (q (q (ReplayFast.packedGroup 6 0x4d8c01b86d50d620a7ca8584d10db2523400146d993ba206c0ac8c34808b0a549b18045006e1b5435881c109a21b643828a3f0f06055c7728007103719543238f148f072c445898b151632257458b848b25b51c1626887050f06056c0ab8625164d1e0e3a1843708723cb23a1ce531cae0c3c728470589a224f44f980b91cce29d423f89dd1a4d1b660e0950b15b639aa266c6c70999182e33484a2899b157c26686c501460aa42d2859d01d203ec16386070c1619267b986d90c9219347ce46d99ee219147b7460b930a2fdc5f886d8899b157c05182a90b5a16942ce838d279a03d411380fb01d20b1c3dd818b0c161c141d681c1006600dc01c830708a6133433389cd06fa41bc3a18bae8c17062c30587058a8e02140e146db9d3639e415c8eb68abf0e342bf82090abe508c16b46d995662fdc5118e3717a51ac622884d307930f2422945af863a0c5c82744cb8b3e49aa254c5690d610d768d0852522dd058e2b481d50952058c4d3835d16be0e0c3f786db07461ea43d589d122265724661435d8952058c4d381d50ad20d7464b86a3070a038cad2435d8952058c4d38a4306ba18d464344a983aa15a48c487a90f562744889915103da2d7c2d78c970952132c4d344a9a3121ed43ae8c95067e0e9c2b487ab222607540f685af192e1ea44e8915116be0d749d682e9190e31f402884a925c11a9631f93e282c7290c0ea8569117222f43528b5f07061fbc1d086db0f521eac4e891132252330c8ad81ed030a061c049802d0db21c140b1833519291b6e3d28c948d4b1a9441a8c968d4b15a494c8c9489972b5c35e8c65072a20cc52191890f6a1d7435c84cb00a119661ca863f01f64c2231ac63f03160e5407d93e3041a148494645af8d4634822c6d22116bd132ead0833f19290b2e0bc8021031a43820aac2d9078d04961a5945681fb03f409286c51159049607e86c301fa1e0c46b83b909b604940aa8029059607342b142cb91ae22dc3c180fd024a231c0aa88dd0c6a0e1c299918d0596211c40a8829116a24148cf80bf1aaa22fa165cee11029055646383b502aa229443484e526da248c0a7815709ea150441e41558a660e1c6ca81551086226c0e78c8122f5055619a88ae824b1ae407ec1550d4a03f435e88ad01fa1af43c1815511ae015c45b88150916004400f801b002e1fc48aa40fd81fa1b2c1bc812481fb05542d785a90d76190416588cf0f0607cc46b88b70036005c36389010c56015c07e881901a63b22165c78311ae22dc165839910c621a402b8761101d0b2e3528783073216bc2d486410b0207cc46b88b70022006c00b805701fa0b2c71e80c70b1a208436d84ca8b1b1d8440a42cb8732015ca908ec70bca24443b0881a82ab19642c688cf0b5e16a432088770cb205543c188d7116e0b2c315892b0b2222dc46b878302aa196443b85af0b521904165862b125621a40f98011003e21b4a9089110906179441887d910f220f40ba892302b23cc2418c78303e622dc00d801701fa35e441042cb83e60b2c495859110b621b448842cb8d0e0e1c3b0929710121cac34381f30d961644483885b039a07dc92c8507059621b4418881b288a240a43bc155115921b6a3e83a5043d216e1f584830bca5484852465982aa22b446b8533116e049446784870b161ed43ae837b11320cd4ad04349816e046a0aac6c7118e16bc2d486bd0c820e643c188d7116e14cc32c8829043605542c587a913a2069446e81550692146c40a475f8bce0b7432f46598a661af40c086590ebe216c8bd87a9034a44d446e88b30fea233a42dd5210ae64a44431886910a618ac34383df0f0a373c2854659908e14cc8bd87ab2226196445f47858f0a20143fa47838f06354a419c18b12251e0e650812488f3122404a41e588f21e0c3bd856f084215cc1de83e310b6079421e41fb891607ea0fcc1cf03f120760008f70902302ec75b465d811643b2277c059085d118e3da86ff022d117635993dc8847096c1684415829e1972092c125115105060318dda824b235c66388b7024a108c29981d50ad2117424385850f521eac89a9113097e050420a8569076a104c0f59413117d105635e883c882715a48f24141824a1af40a088b7084611742b48533090e16143d49135097e1ca441043a58a8e0ed41db8413082a023ca914141916e0494211845d0ad214cc24385850f5244d425f821b0282151ca32808b26be50d41a690eb08c64c1c0be80d124e21af443f4141916e0494211845d0ad214cc24385850f5244d425f86bd12220d6409283a508ba1794a90821b245e35ec0a044bf8d464b5a22ec3a509de0492211c8c70d8e04921d2c6c5024909f617483a482ab1224243881c824b235c09288ad116e11744198155198e07543d285690f56444c0f5814f097e204413e8422897f0ed427a41558022007c00d801722aa231c25f86bf02a912fe35f84be9067151c2a1853f118e2046008801f0036005c8aa87a50f56444c4149257117d12fe361892b260620ca0aacdc304fa0554436949d1006444c0ea91c9067a223440893ad097e2212436cdc304fa0554361892a82ab05542b492991042224417283c682ab203c0aa886888bb235c09288ad0022007c00d801708ba21dc8aa85330022007c00d801703aa1e942b487a90f56274488981eb029e223c8e692571052) (ReplayFast.packedGroup 6 0x3252221d0c90885242e0a292c506f605e2483c90712163ec415a8e7692170af41598e8a920f3ac47f282b1204d24164d68c9b0e52316a45ecaa7067a2b7219dc8bd1a3a0cea481c09f1c350cee19d8a4891f323e4481904106163f22481c319061e3eea480ce95061e3a8247cd04f1f7a0c4c81a48f7a076411c1879062919f0d2c9a148cb83ae0e0cafe48bfa912452ca8c41098212042c0898dde821337cc0848ec0917b2ed468e8bc2917309c401285e0916f15a493b81e6882334bc20885290a5e2a12459d3f902ed22c624c917909d122be29e93f8914b08c411982d0914705840ab8a649137002c95d489182b62be2447c33902b619dc793488d8b924582442c7a922f521de19c94048e7b15a47ea46d182da059c98d45cd8da255cc5a1450d83aa479c8c98a4289b705f49c444a38e961d4a21dc4df275d1066170805087f30e3c98d42858d460e141d09131265a1d6a12ac40d2551091e3058020804f21dc6c280271aa236844428dab048e369c2de88771b0a36bc1fc832706560c8c12a8da51ac6368c07f84e300620a121fcc8771b0a009c6d782471b4e36ac26c825110da0a446b18da509c60c6c3498c3e84ab21dc6c280271b5e36ac1238da70b7a1364184832706560c8c6d28d631b461a4c27180310cd2269c251812d07e636a2123cdab10ee361401380371b4208bc26c87070b9a10346d483f909b64d8c1238d59064e02346d7810b04a90fe626c88771b0a1c1c013840d1b5217346d580371b42352c088923f048e0c9c0468daf04ab369434989ac804f21dc6c280271b4a0c9c12a83438526463a12acdab0686352c12a8da08687368469e828310ee36140138da5064e00f41fc825110da092c91f82871b5a358c2db8daf1b4e367c329873d0ba210ec2f74027804e36ac69e88771b0a0cbc1a18d630332143428c81c71b4213646d7869314fe138c6d38707083222166a58255857636b2013cd3d10ee361419783431ac606642868519038e368413f84d9004e352c12a828b143e36bc27189df1b4d0d0e26c84df00820cac0bc42559b3e012c0128da1021a09fc0cc80690dce0d0c6558da3061a09521a1cda104fe21dc6c28309064609546d1402790ee36142e58d3d1b4209fc01e94810496378414583090646358c6cf8da3004e066412a804b0dce1d2403482df0685106e25e81368833136428b850d0832106c225951c904f136426f882687f313641fc461b87ee186a43fc38f06e921de6d082b91b590fe61f583f707f2369c9928da880930124083806a90db00ec923485b89ba137c183837b0605136e01984db09be0264ae943f5821210d41fa4831abb6356c15690209053576c8254825904a0adc15d82ad1f6d209640d8e7b05563a4240dc2af057239ba3c6c2b70576365a3b2c319278d15ee1b4829488d315ec28b84690ac512467558ead086a3aa222ccc37185e12444cb43f58b820fd43b2878d08b11feea668e988f3f2eac3cf8fbd055a3eba3cfc2b70562403a3c1c8f926091c167a08f3b07363cfa1a4c2e306910f061fb83c08db30e1c3fd462d8a4a4bda30dc02b24451846015910c82030094080460b80ee209202ec52f00b917062e092f88c13182461543778a5e0dda304c32323311776a4380fc8b8b02a4aab456ba4b603f206ac62d01a902be1d880ae8a37122c28d43618a5a0d822afc33d1a151336296939888eb15ec47b4341892e0d021b3c49706cd10de53c8a70879315ac9bc427b8a622f9213bc535243d09ce04693f684db0e1ca394267865601040b942198d5246c410c4261892a498212fc0332669090651b8159159501165e0861a80730ae415d8e58804709a4133847480070eb4001838d16c5000e01180030072032c0228f371e9e09cc7a84045808a3cec1338f3e808b097c130904b057a3a5a011c039008a000c12e8007071a2d8c04382630552008c01b82410c3a1b5413781c10c221694191825d13be157c33294cb07d609b413b827b1ea209fc6f7427b9ff23fec77e900109c6544a136c0cb064609744ef822904f60f24266866904da411c8258e97209a41142df84370ba61e7a136c26d1be5157e703826e899b413c1368e28879340d41368e1e84f7099c13485dc84ef09ec13b827f20123bfc8019005201616fc30542779c2e384470682771bc509ee7fd8efd1fee400413bc5c50c1509be137827721aa0a0413f8e1484ef09bc7078ff90506401a137c26f04ee09a41358e3084ef09bc7108271209109be133826f04da3892132c27704ca476c133826f1f8909de1e4827704e609ec7fe43c99f4e3e941408fa884cb097c13288b0807300e41c6826384664f340438227002e03d48774039899a000c12e87bb00160aa42ce85a508a611441e489df0072098c3328608899b000c12e87bb013a37a42ce85a5071a2d8c062803f006600f422682630cca181a14dc57f0ac61464103404586120114001825d000e0eb414a40878466002c00d80a321dd011602282a9071a16b49e68304808b006417f4007848a090c2ce800b0551000e3dd838d279a157c16380a301f603d407482a9044e16742d285ad099a1b1c06893cd06fa0c141d686c5008a021c9b180370d62000c0e08a33127627c45178a2d14620b8c8fd4003a6c61ac401b950b00062b1c3128ac08007000c003408785320a6c04386048007)) (q (ReplayFast.packedGroup 6 0x47c2428986f22d5213cc569093217942c180a125161eac18d92f480a70d6c1d683ab075e0de41be805305120ebc1d593cd075a0de41be82ff279a13a4562850d052a48fc13c86d50d6234343a18d271a7a50b2358c16102ae2952286cac5008200e2274c57f04c613a4158829510da509a274d3cd045e092c2d082f1a63243ba144d3cd277203a44198a4705fe14549fc8177052a0bc4424813304c60a2416742f1807a4d8c2d080dc80a70ebc1d5835b075a1af436386c506f20df402942dd813e4dd2029c4e900a210942b493cd05fe0b7402993b9277e03a441985150ac24fe40bb8411052a48fc17885850f56444c28642f188ee124c24c93e1089a31ba16ec2dd247e09e413384f7135a269c447893c84f308bc92180fb01fa09e498c42dd91f20a5416e82e3029e25f44d688130d62062c17890eb134e21344d046b1852a05cc562803889d34f3464d82ff00a21a1c2748a4502ae0ce418288cd04c6324436a891089d3230c463922f24860bc4a839319192223e40b0804119150d6e363835b15b112464ee8fbc885b075c1c4874c86b70eb41d586c70d8a0ebc1bc837d11ee0d6c2168339092229d457684e915c63e148b5862515c91246216819302ee223c54e8a3115d110b65778a3115450d6e1ad87bb04c6021c154829b1c462b144248add0007021c154861d0b3a098c3dd8339085a0b04001814f1bc22442216c339158a4f340c9820b0a2a148c9fc842d02ee1ac414a888f1626134491f89a701761242424c05301d2575a1add3cd00a20d6c56e8339060a20a4425884912ae037417f8ac5807600f414a435b85c62072182d3cd03260ce46e98829060a0b8c5fd822f247e099c01e936309ee223c2d080dd134d0c161ad8fbd060a2af62cf936291ef0eb435e83ab0d8e1b141d7837906fa2af44f993cd031648bc6f8924301f603f4a51804f0a8e134c4aa8d0f033e0b8c24f82ff11ed2af61d683ab06f229d45664a798a8234ca53aca31152129c619b823905ba324c7de474d8d4626543a692b494631a8c0eb8389132a1d3c8da872b100646124cac36506c60bb453a407d875a0eac36383af06fa2f946a586a300fa2b245478ac529f60e244018809236a30941b289f1054629fc6858cc70d2629e46a88a85038101f66a58be507561b141d7837d1246265403e8a31248a2d3a4cac6c70d8a29c44ca8b4d18820b8c1c48f6894e349144b58425169d28c64918be50d46352c1be807d248a2d443d287a90f5644d488992d72582561c5a58629157a2d2203ec6c706fa28c45f28d4b06fa2d341c486a307560eb462192b5100646d41b282a314fe01f44908a7114f2342c3498cc694f329e48294a7f94fe2eba03ec24318ee01f25f4c48f077a10fa491cbe503aa352c1d7837d0d8a0eac35e8be9124600046348d551afe35f404f9375007a4d8c91f80cd0b3616742e583ed0c81248e1be83af17ca352c0ea86c507561af45f4837912461b1c60484d91ab6508c2878d331a99356e0ea86491ab62d4c6258c45030249c429d856922f603443d582d7222629c40f680ad0071356e0ea8d5a97d331245f48b4e9247064c270815902ee357476f8d5f1dd2000415d82b9088639244918eda9ab72fa45a04d55800235646aa8f709ab300047b04d5585563d225f4c6a325d60e243928f69236a0d941578f8a80732fa401c8f49056e39aa5f4cf3b17d2397a6a5c38d0d8e352c1be8a271aaa0df455c4d5586fa302c5f281d5075e0de41be856923121eac889841303d607b40a78d5500060b04105851522da30226aac3af11912096019825f25e10ac641282b09a970e346a54d5381f603f26a5c6c706fa302c5f2837d075e352c6a987291571354e1be818b277226226a5c18b0416062c9dc80fb180e12244c44d3d8f76114a699d23f22c12a06540938314b90a2601b8289048534be15d900c9a4f349c7829023062a406a693cd271e120c3480f4d2786360c3c7814d21861e344a68ecf0105763932689d0191d260aec8194d0d9a1a0ab415a8f129a1b393c1578e549a17410c1579082998f415c157909a95672acc8874c9384a2001c4144c8b9e1a30fe785830f1e2d29d653a82af20ea420c187909a90630e240484829906220a2158c2b1186b30d415e8faa986b39c41598e84975f2ebc7df4c2b9ba62fee7d782af1fb92fde4c282af1df12fc6923856297cb0df41bc8bfe97a7006400680c497833e2438b4bafa0aa0acc8084bab80163eb25b1c09d1c352c5e1878d8c962b06c401a817296230aec7ee4ab38b3a167c92482a8950b172c6f04a7594ea410a53fca7f1fca0aac8134a7f855e4f4a53cd099055e409253ad057061e40da538c28b231d299601b824294470c0417f85ad00320aa250fc2b31e2527766e6900e939b029c96249859e0e3c0415c8eec925b02dc90e49278672055c29d8c928c8319043244925913646ec9d549238b3a4d8a31ec63d0d1a34020b7c16f038109e6020923680fb086c03e81c084eb09d413c827f1f8909d682482751fb5248610d808924aa0a642e5829e869b0d34a1081c08eff15a4ad295ab012a0734068927e88c7118c9b342b1904a3f1c80b82b11d3d1c7e05c871f0efe4b3c9d6491fa7922d9248ccc9b15ba325448bc569122b493c85d4913993642ec64a4911a55e3cfc1898f86921b1ec49b69113224e) (q (ReplayFast.packedGroup 6 0x269c24a91890f5e1f5c3da86ff0f561dec2b782e306823e3c1a493f10c52107c06884d509a111063628c9114aa31f435e8051092646243d5877b0f5244d43d685350ae2325c5af8c9503024a749cb80d10ade02fc31284412656107c2a784210a1643f464348b7817e22da543cc5515ae290c6488a5518fa2a06778918894ab1b1c52a4a75a8de1e12538c1e7241e047a10cc62b043129562198a47992228c60198ad68947128c1b14a23a79a4c6410549f78ad24e2a3b5c0b726c902563d28cf8806702540198994895307542b483830fde0e8c3b581ed0222040c254476b8e2e444c4e887ab0ed51b06044937c80671af401942118422062c3518569192a2ea43d2805107021ea4105913501f64b5c6434033812a00cc2c6c9a7095715a464a81a98f4a1eac889863a80670254019922f13ed00ce0198995012900ce63e809500661af452191890f56444c0ea85690b1a27dc25589a7192e46243d687710f5244d429a86a300a2325424f92c125ae18a46438427035203ec87e91dd18e512ae10a80e9148e07b405688490272037425580fc80671b0404a8c7d148646242c687ab222627dc01989a703aa519a019c4c308ca03f4523821501ba03a401949f796be491464b458d87020e342c6499582c6319204ac09515ad1ef689c920c812b025462a4277898601ca0f0c18b1c561ef2055c0c10856078406f80aa812b09dc1bc899501291ace171925e812b16046328b5f22ea1f041c786b3134e03ec06880950912321a4f2c0830531277619a83a6932b0de4632837b132a1ae464a80510f4a55f4b05499586f6382c64a91f5181124d65db80508e2b127c38a49338d7a325a25dc4bb2a7524861c0892103d524ae3d5917a925303a49be8923818248f2488c523257d09de4888276896348345f58487134e12c458e491186f6315213bcad71222290c8c487ad22fa1eac88985690b023194604833302ae4e2489d827703d605f41c08b5f124307348c3491186f2315247bc49b1c6d228e17180b71d2d15462a888a291d750043c248b985d247aa3c4d56b25fe1e22451c54f25d122461c48d42911f0dcc2e2c5c50ac521363129508907b15d4351856f09ff12fc21084fe90271514109818b03851d96451889113ed00ce09d803302711d3e0bc93e502751d361c7863727e91ce6786904f062a40d2395c541036a45b2381c4d927da1ff2358c6b10b060ae43b246b186160c3ca1245f5863a41022cacd611b1a0c546cd45839ce63eec15d8fd2860b37647408e991d3a0c142ca45739d7a0c54752450d8012004c06644918e7249e20bcc3b902f111f61fb88b888db0edc1dc846d01f910b61dd94f082f30edc0bc80fc875719dc595435b8c6e03f42e3434d8ae654ca182cdd91d0209c474e429b80320034066428997ee3bba131c31b1e9507c626c8562836f09441218037026505e625b846e810f003c00e817880fb05848fc90e32839014e6158490809f06dc92393da800f0054004817880070ebc1bc837d0d8e1af41d680530006013c5658c451896248c51b87a521be001a027c0530d7a2b7c027800300a60eb435e86c5075e0de41be807d0ad24dfc00391130f5645ec3d285890a6224d469d8d350926127c68d8d2308fa27aa003c569039e1ec40f69587029e02b405b88c900721eec91f800708a64c4c4ed407d80a61af43638c9c809f000c02983ad0d7a1b1c1d7837906fa2b7c0278d3905122a1a027c04f199e1cf4545404f8ad2073c14485330f4a2a043d591130f6207b40a780ad09ee48fc01c400380a60eb435e83ab0d8e1b141d7837906fa01f45b381f115e22cbc5998b35009e281418287bb04c6021c154829b1c461434001404f90d2219c9e6818b28620d6c715820b12ce013c24f85410a8e2cac58792830e06053c1a68ab683e307c46678d391a76109439e89eb06b62a2a0f8c1f1199234dc2168a87060a0ce43dd8263010e0aa414d8e23158a21244f284e9816e398a216ccc903aa24ac494818b28620d6c10589e5009e02dc2a08d3102c215b487291f883e307c44998931199a1cf4544818b28620d6c10589e9009e1ca424d85471a3107c621684e914ba20e40f844e986724ddc28486b083e313a49e681f1084a253406e82ff0a1b2b1442444e991d607c441e442d98ba109446d88dd0316082ca18804f06b615042a389a713a60584426435b83164eda13cd0351f960ae483841f1867232647b386551f0901f602986bd06fa352c5a9405386fa014c5f28d4b00fa075c0ea8a8e80a70eb41d586c70d8a0ebc1bc835b00a6073c0f886a3071226543a791b50e56200c355850926a507c61d583ad18b61a1c2168051039e09e462b85690a6645ec28687ab0f5a444c3d087b103da07c40a7831b1192178ca648d832846192213cc28904f2295a144c339279e249a13cc5690a1a0ce451c40538d8a0144029835b075a0eac36383af06f20df414486a303aa09e45b2874d102613a45b0842512da4c4c0a7858325ae4b045ae86290be9160e2b488031012444c2f9915f283a47e42c18b5b16be212e8b58b5889d313a4504481394e2516a13ccb6503aa1a1c3a6884b10262d8419b868703aa1094a2d8a2312da022449082c1026604ec056809d158a09e406684bd16b1212e40983391411204e5b086b18ad214367b38f850ca6195494544e98672) (ReplayFast.packedGroup 6 0x84cac9405f833a043c02f4a1780ee285a518c38702c2036228bc51721ed289628487530eaa44d488992030d51278e1c28bfe923303eca2c4913a6325162120c1610481241630c86690a5e15b435583a10d1233ba467c231045e0a6232dc1dd071e461a104c6bb0cb6326c10488a5a6fe2d92104c65b02c2082464d90bb0f56444c0e842098412196c4f190bb0f6a1d7435c89e726d6568232dc65b181d082641a82088947128c1d1432386460ac232dc6bb0cb5222e1738bc2824b144c29281248cb7196c184856d193614a42c387a90f561ed44e891130eba0dec48f8bcf227a2edc16c888b0d722e7a445c209032615b40e787b126a607e40f6815302be23544688347030e446a32dc2090c6a20d40c5837b0cb51ad630587e88cb726b42b68c9b0a52161c3d587b522261d7431d8cc10cb312243bf4639a2560d922efc2e900a1132e0b588ce84df05642b6925703d6073c5b942098d760822132c4a724d9082635c820884af0564270891918b509265cd8b510b0e0ccc8f542098412292464d936f16c90826124820907320dec8eb835303ba0e4c9da91870cb205f4292818f01fa45bc12b8265054a0b0c9478037053e09bc26542658d6a20a455e830284af07741c9918702fa14948b7818f0322095ca418265099728949c08bf886ab056451a420987320e5410486b70a4a461c0ee824884130824124c4e118b62924489925684130e54270820902ee0e640ee9187031e475c1a982490996463c1818295181d09261ca81dd230e0d4c0c78519276a18fc07e85d504ae0a2c12485cb22024d8c125800b10520b1c499808126ad095e0ee8395276a18fc07e8053058e0b0c152893327ca0a62104c257072a08242e5873f0c0e1a3435b42578732095c1128209045e08f4183c39505524f3407e82f084130e6412b822504120aa61ca86a501f614941054209872a082412b80fd0732089435b8525040e15841ae88a5144600e4065803f089a11dc48242098732095c112820901de18e41bd82a884130e6412b8225072a4f7410481db0c720aa61548d5484af095c18385cb0e7e181c34693e2860f03a412b839909c20c1c4458355072a291c35b947b0bbe196a445ca3122dd0c1e12b873f0b3a0e641ca857d06aa0cec029837b1115095e0748257060e0a2c523c39505ad0c1e12b839509c215b435b90c726121a2c0e681dd060e0b5c146832d029e07ac489d1130f56244a521c39505a9095e31f825694630e4c29292be84af095c1188233072a03a416746b5872607741ba465ba86e0cb212bc0fd06f60e6435a86290bc615f431c80e91116431c167828d04ae0a2c1588923015a196c0ea8c5a91770644a60465b89c210442b68a7f00a601441cd81ed0e3a444c3eb87ab0cb6161c3128d1e911743242218519230d08d62238562831300540c49350803b08d4007801d045e05d419648898c7e03f48a446c9890e2d7229cc539093a485a075c0eb224503de9ac80f70041084610884d18d861352108cc951486084444486c9192228c420884d5016a13441c781dd230e14540be85230f4a1eb43d0939729ae45f4398833f0f6a1d743d591130f5215c4ac38155074e154c5de82df0f36269c1f8827318e5222605a86c918ca2d7c7058a4324423242364c6b909ab0144130cc9509aa098444482110d9245cc5af46c9816a1f644d382e90d76325c7058761190e073c97e83a3293218a43aa80d10d912226130821109aa22244d38c5505d21c4435d8c96911302d45238a8718aa511463e856f043a15140ea888916be062c41a80e9106617749cb820507020764912888b065e22eca49488b873e1d4c3ab91350f4252748ce8d169113511463e821d05ce2cf44458889106a119c074922717ea2fbc23b84fe950f02d45238b5f14ab022410e8545031603a44099307040a04cc1a581d9283d291e0e787d9134e0ba462a83830e225654a4c83a3192e321c06887550c7e1b2688984710d9127de0e783832b9d098610884d5016a291c4fb8a55134e0ba405c847b19220984068945916bd295605a847b0f822d7a4fbc9f7148d1fbe3f78bb693ef073c648899599021e92499c39308b91cb691681e689ab135402846c9a75a31f226aca43192a0844364833f09aa1cb450e89a72b4202dc3aa911303ce055c1bd8c088e5b08443648b5f0d764e5c64b8e0b0ffe53749d887eb0e5a535c405864d28192136ade95a089ab084426a86c88e3303ec9f990da89ab1aec26a46c980a2290c64a8211067e3244b0591888a9f0754ac14081897a07748c380ab0a2a148c040928e89ff1a8c2ba84fe89ab31549818c9689a302d423dcc55132a3242108c0b518c9067e2f392190a12535a05acad70d8a067c108918b16be2954268847b016a31f223dc4d114aa067c10d81cf18fa15bc23d85890f56444c0f680bf18f911ee23d849309aa08b469244d58926123468a40b5934e470c05a87aa895717a4426421198aa08440cf84d5095648bc4d3421184221b24648421180a231540cf84d514aa31f42a789a70e321b1c10847198d7a1b1c05c81d50ade34c438c89f684230844648454f89aa48bc0cf44d598aa2d7c499924509a31b1c648422d811608b20cfc6c7033e2b5a220c0b904c1067e52186c5033d0d063128eac833f3244543844103ba295463e93bf0196269c24a819f18fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x136a1adc5a10b660d6a0ccc6b901e703cca1f416d8316083c85e40f380a203cc0b682a3123e326c2b487ef16c905b6079805b09aa06642a08835193615a462d89ad27161ed4390923522b503ce028805b09aa243c0cc854122da326c0b3816d029e234c3d8863f11ae03cc2498c828f6315a45b28c8d0f62121c93b490f872607749da819903164afc02d84d50a82246407e890d8e8e45b20ccca49193624340cc93c9244106660cc8b64921b29241bd8c9b03324e343c88c0e833350fc64d839900b613544748c5b072a15a40288a490a6a46243d587ad0f6a444c3b8875d22b624340a786a50fc613dc6468c790776121c1ef83fd03325682486c5130a4a11748c348e98cb6063c28a837b27f10e761c0839c8c834d0417785aa898b0874a9c44b9990a12e463d43d7a91212d426284c1117e0f5c2cd859d0c8123567c68f4106263de245bcf651eea0c4c79d4493892622da1bbc3691c710cce1c391d10666055c2a5837691a3269c33e8032914b46e4aee488b82da15da43ecb4f0e7a2842340c7b10d02444c27e892a90f706043c8446f894e109c1c780fb122211ba416c1a525591f960318c7a8fbf0ccc0ab839c8e9307741c787488f4749d44444749a76a4c6a3a3c16702da4c62344c38527fe350a23cc3850ad21a8c071915a88bb0734ac0439d905a0dde89883a10a1213ec8ff4355841e1cca137c20f0ad21ccc41981cd070207ac88987550f560e842c3832f0a621f94137423188de03f20c8cc5d0e7a3042055c0e901560e3c0bc92bf218e0644118802121f224a2118c23104660b3a137c90f2925082602d839908f502461dd820881031c5c75f405b977a11e45de808104de0d5402d854504261b0c2c9845d06ee02445de80810ada306c62381d5070a0ba43ef95cf0c5602e461e84a71871016e0488bbd01020e743a38a5b11d2016c3618cca873b0ddc1ce8a3486ab0ddc5de8b510e8e2dca137c08104de0ddc1aa809105be0e640e891130eaa42e41d3467996a20ccc5094415882a045230bc2e90b331b0c0284479870e073c048856d0ed50f8e1c28c5a873b14bc5de856d18b62354468839c86ef0dec1bb439d83aa1a8c1c292570e5e1c5c38d874b226a1e541b283630d561ab430b86690d1216621bbc091177a15b462d81d5070a1daa048c0911359079619982e12b4218ac51289d6812307940488bbd06ee0e1c0e78081043a51142a2856d0d8648942c98477096a0e7451891e70e2e444c4e8875503ee0e840be832f0392022423c439d9872311c6188c3d0a560ef4773862b07be43c43b692fd0ca60fea1bbc081043a51142a28bbd09c20e6436192250b26177425a839d010f062c10e854506ee021c85e439d96a22e445cf8b8d172a058431583e286ab05841aa41e5812207944d680810d860e7232cc0fd27cd0e760409445073a2ef41c381cf0ada11e464180bf2b9d0e76040821d177a52fc0a78cfb01b10e2e1a58089260d0796048838b135a02043618081043a51142a28bbd073a2dcc5c88b9f0d4648942c98b8d08ee12d40f28b94873b02045de84e114aa119c419838100a2316c23c8a8719190e2e040809104df45cc5b2409184de2ef41c38091149109be13786c3010109be4d68bbd073a19641a38a1310f621f45b982a304de1a8c1c546598102119c5248bbd00a2316c646838524ae38ec6a1439d810228745b243778a8a062c52a80e906a24604102405b866614bc0b0856d05d246a41ce89d70eaa018c02d817f222617cc0f3837700ba19e40574209883e1132040c2090102196422ec74718b5020664d82090102196422e8c1a8e8f1a8c1c281610ada456c38b874b219a444c3aa91350d560e8427d830f0e8d08260408659041215b469c8c4b122a333a32cc081193619644528c0e8cb31d2464d8081031642ec3da875d0f56444c3e089190cb205840f380b7135919664cc865918791d2664d808109b70e6460790b91492136c32d44799116014222fc38716c9117685d87ab22261ea43a585290ada07543518385270e0d941568bce868f0e141c38b728547073c0ea8b7281032ef42b68c9b0a5242ec3d487ab222602041a382a316ca26b40e783870f4607b40818bce868f020464d90bb0f56444c2b68c5b0c7626b2151c0811936095e1cc89ad071e117406880fb08f23232040c08119362ef485d87ab22261ea44e88529061215b42708b6511aa234448681cf070e116c3d1935302be054c0f68bcf227a024c0c3824f0e920b641a3408199362ef485d87ab22261ea43a585750ada135c040825718b607543518385050a456c9c3836506c61ddc19788d711a629240a780ad05460bb420f820f03824a0407490e92371020646988d703ba326c5de90bb0f5a45f43d591130f52069429483990f8203a41c78a49230e431c0ac841302fa148c0c881e70aae067405f80591906020449480eb18f20144646862b08bd2ef61048ca2975f4dfc5ff4b4d81a205f494e4b3d870a315a1adc35b07724dcc07e4b138e0e1152574c47914812af622380ca922b058448a4905a4a24a5a1c5c90507152a2e0e783870ed5128e0ea86a3070a128a23ac48b151503ce07c82ef004203cc23a4a8b869218ac90586f6950f18ac3ef4a47870a26720f2c62b03c9241639787170e36444c3a591350f2a1d541b2890506c503661c380d8821f) (ReplayFast.packedGroup 6 0x21e40ab82850b32189c897871f068e21d45b580e303ca2e22313c59900b605e429d844f0d760d1c5c7818129dd0d1e1a3805a850b05e41cc853d089e1aec0fa86c300b6087c4ea959308ee189c3d8912f12e60a144ba47b183ea1e9e35d89ae8c4f25dc27c89e882f3113c35d81f502f2281c237c5b3146d05e635d846f02f229cc2d98a0e82f31aec313805b02f21c8e3438577a33a58143fb417980b61aec31385e50a6e21e450a8839039e05e453d82e10e46038c2bb417980b605e45dc46278d86284427c8a8888df24e427c894c889f07d402d8e45089e0cd419f893a889f1aec02d86c303ea391423784d9089e265c4c7899b0bca1c7c177898b0f0a07742d58992889f07d472289a100b61b0c0fa8e4508de16640ab85e5089d11be4a4894308de1aec4a6446f8d0e46743f587a1226a1e14a4e894708de24fa0fad16b03e9185e5a385571865136e609835b186510de624835b18310f7624e84da83eb03fc29e839903ea087c35d9593086e1b0c1ee8a07146628bc3b08a3687bb0e6407f821f13aa11dc02d957b0d86185c27c8a4a84930bbc02885e518f507d6361805b2af6092435d87a707ba0d6c5ff805b0d0e07d4a6b958d00a10f7635d8c1104921aec36187a701fe14f426c857907ba45848b688af083a07642b184450fca189a3d3c05b2af64e4c3d391a90eae1e848ce8a3c8f4f28cc544955114b1092626c81dd0b56092421bc2df0b8d09261cc835300b655ec07f86c30a7a15e421b8d33016e09245198f190332398a3d2c9db06b626d23c8c41d2a311dd629e93ed018e226ca8c432588f2267a039c32500e5124e06084928717083c1c5474d81f61d3219dc39906751cce3998c3487eb00ac1fa47338576206a396c12326690f062de83c089cf15b427343c7878e016a316c71100b50dde28c862c81c311fc070435ba392016a192c3b706b5097e19283768243048412f471fa606016a02ec56d00b9170601585c08e03200402d46cfa3ea016a344c0b515f11a062a0888a87c31e9402d40d787161e9a06ac0d701a90ece1d983e08cff10cc367467d88fe470233cc20f25b9139e29784e68a070e24281463fa6da016a310c33f1411185e50884db141d171e02d833f074e1d5488991ed03a116ce1c3805b0d0e47b441b458d890a189a214c5c7085115de52e83831429155e02d853b039e0e1c8f6915289f30e1c02d91ed0fc113c619a8b4089b7016c29e91f089472624abb896c87ff179429b83fe88f30cd44c44209937626cc10489b688bf016cabb875522264344a8c442b80b60f8e19f83478bca0cce5dc82efa3da4e3a151c53d02d90a16abf878484930ba429e958a841305e43c241dfa47e52220bcc53d090655fa0aec33f0bce2f9c0ae405b8666082402d86c302f209240ef8c831946316c028856f01720f8c0ea82e92b9d05e602d853d0d8609240ef820902f2328c62d805107c61a8c17487010c4618ac5b2810f191905e60ef82490412016c36180ff1946316c02883e30d4605e417487010c5218ac98a8c8c8493016c36181df0412328c1248c830ade02e4142805b22e614f41cc805102da0dec85c428580b62d9422f81cf0c2e573a124c05b0a7a1b0c10481df09b2092444591731946234c46b805116ca19043b08c8c84df4a3c3a4424980b614f434886c30412077c07f84d90af20e644698a4919460144174824903ba525c1c785ab08563c6464680b708ea122c06893dd257e4a3c1bd940b06a60664607424996ca4e3422f919484131aec02d41df935a016c0ef86bb24de119c71f8e45143a01446418c8d18f2328c3448c5a83bf016c361805b0d76016c02882e12a32053c5b280d9194506662c8933f1d7105e602d853d0d860a8c1cc821f13aa564c23b81990706077c104817913d5082631182e9129627848a890cf1121077e4f387f11a5106664bc8ba1173e2e541a382e9150d02ce059951882f35654696416d8172125c2b791a90eaa1d6c889871f25ca079a07cc0bf01e71cb4ad040e38982136421385ab2a7e077c49195d905dd016e64d80f900b605b4071858d1989038e07c8c5b0492467c0ea81790a8205b407989ad0cfa066427a83bb0d7208240ea867d0ad2303c6418ca3191a13c41c286a3050a11e40718c79061a4e1c217810d094508263e78c82833306640a78479194505e607c817882db03e40b681798ad203cc62d8b6522821ae4651416d87320924104919f0a8205b40a7820f0e66076407980e902f220d407c826f08f2316a104c0f90411124e2618d0884af02b49be40f989b6095c22f849304920ccc2a080f319362d9446989ad11ae073c27c867d191a1a0464186370c4203e40a7857705dd095e64d82570927136c2d9845f04920ccc2a0849301e6326c2b48b65181e1b6434083a1029e0cbc1988bc30112071c986817d04e64d4c2ab8c788b67136c35382490666150424983990afe062c0ee820f227e05b4a68867f2872059c46980208aaf27442988884892709248cf833380b63252124ca490492124c26d8c9b08b646945b942498732124c11080f309b60dec19985690a6a116c8c482490cf22d443d487ab02ae1e440d291130eea141c0f381eb00b20434056855712f23904a618b9486670dec26d849318860ccc5cd44db8332328a249ca490332124c64d8c5b234a328a249cc9b06f6)) (q (ReplayFast.packedGroup 6 0x67c1428467131e0c948ce428581c6016c8cf8079041205b4010819f0426275423b80f9049209f402d81d5180a15bc27f8c0684fb14f45a1898b182a084c91284c51826445c60b4249a33e14f41cc9445131625aca4e8213100a27548998477131e0c94abf407981c6008410486c300b605b407c919f00f20754a4e88032226092461b95cd2a310926a2286c3132d08260b6802101f2038c8cf859905d218b45ff416d81c6467c01083e281ef1b0c17740798d863062010c02109f2016c010955101c603dc912807901f2267207bc0f700b600842cc807901f2038c29e955102da25bc5b68b6b098a08740edd11716dd05b602d80212aa203e40719519029e1f841c0810f9066267207bc05b00420cd42cc80790d4e03e40719551288a14f44b7810f041101e602d80210d0e0cd407c80e30a7a554403c83cd01ee46a40b68753226a45ac5b688e511c6062c1098a2329660e0494b8cb881ef1b0c5b8821313aa44cca5984771976092465f407980b60084aa8833501f2038c29e8599235205b41ee875311c22dac46f8cb50316084c3409593144632dc1c0876680431aec02d839901c600843ec833501f201e407b89bb08be15bc8b587a481ef01e402d8599066a14f40b6916b190901e602d85990732038c01087d9066a03e403c89d313760e0cabb91a70eae1424a00407980b6166419a82a28043038c13e80f7244a25b491283cd233e084c35d8821103e062c1cc91f302ce1d1c10281db0f960084305835100f103de13e82850b3203dc35d8b6681ef016c19a80e30a7a062c10986bb13aa48c423b951902ce0d1c2339359103e274c41080212afe03dc1f3875723460e041cf82e70c16261a1a3c0e30426062c32189d5099e44fc918951902ce053c02d86bb190a15bc23b83350a7a0d5407481cd068e55fc63d434781fa190c38d81ef015a16c4452428584fa038ca2287a684fb016c19a853d0b3205b41ee827d050a45ac5ad42858b3214f402d833502da0f745ac827d81c6084c35d84b913a9092605c86dc833f14f44b58b47288a131410e819f16910796315865f0fa2069489a87f481f3016c071919f073203e43ec81e5049211e42d9424983ca03e42cc84f901c6467c3b08c0704924f646024249a33e226444a84d90d0219020f2c0e300b60e6407c87d90f4e038c8cf83e303ca016c2cc853d066a05b40bc41e581c6467c1f1805b0b320cd41ee916b1455067e88b8b4a81f3079407180f9033e48944b6419f849207940cf805b01c603e42cc853d12da131410e8b5d16b2445c5ad42498d7603e45b341e58b32016c071919f01f213c429e819f02da2d6a0cfc0e301f251144b6859900b6038c8cf80f909e20f7442540f9a2e6038e02d81e5067e092438f855701f22d5407c853d01c654640a781e50b32092438f9161077605a40b88879050a45ac937805b067e229c628899d092e4bcc98c87550fda1c3413e9405033e0e040be8bb3066701ec3e6428583ca092402d833f01c654640b8814f10f20d1c45f85a3050a03e402d81e50b32092438f8687067e0cca1a3c0f900b607942cc82490e3e1a1c19f8e450667313c389899c8493016c0f2833f04921aec19990b516cd0cce0f280f904921aec02d853b067e54640a78b7529ce0012124c59901c654640b886c30d76092435d8333190a03e42cc81e5135e016c19f854f18b90cce35d916b1c8a166402d81e5067e26bc151c3dd18f50a1610b839d01b9092610b83d713a907d651c893d05d218b20f2c0f903ca166417081418c5a28e207cc37b01c503ceae5949c81c7016c07c80e301e60cfc1a386bb01f23042079c05b2af603e40718a070d7611ba071c0f901e6038c2cc926f06662622071c05b2af603e407186c3146603cc937893b054628b207cc1f50b32016c0ab8141066a038c12480f900b644bc5ad424983ea055c02d853b0b32050435d8335050a45f490f8b6683eb05040fa41798d7632120a0c59901e649bc07181411346016c19a839906a6032c05f834082831664199859901e649bc071805b0a7a0cd451f816d127903ce0a0805b01e605e419f8249068f155c5a0414180b605040798179067e0d1c12486a70d0e1c7c26d8713233a262c3d084670f0a305a1f1c6bb18210d1e50e842b131e0cce17485c6828303cc0bc805b067e1b0c0a08b4f0aae0bbe35d8c48828303cc361817900b60cfc0a086bb086d050636180f301c605e450e8c2f186e1dd43c8899708b202e40a040f380b616640bc82ef225e03cc0ab833f01c60ccc07c8b868667016c2cc83e302f10bbe35d805b0b3203cc0bc8157067e0a1429d917d05de487c2f28b8e850b016c19f8bb881e705e429e80f3042e09243ef8381279a4fe2124c5990d76016c0bc833f0d8609245dc40f382f2016c2cc80e302ae0cfca1480f282f3289c0bc81f583ca13e45044179944e038c361805b066a05e4233821713aa11dc0f2805103ea29b4537856f143a293c0ea84fe83eb085c4ea847708ce14f4abf88050f0a527450e8a5283cb1aec525417981c6166402d83350a7a05e44a28943091e55fc5dc417980b60cd429e83dd02da29b2071d16b00b655ec22786bb03ea1b0c43c805b02f2079430b828506661c7c2ab8b430c1e2d3c43582ef01c61e145a5433380b64ecc1998c48850b25ac2ab899a83cb05e402d853b089e) (q (ReplayFast.packedGroup 6 0x166402d8065017a4c7c1c38687010e00841cc87d9042215b407f81cf00f216041708bb725fa0364a4c914f2b9e1d4c3ab862b02be054c2838187016202fc89a87a10ee2036c95986f30dea1a7c3a086eb0f1e0bd4034817f094240ec1b4905081ef01a40bf40bd8d76016c1cc8065010e1f6452540978042016c1cc8065010e1f64108856d039e05e2043c065039e00840438387017a269c2b680970b320b84079949925fa573c06886290c5650b423889b681e70e1c0e786a30a0618b488991b50c71025e1bd8097017b021c03285990c860084130856d151502be2b6856f18f9021e35d89af0d7601942cc8643004209842b68087039e539c3b5409780f22622043c37b00f20f8a037c6b900a10196043805b00ca16640378545012e02bc9129445043a164c25a82a316d6076c5b640af812e16640438065015e0a8c4b740af812e1664043806505d218b45aa409786f6025a037c08700ca016c310806f0b32190c010826100b6021c03295a10ea61d5489a91130be628240ac805d2406079c1dd92d7015a02fc5ae916916b5025e0438065041101be2cc864300420984043806500de025c174862d141621c4057409792721c7c4b7406f86f6021c0328399043e1664321802104c201e40bb8a0712d605641748ede80cb01e4010805b017a151410985930d86135407b806524de119c2ee94450b3201bc04b80f5065e0cf498386790112220a04bc4771826237c65b8cb5071619e42108bc9065e55b2037c4670a5a135c23b82130a8a1a1c2ba85e500de1a8ca4e8385100a2a0c88c832f067a0f7c98386790112221a037c2130a8a01bc197833d260e19e4044888080df51142338687233a1e843c288e7197204a4266814f1025019607b8021017a1b0c26a856d00b6084c2a2818b00ca01bc19781c501e62672037c079017a062c10980f70b320194037805b012e03d6a4e8385215d025e2a2859308ee262c4d994b322664f7c4db956f136901be032859901ee008405e86c309aa15b402d84d7042615142c9847703161a1c2ba85e500de0cbc0e29307029e01641b091250cde19cc4ce81d50d4652741c28803100a46d436f911904560d9430c8097076501be02d80f700ca1664343919d0fd644d4a4e899c80cb166407b8021017a1b0c26a82130a8a164c23b807900b60ba4316806500de0cbc19e93071766023c627406f80b601e405e82130a8a164c23b80210d86135407b82e90c5a01940c580f500de50ac9ef8c4e80df016c03c80bd042615142c9847700421b0c26a80f705d218b4032852d0d0e01bc87f869b07021fcc8d186fb01a203ec8618cb7226632e207ac2e90c5a03dc03c8bfe80cb0ba42968213031615140f28065065e0714983814f00b24494629959318a1019617481e50bca084c343919d21fe1fcc1c086fb23464f3406880fb01ea019407e8c17179a239c0f040f7a2e602f6010821100b603dc07c8673067e05642cc81410a5a057417095a124661d543ab8183222617cc8be81d103ce01740cd80bd017e129207bc141033e16640fa837b01ed05b624181e482830504233805b00420844142833f0e3e05b42cc85e524ce1e1462942858282119c0b6859900b60a1448482a385c218b2142c05b0d0e0d6c8ce8a5304931e843c2416d943a050602d8141067e1b0c1248050828324f40b682df028107962f281e484931c8c02d416d86f6008410886c301ee016c19f868700f205b42bb899682db016c19f86870e260b7c45080ae81ef01e4513408782da1b0c12486bb16ce1aec9128c7b00424894a22828500b601e426a86bb190a03dc2ee85450bca0ef4043838b0c1a189484f4285a5520bcc40940878732021a07bc21d0d7617742a28593096a11dc91280f712623464695838b02520f7c5fe88130bd61e4a124c6bb04922d9a13ec42d00b90926361816d04921aec937802109aa016c5258159067e495c273924d18f61c6c1fb938e84931aec62e8a1d02db1aec0b6420980f22d020b6c9af00420824268856d02da31740ea876b05be18ec1c091130eaa0e9c19788db293e468c6a992c2841326bc0b686c318ba177c01082110412292c42e805a84132a2449780ae81f315b407c805a82db1aec0b6917316cd05b635d86c302da0b7c17089e882db05b44d78a4b11b202ba079c14f01e505fe29685e5256e0ffa0bcc15922b2016c29681592b1103e60ac833f223e142497740e3a4121a62057c05b067e05642b6852d24660e9c284817f03061d543ab92ef222617cc8be92670ce6079c02e819b07ee02ba03cc02100f21c04268407980b60cd4010807901f2038c321826102c247e425792c90f32179428486e502f2082435d939d244a31ea104c2090d762852104c7a7033f085ca82417990ee016a07cc07900b60cd401086872592269c26a821109921514a1940e380b60cd401086bb0d8653e496484d480f3016c19a802101c601e402d80f902db008426840f9a43a02e40bc407980b60cd4010807901c71a1c96484d080f3016c0108079125a151426a95af0d7e084c5cb407980b6008449682108043016c1cc80e3233e008410480790fb2262203cc20902da008407c80e3233e016c03c824904fa07540cf922512d62644109856f13aa52cc23b84ff1325067e0b6805b01c6467c07c8021041201e4124827d293a20143d086870732) (ReplayFast.packedGroup 6 0x3bc380889f113a49f2077c91b123a49f2066c123025e0b4c1458666812f03340328021011a054c04b919f01ee09741a58c910d7201441bd8c5705c20e0c02d856d0042231446089a9039e01944fb914f074652640be85070a1206140c387550eae024c88987a10ee207ac0a7815f01dd03de04b802100b60dec08740ef8cba093c63a86e701ed025e03280f9012e008435c80511816231c461870104c21504077916d029e0b840108c0b00b658044ee8755222634cc8258c9f03cd025e010805b012e043e5df8c5724a601ba04bc39906a2016c01096010c7a1ae40288c0b177e179c38084d50a82458404b87b904723f6a07cc021135103be2be854109b202248b0916d008606cc0b393e72bba04ec2258902819b023406680ef004254ac03283990042467c23d856d039e1daa077c37b019903665ce86b91731033602d802100ca023464e86b900a20ba4605870113ba32443aa8541222602dc91a81e6811b00845b0807b80ca016c03d808d0ad24a6406680ef01b203e44ce88a9114e076a07cc0d9233e03bc066805b0ad24a645d98c55021e0cf409a40ef819a050406cc3e100b603343d591130ad24a64343818b00420e645ff88a9114e0cd436792c9070211ec2a0819a819b0dec06687c100b611e41c781dd276a1f0402d868713124b240c189a6819b0deca2c80d112320f843da86ff0eba1eac889805b03160b7c05b877f074e27740f381150912126c197814f00b243b4616408d80f60194010805b011a03640669565011a0364066883307021f0402d802118ae2efcab1949c819b03a4107818b227e0d2c044838b07b6233c099851103b6033407580fc81b302341aa81d910660e043e0820f031644fc02d868700420e64b0088c71186302c62b91b92592527423d880b21c203643ae835127d61434a5b827700a1023602d818b00420234077832f2aca231c4d488c305be18b462b81dd123251641c782f9191203441fc847502d6020c11e80510bfa31d44f282a107be096416085ff0cfa31fc1ba82fb085103be046805b0d0e062c01080f907022cf495f81dd12320be446389a9118603440778c8907f202dc16f83a70eae1d643d086fb023604548fb8477090a016463f8c750d02151c64889d90a5a4fba07cc05b0d0e008407c408d80b61a1c0109601011a2464a2c80d11352302c64480b705be4b24a71847519221d6402886fb023647dc2428c7f259a31d207cd1310ab2152c3b589a8811b008402d960106b6315a03dc06500f6023407c83950c6a20d41f087ad0ee21eac889805b0ad214cc0c58021032e078435c837b00a2043c4d2938722b6121c0569429029e17f40cf89a083c303e441a805b02aa25f20cbc0f9106a0f843da875d00b611e40bcd5a100dd03e61ca863507c21ed437f875d0f56444c2b4818b0efe0b7cad2848909360e9c0e6832f041a034407c854718e102361f087ab2226016c0aa8569011a05e45e289af041e0d548f794be82f326bc60892390d9d02361f087b50dfe1d743d591130ad2062c3bf82df2b4a56ac244849b074e07341c0832f041a034407d80f90a8e344203dc0650042054c41a89a900ca054c04682df016e18d41ca818b0042016c8cf86b909aa15b41bd81791912315c028863b09161c5c38d871d034a1dc437d87d70236034403d816b099617f42898c7503c21ada03dc18b072a08342b0820b218e18d464488c301fa1f340cb807b261e31d40f0c6291819065e31a80fd072a062c35a41798042016c62b863b22261d540bc408d80ca054c1cc837f00b6008405b82df0d72580431a9459032e034426a808d1876310424587810691076e1aa81d901d2083c0c5913f07160f6c2888246833f0f7c2f28bbb07f5066e22e86d122d9065e1c781dd276a060e48c80fd28b215044864179aaca47a45df415d8042315a0a9c021193905061f087b50eba1eac889805b02aa15a40c580b70efe18ec0f3849b029e2ecc2fe8c4e81f302dc20a81e681b350e4af540bd85ca0f1a058c3e10f6a1d7402d83c713ba2e8a055c1b317e5025e4468606811b487402d40798986199a032c0d900b60e6401080650442025a032c05b00f20194058802100ca295c03c805b174e0d6a032c05b00f21a1c353857501b200841cc865b0a2a05f429180650a660f840aa87ab0f5a444c50c86cb04e628f40468a4107be142c26b85530422561c0558a3e811b12dc3a6407981b2016c05e82e101f2292c07480650a6615a41f080790f561eb43da87af22261dc43ae87d72b4224249c380ad2b6a323c5208487028228f4046841a828317941ef865f07f618a41dd8d3d148503e605e805b00ca0f843da875d2b420decabd40d981b2016c07c806507c21ed43ae95a10f56444c2b48141127a065c310414180ca050402d80f907c21ed43ae95a11212109449e414181f200841cc822514960b84010839912660d74163881c81f302f406cc06507c21eac889856901b224f4ad281cf1411036602d80650ad24a6451c893d00420e64112806527ba034407d8ae8817b01bc52540b18ad24a6451c409780ae2822043c4070c0901e61f087b50eba0cec1d382e7143101965228021812e016c2cc80210732019404387d9042215b40e780bd070e01e417080f325fa5264ae786290c56034405f8a5308e2294203cc05b00ca021c282859106b2)))) (q (q (ReplayFast.packedGroup 6 0x16c03d802d067e1ae41f087b50eba01ba032c07b00b600b419f913b00ca01a41bd914280f700845b0806580d200b402d833f00f60f843da875d02f201ec1f087b50eba1eb48be87ab222615a41bd802d00b614ec19f807f0e3e42249c383a711ba036c46d8381015a02dc05f82e1135e321402880e900ca4df203fc3e10f6a1d743d6917d0f421eac88985690ae200b402d853b067e064c010839918ba22a4453868702aa5684a6b913b074e2ecc028838105be291c074806500fe07342a991870a2a05f429187310a1609cc1f88c4e80ff561c0f6825718a101ee1bd802d00b60cfc0c9802100fe0e5435c8c5700a20754ad082e1109a1d543ab875918fe444c3d087d724ae08448b58c75233a179434186a50d6e3224314959880df5684028406980f601a41f087b50eba016c016833f02f101a602d807b005a0cfc037806922760234a458b52811b01ec037808d00d301a402d802d067e44ec4f1819080df01ec0378b41011b008401681930732088403d83e10f6a1d743d5911300b60cfc0ab89dd03ce0e641a984c680df016c016833f032600841cc865b02fa4e04037821080f70e6403d837e80ff00b4010815d0e3e327203dc07f0042302c353802100f6023417080d8811b00b40ab81930042016c1cc865b02fa21dc38685f323f223a4108407f8042302c016805b032600841cc9391119a08445b081930cb614540c793f880f700b402d853b032600841cc89d702fa196c5b04075831e07648c3406f80b600b419f940880d30f843d591130ad200b402d833f032600841cc93890d9e055c0be892080cb016403f8075034603740be8126805b02341f0809300d21ed43ae86b900a200b41c18bb6805b016c046809300ca02f401683e10f56444c2b4915b029e01bc09280690d7201441a58089261a1ebc3eb807b012e3afc170838116b61adc647862916ba434c2438b592ba2197a037c08d012601a41f087b50eba02c41c183a305c201ba049c065017a03cc0448069005a0d2c049808d07c21ebc3eb87b50eba1eac889805b0ad203bc0e7863f03da053c05f8125261a314435c8c8f00a2314c5db82e1090e0e0435b862921a6197cae88c4e817b01a4049802d011a0f843d687710f421eac88987a913a2016c2b4807b00ca00841cc822301ee456c0a780bd069652ec0e0805901f212a489489a10a0e14248cf86b901aa11ea07cc08d07c21eac889856901ee01ec31d896c817b016c04680f70a6602f425495b9067a25f205ec08d00f62cdc05e896c81ef024c04683e10f56444c2b480ef039e56944ce40f38126023402d8155176503be03d809316a901a604680f307c21ea44e880691986034407b87b50eba0e0c3d591130ad24e1c056806501de022409b9245039e561c5db8c850986014207bc08d01e601a42549245135d01a6046805b07c21ea407980f7070e536406881cf01de024c3da875d0f56444c2b480652b0e56945db81ed18a22674034805081ef024c62e40f380b6024c046856900f603cc94c8b5481e701ec5b340ef812600b404683e10f6a1d743d591130f52274402d856900ca03bc0e780f3065e0cf48e381f703f205f406895ab2b0e2edc31f83a303da053c15680ad23a6471c8cf874b01ee4a643c5897f179618a49be95b7081e01e207bd19f17aa261c5f6835f0cba56dc1768707065903ce0778093011a0f843da875d00b605548e383a081df024c046856900f6016c079833d01dd03ce59f9299167103be03d8093011a0f843da875d22860e8206dc0ef00b502c6046807b01e6016a04bc08d07c21ed43ae893481270dec0164069815a1b02016c08d07c21ed43ae87ad0ee21e843d591130f52274402d85690a6601ec032806901ee02c45ff85cd1126225c92284a92b724e1c8ad91291986025c60884a3065e0cf4016814f02fa141c2848185030e024c04481c70cba072c2a08c030dd21ae40b1810101ab05fc02840b1811a019401083990e0218fc23d814f09e501a6058825d011a0f843da875d0f5a1dc43d591130f52274402d85690a66019407b81cf0c7e07b40a780ad005a03e41c38d6f0f1653643679349074207dc34f80d10206024c4498897065e05f42838185030e262432e81cb0112300c37486f1026e01a406d8477080210bc2de80d481f302341f087ab222615a407b81cf03da02b431f814f01621ebc3eb805b0a66019407c8051021e30441c88135065e5694170958713123014044814102fa149494e86b701a218a409b90d3097a57fa0a0c051038e43b42898c03237e1ada09ad60b07c1043e046863f029e019438084f309a903e604680f70c7e053c03286b918221b3c38084f31c1503de04683e10f6a1d743d687a10f5617cc88987a9226a016c299807b00ca13c407b86870d362d042f191f916be13cc0a781e724061aa4a7195a1017e18a44b6805100f22d6a07bc05b011a0f843da875d00f613c41d3841900f61ae45b340b18162023402d807b012e0e1c079c155166d02c604680b10832016c35c80ef82aa2f1204bc3e10f6a1d7402d86cf07420cf45d1408d80ca025c04680ef01ee00848cf815d192215b407940f786f603be02d80212c02019404b808d070e073c02d8687004244c41d094e1106e554c2a586a10d3e1d4c3aa84fd030a061c0a7878b29b2444c5d885cf03da16ec016809309e6) (ReplayFast.packedGroup 6 0x61e0c38ce9070632f20c8cc85030e2db41c28b78830f0e1c1c48ca6830b0aec76f4183865629da0bfc7bb089a114401f83d90b3a37a20bccedf1db60ae477441638042054c635415d804231340ea815c82bf32c402b8b6882bb008462680e11006444ca0e8c6082a700845ab94eb1899050e2ba8021189a1a8c07081d500ce200a070c6a318d6014496b8c6280cf05642b69113242a019a06dc289130a0aac50f40d9804229842b7802114c229a45338a4d017e189434386a3269a298c2338a0d29f6035676e8802817b15d42288265083e298c3ce880925ad02c60ea856d02b207ac2b686a303aa15d401087170e361c8489a8795011a12fc25389c0815f32c46578ca519520b8c0f240a588aa11342ae942681271a8c1a68803112102465e995e8811b135c02e80910ab501f62a2818b24b900b6016806d80060232016c0030059019615d8e62805b0194010802d18cd010e26c8d3322c201343cf402d805a010c0108c6b0d86064c1a980b10af20dfc01080930422136429e81df22da4fec8b088af113605140f8804d0f3e187ca878a1d11f201a449386db02a619545c04069856e2c42021c157032600840588353005a010c108817701263c344e486c305c6340a021c1df06fe14f42bc8f190f3e0dcc26c836f06d619ec034819322da45844578043028601b410f803880db136410680fb0582249414c916b083901a60c9834f02ae0084058806904722ed2034c6c3272a3c3463b8fbc80cb000c03486c701b601940e78021014a1b0c05e80af09aa01f42a2806d01fe48943ec821d01b2035466d8ce70b260584312848f079212d42108cf080db073c010810101c203646138c1f05c6189403693ad092e308438e86fb0efa1f5ca178be906ce0164aa18c1c81c304040e7802102c207bc38b871b0e3a1e5437d877d0fae47e468189c919ce0b8c3128be901c20d9c24b942f19b65514678407d804229a4514807d14c102f63618021017a03fc0ae84c5244a1f6406a8ce719b633c4312856f017e123c2108779220505760ef853d0d8615e40108a2914ce298431280bf0e0614f40a9d3fb1d7a04d673d83131d4902f636181cf0042040405e813501b2309c60f82e30c4a01b49d6849718421c7437d877d0fae50bc21f836700b2178c1fb953c826b04d408080cb03be0dfc72c8e6d0f060c4c1b78e60826b040406581df004204d44df89c70c4a546475e8e7b03660c6475641358202032c0ef8051004254640d98199092e318205ec1f30042299c10f894101e62982052c0a50d86008405e8c00814b04d4361853d0af2008478c8265014a09944e489c7138245ac4de85370bca120c3c283df0ee243cc1fd40a580420144631848b014904d6a22805a824f051ca0f406581b6008402d854500ca049c361859309aa11dc0a98135168a2e0c5c08b7902c214b433b80bf00fa18940f44135826a016a0aac14121620104a878bf08203008408041538a8a0194093859308ee1b0c01091332b26043c09ad17306fd049e0108213043a2d145c18971125a2df2080c0b7017e26fa032c545004204044ea84770d86019426292e7024d019608086c303be27540108135019601945a28b8312e22de405b856f170218944b885792a32522475e8e7b07760c4c18c87db1d4a3ab42f281ab06422ddc3358405068905061bf86e106d60ac209ac54502021b0c4ea8477004244ccac98127821e01968b98064824b27244e089bd00f6271a087cb8316f62ddc03d8b8082030084109821d12e202dc2a28d33042600845a2802104261b0c5c0821d12e215142bc8f192a3206cc0cc849d092e2ddc8b58b7881f3136421985ab287a05b453140f78c4a10fa079c6250cfd02960e780d306921bdc37c80a522261524ad240ef804202dc05f89cb288a33a206dcc9d0d8e00b2002c181039e1fe4002854b2481036661487d9131902f605e84d481ab340c3ec89c6817b073c01093c118d5019e2b684d70be61b7c02e841f26890186030898100ce26f2030c06300c22f5a058c193067242e204bc64900a1024e34388cc811b0084600406f8bca14dc24e868704321e141ef81e50ee2041c20040658d8e008463582130d861b1c010802d00a201bc0328c6300ff52cc62f406588ae03f431586870426062c91885450b2611dc010806514460e04357880322260234652807f244a26c2046c02103aa317c899883d18c101fe109818b0042329489991f3194e053c3a3856f01724b4c102406f8426062c918854500423004343857929a20194511838100fe075435192b5100620148da87a100de0d8a03fc021189901ee343862b00f60f7c2a8407b8d0e15d42f2878507be4462037c537233a1794187869480d300846334065804222aa02dc021147500b66368021804200b40c9839900ca07cc1108181039e016c29d833f00d215a41f095b90f561eb43da8057222645f43ae81ed0e620e9c086806f00f61ae4ad0837b137101ee02d802d00ca060403483e10f5a45f4398833f0f6a1d741d381cf0ad21eac88981ed021a0e64010819303e6088402b887b131101be02d802d00ca060403483e10f5a45f4398833f0f6a1d741d381cf0ad21eac88981ed021a0e64010819303e6088402b845b135d01a6010802d03260e6403281f30442016c19f8057216a26a462b80b7124e0dec605406580ca)) (q (ReplayFast.packedGroup 6 0x33e3dd80cf044d0f9e17687d917010f8e5268ca700c645ac65243e18bce2ed21eec2a10532102c2ed89ce87b7053c2664091832602dc73180911dc50bc69e682f087af06040e78660879305541e3c37d18d500161c48831000a0f168f684d487830b8c4b243b382aa2b3a031c49d00c638ba1d5c08d23c90d7e0aa8c6a85f7008456842eb95a245ac56b41e18042584a0ecc02105d5074e01082e705d225420cbc5911cd5055635d82f503a615140ec82130b264c1c409818b05da1aec1cc86c30af20bec0cb9445227e07840ee8e1b02a90786176839906fd065e109917500422b74109832f004207840cb834e83c300840f0434f8d0e00841cf87530eae44d43d0949d252e467457394b315c50bee0108b310a8a084c983832f22ea0d7a0ecc6bb00421b0c0ec837b05f62a8c5528aa1069e2a4a17dc1d300420e6417d821d0723015c56e42fb86f60e6401086bb03321b0c56f802105f60b8417283458c462bba172c2e10042188c97e83a312ae18a431587530eaa2b9c89a82e50ef64acc068854b0aaa11c47c78ae485f700841cc8aed05f6093a0ecc6bb03a6151401086c303b22a8c5528aa1151e1a1c1708335068a511410e92251532164c54b81cd0c4a11dc3ea4345866a0084550894f29c603de34387550eae1dec3d0934f233a2a7454b9161078a0eec54c8497017603da0ecc6bb03a6151401083990d860d14a22821d00ae489458c859305122cd45868625096a0b840ec8b20868b1aec010834515bd0e2e3d085e5093a55fc1d58696868b0084361834515ba0b841c3868706c20cd41cf87530eae44d43d09297233a0084a7285e315aa44b4568436185c20e1c01089530ec24bf41d18ac30c521d4c3aa913505ca1dec95980d10a9615542388f8f15810d161c380210732218442f8b31158e093c343833505be538caac94e522624bf43a986710cea1a842e782e50dae034c31841dfa63208bc15841d383a60bba0ecd1030dc652aa0e9c6c303b2074c196833f00a20d841bd82e103be0e641a98f6683bf1b0c0ec81d3065a1aec028836105c20dec19f80210b22163c10b80cb074e1d543ab877b07160d14a8c9161029e0eec9c785e51606256c31281df27950e2e170833f074e1d643eb87570f421d543bd853b00420e2c312839112ce125c40843918c4a1a1ca55869b0bc644b420b895f0776125c9e5438b80422b4a1b0c6c303b2074c19686bb06c10d8e5788ae315ce0d7634388ea8673008464291c915c90cb60108399140627ec35d835d06f627c419a8625143a032c56d83531d59074e0ec86c30d760cb4179836306f60b8419f8021074e1d5c3ac917d03a61f5ca8c814f14364e3c54c8aa50bc6073431294ab225a2a6a196c021065a280a0fbc4970c4a20420ecc02107321b0c35d81f706720dec1c5913300ae07642338391067e014456f839d85c2008407a8ae302da2b9a1c8c021140628144fc89fd05c205b21c5c021042e0d7419f835f05c20e2c19f80210ffe4724549433980420e6419c91330fba015c0bb8391073a0e6450e837e873b2a3c54e867727510e460108a03140a27c44f689f913fe1a1c19a8467236e09244fe43398042085c179833f065a0b841d3875722fa074c8b59519029e286c0e6938e83a745f43d0833f0042074c19c8a8f269e2a721b1c33f00420d8c1c5c68515490d8e19f8021239244bc54941f783ee0dec35d86c306ba0dec1b0c02115be0cfc01091c915990d7e0108b3323922bb21aec021140628141adc9f5069f0b8438841f78d761b0c2bc833b069e44cc0fb89d52a3222bca448145088a07c20fbc33f00420e641a2847703ee0d4c17094da83ef2b1c0fb8b270cee37f21a7c6c30d760cec19f853b004216441a7834509b25464457814f028a16ac1ad82e1074e48cc3ab85090f424674568435b80420e641278b0b03ee163458f4345867e14ec0108177068a0b841d387570f42074c3439361069a1c4c5838677157d0d3e8b58177068a0b848b5833f00420e9c3ab87a103a62ae49a78ad6869b254c9a789a683a745f43d080211596074c59543478042259c8e48956868b0cfc29d802107322b1c1278b33164e1a1c33b815b01c63ccc0898dec86770084501802113e20cd435d8a050d0e24dc17483a70eae1e849a7919d13fe45ac4fc433980421ffc8908a1a865b0084599912f1541074e33b815b03a50bb610982ec811b1c6c390879501190c961c489b085f70b7c31142f99f363dd40898dfc85eb008456f42f3804227ca177c02115b90bb62a2881306524c1a175c38715210b961c394d8855714ec19f8181240d0a8e39d82ea851700ac1e042899a060084598428589aa2c9a13bc14905fd09ce0c792c684630edc1dc823084b3194c02842578012004c062424f92c600844e3402580960092123c021140508f60c5820c835b06f40d685268457308c5bd4219a51e0832104c2091559082e9d188fc804b0094035404987ee0122104cb19067a2bd20fcc6570921012601585bd00924f14a2e41f792c62c2c0318a0283eb54c463341e9959e0786a578acc83bf125c247895a83b72a6454b83bd153907664f68a93154a2a8c0e683850d460cfc99841cd95422a8c2f28a9683970e1498841a3966218ac590419f96360ef4587419b9c46158a0ccc7bf15c20e24580419785d22552030c0611281) (q (ReplayFast.packedGroup 6 0x1aec3638063000a0cbc0aa86c30b0200b41bd80cf0b2208745068a6914ce29ac52681cf010e0364a7d86a324f63e2440185010e2e46d41b280b3015a0ab499180bd01f207ea059c0b303d9033e2bc807f0a8a51141e981c1039251dc195816b0a3206343fe8397019d01fe506805714d101be05d81f70c4a065a031c06f0b020184363815506f6267c35d806305da1b1c00281550d8601fc2c8858f011902ce0f3856d0789023605b857918da023426a95191e32053c0f38717226a313402880e103ee0994630408d8aea02dc2b68a3b02b2313402881e703aa1a8c04680cb03ee318203fcc6b05da02c426a807f18d902c62bc853d2a323c64195803880ff02dc51d8159189a01440f381d50e2e1c6c39791350ee245f434980e10a7201fa031c6c702aa2b3c03186c707661b1c0aa80b1016625c435d837b030255044e440b386f61b1c05880b302aa1aec0a98c6c816705543618b830d760dec6838cb110623e2405b84d50e2e02ca058c6c7000a0cbc0aa81710b1e087c0c180b112e2270c35d837b039e15b44e589b106823e240a791448163060c3638171043e055436180b10d760dec8cf8b8516d2135435181d5016e15b40f68717226a05a495940b183061b1c0b8821f0b1e16440aa86c3039e0dec0588caf0d76467c68284d51f12078a058c6c702aa31340e786c7000a0cbc0aa86c30af21aec8cf84d5016e15b429681ed06821c5c0588f89019607dc67441fb8ada13520f1c0b70ada473a0c1c6c706bd05c63638005065e055436185790d760dec0c18a6714d62504526817107fe15b42b784d514c214f478c8264830715e42a283d3038207240b5832b0a3206341cb9477284e033e067890682f315149834171810e05c202ac0551efa0c7479e4171941a07ec531416f93960c944b8416984da2d5a043ca4d07122832002c00500df0554033c6c7159d001600280638b02018635d802c800b05541be8005159d00766ba8f851e7e509c15e8e62800b0df41e481550d860014194951909aa01840318067003a0dec6574067843a085c1bd8a4d07ae2da2031c0610d860f2400283292a3213541be815506b2018c1f386bb14ce34141eb81591702119c043406386b201841e486c3000a0ca4a8c84d506fa055403186bb00ce119c937806f014f31b4048c159010f050c0ae406780ce29ac1eb8b8480cf0d640a98a3a80c7055417687d916ad0186361805102aa0df41bd8c4d02aa0df435d86c307920014194951909aa15b40ea806105da018c2c8840480c70ca4a8c84d5064e05e40ac8a3a80c315b4296806100c6087c89980cb00ce0f5c0ac8971277a2de2033c3ff14d501861a58b5718da0f8495240058d8601441be8155000a0dec626401d82aa1aec1bd90fb1966057c652868708ce46741248ca8800b01841be83c902aa1b0c2bc8359003a16442c7821d042e1aec03384d52a320cac002916b0e061e7c3dd89cd03e100160438b57000a31b2043ca6b14be283435183890a6e2802033c217043a075426b856d00c6019c1eb8159170a07ac2ba86a30e2e44d43bb84bf083e48145bd40678a5a085c10e8a6b141a4a942f18fa080c714b403383d714d6547c52f401d86b201842bc801d09b214f497387dd030622fc381859d08861e7a00ec06107920df402b81d506b2055436184d50ada1aec87d85dd00c60074033846700de056404384c102fe024405680c303de037438b8381226a4ad4636409196261e7a043c4d508ce01bc0ac8087017e1894a8586ef1d59021e233835902ba3212037ca6b14be0d7453140678a5a07541ac8a0d170a2ddc0ac85750d0e1a8c50084cd233a064403387ec80c7015ca2282ed03822de41ed8b7680c30df40aa857900c614f4030806f0b220dec8cf8f19136207dc1f1406f86f63c6427489b080c3018c29e84d906fa15e41ac80610b221aec8cf86912a323c6410f832b02e21e7c11987bb088607c4228859d0b4a16b40ff820103fa22fc3f4868f2a2901861ac80630a7a13641be83c902aa1b0c2bc89d502de1aec43c951922c23c64195816902e21e7c11987bb088607c42ce85a50b5a029c0f18227251e0bc498c82bf0d1e0f7445188bb010e01844c18e3080c70df41e481550d861354296856d00de02442c886bb06f632cc4d880b707e22da41768a4d02b2018c0f38ca50e361e5413e926687e31a1c0e781ed0e2e1c6c4e881a50f42146c34d919d1952178c8968ca481231b0c26a837d02aa0dec4d883f1149a0564048406f8d860f2426a856d06fa05540ea806f0b22163c35d8401080b10140ac81eb0e361e54933805d0bc617941dd841718bd10160ea856d09ae29ac4a085750d0e1a8c31d87170e3644d43bb87a1097e4b0420f919d14c618a49978a5e880307542b684d70af20bb42008b8512e215d434386a30c761c5c38d91350eee1e8425f92c1083e46745bd8629265e2dda200c1d50ada14b41a0814f016207ac06581010e2e3ab47c4862519090d060e3817d273e478463640b18ada053c05281eb07761c6c3ca923a80df0d6436183c909aa0df40aa86bb07e201bc0ac8091139602c44df80cb02020d02037c56d0a5a29ac4a086a307fe01bc5308497211501be8998a5f00de28045318381094e03eca5843ff928228341fccbc10c750fc62bc854507a607040e4816b065614640c694270f3e) (ReplayFast.packedGroup 6 0x3fc06591732a2e2a62042c64315322a5c0e686250fa901be010854501ae164c0378acb10d2219c552812912ce02bc0478085081a2adc8b08b2b0cee157c1c082f0815f0ba419a802110ce32144348545161e1e5c1c58b2b0eae1cac384839e80df151406b85930042190c037807d066a02bc044808b096a37fc1b186a3070a034c54182e70a6e2aaa057c6870042255ca4e80d3100a074c3d0808f233a02f203ec84312a621040948a8e80df035c01082e900de0cd40f4834e80df0ba40108abb03c2034a00ec07b0d7601dc01080630a8a1b1c0028579015e1f6417080cb00de254c4b38335070e0e7c3ab87a1069a34cca8c8167036a2c5400e406f80fa01bc642407d804201641b08387263e0cd403e8aad29ca023c2f28b02815f01ec35d80770042018c321800500b22b2459a8b19070e0b8403e89650112022c55a860d14ca2c3411c85e91f8901f6170849701760e8c37e811e80f71aec03b802100c615143638005288a01f417782e1013602bc19a807b0426568455280f7028501ee03180770d7601f41778021000a1514a2286c700f6026c17091330b2611dc8b980d480f75114010854501ae564c8998593018a02f423b896700f6257a06bc02104262a4c5529551151d03161748021015e035c10980c481af0cd417480210a8a44cc1b180d3161e0e2c3ab94af073d034e1c2834e815f2b0c5478acb02da084c8998abe80fb511435d80770042018c00280af05c2026c03e895312ce257c19a8687070e241203ec0210a8a016403e83352b421d5c3ac87a10df6034c0d8951901ae2c8c9a78b1c81af122c88a40d3804244cc2c98477023a034c5919561160902bea2286bb00ee00840028b3512ca1d84590809b894e026a041d17315490206177807680fb00845618761159501de35d86c700c616040168ace80c7151432186c7000a0204031802100ee02240459445043a1f64306869d0d76164c2ee82e108ee12d483280d50c4a057c094407780c6008404085450c861b1c00286bb06f6467c0578213031620942c980d700ee03bc4b3895712a20cf407a4077842600140c580210696023c041807700fa133c0b2935922a903be010951715ca082407a8c8481af0bd410991330a8a564c2c984770042035c573807b15c5035e10991330a8a564c2b5859308ee062c41282e100420e74a4e832f067a200c402807d0be61dc40a7803502ca03bc22983bb01ae2c1c0f28b1c81df084c2b5818b0ac21eec0ef820481af14b402c84eb0d26100c0b140af85c21aec01086c7000a035c06580ef015e16440fb8c851532064417240af81de164c23b8255015d03be010896712ae188c4a740af804202bc5528a9915261a1c07a80bb0c4a0e1475e87d30d260d9a057c021033202bc17294b3190a2cac0cf80bb0c4a3ad206bc2e10d760084363800501ae164404d80c5033202bc1728966818b00845528a93032a2a6a04dd2d50af2109c132844d0242031404d8517077d035e01095932266164c23b80d5015e256c4b381e512bd03565528a9b03ca2a5a057c02103320b9457894d51645018e04086c700c61f64002808b043a151432186c70d76164c2ee8477025a12d40578129045e08cc15840af821e2e12031c6c7159e1aec04085450c861b1c002805906f6467c26a852d0ada018c109818b104a164c23b80af0202095406a89bf1032205c31280d702f10356296856d08ee02bc080818b04260b8c3fd814f01de0354a8b8c8481df545c65340d583aa07bc38b871d226a1bec95a9355023102be10985450c86564c89980af024a272a057c21322661514ac980b7015e32cc6798cdd03aa1794914876f0ee64e7c88987f303de46740a7832f00f902be05b821322661514ac986430d0e02bc0ea80d51006201488987a103de053c03e832f069655c434d40d58c860382031c643233e13542b680ef0196018c2c880f302de26fc4e5815501aa4ad2079c1f7194e2de41fc8ce880c7018c4e580f31909018e0808643233e135408a816f137e05544b892b50c4a018c40189c10ef652cc5f480bc822b032c08093fc81df190c8cf84d50ada01640c189cb19662e1407782e30c761c7437d8115023e0344069849d19e6337421390da8307190c8cf84d50ada267c62686a30c761c5c89a947725650206002817100420204044808b288a190c55a860d161a12ac58c408182e2008435d8183233e062c1098545000a016459a896516520dec57788250d460e140c68b190c4a02020c6c59308ee190cac9913303462c8458686ad0ece0f7c29588070eda0ff43c383bb21cd060e0b88021166a2a8c4b2837b05d20d120bcd39b1d3d05c63638c6a82d3008456641638316214450b8aaa82bf23c4010885482bb2df40108a9c82ab26c40108956828725c4010894e81f32ddc0108a9681b32554010899e817b26f4010895a8127110c158408181960f044d58e9e80c7075c049400582aa1b1c567806302aa1b1c0028081042e1aec05e40cf9246115205ec581005a0dec048c16318d9020600286c700c61aec04040878f8e42e2040c1550d861604016837b010e0204636846701221354a8c814f02b902060af80bd00ae341c6738f890101021e63687dd09aa021c2338142810f057c04380bd82c62e12043c0571062341a002c1550d8e00140318087065e085c0bc8a3a810f))))) (q (q (q (ReplayFast.packedGroup 6 0x15a41be8571086601bc8cf803309ae42ec3d487ab222607b405691af083e1ddc35186b918d901be03181d5008e15a41be837b000a088403b87ab222607b405691af0f762322031c0470ad20df41bd806300de2da46578155039e1c52037c1d50ad2018c1be806f020207b488987ab21764624468919f012101c6a388a3a80df10cc031856906fa01bc127863b0e52444c57e87ab22d60212037c42506fa267c031c0d500c601c48cf837d00de339467b817b1d7d01be1be8071233e018c13090bb0f56444c75f8c6080c70144038919f086600cc85d87a913a2029c03f81d50ad21eac88981eb029e07b4056837d191e31ac631806307d601bc1c0935302fa142432e80af065e41ca037c4bd0116323c8cf8433006642ec3d787d70f5a1e8429480b307d60df4635865d0bfa02bc197806f0bce288434d406398d642ec3d687710f5206944e885290ad20f940318c5f01420f7c040838107f61a0c1dd86b70c52439a050c5e50a5215a405040a7808e0df45ab4081890e14a42f283df010101fe038919f086600cc85d87a9226a011c1be837b00fe491463640a1a6a650ec284808187f6138c050407f8ad22e045c28b830d462ea496b92c114fa08aa038c04706fa0014110807101623afc88987ab00ef462403f40718866011c002837d044207542b4807f23121eac3d69113010207ac8b5814f09ee0eec1e3807100ee2e0203ecb8500e2341a03bc0d716ed011e06a80a706fa011c8cf807d0106083c03b81d50ad20dec2c387ab22263afc0f681eb015a053ca5f8c61098656dc0bf89df0f0501de03b80a783aa011c8cf856911a242ec3d591130c760df44cf407786fa011c8cf807d010607542b485870f56444c75f81ed106a02b41be8c6106fa01f4062847724da0f92023c37d06f63134023856906fa075403b80e123121eac889863b1d7e07b40f58081015a053c05386b91395029e27b83bb22da14443f1837d0d7203a43d98ce919ba029c9be40e180ee011c1be86b914d501de2b4837d00ee0384069c569128206a4534407783aa011c2b4837d00ee46243d591131d7e07b40f58081015a053c27b83b501d231ac4558c611752130c24983d107024c8c10c404781aa034c2b4837d000a07540718225012246243d591130c763afc0f681eb102e272c4df8081015a053c15483070fc6134c36a83d125aa011a071c1d501a615fc2b4837d06f603a451d91890f56444c75f81ed03d60204056814f09b245b427b85130a2a0ed407180eb11f634146818ce5072a1c3c1e886b717be1fa4a1193e881d7034c8c4814f01c613dc1dd87ad06fa035c63540e3a2da144c3f184d90afe0df41bd8cdd11da33441ca83cf0d6e508c444832324e9035e24c917d0ee222c499440d386f6034c2b4837d01ae0244070d1890f56444c31d899e81232504212809081af07541be856901ae14c42c387a90f5644d48898ebf03d6053c51d808122da144407080eb18c1035e0ea856906fa01dc8c487a90f5644d48898ebf03d602040a787e322da336c66c8cd10a2212fc0758cd280ef15a453480771751017626b815900ba1e6c1f7819c81ab0dec069c37d18990316419838106fa467c03e808306f631ac2c287a9226a31b495a8c4c81270e1c049408f811e319a05ecaa500422e12059cb4d026d02c65bc807119cd02be62f85fd1769029e2778cf280ef0e1451d406780ee019a04dcb7f00422a7a049c7530db2274489a854d0a964612048c24714cd023e0108ad8811b3c4c82c84e320d9021685d8032810714a4a34408180660754209407da2ba0ca4406407b8042019a03bc02100ed01be0288c6300de2ed203bc00518cd01c60f9807080df121c3af4067800a2b62031c05118be179463540618cee1a22021d14328ed00163618004803b0e0416b400580a21aec031806f143a0184033807b067e1b1c03782e100ee018c010801d000a4eec1a9807d03ba32842bc8035083a05dc44d81a1248e4a3c2a1916b00860dac38c85c480fb546429d833f0042038c7098ab880df01bc033407b80ee018c033864300c2007419d832c80ef019c1bd806f80c2007417a802100de0cfc07a8acc80df00841ad406380c200840318a9080cf0bbc030c6c7159e16040308063003a1b1c2bc806702e201bc35d837b00ee49bc03d821109b214f4a8c8e45065622fc381859d012501ee2338643014d01de35d86c700c62e1400e806702e201bc1bd815280df1b1c0028059141a1aec233926f14d6298c52f85370bca120c53a40678d8e267c32180670d8e0dec05885910a7a1aec00e808c80cf019c32184d50d8e267c0ac86c7000a016417180b714e2122c24b8c6301363182033c01d00ed018e031806700f6001402c806e80f70bbc031406f85c20aaa033c01d05e6018e03386bb039e1b1c0b8801d000a01642c0802d06f601bc02b8131025601dc29d818100c60844a8c814f06560674158870b0e1a1eec4e8911308a24ec4ac3818680ef1b1c51d406f8d8e190c2c0802d06f607cc00e8091039e25045358a4d016e3e2438b80b280c714bc91581590bd90076363800500c601dc01086bb00f60074040806f010601dc00286c700c61aec03d801d010201bc17080210a8a1a1c047807d066a02bc044808b043a29942c98477025a050404240afa2e6050a03ec54512a601f4a19408f8042) (ReplayFast.packedGroup 6 0x41aa057c0af20bd03be851864f0caa42a2075c64d0cae429a073c0e70206042c75540e79da6044472340e386620cd455a405d80ba3b8a070c3131e7d03560c28e4881a70b5405cc0ed0cb102d6028849915a102ce4aa8059135101fe29b8a8280ef0164016406d8b3e0c0a031c66b0641016e1bc8063016a14a42b485870f5617cc02d91f90d7a00a4036405b816a14a402d85690b0e1eac88980e30052303a036cbff248a304202fc1590e4a1c9c889917d00bd016e1bc805a80c702d4014805900c605843db867716c9018e02c8b4080b71b1435e805a80bb0c6476d405b816a017402d8029175d016e02d805d816a00a403f805916ce0144069805d00b2018c05c8059043608b45a081610d924a0a031c0d300b215a45ac93330cee2d0202ec05d217649143d582412bd901760ea84d700b215a42b8806300ee02cc35180d500ba01b485d87a9226a1ddc25f841f25622d2a02ec68700b201b4503805d168d035602c806d16a1034e02c8b64817301b44b540b380b225ac39e893880ff49140368c1080ef01640368b5280c7016443e405b96aa016602d86b900b1016e02d80e1000601642c080d3267a24cc0688569016e014424f86b280b3000c0108c6d00b6062c2bf856901a6077406a854700b2018c65081f1079a107c03b91c3092a02e43d5877b087a0eec27a81670e9101de06980d500b202cc0318ca10006008402d80ff259a23c42a3890d28b1018e02c805b01aa034c0018021079a3284031816722ba267a031c0eb1225016602d80d31232038402d80d50a8e034c00185690042018c6758033091210848e180b928b21ea43d587b501a206943bd86ff1f1e110408b8cf705b6016403f8bda80c7038485d87ab0ef6444c3d481a501a601dc02d80d50a8e07740018569004202cca2c838f01a24ed405b80e300c61254220846305b601640148c21174a01fe301807e80c703f466f8c1f0912018c92f82db17b101de069805b123210cc01980e121761ea489a87ab0be6034c65087b50dfe444c0d280ff01aa077402d8003004201dca2c838f01a24ed405b834902360b6c073837b01c630845d2823b0c5212ea073c02105124e548fc8063184d038e0b081d080ef000c010807681ab034c02d891901a9035e0b0931c81ab038407f80d303ba000c02d857f0ad2008407e80d50b121ea43d581a50ef6035c2a0919f03e2107ca2c838f1a663c6406893b5016e1d1c27a83bb216e03bc07180e719a103be22286da81c7035c07080ff0006008406a805b0ad216243d580e319bd035e07080210006034c07f80d50ad2162405b805b28b203443d481a501ae1eac2f9911301de03c48d6944281e3008466d91f900523072077c0e10042000c06980ff01aa15a42c4805b28b203443d481a501ae1eac2f98cf123f20dec61040b38d4e02ca071c10101c503ae3e0881681c715042799161029e0eec96840e181a6016c00180210f82267a06bc02119d600cc9438cd481a7008400180d3189903565d68be081a70d64062c003010902ce001846081630084456407d871a0bc2004c009002a01f2057c64520c101b60b0891680b701b400180290b020084043805b0e7a4e240be865b189901b6014806c80b7000c02d404580520112043d1d7010d029e014802c80930a0c02440a580520ea2050c0b502b902568cf8a788123147c1bb408580520dfa040c02910d901fe23f878880fb0b2c0b94071871a2122027c4df031100d601a804e80df00a40db4023849a008a02ed1890f5a45f43b887a10f5617cc3d485350ae212642f2919d242e0172023cabd292d00a61be8005011e00a435c804700420dec5668047004201bc8cf8add15be03c456b406f86fa0dec023802103d20bbc038806f0f5244d4a4e8ade80e30bbc010871115bd01be2998029008e00841bd800500de162c2c3854b0ace01c419f9311067245ac16f8be3068e12042328b2280e314cc2c385670b160014023806f005200844fd82df22d624dc4fc8465090227f2037c41100f900a6023802106f62b34038919f00de00a4028804700fe2eda014c06f00e2467c0238029004200141c0838315ba2a444238051108a2b5c20c8533106a062c31a807f2176255456a83a70f5a1ebc24f832f117a1dc43eb806315a2134c2f290d324520f7c700862900b20fec56986b70776144c05281c680ff011c010875b22be42ec13d8b29160e14cc2584071808e008403f8419074e1d6c8af90bb15ba0144299807080ff00845e88adc80fb008485d8587165627fc594854b039501be023802106f60df40f489350ea61d6c037913522be138417a804700421a8c355805109f601c613d941505d62b4a037c75b22be581a031c18b0bfa05940b593190665011e023837d159d011e1bd837d189a018c35c8071233e01bc0ea80470ad20df446890bb0f56444c31d8143248a272a038c0630d7201c203bc48918c501c603781d5008e15a41be837b00ee04040f68717222627443d5807116f225c48598a0c80ef011c1be806f00c601dc03e92cd248a034c4e588f719b901f6219803326de034a03bc43303aa15a42b88971141a2e1471b86a308ee126c1d580f9259a00ca038d47700e101be1be806f00ee467c6308ebf22261eac85d809480ef01bc031804706fa001403b92450d7201f203bcb7915022832037c1d500c6)) (q (ReplayFast.packedGroup 6 0x41647ff9065003e02ec23e41df9e1e3bf41298f1083b31d8c14541d785c20b8c0a2405fa126012476a405b855e017c02d8e8f04a6375a0eac22318d1074e05e81d916ad07460ee808481ef175407b41cd852229920aecc6700b22b3a0a2c9c500b22562004c1cd00120c240434009865e072c004829503623cf2004c32f039600240588e0302ba23e413f81130b063f4c7908655039a02141b58373009a3f347e7839b028a17020e6c1cb075e3cf20a2c76905450026197830902ba0a5400481cb0b05002600981cd025e00240a28b631e410516223817f028a158a0e6d2cb01962eac44d844b0785072e1858319065e23e415c90808393072418c830b1b8107266ce830f1b1d07066e583131b2506de6b58d77061635ca0d2ce090502381209ec1b5036604f20acc1a512d1045608a81591e160c4c78b4159862217d209cc1590271035e06b807c80ab015469f8eea83532a3403d8aa8834b01ec4c041a39c0a379c18e8e3481c33e1c0708f7683430d4414682d0833f008c30a414b80520dc40a582fe833b0014a3f419986d20e5a0bec17d1dee3fbc18d8fd882fb05f479983191e4505f618b831d211905d60218397212e3ca418e8fe282d3143c28f81c282b305647f383151f99056618e831120ed04e678d8ef506263caa09bc28304e904d609a8fef1fa20c5477b4135826a41ec1888f32826b0c4c18e8f1c824b05d468040f380fa4dfc01940b5800a05ac03d8051000a03cc05a8483171503ce24c8487171102d60028b9300f633b2049c02906a5023e299801a80f7023c03d80930706008403e82ef066a14ccabb913d11961d6c2b3915f0b162b4c56b86b922d602d2071c02101c5024e079808f80420e6403e8005011e2b7c0498adc81e705a4010839900fa00140478add066a03cc34186b91b66014456a95a1090e1ef2079c021000a0e64047807d066a444456b85330d720144ad0919b0eb62b448af916b282a2b4a077c021161903ae169836b05ad01f6001807d0042056203ec029180101c6656802115d500de1178037042a0e3403e80c300e100de01b80050d9503a6689906d056a3a82060d00d024a0ad474a408d826a0232057c0af01d6194c0774037898603a401b822f01e605f4060820f0d861b1432d80848183130c074822f018208144ef87c88183130c09c80c1033100de01e8037026d066e02c808e833309cc3a7415195f62bfc5798af702a22c020cbcb27004233da0cad2cb0102027a0c8c0011e91030e06180dc81fb0c3c7a540bf81fa02fa07bc61d02e1004600880f6831b0044137407d802201f20c4c0110431061e00892a683070044214418180221d1a0bfc011124505f6008928e82f700442fb40dd802203720bcc0110bf505d600891b282e300442da416f9f72014c1878f20819f004406740b7816e50920b6c33718d500b6184802c82d70f9466b8ced090633f20b2c22300bb01740b2831704c505967c3831d1e7d035e06b8aa682c7088402e87650e0a0c7418b8f8680bb017477540d7800a00840b18bdd17b6035c5eb4163800a00845ee802100664dfc59d415f82ba36446e483131b7105760ae8b171b35057618583191b7d05660148ab882ab36d49258d6482a710ec0cd4143905204b415782b5120101960328f6682830c547c34135826a344c02d84e31a3904d615782b50ff504b66978e86825304a44144119823204b48388315212904c60148ab2825b046418d830d210104a6092830f20da3af41569032824b40fc75282ad2039046e160813282333cd478f830f1e49045e18d8fb8816f02dc15e906d056e02da088c319063a3c92085cd871b320abc6c541039b121e346a340fd856e0af48368313207d02fe05b813506260ae474a40b79d7a0ae4750406991f21ac413c80691d5e0c4c73a40b19fa23fbc1878fd880bf3fcc15d8e7e80b7404c746401f9ffe416430d9064803722e45f540138026000c455401380422112004c0110026002200bc29f19c60a62008c84700220ed4a09801b002e0164437401b802e235c29980fd076a112405680b7017e20548b488b4802f045c36388c68023211c01088ad108e004402d88c6802303f41da8011003e006c2d485a1002e042c02f84a7095a1814081886510b2215c4299291077a02c2081c02102061b1c47f41038216008408186c711f9040e01080fd00be12b408186c711dd040e01085a10b52042c07e805f095a181425383b50bca02c436388f2816316447c8405f824a1b1c02f8873004220fa02fc0b10216177407e83b9076e0b3402f8021020621a202fc5dd024a1b1c008801f11fe23d4088852d02ea08c4068884f0232087c08d92a3039e05640c0805f1dc9044608585dd0b52168436383a5023223f430288ef0bca1274088905c82070e6401083870232040c43288630ffe4144411849d074a214a085c0fd0966042a092c0b1108e016405340b1908e1af4058411f887231f208ec0db1e420c547dc411b905e00844114119901e008440c41178022007c00d8017115a00848aa41159f763f2418a8eee8223082c17182e11031043e1cb80431ed1042e31b846c8207213c40782e910c5024e04983872189040696a89d881ef0a9413740f58ea61d6c0d2915f28a903ae07580ee81e7030468440f19676008454640af815e4174832864720cd02be05786510c96) (q (ReplayFast.packedGroup 6 0xd603e800b02de000c0038013010a00d4071c7a3024900d603e800b052a001400186cb00d22d8c042837302be008c026836b032a2b140088161078610cc47c86630cca0a9c0a78007006a19b407180eb051e04840cd80090416029a090c11105723f5c7658e051fbe0fd47ec40e38e5a04843a2403582c201f401182950052004ca0d818302f617e42ec85db01ae038c01a819e8023475403a801082c301f4002816082ef151c29f8176822f045c02941a980fa0014112805c831f01f400282231b0635ac18c8d768317063c0c588b2833707945674163aaba2bea0aec00502b900ce0338033014d02ce01080b28017001c03e802906862a141259363001605ac30481198232058c15d8179845a1ce20b5c07d105200c41154117822e036a0b1c1df0e85008e0e4802282c3088407e414988d20fa209fc02109ee03860ea81b6816300840ea4059804201f40028059043a2e0a045c07d000a2a9404d83570141019e270807d0052001401084af00b208740f140078b9200a42f18007065e0eb41a883530bfe18041e1821100370014365807d00ce14a40458051159e033c00d90bb0f5a1e84ac780b0819f2b3c059c07b1521022e03e8161011502c641a8964811701f40148005004212bc0cd8cdb03c633fc98e80f2800f172c2cf802900fa03843668007075e03f2011c1c11b75001e09f85cb0052167c07086cd0b9216740038601010a0014365946100fa057c0348903032a0fb4011800903ca072c7dc816b219208d4058402387da01f40af806911f2004c0028053022243241b582b90c6608d405880cf016a4cf403a4007827e01f42e580290b3e038436688f90b36183407183cb02ee001c0f7825b0c2a02cc03e800501162034011821901e24dfc0d440b3816601f209fc07d0b9600a42cf80e10d9a17242db859b0cc617fc00180e30292005409f825b0c2a08a403e88f9010a044413c822f06b20ae43348fd71fbe0ec42e9861305ed0526014859f0d9a01f410b806881c3172c2cf859b005201f414a823306020c0c1b7801501c2198c2ff842281c3172c03e82950b3e00a4180836f0b3a004c00180e102f2038c02940e18b96167c014807d052a0c04181836f0466038400185c909ee0ac40a480050c1a071c32d8162838f01f4002800323aa022498986cb038e04bc2898db3016a05f2070c5cb00fa0a541b78bd3056102ce00280e103360144567808f01662b72070c22301c108ce03e80290af60c0414a4231855e3ed2117cfe105724252004c319061e0022116cc3f06360c34820422b81d20c6c109cd0d1e0104b6414812912020abc690812c83bf077c753830d1d5d077e18d83151d450636940818c811b023418a81df1bc9023681c8ff71c3e094c81e405ba0da3c4c18a903e806300a491f807d011a016c68682af0ae63ad475e8031063620a40e68ddd03ae3a0c134806b06863aea0ebc28700d9016e0468029247e01f47488d131c9a0c5418d8e87105207340368293050e016a046c07d055a0aec04641d580fa001426a81cf26fe4f0467f41b780fa00145bf8b83152a1394050409987ee174405d85f0811b0c2481980991e0e33842cf8c77011a20a418786cd2039023691f902b039a023470e4099861248fc815831b062a408480e81cd1c3a01b4046c02f04ba0a4c143902f00d63fd201fc57d000a023401f82231aaa06dc16e403f810a023406586b90afa065403e80051266074404c933501264dd401f9265078601447dc80db03ae0c746c48fc1008e16ac27182131f85023604986b9010a00140ea8029056248fc197809524ca01440d981d7011a1354047c005164a1a24594808f134d0646000807d03221e0c18e81951dd1028e0518099056102be0578050844f0b4c88382ce843f0b1416386b6816700142968ad900a2006c059419b800a066a10ed37f19fd07f61c88a9081b303644b341fb83fa01ec0fd421b80ea05ca10ccbdd00422ac2088c07d0052371c6e28fdd212a0444189907106de051c1b8879f009a085ea0f83c30fcd085617182e1133d084e14289a709aa122c58e421189aa2b5a105c7b7006505b618d8e2881f718dc07d8472824b08cc1538124828b08140a240e381c605b45da420986de0212102d2ed09362f1a100c153088507fe2b98e5483fb03644e541fb81b225ea023c005010a011c11141f981b2272c010896681770fdc3e187c50ec61bb41ea80bb004907de2de85bb0b7242820f9c96d00f6267a06cc1f306f203620f9c00503e602cc4b641f3933a07cc922895483e7001435380a712c107b603e84dd09be0c0c0f641f189ba137c18181ea83df1354557868883db35146ab83151a9d07ae6b38dd1062a36f201bc393006d06de0db8d6900fa02046ae831d1b0106de97d80011af900267e58d8f001103f607081b7039603f400441e983d22c0c24d895c83d31254246895a834b0fdc1ea802b18b101b61218245001a01b209bc13703490046119801083cf09ac0fc41e5866a0bba084c0e527d103de11980f682031ae40f4400f8016003c006810081df03bc66d4105963a121458340e781ce3a5c7668105208d041e0848f6d1d8a041c6fc41e3952a2e0c05084af1689078683e8e2d20f240fc83f80491da1016657f805919fd01ae2e187370ea21cd437685d1009616f41fb861b0bde545c035401f9c4e) (ReplayFast.packedGroup 6 0x360a037c02900fa0a440438f7702823b8a035c2c70c9201e4028402b803601f4015806b00020274965937500a901b60bc82af1a4d01ae0158063003600be014800100ce0dbc6f48d6b0f76054a015c039005e001c00d806300da01f4014923f13de097403580671cd239b47308e65061e01940e682871baa00ac72d406b8002006a017c0070036018c0368039000200a44f7825d247e0aec03e80671eca3dd47b78f6b061e00bc03281cd050e37cc0358f4e80db01b401c82bb00fa000403381851eea0c547b2406d801a000403e80671cda398418a8e4880cf0dbc098400d80fa00a473e8d4902061ccc7258315001a39ca031c00300360ae4159807d046e22dc042836f1ab101761b88084809f013c02e908106223cd202ec31d06263c7a027cff11df20c547e94043a156010c850400980fa000c0428111039600247f84045805207748dd83c31215006e00d800300fa00a47d18d7f1afa3d2418e83131dd23dec0228783013e049c0198e1b010a13b4a62404580060822019c029024e0f0c6a0401b800e01f4014923f003609747ce8fa31afe35f47c981f7009e3e1414882871bf63d4c019803d008a03fc06484330c3500ce6fd8e6b00660092027cfa3005248fc03e831b061e3ba47bd8041028e165a015c02b00d500961fb8099004a19dc0ec86e8808b00ac1fb85e0808718447214035913602545d5401b800e00d400d8f9c806b00a41288a6500673dc4735810d1bf5006e014806d018a00a4122859b04a2299463b923f000601f40ff801b006611f47a9809122ee016c0188283058201bc0ac4033a1423cbc18a90788037390c6f583151c59005603d89ed02b60282006c36f0f760802005cfc11fd20abc7d940078006003400d800700160054052814b0d720d540cc401580060214003801b06de198c006800300520682005c043006a00cc0038663003600340058003002a0dbc158825726760b4200ac02904ee10ec2bf835106a6052c18082ff0bf208f4103866b002a05240d740438036000c1b48084806b001c331866500360034005800300520014111835106a60a5c02180350d72066201ac6b70069010e0319326806b001411181f305f200d41b78d4d032100d603e80291c72043c0218175022637da019c05d000d007603e815702b6023c0cb40078006001401486cb28c2006c006800b000e004c042836f06e20da401f885b003a175439f8045051a05c4113810905620bf40bf846a803b004c35b868b0d1a52d415881870535006e0068003000e001400e801b00661b2c042803f01ee0492019c6b9006a1994019801b001a002c00181fb000a088c03e8055036a041c05192cb007100d600e800d0006001c01480350bf20d4201ac01302e202140e882a710fd00ce00680030125006e0148003001a0d4c001800500665184365800d0016001c00d81b5036606e40d580350c0a4e842eb80810562087c0994035801a000c019801b03660cbc2f1803502ba020c1e1916b0816484a01ac0050d96008403d88351521006e001803309e6003419785e30422019c00d915d019d00ce35c800d000600a41a980070006002c006801d0cca00cc19780130bc60314038814f036a04f40d9803b0276022c02780348117004c02780838052078c02b805880e301f401485e3022a13cc03881e300b201cc053807f81e6073c4ca407380fa00143448163160101c6009807d000a178c010807b05b22a8c05e809b014203c434386770aca180c2fc818303b64d2a02ccaff00b233e202ec003001a00a43018350806b008403d808a806700a41a9801300e50076006800b000600a400285e309ba16b493a86cb0cca198c336835106a60a3414b8603006a02143e0803500520d4c290851d0a260cbc00e805d027a06cc481843300664584026837306da29fa019c03303f90176009807d02720db41b58563029a0ac416980df0f6603940bf8430803b00a41a983510a2601f4002805d28fe45b40e9807b03ea020c00e8123016e02fc2c1831510762b3a02ec005264e04ecaef814f01a202b40e9807b03ea015c9428afe809f059c05c403580520d4c290851d0a4a144c197807d000a00d4027807701b2040402e8071036604d40f4849b09124a245824071805201dc290851d002601f4002932711aa03ec08380d1040606040a88563074244f420f8753160e2c74082882c80bb01c45978b2d16121a8c03f404f80fa00141cb80430446235201ac005006a0ac41b5804f044600e2027c07d0052001437080770e9a06cc06c8115026a0b7c102403580fa00a400281950196045409a81c32512088c0a2807705be0362006c035001600a40098cab001a013c0a3825f0d9a38e41b7805d0cc60ac401d80d280bb0dbc2d3800b0006001c01494610c0a05dc1588127298a240a027c035001601f4062836f022d00660cd81e501c1003601a814b005232ac0058003000e01f40af81611c720bfc1808277035213cc00685a70cd603ac30283d90cca1ae40be8019009e01dc06c819b018e044c0d181bd00b9031e7de85af1e19013e03e800502c90066006801900fa00a400281c50a4e013c111931708d201dc06380d90336039a075c1a901d604820b0c0030016057c01a836f00fa045c0ca82b082bf15fc0c74121a1da07142049451035903ae01481770a8e06a2045c08b1545)))) (q (q (ReplayFast.packedGroup 5 0x35a00ac029000a088403a802f0cb500260018001001a02141b780070052001400a8009033a06cc016865a802b02141b5836f00fa00a491f89ef008200840d880ab05820b0c0f0804903660c3c00a4049a0da42ac8508ed91c8601248564015802a421a010c029000a086c1104015a11e412c0d880ab1c660b04161805e801b000c042800d00ce08dc03e8057004200540f540218052003403e806700ae04641b9923f0006004c010857d0d72158c05480e306a208fc0c68038804300a4006807d00ce015c08c923f09ee0004001800706e60dac0338029247e01f419781cd009e01dc0108093041e08f40fc82c105be016c046906920b638a41299000809f01f4002804e80af0dcc1b58029001a48fc27b80670002000c009807d000a0274a038251007a4bec396812b031208840a6817f0c164c3419780390d72013e00d802100f6026c55180bd0142074c317934e8073000c09f80ce801b0004001800700fa02141b78115052a013c15c82bb0b2a003401c8051042a194c32a812f1fd500e61b9836b0002000c0148007000a00e4111812f0256199c161829d06a100e60148353041e08f402386d2805f1454459402d8a2a062a015c07d036e01640588060804301cc57f401b80fa0084016805900fe06da00bc143105204b418782bb01d100060018085005e018c00d8001002b157426c8029020648fc229882703da0aec0aa811f1b690006017802b0036000c0148001002a00e463b8057002e07340438064802f046c1a9801680af00540148003005600bc038801b000200e463b806300fa0254041811b03fa005c010832f00b2015c18f80a0802b006c017800106de018c03e8015022a0aec006401580e200bc00d800300fa00a491f84f7011203543b2802100290226014923f003600bc000802b000e020c0998169058e03b444795b7012d020e0448a6480f301f401880e901820c541094071a82200aa037c0f900f62bca035c081013e00ec11a844b0089015621a823121e900be00180850036018c01780010056000c0148013000e01f41b5837300d63d1c6b48d6b00aa03f4481804d046a0fb40618f431e8a0fcc1a88003000e01bc9d280b480df4e9c077805701f101ae00d800106e60dac031802f005603fc00180290026001c91f8251007a501c06e83ed00d60204037807100f24e9c16182c702760a4404480871d863d9c7c18f7f1ea23e040f383f305f501c600d80010056001c04b800300520b1c09d93e10522022405a80871f0101be11a84c31ada09646bd406b80520944a03837300fa01ac038806f027608d46c08d71062a3572037c08900dd01c66b98d5f062a) (ReplayFast.packedGroup 4 0x4ac097801509ee0024006807d055e01b402e85ab003a1ae400dc01b009d00760038417002a0024001813f016a01bc81492ab2059004e01e8085002615fc0e8809f0ffa4dd401b818880330974003800300020024006807d000a088c11080ff0256064c00a94790ffa10cc00c801d003e18440b68de4803f416c18d8f0e803b3c4418d90308033412482286111c41005600184f7065e013c35c8038802300a491f8079006205ac074832f039a075c00883050b7e01f415a90131fe640547808e19087209c402580bb0ba20fdc01281a50bde03fc321801c8023007c74f400d804e0034014882700fa004415781f0802300a4413807d1aca36dc18a8cab1b610036013807d05623ee404080db063a365c1578d888013000c03e8029001a02141b780090102209c05f81028013000c000800d010a0dcc1b580070052002400889ef002a069c04a80ab0582083400c804f0002000c0d980070d7202cc028802b21210066000800d000602141b58029000e00240088015034e0dcc4f780ab0582083404a807d00421ae400c402180020034001808506d600a40038009002200540d3837313de02ac160820d012a01f400dc01b03350046042837306d60dbc03e8005002a06c40d9806900462b1415088f9120601aca13804d057204dc20b80110786)) (q (ReplayFast.packedGroup 3 0xfc02380cb03f2003c03b85ab0d122c940828b1d01ea538a00cc009002200a4001800d06a6005200bc1b31a8100567dc82b100fa045c0b7805300ba00cc18c801382160132008c0030012000403e80290022004c00a81b3002d0056014807d04ce051c1a98014802f02544158015802e04a2009c029002248fc0018085008200d402289ef000e0004004800d259600cc396812f02560dd4009819d053e0b2406680ae802300a491f800700060004004800d000a13dc0088251007a097439680130446088400c80ff0256064c00a94790ffa10cc00e804300361ae420c802a8037000c00d807c803b000400180050446) (q (ReplayFast.packedGroup 2 0xa4006801105620054002811d007606740d9872d02e602948634005800600240038001001a004400a8fb90562021403e802900ba0da400b80db063a00642798013037601f418e82b1000a002c271800f04460284097807b082e1a2467a8cd501e6123402a8fec801f06fc1978029000a08f410780d1266a) (ReplayFast.packedGroup 0 0x24000800300fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34505 : (runProg 6 (evenMask 217) (s34505,get4 s34505 0) p34505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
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
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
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
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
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
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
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
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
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
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h22 h27 h30 h64 h78 h87 h88 h91 h94 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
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
  have u62 := (R u126 Z3158 126)
  have u125 := (R u128 (R u126 (R u94 Z3188 94) 126) 128)
  have u122 := (R u128 (R u126 (R u94 Z3197 94) 126) 128)
  have u118 := (R u128 (R u126 (R u94 Z3199 94) 126) 128)
  have u110 := (R u128 (R u126 (R u94 Z3200 94) 126) 128)
  have good : Claims4 f s34505 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R (R Z7510 u88 88) u122 122),(R u1 Z3 1)⟩,⟨Z753,(R Z4916 u78 78),Z753,Z753⟩,⟨Z1862,(R (R Z5588 u27 27) u91 91),Z1862,Z1862⟩,⟨Z2670,(R Z6781 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z180,Z4270,(R (R Z7728 u118 118) u122 122),Z180⟩,⟨Z1007,Z5046,Z1007,Z1007⟩,⟨Z2054,(R (R Z5683 u27 27) u91 91),Z2054,Z2054⟩,⟨(R Z2972 u62 62),(R Z6947 u88 88),(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩,⟨⟨Z354,Z4588,Z354,Z354⟩,⟨(R Z1302 u91 91),(R Z5156 u78 78),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2218 43),Z5782,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z3412,(R Z7215 u88 88),Z3412,Z3412⟩⟩,⟨⟨(R u43 Z519 43),Z4789,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5273,Z1572,Z1572⟩,⟨Z2435,(R (R Z6286 u16 16) u122 122),Z2435,Z2435⟩,⟨Z3680,(R Z7356 u16 16),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4048,(R Z7593 u118 118),(R u65 Z34 65)⟩,⟨(R Z826 u78 78),Z4947,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u45 Z1892 45),Z5610,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R Z2731 u118 118) u125 125),(R Z6819 u88 88),(R (R Z2731 u118 118) u125 125),(R (R Z2731 u118 118) u125 125)⟩⟩,⟨⟨(R u65 Z231 65),Z4453,(R (R Z7828 u118 118) u122 122),(R u65 Z231 65)⟩,⟨(R Z1041 u88 88),(R Z5069 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2071,(R (R Z5704 u27 27) u91 91),Z2071,Z2071⟩,⟨(R u45 Z3119 45),(R (R Z6980 u88 88) u122 122),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z380,Z4680,Z380,Z380⟩,⟨Z1336,(R (R Z5175 u78 78) u124 124),Z1336,Z1336⟩,⟨(R u107 Z2238 107),Z5831,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3458,(R Z7246 u122 122),Z3458,Z3458⟩⟩,⟨⟨Z589,(R (R Z4840 u27 27) u91 91),Z589,Z589⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5311 u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z6402 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3735,(R (R Z7392 u16 16) u118 118),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4138 u78 78),(R (R Z7641 u88 88) u122 122),(R u65 Z69 65)⟩,⟨Z929,(R (R Z4995 u27 27) u91 91),Z929,Z929⟩,⟨Z1967,Z5643,Z1967,Z1967⟩,⟨Z2834,(R Z6872 u122 122),Z2834,Z2834⟩⟩,⟨⟨Z277,(R (R Z4493 u27 27) u91 91),Z277,Z277⟩,⟨(R u87 Z1186 87),(R Z5119 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2090,(R Z5735 u124 124),Z2090,Z2090⟩,⟨(R u128 Z3299 128),(R (R Z7056 u16 16) u88 88),(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4741,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1433,(R (R Z5235 u27 27) u91 91),Z1433,Z1433⟩,⟨(R u107 Z2272 107),Z6006,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3557,(R Z7299 u16 16),Z3557,Z3557⟩⟩,⟨⟨Z612,Z4861,Z612,Z612⟩,⟨Z1755,(R (R Z5359 u27 27) u91 91),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6528 u122 122),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3793,(R Z7427 u88 88),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z158,(R Z4175 u78 78),(R Z7675 u88 88),Z158⟩,⟨Z991,Z5013,Z991,Z991⟩,⟨Z2018,(R (R Z5664 u27 27) u91 91),Z2018,Z2018⟩,⟨(R Z2866 u64 64),(R Z6921 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z330,Z4520,Z330,Z330⟩,⟨(R u22 Z1216 22),(R Z5138 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2155,Z5762,Z2155,Z2155⟩,⟨Z3328,(R Z7177 u16 16),Z3328,Z3328⟩⟩,⟨⟨Z478,(R Z4763 u78 78),Z478,Z478⟩,⟨(R Z1488 u30 30),(R (R Z5253 u27 27) u91 91),(R Z1488 u30 30),(R Z1488 u30 30)⟩,⟨(R u109 Z2326 109),Z6174,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3632,(R (R Z7328 u16 16) u118 118),Z3632,Z3632⟩⟩,⟨⟨(R u109 Z664 109),(R Z4886 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u43 Z1792 43),Z5381,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2617 113),Z6742,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3845,(R Z7451 u122 122),Z3845,Z3845⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3885,(R Z7527 u118 118),(R u65 Z19 65)⟩,⟨Z774,(R (R Z4925 u27 27) u91 91),Z774,Z774⟩,⟨Z1873,(R (R Z5592 u27 27) u91 91),Z1873,Z1873⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨Z184,Z4290,Z7754,Z184⟩,⟨Z1018,Z5053,Z1018,Z1018⟩,⟨Z2058,(R (R Z5688 u27 27) u91 91),Z2058,Z2058⟩,⟨(R u43 Z3016 43),Z6961,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z360,Z4604,Z360,Z360⟩,⟨Z1307,(R Z5160 u78 78),Z1307,Z1307⟩,⟨(R u43 Z2224 43),Z5789,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3420,(R Z7225 u122 122),Z3420,Z3420⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4826 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1588,Z5278,Z1588,Z1588⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6302 u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3686,(R Z7372 u16 16),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4076 u27 27) u91 91),Z7612,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4981,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1924 109),(R Z5614 u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2787,(R (R Z6827 u88 88) u122 122),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4472 u27 27) u91 91),(R Z7843 u118 118),(R u65 Z239 65)⟩,⟨(R Z1093 u86 86),(R Z5078 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2078,Z5710,Z2078,Z2078⟩,⟨(R Z3232 u64 64),Z6994,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z386,Z4706,Z386,Z386⟩,⟨(R u94 Z1345 94),(R (R Z5180 u78 78) u124 124),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u43 Z2243 43),(R Z5847 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3464,Z7266,Z3464,Z3464⟩⟩,⟨⟨Z593,(R (R Z4844 u27 27) u91 91),Z593,Z593⟩,⟨(R u94 Z1652 94),Z5344,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u113 Z2513 113),Z6426,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3758,Z7406,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4146 u78 78),(R Z7647 u88 88),(R u1 Z89 1)⟩,⟨Z933,(R (R (R Z4999 u27 27) u91 91) u124 124),Z933,Z933⟩,⟨Z1976,Z5649,Z1976,Z1976⟩,⟨Z2844,(R Z6901 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4497 u27 27) u91 91),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1192 87),(R (R Z5124 u78 78) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2095,Z5746,Z2095,Z2095⟩,⟨(R u128 Z3310 128),(R Z7065 u16 16),(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4747,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1451,Z5239,Z1451,Z1451⟩,⟨(R u45 Z2299 45),Z6044,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3581,(R (R Z7303 u16 16) u118 118),Z3581,Z3581⟩⟩,⟨⟨Z616,(R Z4865 u124 124),Z616,Z616⟩,⟨Z1770,Z5364,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R Z6562 u122 122),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3810,(R (R Z7432 u88 88) u122 122),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z162,(R Z4188 u78 78),(R (R Z7680 u88 88) u122 122),Z162⟩,⟨Z995,(R Z5018 u124 124),Z995,Z995⟩,⟨Z2035,(R (R Z5668 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u49 Z2902 49),(R Z6927 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4541 u124 124),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1221,(R Z5142 u78 78),Z1221,Z1221⟩,⟨Z2178,Z5767,Z2178,Z2178⟩,⟨Z3352,(R (R Z7184 u16 16) u118 118),Z3352,Z3352⟩⟩,⟨⟨Z495,Z4768,Z495,Z495⟩,⟨(R u94 Z1493 94),Z5258,(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2333 45),(R Z6234 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3639,(R (R Z7335 u16 16) u88 88),Z3639,Z3639⟩⟩,⟨⟨(R Z693 u16 16),Z4900,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1833,Z5389,Z1833,Z1833⟩,⟨Z2647,Z6758,Z2647,Z2647⟩,⟨Z3854,(R Z7470 u118 118),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3988,(R Z7570 u88 88),(R u65 Z23 65)⟩,⟨Z809,Z4933,Z809,Z809⟩,⟨Z1880,(R (R Z5597 u27 27) u91 91),Z1880,Z1880⟩,⟨Z2681,Z6799,Z2681,Z2681⟩⟩,⟨⟨Z189,Z4312,(R Z7761 u122 122),Z189⟩,⟨Z1029,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1029,Z1029⟩,⟨Z2062,(R (R Z5693 u27 27) u91 91),Z2062,Z2062⟩,⟨Z3054,(R Z6967 u118 118),Z3054,Z3054⟩⟩,⟨⟨Z369,Z4620,Z369,Z369⟩,⟨Z1315,(R Z5165 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2228 107),Z5801,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3436,(R Z7233 u88 88),Z3436,Z3436⟩⟩,⟨⟨(R u107 Z556 107),Z4830,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1613 87),(R Z5289 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u128 Z2481 128),Z6310,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨Z3707,(R Z7378 u16 16),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4088,(R Z7625 u122 122),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4986,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1939,(R Z5622 u124 124),Z1939,Z1939⟩,⟨(R Z2810 u23 23),Z6843,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u22 Z255 22),(R (R Z4479 u27 27) u91 91),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u22 Z1101 22),(R Z5083 u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z2082,(R Z5714 u124 124),Z2082,Z2082⟩,⟨Z3237,(R Z7012 u118 118),Z3237,Z3237⟩⟩,⟨⟨Z397,Z4718,Z397,Z397⟩,⟨Z1424,(R (R Z5187 u78 78) u124 124),Z1424,Z1424⟩,⟨(R u43 Z2247 43),Z5856,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3498,Z7278,Z3498,Z3498⟩⟩,⟨⟨Z602,Z4849,Z602,Z602⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5351,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),(R Z6450 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3762,Z7415,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4154 u78 78),(R Z7661 u88 88),(R u65 Z117 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z5004,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R (R Z1993 u110 110) u118 118),(R (R Z5655 u27 27) u91 91),(R (R Z1993 u110 110) u118 118),(R (R Z1993 u110 110) u118 118)⟩,⟨Z2852,Z6906,Z2852,Z2852⟩⟩,⟨⟨Z300,(R (R (R Z4501 u27 27) u91 91) u124 124),Z300,Z300⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R (R Z5129 u27 27) u78 78) u91 91),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2099,Z5753,Z2099,Z2099⟩,⟨Z3319,(R Z7124 u118 118),Z3319,Z3319⟩⟩,⟨⟨Z460,(R Z4752 u78 78),Z460,Z460⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5244 u124 124),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u45 Z2307 45),Z6064,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3613,(R Z7310 u16 16),Z3613,Z3613⟩⟩,⟨⟨(R u45 Z625 45),Z4872,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1775,Z5368,Z1775,Z1775⟩,⟨(R u49 Z2579 49),(R (R Z6694 u118 118) u122 122),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3826,Z7438,Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z167,Z4209,(R Z7693 u118 118),Z167⟩,⟨Z999,Z5025,Z999,Z999⟩,⟨Z2046,(R (R Z5673 u27 27) u91 91),Z2046,Z2046⟩,⟨Z2950,(R Z6934 u88 88),Z2950,Z2950⟩⟩,⟨⟨Z341,Z4558,Z341,Z341⟩,⟨(R Z1276 u27 27),(R Z5147 u78 78),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R Z2203 u110 110),(R Z5771 u124 124),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3384,Z7191,Z3384,Z3384⟩⟩,⟨⟨Z505,Z4774,Z505,Z505⟩,⟨(R u94 Z1498 94),Z5264,(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6250 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3654,(R (R (R Z7339 u16 16) u88 88) u118 118),Z3654,Z3654⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4908 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1847,Z5399,Z1847,Z1847⟩,⟨Z2652,(R Z6766 u16 16),Z2652,Z2652⟩,⟨Z3861,(R (R Z7484 u118 118) u122 122),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R (R Z7576 u88 88) u122 122),(R u65 Z28 65)⟩,⟨Z813,(R (R Z4940 u27 27) u91 91),Z813,Z813⟩,⟨Z1887,Z5604,Z1887,Z1887⟩,⟨(R u49 Z2700 49),(R Z6806 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4424 u27 27) u91 91),(R Z7808 u118 118),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),(R Z5065 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2066,(R (R Z5698 u27 27) u91 91),Z2066,Z2066⟩,⟨(R Z3075 u64 64),(R Z6975 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z376,Z4656,Z376,Z376⟩,⟨Z1322,(R (R Z5169 u78 78) u124 124),Z1322,Z1322⟩,⟨(R u107 Z2234 107),Z5813,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3452,Z7238,Z3452,Z3452⟩⟩,⟨⟨Z579,(R Z4835 u124 124),Z579,Z579⟩,⟨Z1625,Z5303,Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z6336 u118 118),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3715,(R Z7385 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4118,(R Z7636 u88 88),(R u65 Z65 65)⟩,⟨(R u22 Z894 22),(R (R Z4991 u27 27) u91 91),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1962,(R Z5629 u124 124),Z1962,Z1962⟩,⟨(R u87 Z2828 87),Z6863,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z262,(R (R Z4489 u27 27) u91 91),Z262,Z262⟩,⟨(R u22 Z1108 22),(R (R (R Z5115 u27 27) u78 78) u91 91),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z2086,Z5725,Z2086,Z2086⟩,⟨(R u128 (R u126 Z3292 126) 128),(R Z7025 u122 122),(R u128 (R u126 Z3292 126) 128),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨(R Z403 u88 88),Z4734,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1429,Z5197,Z1429,Z1429⟩,⟨(R u43 Z2251 43),(R Z5867 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3545,(R Z7294 u16 16),Z3545,Z3545⟩⟩,⟨⟨Z607,Z4855,Z607,Z607⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5355 u27 27) u91 91),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6494,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3767,(R Z7421 u122 122),Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,(R Z4166 u78 78),(R (R Z7669 u88 88) u118 118),Z141⟩,⟨(R u87 Z969 87),Z5008,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2006,(R (R Z5659 u27 27) u91 91),Z2006,Z2006⟩,⟨(R Z2861 u64 64),(R Z6917 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4509 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u22 Z1212 22),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5757,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z3323,(R (R Z7168 u118 118) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z472,(R Z4758 u78 78),Z472,Z472⟩,⟨Z1466,(R (R Z5249 u27 27) u91 91),Z1466,Z1466⟩,⟨(R u45 Z2311 45),Z6118,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3617,(R Z7322 u16 16),Z3617,Z3617⟩⟩,⟨⟨(R u109 Z657 109),(R Z4880 u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1781,Z5374,Z1781,Z1781⟩,⟨(R u113 Z2604 113),(R Z6719 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3830,Z7447,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z176,Z4240,(R Z7714 u118 118),Z176⟩,⟨Z1003,Z5038,Z1003,Z1003⟩,⟨Z2050,(R (R (R Z5677 u27 27) u91 91) u124 124),Z2050,Z2050⟩,⟨Z2966,Z6940,Z2966,Z2966⟩⟩,⟨⟨(R u87 Z345 87),Z4572,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1286,(R Z5151 u78 78),Z1286,Z1286⟩,⟨(R u43 Z2212 43),(R Z5776 u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3393,(R Z7198 u118 118),Z3393,Z3393⟩⟩,⟨⟨(R Z510 u78 78),(R Z4781 u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u126 (R u94 Z1549 94) 126),Z5269,(R u126 (R u94 Z1549 94) 126),(R u126 (R u94 Z1549 94) 126)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6264 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3671,(R Z7345 u16 16),Z3671,Z3671⟩⟩,⟨⟨(R Z748 u16 16),(R Z4912 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1856,(R Z5409 u124 124),Z1856,Z1856⟩,⟨Z2661,(R Z6773 u16 16),Z2661,Z2661⟩,⟨Z3866,(R Z7502 u88 88),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3882,Z7512,(R u1 Z5 1)⟩,⟨Z764,(R Z4917 u78 78),Z764,Z764⟩,⟨Z1863,(R (R Z5589 u27 27) u91 91),Z1863,Z1863⟩,⟨Z2673,Z6782,Z2673,Z2673⟩⟩,⟨⟨Z181,Z4278,(R Z7744 u118 118),Z181⟩,⟨Z1008,Z5047,Z1008,Z1008⟩,⟨Z2055,(R (R (R Z5684 u27 27) u91 91) u124 124),Z2055,Z2055⟩,⟨Z2999,(R Z6955 u118 118),Z2999,Z2999⟩⟩,⟨⟨Z356,Z4592,Z356,Z356⟩,⟨(R Z1304 u91 91),(R Z5157 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2221 43),(R Z5783 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z3413,Z7216,Z3413,Z3413⟩⟩,⟨⟨(R u43 Z521 43),Z4790,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1575,(R Z5274 u124 124),Z1575,Z1575⟩,⟨(R Z2456 u64 64),(R (R Z6288 u16 16) u122 122),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3682,(R Z7357 u16 16),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z35,(R Z4052 u78 78),(R Z7595 u122 122),Z35⟩,⟨(R Z827 u78 78),Z4948,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u45 Z1905 45),Z5611,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u22 Z2744 22),(R Z6823 u88 88),(R u22 Z2744 22),(R u22 Z2744 22)⟩⟩,⟨⟨(R u65 Z232 65),Z4456,(R Z7833 u118 118),(R u65 Z232 65)⟩,⟨Z1042,(R (R Z5070 u78 78) u124 124),Z1042,Z1042⟩,⟨Z2072,(R (R (R Z5706 u27 27) u91 91) u124 124),Z2072,Z2072⟩,⟨(R u45 Z3121 45),Z6982,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z381,Z4692,Z381,Z381⟩,⟨(R u94 Z1338 94),(R Z5177 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2239 107),(R Z5836 u124 124),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3460,Z7251,Z3460,Z3460⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4841 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5340 u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),Z6406,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3739,(R (R (R Z7393 u16 16) u118 118) u122 122),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4140 u78 78),(R Z7644 u88 88),(R u65 Z70 65)⟩,⟨(R Z930 u86 86),(R (R Z4996 u27 27) u91 91),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1969,(R Z5644 u124 124),Z1969,Z1969⟩,⟨Z2840,(R (R Z6879 u118 118) u122 122),Z2840,Z2840⟩⟩,⟨⟨Z286,(R (R Z4494 u27 27) u91 91),Z286,Z286⟩,⟨(R u87 Z1187 87),(R Z5120 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2091,Z5737,Z2091,Z2091⟩,⟨(R u128 (R u126 Z3304 126) 128),(R Z7058 u16 16),(R u128 (R u126 Z3304 126) 128),(R u128 (R u126 Z3304 126) 128)⟩⟩,⟨⟨(R u65 Z434 65),Z4742,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1434 u27 27),Z5236,(R Z1434 u27 27),(R Z1434 u27 27)⟩,⟨(R u107 Z2273 107),Z6008,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3560,(R Z7300 u16 16),Z3560,Z3560⟩⟩,⟨⟨Z613,Z4862,Z613,Z613⟩,⟨Z1756,(R (R (R Z5360 u27 27) u91 91) u124 124),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3794,(R Z7428 u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z159,(R Z4176 u78 78),(R (R Z7676 u88 88) u122 122),Z159⟩,⟨Z992,Z5014,Z992,Z992⟩,⟨Z2020,(R (R Z5665 u27 27) u91 91),Z2020,Z2020⟩,⟨(R u128 Z2871 128),(R Z6922 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨Z331,Z4522,Z331,Z331⟩,⟨(R u22 Z1217 22),(R Z5139 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨Z2175,Z5763,Z2175,Z2175⟩,⟨Z3337,(R Z7178 u16 16),Z3337,Z3337⟩⟩,⟨⟨Z483,(R Z4764 u78 78),Z483,Z483⟩,⟨(R Z1489 u30 30),(R (R Z5254 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R (R u109 Z2328 109) u110 110) u125 125),Z6182,(R (R (R u109 Z2328 109) u110 110) u125 125),(R (R (R u109 Z2328 109) u110 110) u125 125)⟩,⟨Z3633,(R (R Z7330 u16 16) u122 122),Z3633,Z3633⟩⟩,⟨⟨(R Z665 u78 78),(R Z4895 u124 124),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1815 107),Z5382,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2628,Z6750,Z2628,Z2628⟩,⟨Z3847,Z7462,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3886,(R Z7529 u122 122),(R u65 Z20 65)⟩,⟨Z775,Z4926,Z775,Z775⟩,⟨Z1875,(R (R Z5593 u27 27) u91 91),Z1875,Z1875⟩,⟨(R Z2678 u124 124),(R Z6794 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z185,Z4292,(R Z7755 u118 118),Z185⟩,⟨Z1019,(R Z5055 u124 124),Z1019,Z1019⟩,⟨Z2059,(R (R Z5689 u27 27) u91 91),Z2059,Z2059⟩,⟨(R u107 Z3037 107),Z6963,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z363,Z4608,Z363,Z363⟩,⟨Z1309,(R Z5161 u78 78),Z1309,Z1309⟩,⟨(R u43 Z2225 43),Z5792,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3432,(R Z7227 u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u107 Z545 107),Z4827,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1601,Z5280,Z1601,Z1601⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6304 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3688,(R (R Z7373 u16 16) u118 118),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4077,(R Z7614 u118 118),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4982,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1925 109),Z5616,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2795,Z6833,Z2795,Z2795⟩⟩,⟨⟨Z244,(R (R Z4474 u27 27) u91 91),(R (R Z7844 u118 118) u122 122),Z244⟩,⟨(R u22 Z1096 22),(R Z5079 u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2079,Z5711,Z2079,Z2079⟩,⟨(R Z3234 u64 64),Z6995,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z390,Z4708,Z390,Z390⟩,⟨(R u94 Z1350 94),(R Z5182 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u43 Z2244 43),Z5849,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3465,(R Z7270 u122 122),Z3465,Z3465⟩⟩,⟨⟨Z594,(R (R Z4845 u27 27) u91 91),Z594,Z594⟩,⟨(R u128 (R u94 Z1655 94) 128),Z5346,(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u113 Z2514 113),Z6430,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3759,(R Z7411 u88 88),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4148 u78 78),(R (R Z7648 u88 88) u118 118),(R u1 Z91 1)⟩,⟨(R Z934 u86 86),(R (R Z5001 u27 27) u91 91),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1982,(R Z5651 u124 124),Z1982,Z1982⟩,⟨Z2846,Z6902,Z2846,Z2846⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4498 u27 27) u91 91),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1193 87),(R Z5126 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2096,(R Z5747 u124 124),Z2096,Z2096⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7072,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4748 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1453,Z5240,Z1453,Z1453⟩,⟨(R u45 Z2300 45),Z6050,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3589,(R (R Z7305 u16 16) u122 122),Z3589,Z3589⟩⟩,⟨⟨Z617,Z4867,Z617,Z617⟩,⟨Z1771,Z5365,Z1771,Z1771⟩,⟨(R u113 Z2552 113),(R Z6564 u122 122),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3813,Z7434,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z164,Z4202,(R (R Z7682 u88 88) u118 118),Z164⟩,⟨Z996,Z5020,Z996,Z996⟩,⟨Z2038,(R (R (R Z5669 u27 27) u91 91) u124 124),Z2038,Z2038⟩,⟨(R u113 Z2934 113),(R (R Z6928 u16 16) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z335,Z4552,Z335,Z335⟩,⟨(R Z1226 u23 23),(R Z5143 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2179,Z5768,Z2179,Z2179⟩,⟨Z3353,(R (R Z7186 u16 16) u122 122),Z3353,Z3353⟩⟩,⟨⟨Z499,Z4771,Z499,Z499⟩,⟨(R u94 Z1494 94),Z5259,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u45 Z2334 45),(R Z6236 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3641,(R (R Z7336 u16 16) u88 88),Z3641,Z3641⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4902 u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1837,Z5393,Z1837,Z1837⟩,⟨Z2648,(R Z6760 u118 118),Z2648,Z2648⟩,⟨Z3858,Z7474,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4002 u27 27) u91 91),(R Z7571 u88 88),(R u65 Z24 65)⟩,⟨Z810,(R Z4934 u124 124),Z810,Z810⟩,⟨Z1884,Z5599,Z1884,Z1884⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4421 u27 27) u91 91),(R Z7763 u118 118),(R u1 Z195 1)⟩,⟨Z1030,(R Z5062 u78 78),Z1030,Z1030⟩,⟨Z2063,(R (R Z5694 u27 27) u91 91),Z2063,Z2063⟩,⟨Z3067,(R Z6969 u122 122),Z3067,Z3067⟩⟩,⟨⟨Z372,Z4624,Z372,Z372⟩,⟨Z1316,(R Z5166 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2229 107),Z5802,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3437,(R (R Z7234 u88 88) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z565,Z4831,Z565,Z565⟩,⟨Z1614,Z5293,Z1614,Z1614⟩,⟨(R Z2483 u110 110),Z6312,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3708,(R (R Z7379 u16 16) u118 118),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4104,(R (R Z7628 u118 118) u122 122),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4987,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1943,Z5624,Z1943,Z1943⟩,⟨(R u87 Z2817 87),(R Z6844 u118 118),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z256,(R (R Z4480 u27 27) u91 91),Z256,Z256⟩,⟨(R u22 Z1102 22),(R Z5084 u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2083,Z5716,Z2083,Z2083⟩,⟨(R u128 Z3242 128),Z7016,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R Z400 u88 88),Z4720,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1425,(R Z5189 u78 78),Z1425,Z1425⟩,⟨(R u43 Z2248 43),Z5859,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3500,(R Z7281 u122 122),Z3500,Z3500⟩⟩,⟨⟨Z603,Z4850,Z603,Z603⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5352 u27 27) u91 91),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2518 113),(R Z6464 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3763,Z7416,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4156 u78 78),(R Z7662 u88 88),(R u65 Z128 65)⟩,⟨(R Z959 u23 23),Z5005,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R Z1994 u110 110) u118 118),(R (R Z5656 u27 27) u91 91),(R (R Z1994 u110 110) u118 118),(R (R Z1994 u110 110) u118 118)⟩,⟨Z2853,Z6907,Z2853,Z2853⟩⟩,⟨⟨Z309,(R (R (R Z4502 u27 27) u91 91) u124 124),Z309,Z309⟩,⟨(R (R u87 Z1197 87) u88 88),(R (R (R Z5130 u27 27) u78 78) u91 91),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2100,Z5754,Z2100,Z2100⟩,⟨Z3320,Z7131,Z3320,Z3320⟩⟩,⟨⟨Z466,(R Z4755 u78 78),Z466,Z466⟩,⟨(R (R Z1462 u91 91) u124 124),Z5246,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2308 45),Z6070,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3614,(R (R Z7316 u16 16) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u45 Z627 45),Z4875,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1778,Z5369,Z1778,Z1778⟩,⟨(R u49 Z2588 49),(R (R Z6696 u118 118) u122 122),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3827,(R Z7440 u118 118),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z172,Z4216,(R Z7695 u122 122),Z172⟩,⟨Z1000,Z5028,Z1000,Z1000⟩,⟨Z2047,(R (R Z5674 u27 27) u91 91),Z2047,Z2047⟩,⟨Z2960,Z6935,Z2960,Z2960⟩⟩,⟨⟨(R u87 Z342 87),Z4560,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1278 u27 27),(R Z5148 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R (R Z2204 u110 110) u122 122),Z5773,(R (R Z2204 u110 110) u122 122),(R (R Z2204 u110 110) u122 122)⟩,⟨Z3385,Z7192,Z3385,Z3385⟩⟩,⟨⟨(R Z506 u78 78),Z4775,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1500 94),(R Z5265 u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6252 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3656,(R (R Z7340 u16 16) u88 88),Z3656,Z3656⟩⟩,⟨⟨Z724,(R (R (R Z4909 u27 27) u78 78) u91 91),Z724,Z724⟩,⟨Z1849,Z5404,Z1849,Z1849⟩,⟨Z2653,(R (R Z6767 u16 16) u88 88),Z2653,Z2653⟩,⟨Z3862,(R Z7489 u88 88),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4016,Z7578,(R u65 Z30 65)⟩,⟨Z820,Z4941,Z820,Z820⟩,⟨Z1888,(R Z5605 u124 124),Z1888,Z1888⟩,⟨(R u113 Z2719 113),Z6812,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4440,(R (R Z7813 u118 118) u122 122),(R u65 Z225 65)⟩,⟨(R Z1037 u88 88),(R Z5066 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2067,(R (R (R Z5699 u27 27) u91 91) u124 124),Z2067,Z2067⟩,⟨(R Z3077 u64 64),(R Z6976 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R Z377 u16 16),Z4673,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1323,(R Z5171 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2235 107),(R Z5815 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3454,Z7240,Z3454,Z3454⟩⟩,⟨⟨(R Z586 u16 16),Z4837,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1630,(R Z5304 u124 124),Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z6342 u122 122),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3716,(R (R Z7386 u16 16) u122 122),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4119,(R Z7637 u88 88),(R u65 Z66 65)⟩,⟨Z907,(R (R Z4992 u27 27) u91 91),Z907,Z907⟩,⟨Z1964,Z5633,Z1964,Z1964⟩,⟨Z2830,Z6869,Z2830,Z2830⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4490 u27 27) u91 91),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u22 Z1111 22),(R Z5116 u78 78),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2087,Z5728,Z2087,Z2087⟩,⟨(R u128 (R u126 Z3293 126) 128),(R Z7027 u118 118),(R u128 (R u126 Z3293 126) 128),(R u128 (R u126 Z3293 126) 128)⟩⟩,⟨⟨(R Z404 u88 88),Z4738,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1430,Z5198,Z1430,Z1430⟩,⟨(R u43 Z2252 43),(R Z5870 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3550,(R (R Z7295 u16 16) u88 88),Z3550,Z3550⟩⟩,⟨⟨Z608,Z4858,Z608,Z608⟩,⟨Z1731,(R (R Z5356 u27 27) u91 91),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6496,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3769,(R Z7423 u88 88),Z3769,Z3769⟩⟩⟩,⟨⟨⟨Z146,(R Z4168 u78 78),(R (R Z7671 u88 88) u122 122),Z146⟩,⟨(R Z986 u91 91),(R Z5009 u124 124),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2008,(R (R (R Z5660 u27 27) u91 91) u124 124),Z2008,Z2008⟩,⟨(R Z2862 u64 64),(R Z6918 u16 16),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z4510 u27 27) u91 91),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u22 Z1213 22),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5758 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z3325,(R Z7173 u16 16),Z3325,Z3325⟩⟩,⟨⟨Z475,(R Z4759 u78 78),Z475,Z475⟩,⟨Z1477,(R (R Z5250 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z6140,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3618,(R Z7325 u16 16),Z3618,Z3618⟩⟩,⟨⟨(R u109 Z659 109),Z4882,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1782,Z5376,Z1782,Z1782⟩,⟨(R u113 Z2605 113),Z6725,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3831,Z7448,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z177,(R Z4241 u124 124),(R Z7721 u122 122),Z177⟩,⟨Z1004,Z5041,Z1004,Z1004⟩,⟨Z2051,(R (R Z5679 u27 27) u91 91),Z2051,Z2051⟩,⟨(R Z2968 u62 62),(R Z6942 u118 118),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R u87 Z346 87),Z4574,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1287,(R Z5152 u78 78),Z1287,Z1287⟩,⟨(R u43 Z2213 43),Z5778,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3395,(R Z7200 u122 122),Z3395,Z3395⟩⟩,⟨⟨(R Z511 u78 78),Z4783,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u126 (R u94 Z1552 94) 126),Z5270,(R u126 (R u94 Z1552 94) 126),(R u126 (R u94 Z1552 94) 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6276 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3672,(R (R Z7349 u16 16) u118 118),Z3672,Z3672⟩⟩,⟨⟨(R Z749 u16 16),(R Z4913 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1858,Z5411,Z1858,Z1858⟩,⟨Z2664,(R (R Z6775 u16 16) u118 118),Z2664,Z2664⟩,⟨Z3868,(R Z7505 u88 88),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3883,Z7524,(R u1 Z9 1)⟩,⟨Z772,(R Z4920 u78 78),Z772,Z772⟩,⟨Z1864,(R (R Z5590 u27 27) u91 91),Z1864,Z1864⟩,⟨(R Z2675 u124 124),Z6783,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z182,Z4284,Z7748,Z182⟩,⟨Z1009,(R Z5048 u124 124),Z1009,Z1009⟩,⟨Z2056,(R (R Z5686 u27 27) u91 91),Z2056,Z2056⟩,⟨(R u43 Z3002 43),(R Z6959 u88 88),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨Z357,Z4596,Z357,Z357⟩,⟨Z1305,(R Z5158 u78 78),Z1305,Z1305⟩,⟨(R u43 Z2222 43),Z5785,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z3417,Z7217,Z3417,Z3417⟩⟩,⟨⟨(R u43 Z525 43),Z4795,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1576,Z5276,Z1576,Z1576⟩,⟨(R Z2457 u16 16),Z6298,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3683,(R (R Z7358 u16 16) u118 118),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4073 u27 27) u91 91),Z7607,(R u1 Z36 1)⟩,⟨(R Z829 u78 78),(R Z4949 u124 124),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1913,Z5612,Z1913,Z1913⟩,⟨(R u22 Z2750 22),(R Z6824 u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z233 65),Z4468,Z7834,(R u65 Z233 65)⟩,⟨(R u87 Z1082 87),(R Z5072 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2076,Z5708,Z2076,Z2076⟩,⟨(R u45 Z3124 45),(R Z6988 u118 118),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z383,Z4696,Z383,Z383⟩,⟨(R u94 Z1339 94),(R Z5178 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2240 107),Z5839,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3462,(R Z7253 u118 118),Z3462,Z3462⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4842 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5342,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),Z6410,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3741,(R Z7399 u88 88),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z7645 u88 88),(R u65 Z71 65)⟩,⟨(R Z931 u86 86),(R (R Z4997 u27 27) u91 91),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1970,Z5646,Z1970,Z1970⟩,⟨Z2841,(R Z6885 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4495 u27 27) u91 91),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u87 Z1188 87),(R Z5122 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2093,(R Z5740 u124 124),Z2093,Z2093⟩,⟨(R u128 (R u126 Z3305 126) 128),(R Z7062 u16 16),(R u128 (R u126 Z3305 126) 128),(R u128 (R u126 Z3305 126) 128)⟩⟩,⟨⟨(R u65 Z437 65),Z4743,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1435 u27 27),Z5237,(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u107 Z2275 107),Z6034,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3561,(R Z7301 u16 16),Z3561,Z3561⟩⟩,⟨⟨Z614,Z4863,Z614,Z614⟩,⟨Z1768,(R (R Z5362 u27 27) u91 91),Z1768,Z1768⟩,⟨(R u49 Z2530 49),(R Z6554 u118 118),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3799,(R Z7429 u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4180 u78 78) u124 124),(R (R Z7678 u88 88) u118 118),Z160⟩,⟨Z993,Z5015,Z993,Z993⟩,⟨Z2021,(R (R Z5666 u27 27) u91 91),Z2021,Z2021⟩,⟨(R u128 Z2883 128),(R Z6925 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u87 Z332 87),Z4524,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R Z5140 u78 78),Z1218,Z1218⟩,⟨Z2176,Z5764,Z2176,Z2176⟩,⟨Z3339,(R Z7182 u16 16),Z3339,Z3339⟩⟩,⟨⟨Z488,(R (R Z4765 u78 78) u124 124),Z488,Z488⟩,⟨(R Z1490 u30 30),(R (R (R Z5255 u27 27) u91 91) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2330 45),(R Z6186 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3635,(R (R Z7332 u16 16) u88 88),Z3635,Z3635⟩⟩,⟨⟨Z676,Z4897,Z676,Z676⟩,⟨(R u107 Z1819 107),Z5383,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2645,(R Z6752 u88 88),Z2645,Z2645⟩,⟨Z3848,(R Z7464 u118 118),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3976,(R Z7567 u88 88),(R u65 Z21 65)⟩,⟨Z776,Z4927,Z776,Z776⟩,⟨Z1876,(R (R Z5594 u27 27) u91 91),Z1876,Z1876⟩,⟨(R Z2679 u124 124),Z6795,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z186,Z4296,(R Z7757 u122 122),Z186⟩,⟨Z1024,(R Z5057 u78 78),Z1024,Z1024⟩,⟨Z2060,(R (R (R Z5690 u27 27) u91 91) u124 124),Z2060,Z2060⟩,⟨(R u107 Z3042 107),Z6964,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z365,(R Z4612 u124 124),Z365,Z365⟩,⟨Z1310,(R (R Z5162 u78 78) u124 124),Z1310,Z1310⟩,⟨(R u107 Z2226 107),Z5796,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3433,(R Z7228 u88 88),Z3433,Z3433⟩⟩,⟨⟨(R u107 Z547 107),Z4828,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1606 87),(R Z5282 u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u128 Z2478 128),Z6306,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3691,(R (R Z7375 u16 16) u122 122),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4079,Z7618,(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4983,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1930 109),Z5618,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2801,(R Z6835 u118 118),Z2801,Z2801⟩⟩,⟨⟨Z247,(R (R Z4476 u27 27) u91 91),(R (R Z7849 u118 118) u122 122),Z247⟩,⟨(R u22 Z1098 22),(R Z5080 u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2080,Z5712,Z2080,Z2080⟩,⟨(R Z3235 u64 64),(R Z6997 u118 118),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z392,(R Z4712 u124 124),Z392,Z392⟩,⟨(R Z1357 u122 122),(R (R Z5184 u78 78) u124 124),(R Z1357 u122 122),(R Z1357 u122 122)⟩,⟨(R u43 Z2245 43),(R Z5851 u124 124),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3467,Z7272,Z3467,Z3467⟩⟩,⟨⟨Z596,(R (R (R Z4846 u27 27) u91 91) u124 124),Z596,Z596⟩,⟨(R u128 (R u94 Z1664 94) 128),Z5347,(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u113 Z2515 113),(R Z6434 u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3760,Z7412,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4150 u78 78),(R Z7649 u88 88),(R u1 Z100 1)⟩,⟨Z936,Z5002,Z936,Z936⟩,⟨(R (R Z1990 u110 110) u118 118),(R (R Z5653 u27 27) u91 91),(R (R Z1990 u110 110) u118 118),(R (R Z1990 u110 110) u118 118)⟩,⟨Z2847,Z6904,Z2847,Z2847⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4499 u27 27) u91 91),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u87 Z1194 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2097,Z5749,Z2097,Z2097⟩,⟨Z3317,(R Z7108 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z455,Z4750,Z455,Z455⟩,⟨Z1456,Z5242,Z1456,Z1456⟩,⟨(R u45 Z2301 45),(R Z6056 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3591,(R Z7307 u16 16),Z3591,Z3591⟩⟩,⟨⟨Z618,Z4868,Z618,Z618⟩,⟨Z1772,Z5366,Z1772,Z1772⟩,⟨(R u113 Z2558 113),(R Z6616 u118 118),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3821,Z7436,Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4206 u27 27) u91 91),(R (R (R Z7683 u88 88) u118 118) u122 122),Z165⟩,⟨Z997,Z5021,Z997,Z997⟩,⟨Z2043,(R (R Z5671 u27 27) u91 91),Z2043,Z2043⟩,⟨(R (R Z2942 u122 122) u125 125),(R (R Z6930 u16 16) u122 122),(R (R Z2942 u122 122) u125 125),(R (R Z2942 u122 122) u125 125)⟩⟩,⟨⟨(R u87 Z336 87),Z4554,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1254,(R Z5144 u78 78),Z1254,Z1254⟩,⟨Z2196,Z5769,Z2196,Z2196⟩,⟨Z3357,Z7189,Z3357,Z3357⟩⟩,⟨⟨Z500,(R (R Z4772 u27 27) u91 91),Z500,Z500⟩,⟨(R u94 Z1495 94),Z5260,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u45 Z2336 45),(R (R Z6248 u16 16) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3652,(R (R Z7337 u16 16) u88 88),Z3652,Z3652⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4904 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1840,Z5396,Z1840,Z1840⟩,⟨Z2650,(R Z6762 u122 122),Z2650,Z2650⟩,⟨Z3859,(R Z7475 u118 118),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4004 u27 27) u91 91),(R Z7573 u88 88),(R u65 Z25 65)⟩,⟨Z811,Z4936,Z811,Z811⟩,⟨Z1885,Z5600,Z1885,Z1885⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4422 u27 27) u91 91),(R (R Z7764 u118 118) u122 122),(R u1 Z201 1)⟩,⟨Z1031,(R Z5063 u78 78),Z1031,Z1031⟩,⟨Z2064,(R (R (R Z5695 u27 27) u91 91) u124 124),Z2064,Z2064⟩,⟨(R Z3073 u64 64),(R Z6971 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z374 u16 16),Z4636,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1317,(R Z5167 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2230 107),Z5803,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3439,(R Z7235 u88 88),Z3439,Z3439⟩⟩,⟨⟨Z567,Z4833,Z567,Z567⟩,⟨(R u87 Z1618 87),(R Z5295 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2490 49),Z6320,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3710,(R Z7383 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4108,(R Z7633 u88 88),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4988 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1955,Z5626,Z1955,Z1955⟩,⟨(R u87 Z2820 87),(R Z6846 u122 122),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z258,(R (R Z4484 u27 27) u91 91),Z258,Z258⟩,⟨(R u22 Z1105 22),(R (R Z5085 u78 78) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2084,Z5717,Z2084,Z2084⟩,⟨(R u128 Z3246 128),(R Z7018 u118 118),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z401,(R Z4726 u124 124),Z401,Z401⟩,⟨Z1426,(R (R Z5191 u78 78) u124 124),Z1426,Z1426⟩,⟨(R u43 Z2249 43),(R Z5861 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3505,(R (R Z7288 u118 118) u122 122),Z3505,Z3505⟩⟩,⟨⟨Z605,Z4851,Z605,Z605⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5353 u27 27) u91 91),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6466 u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3764,Z7417,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u78 78),(R (R Z7663 u88 88) u118 118),(R u65 Z130 65)⟩,⟨(R Z960 u27 27),Z5006,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R (R Z1995 u110 110) u118 118),(R (R Z5657 u27 27) u91 91),(R (R Z1995 u110 110) u118 118),(R (R Z1995 u110 110) u118 118)⟩,⟨Z2856,(R Z6913 u118 118),Z2856,Z2856⟩⟩,⟨⟨Z315,(R (R (R Z4503 u27 27) u91 91) u124 124),Z315,Z315⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R (R Z5131 u27 27) u78 78) u91 91),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2101,Z5755,Z2101,Z2101⟩,⟨Z3321,(R Z7133 u118 118),Z3321,Z3321⟩⟩,⟨⟨Z470,(R (R (R Z4756 u27 27) u78 78) u91 91),Z470,Z470⟩,⟨(R (R Z1464 u91 91) u124 124),(R (R Z5247 u27 27) u91 91),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2309 45),Z6072,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3615,(R (R Z7320 u16 16) u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u45 Z628 45),Z4876,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1779,Z5372,Z1779,Z1779⟩,⟨(R u113 Z2602 113),(R Z6715 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3828,(R Z7442 u122 122),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z173,Z4218,(R Z7708 u118 118),Z173⟩,⟨Z1001,Z5032,Z1001,Z1001⟩,⟨Z2048,(R (R Z5675 u27 27) u91 91),Z2048,Z2048⟩,⟨Z2961,Z6936,Z2961,Z2961⟩⟩,⟨⟨(R u87 Z343 87),Z4568,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1279,(R Z5149 u78 78),Z1279,Z1279⟩,⟨(R Z2205 u122 122),Z5774,(R Z2205 u122 122),(R Z2205 u122 122)⟩,⟨Z3390,Z7194,Z3390,Z3390⟩⟩,⟨⟨(R Z507 u78 78),Z4777,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1518 u125 125),Z5267,(R Z1518 u125 125),(R Z1518 u125 125)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6254 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3660,(R (R (R Z7341 u16 16) u88 88) u122 122),Z3660,Z3660⟩⟩,⟨⟨(R Z746 u16 16),(R Z4910 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1850,Z5407,Z1850,Z1850⟩,⟨Z2654,(R Z6769 u16 16),Z2654,Z2654⟩,⟨Z3863,(R Z7497 u118 118),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R Z7584 u118 118),(R u65 Z31 65)⟩,⟨Z821,Z4943,Z821,Z821⟩,⟨Z1889,Z5608,Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z6814 u118 118),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4449,Z7818,(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),(R Z5067 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2068,(R (R Z5701 u27 27) u91 91),Z2068,Z2068⟩,⟨(R Z3078 u64 64),(R Z6977 u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z378 u16 16),Z4675,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1327,(R Z5172 u78 78),Z1327,Z1327⟩,⟨(R u107 Z2236 107),Z5819,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3455,Z7242,Z3455,Z3455⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4838 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),Z5306,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2507 113),(R Z6344 u122 122),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3719,(R (R Z7388 u16 16) u118 118),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4120,(R Z7638 u88 88),(R u65 Z67 65)⟩,⟨Z923,(R (R Z4993 u27 27) u91 91),Z923,Z923⟩,⟨Z1965,(R Z5635 u124 124),Z1965,Z1965⟩,⟨(R u87 Z2831 87),(R Z6870 u118 118),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u22 Z264 22),(R (R Z4491 u27 27) u91 91),(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u22 Z1114 22),(R Z5117 u78 78),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2088,Z5731,Z2088,Z2088⟩,⟨(R u128 (R u126 Z3294 126) 128),(R (R Z7032 u118 118) u122 122),(R u128 (R u126 Z3294 126) 128),(R u128 (R u126 Z3294 126) 128)⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4739 u27 27) u91 91),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1431,Z5202,Z1431,Z1431⟩,⟨(R u107 Z2269 107),Z5978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3553,(R Z7296 u16 16),Z3553,Z3553⟩⟩,⟨⟨Z609,Z4859,Z609,Z609⟩,⟨Z1742,(R (R Z5357 u27 27) u91 91),Z1742,Z1742⟩,⟨(R u49 Z2525 49),(R Z6518 u118 118),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3773,(R Z7424 u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z150,(R Z4172 u78 78),(R Z7673 u88 88),Z150⟩,⟨Z989,Z5011,Z989,Z989⟩,⟨Z2012,(R (R Z5662 u27 27) u91 91),Z2012,Z2012⟩,⟨(R Z2864 u64 64),(R Z6919 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z328,(R (R Z4512 u27 27) u91 91),Z328,Z328⟩,⟨(R u22 Z1214 22),(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5760,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z3326,(R Z7175 u16 16),Z3326,Z3326⟩⟩,⟨⟨Z476,(R Z4760 u78 78),Z476,Z476⟩,⟨Z1484,(R (R Z5251 u27 27) u91 91),Z1484,Z1484⟩,⟨(R u109 Z2322 109),(R Z6170 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3619,(R Z7326 u16 16),Z3619,Z3619⟩⟩,⟨⟨(R u109 Z660 109),Z4884,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1784,Z5377,Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z6727 u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3842,(R Z7449 u118 118),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z178,(R Z4243 u124 124),(R Z7723 u118 118),Z178⟩,⟨Z1005,Z5042,Z1005,Z1005⟩,⟨Z2052,(R (R Z5681 u27 27) u91 91),Z2052,Z2052⟩,⟨Z2970,(R Z6944 u122 122),Z2970,Z2970⟩⟩,⟨⟨Z348,Z4576,Z348,Z348⟩,⟨Z1299,(R Z5153 u78 78),Z1299,Z1299⟩,⟨(R u43 Z2214 43),Z5779,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3397,(R Z7203 u88 88),Z3397,Z3397⟩⟩,⟨⟨Z512,(R (R Z4787 u27 27) u91 91),Z512,Z512⟩,⟨(R u126 (R u94 Z1558 94) 126),Z5271,(R u126 (R u94 Z1558 94) 126),(R u126 (R u94 Z1558 94) 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6278 u16 16) u118 118),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3675,(R (R Z7351 u16 16) u122 122),Z3675,Z3675⟩⟩,⟨⟨Z751,(R Z4914 u78 78),Z751,Z751⟩,⟨Z1859,Z5414,Z1859,Z1859⟩,⟨Z2666,(R (R Z6777 u16 16) u122 122),Z2666,Z2666⟩,⟨Z3875,(R Z7507 u88 88),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3884,Z7526,(R u1 Z18 1)⟩,⟨Z773,Z4924,Z773,Z773⟩,⟨Z1869,(R (R Z5591 u27 27) u91 91),Z1869,Z1869⟩,⟨(R Z2676 u124 124),Z6787,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z183,Z4286,(R Z7750 u118 118),Z183⟩,⟨Z1017,Z5050,Z1017,Z1017⟩,⟨Z2057,(R (R Z5687 u27 27) u91 91),Z2057,Z2057⟩,⟨(R u43 Z3005 43),Z6960,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z359,Z4600,Z359,Z359⟩,⟨(R Z1306 u91 91),(R Z5159 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2223 43),(R Z5787 u124 124),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3418,(R Z7223 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u43 Z530 43),Z4798,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1582,Z5277,Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),Z6300,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3684,(R (R Z7360 u16 16) u122 122),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4075 u27 27) u91 91),(R Z7608 u118 118),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4979 u27 27) u91 91),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1918 109),Z5613,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2755 u62 62),(R (R Z6825 u88 88) u118 118),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4470 u27 27) u91 91),(R Z7837 u118 118),(R u65 Z237 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2077,Z5709,Z2077,Z2077⟩,⟨Z3211,(R Z6990 u122 122),Z3211,Z3211⟩⟩,⟨⟨Z384,(R Z4700 u124 124),Z384,Z384⟩,⟨(R u94 Z1344 94),(R Z5179 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2241 107),Z5843,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3463,(R Z7255 u122 122),Z3463,Z3463⟩⟩,⟨⟨Z592,(R (R Z4843 u27 27) u91 91),Z592,Z592⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5343,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),Z6422,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3756,Z7401,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z87,(R (R (R Z4144 u27 27) u78 78) u91 91),(R Z7646 u88 88),Z87⟩,⟨(R Z932 u86 86),(R (R Z4998 u27 27) u91 91),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1973,(R Z5647 u124 124),Z1973,Z1973⟩,⟨Z2843,Z6891,Z2843,Z2843⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4496 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1190 87),(R Z5123 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2094,Z5743,Z2094,Z2094⟩,⟨(R u128 (R u126 Z3306 126) 128),(R Z7063 u16 16),(R u128 (R u126 Z3306 126) 128),(R u128 (R u126 Z3306 126) 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4744,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1437 u27 27),Z5238,(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u107 Z2277 107),Z6042,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3570,(R Z7302 u16 16),Z3570,Z3570⟩⟩,⟨⟨Z615,Z4864,Z615,Z615⟩,⟨Z1769,Z5363,Z1769,Z1769⟩,⟨(R u49 Z2531 49),(R Z6556 u118 118),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3800,(R (R Z7430 u88 88) u118 118),Z3800,Z3800⟩⟩⟩,⟨⟨⟨Z161,(R Z4186 u78 78),(R Z7679 u88 88),Z161⟩,⟨Z994,Z5017,Z994,Z994⟩,⟨Z2022,(R (R Z5667 u27 27) u91 91),Z2022,Z2022⟩,⟨(R (R Z2889 u88 88) u118 118),(R Z6926 u16 16),(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z333,Z4526,Z333,Z333⟩,⟨Z1219,(R Z5141 u78 78),Z1219,Z1219⟩,⟨Z2177,(R Z5765 u124 124),Z2177,Z2177⟩,⟨Z3351,(R Z7183 u16 16),Z3351,Z3351⟩⟩,⟨⟨Z489,(R Z4767 u78 78),Z489,Z489⟩,⟨Z1492,(R (R Z5257 u27 27) u91 91),Z1492,Z1492⟩,⟨(R u45 Z2331 45),(R Z6218 u118 118),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3637,(R (R Z7333 u16 16) u88 88),Z3637,Z3637⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4898 u124 124),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),Z5386,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2646,Z6754,Z2646,Z2646⟩,⟨Z3849,(R Z7466 u122 122),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3980 u78 78),(R Z7568 u88 88),(R u65 Z22 65)⟩,⟨Z808,Z4928,Z808,Z808⟩,⟨Z1879,(R (R (R Z5595 u27 27) u91 91) u124 124),Z1879,Z1879⟩,⟨(R Z2680 u124 124),Z6796,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z187,Z4300,(R Z7759 u118 118),Z187⟩,⟨Z1025,(R Z5060 u78 78),Z1025,Z1025⟩,⟨Z2061,(R (R Z5692 u27 27) u91 91),Z2061,Z2061⟩,⟨(R (R Z3047 u91 91) u124 124),Z6966,(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z366,Z4618,Z366,Z366⟩,⟨Z1311,(R Z5164 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2227 107),Z5798,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3434,(R Z7231 u88 88),Z3434,Z3434⟩⟩,⟨⟨(R u107 Z551 107),Z4829,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u87 Z1612 87),Z5284,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u128 Z2480 128),Z6308,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨Z3696,(R Z7377 u16 16),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R Z7623 u118 118),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4984,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),Z5621,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2804,Z6842,Z2804,Z2804⟩⟩,⟨⟨Z249,(R (R Z4477 u27 27) u91 91),Z249,Z249⟩,⟨(R u22 Z1099 22),(R Z5082 u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z2081,Z5713,Z2081,Z2081⟩,⟨(R Z3236 u64 64),(R Z6999 u122 122),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z394,Z4717,Z394,Z394⟩,⟨Z1413,(R Z5186 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2246 43),(R Z5854 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3495,(R Z7274 u118 118),Z3495,Z3495⟩⟩,⟨⟨Z597,(R (R Z4848 u27 27) u91 91),Z597,Z597⟩,⟨(R u128 (R u94 Z1667 94) 128),Z5348,(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u113 Z2516 113),(R Z6442 u122 122),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3761,Z7413,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4152 u78 78),(R (R Z7650 u88 88) u122 122),(R u65 Z115 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z5003,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1991 u110 110),(R (R Z5654 u27 27) u91 91),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨Z2850,(R Z6905 u88 88),Z2850,Z2850⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4500 u27 27) u91 91),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R u87 Z1195 87) u88 88),(R (R (R Z5128 u27 27) u78 78) u91 91),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2098,(R Z5751 u124 124),Z2098,Z2098⟩,⟨Z3318,(R Z7113 u88 88),Z3318,Z3318⟩⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨(R Z1460 u91 91),Z5243,(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u45 Z2306 45),Z6058,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3595,(R (R Z7308 u16 16) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u45 Z622 45),Z4869,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1774,Z5367,Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6677,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3823,Z7437,Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4208 u27 27) u91 91),Z7691,Z166⟩,⟨Z998,Z5022,Z998,Z998⟩,⟨Z2044,(R (R Z5672 u27 27) u91 91),Z2044,Z2044⟩,⟨Z2949,Z6933,Z2949,Z2949⟩⟩,⟨⟨(R u87 Z340 87),Z4556,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1261,(R (R Z5145 u78 78) u124 124),Z1261,Z1261⟩,⟨(R (R Z2202 u110 110) u122 122),Z5770,(R (R Z2202 u110 110) u122 122),(R (R Z2202 u110 110) u122 122)⟩,⟨Z3359,(R Z7190 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z501,Z4773,Z501,Z501⟩,⟨(R u94 Z1497 94),Z5261,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u45 Z2338 45),(R Z6249 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3653,(R (R Z7338 u16 16) u88 88),Z3653,Z3653⟩⟩,⟨⟨(R Z696 u30 30),(R Z4905 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1841,Z5397,Z1841,Z1841⟩,⟨Z2651,(R Z6765 u16 16),Z2651,Z2651⟩,⟨Z3860,(R Z7477 u122 122),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R (R Z7574 u88 88) u118 118),(R u65 Z27 65)⟩,⟨Z812,Z4939,Z812,Z812⟩,⟨Z1886,Z5601,Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6804 u122 122),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4423 u27 27) u91 91),(R Z7806 u122 122),(R u1 Z213 1)⟩,⟨Z1035,(R Z5064 u78 78),Z1035,Z1035⟩,⟨Z2065,(R (R Z5697 u27 27) u91 91),Z2065,Z2065⟩,⟨(R Z3074 u64 64),(R Z6972 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),Z4648,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,(R Z5168 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2232 107),Z5806,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3451,(R (R Z7236 u88 88) u122 122),Z3451,Z3451⟩⟩,⟨⟨Z573,Z4834,Z573,Z573⟩,⟨(R Z1621 u91 91),Z5302,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2496 49),(R Z6334 u118 118),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3712,(R (R Z7384 u16 16) u118 118),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4117,(R Z7635 u88 88),(R u65 Z64 65)⟩,⟨Z883,Z4990,Z883,Z883⟩,⟨Z1959,Z5628,Z1959,Z1959⟩,⟨(R u87 Z2823 87),Z6857,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u22 Z261 22),(R (R Z4488 u27 27) u91 91),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u22 Z1107 22),(R Z5087 u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z2085,Z5718,Z2085,Z2085⟩,⟨(R Z3263 u125 125),(R Z7023 u118 118),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z402 u88 88),(R Z4733 u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1428,(R (R Z5196 u27 27) u91 91),Z1428,Z1428⟩,⟨(R u43 Z2250 43),Z5865,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3506,(R Z7293 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z606,Z4852,Z606,Z606⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5354 u27 27) u91 91),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R (R Z6486 u88 88) u122 122),Z2522,Z2522⟩,⟨Z3765,(R Z7419 u118 118),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,(R Z4160 u78 78),(R (R Z7665 u88 88) u122 122),Z139⟩,⟨(R u87 Z968 87),Z5007,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1996,(R (R Z5658 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2859,(R Z6915 u122 122),Z2859,Z2859⟩⟩,⟨⟨Z318,(R (R (R Z4504 u27 27) u91 91) u124 124),Z318,Z318⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R (R Z5132 u27 27) u78 78) u91 91),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5756,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z3322,Z7158,Z3322,Z3322⟩⟩,⟨⟨Z471,(R Z4757 u78 78),Z471,Z471⟩,⟨(R Z1465 u124 124),(R (R Z5248 u27 27) u91 91),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2310 45),(R Z6094 u122 122),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3616,(R Z7321 u16 16),Z3616,Z3616⟩⟩,⟨⟨(R u45 Z634 45),Z4879,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1780,Z5373,Z1780,Z1780⟩,⟨(R u113 Z2603 113),Z6718,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3829,Z7446,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z175,Z4232,(R Z7710 u122 122),Z175⟩,⟨Z1002,Z5035,Z1002,Z1002⟩,⟨Z2049,(R (R Z5676 u27 27) u91 91),Z2049,Z2049⟩,⟨Z2962,Z6938,Z2962,Z2962⟩⟩,⟨⟨Z344,Z4570,Z344,Z344⟩,⟨(R Z1280 u27 27),(R Z5150 u78 78),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R (R Z2206 u110 110) u122 122),Z5775,(R (R Z2206 u110 110) u122 122),(R (R Z2206 u110 110) u122 122)⟩,⟨Z3392,Z7196,Z3392,Z3392⟩⟩,⟨⟨(R Z508 u78 78),Z4780,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1546 94),Z5268,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6256 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3665,(R Z7343 u16 16),Z3665,Z3665⟩⟩,⟨⟨(R Z747 u16 16),(R Z4911 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,Z5408,Z1853,Z1853⟩,⟨Z2660,(R Z6771 u16 16),Z2660,Z2660⟩,⟨Z3864,(R Z7501 u88 88),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R Z7586 u122 122),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),Z4946,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1890,Z5609,Z1890,Z1890⟩,⟨(R u113 Z2726 113),(R Z6818 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4451,(R Z7823 u118 118),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R Z5068 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2069,(R (R (R Z5702 u27 27) u91 91) u124 124),Z2069,Z2069⟩,⟨(R u45 Z3117 45),(R (R Z6978 u88 88) u118 118),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z379 u16 16),Z4676,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1333 u30 30),(R Z5174 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2237 107),(R Z5829 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3456,(R Z7244 u118 118),Z3456,Z3456⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4839 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5307 u124 124),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2508 113),Z6350,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3733,(R Z7389 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4124 u78 78),(R (R Z7639 u88 88) u118 118),(R u65 Z68 65)⟩,⟨Z925,(R (R Z4994 u27 27) u91 91),Z925,Z925⟩,⟨Z1966,(R Z5640 u124 124),Z1966,Z1966⟩,⟨(R u87 Z2833 87),Z6871,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4492 u27 27) u91 91),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u87 Z1185 87),(R Z5118 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2089,Z5734,Z2089,Z2089⟩,⟨(R u128 Z3298 128),(R Z7055 u16 16),(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z406,Z4740,Z406,Z406⟩,⟨Z1432,Z5207,Z1432,Z1432⟩,⟨(R u107 Z2270 107),Z6000,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3555,(R Z7297 u16 16),Z3555,Z3555⟩⟩,⟨⟨Z610,Z4860,Z610,Z610⟩,⟨Z1754,(R (R Z5358 u27 27) u91 91),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R Z6526 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3774,(R Z7426 u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z152,(R Z4173 u78 78),(R (R Z7674 u88 88) u118 118),Z152⟩,⟨Z990,Z5012,Z990,Z990⟩,⟨Z2017,(R (R Z5663 u27 27) u91 91),Z2017,Z2017⟩,⟨(R Z2865 u64 64),(R (R Z6920 u16 16) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u87 Z329 87),Z4518,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u22 Z1215 22),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5761,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z3327,(R (R Z7176 u16 16) u88 88),Z3327,Z3327⟩⟩,⟨⟨Z477,(R Z4761 u78 78),Z477,Z477⟩,⟨(R Z1487 u30 30),(R (R Z5252 u27 27) u91 91),(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u109 Z2324 109),(R Z6172 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3620,(R Z7327 u16 16),Z3620,Z3620⟩⟩,⟨⟨(R u109 Z663 109),Z4885,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1789 43),Z5378,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z6732 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3843,Z7450,Z3843,Z3843⟩⟩⟩,⟨⟨⟨Z179,Z4252,(R Z7727 u118 118),Z179⟩,⟨Z1006,(R Z5044 u124 124),Z1006,Z1006⟩,⟨Z2053,(R (R Z5682 u27 27) u91 91),Z2053,Z2053⟩,⟨(R Z2971 u62 62),Z6946,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z353,(R Z4580 u124 124),Z353,Z353⟩,⟨(R Z1301 u91 91),(R (R Z5154 u78 78) u124 124),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2216 43),(R Z5780 u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z3399,Z7205,Z3399,Z3399⟩⟩,⟨⟨(R u43 Z516 43),Z4788,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R (R Z1566 u78 78) u86 86) 94),Z5272,(R u94 (R (R Z1566 u78 78) u86 86) 94),(R u94 (R (R Z1566 u78 78) u86 86) 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6280 u16 16) u118 118),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3677,(R Z7355 u16 16),Z3677,Z3677⟩⟩,⟨⟨Z752,(R Z4915 u78 78),Z752,Z752⟩,⟨Z1861,(R (R Z5587 u27 27) u91 91),Z1861,Z1861⟩,⟨Z2667,Z6779,Z2667,Z2667⟩,⟨Z3880,(R (R Z7508 u88 88) u118 118),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34505 ok34505)
