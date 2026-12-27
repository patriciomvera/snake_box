import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12384 : Store4 := (node (node (node (node (node (lf 57349) (lf 1663171) (lf 17114783975) (lf 13691191372)) (node (lf 13758472325) (lf 100948774286038799349235726) (lf 3326245) (lf 8707709972986590625834)) (node (lf 1384489) (lf 104576584825608356753915930) (lf 3416479) (lf 1384489)) (node (lf 1089973376418857106) (lf 16846282987) (lf 139648916504696) (lf 1089973376418857106))) (node (node (lf 2483101701) (lf 15503843527) (lf 16846315707) (lf 112158239719448)) (node (lf 116558232961156) (lf 14027432137) (lf 3359031) (lf 9002866895261339729980)) (node (lf 97318121808009) (lf 843877) (lf 1335326) (lf 97318121808009)) (node (lf 101717107957927) (lf 132507192058063) (lf 12482723870) (lf 101717107957927))) (node (node (lf 1105927) (lf 128106595147913) (lf 1153061709118619886) (lf 112158239719488)) (node (lf 2080595979) (lf 134704470204565) (lf 3375445) (lf 2080595979)) (node (lf 97318390292621) (lf 16443580645) (lf 16107724912) (lf 97318390292621)) (node (lf 9224218816401005428890) (lf 13577312605488510992464) (lf 13691617356) (lf 9224218816401005428890))) (node (node (lf 900812293645844612) (lf 13758980235) (lf 3293453) (lf 9002749779680795328532)) (node (lf 352291) (lf 2023641) (lf 3162479) (lf 352291)) (node (lf 1071961176731369638) (lf 1908841) (lf 116561319460894) (lf 1071961176731369638)) (node (lf 34638576148511) (lf 958565) (lf 12483231802) (lf 34638576148511)))) (node (node (node (lf 1106053) (lf 117111747322053) (lf 1693419988264583272) (lf 14228062292)) (node (lf 43432789794827) (lf 1071971074416656526) (lf 3309863) (lf 8707709977384637136946)) (node (lf 26940786663433) (lf 2056347) (lf 3539325) (lf 26940786663433)) (node (lf 3422855189) (lf 7584194637) (lf 12214255640) (lf 3422855189))) (node (node (lf 4630814725) (lf 1646665) (lf 1711434936395595836) (lf 918836583665713182)) (node (lf 3691241495) (lf 696403) (lf 3408193) (lf 8707800054874742849596)) (node (lf 128105521225897) (lf 1925349) (lf 12214362166) (lf 128105521225897)) (node (lf 135802102669479) (lf 17114718443) (lf 13825064990) (lf 135802102669479))) (node (node (lf 9597689991) (lf 119311039013001) (lf 1148555360443678910) (lf 131949449314368)) (node (lf 1532059) (lf 1098995421161226388) (lf 3539285) (lf 1532059)) (node (lf 8707709976289488486564) (lf 15906676933) (lf 17046986878) (lf 8707709976289488486564)) (node (lf 4362575931) (lf 141303419117745) (lf 17047060606) (lf 4362575931))) (node (node (lf 2885787659) (lf 44535388872717) (lf 3408153) (lf 9002857866071852417044)) (node (lf 1466531) (lf 5973385241) (lf 3252619) (lf 1466531)) (node (lf 1450033) (lf 66527500509225) (lf 102265520652346) (lf 1450033)) (node (lf 140200551866551) (lf 16443654356) (lf 13825065024) (lf 140200551866551)))) (node (node (node (lf 1138823) (lf 117111747289221) (lf 1693419988130267224) (lf 116553869934616)) (node (lf 113259295359110) (lf 62127843434573) (lf 3309867) (lf 1062952878501363772)) (node (lf 57727649128485) (lf 761933) (lf 3441023) (lf 57727649128485)) (node (lf 7852236837) (lf 1080994218402152652) (lf 13690830872) (lf 7852236837))) (node (node (lf 13221568645) (lf 57729796874309) (lf 1711431637323710524) (lf 1080980470345105492)) (node (lf 1261021641035644936) (lf 1745107) (lf 3195205) (lf 9003056046445689634876)) (node (lf 1342130965958639626) (lf 1990887) (lf 1335360) (lf 1342130965958639626)) (node (lf 1515702) (lf 62129856946281) (lf 17046683678) (lf 1515702))) (node (node (lf 13355835527) (lf 7969930299079227113608) (lf 3252619) (lf 140750105501756)) (node (lf 1220749) (lf 729111) (lf 3359067) (lf 1220749)) (node (lf 11879669927) (lf 7449944167) (lf 102265520603160) (lf 11879669927)) (node (lf 12685099180) (lf 16846332147) (lf 131953610063926) (lf 12685099180))) (node (node (lf 11476787339) (lf 114912724033677) (lf 3522841) (lf 9002812838871671652388)) (node (lf 1026915284114751620) (lf 1777877) (lf 3449251) (lf 1026915284114751620)) (node (lf 16174686381) (lf 1080992019110461608) (lf 1144016570873266234) (lf 16174686381)) (node (lf 175926223028284) (lf 8523817079) (lf 17046683712) (lf 175926223028284)))) (node (node (node (lf 1597587) (lf 8412670172895966150788) (lf 8523833403) (lf 1080966172666970136)) (node (lf 1677893637) (lf 132505178595533) (lf 3244337) (lf 1099008063799459948)) (node (lf 128104447402149) (lf 1777873) (lf 1335320) (lf 128104447402149)) (node (lf 1387172460931350548) (lf 1957999) (lf 983064) (lf 1387172460931350548))) (node (node (lf 11074183301) (lf 99135754527527676485877828) (lf 14093884494345342271550) (lf 900822184887844922)) (node (lf 1261056275853262856) (lf 1744981) (lf 3490125) (lf 1153051259596275772)) (node (lf 102815948431499) (lf 8929278100447367282850) (lf 13690830915) (lf 102815948431499)) (node (lf 7010609527555859234970) (lf 62129856716849) (lf 113260972589096) (lf 7010609527555859234970))) (node (node (lf 9740205152082650513412) (lf 5302231115) (lf 3227913) (lf 8707709956493916209164)) (node (lf 10551960982613777399830) (lf 581655) (lf 3309923) (lf 10551960982613777399830)) (node (lf 12819243151) (lf 15638257863) (lf 102265520603166) (lf 12819243151)) (node (lf 69823350956091) (lf 958579) (lf 112162668904506) (lf 69823350956091))) (node (node (lf 1207006482449645572) (lf 1062963875027648652) (lf 3522847) (lf 9002857874867945439268)) (node (lf 12282306727) (lf 761939) (lf 3187075) (lf 12282306727)) (node (lf 133603213631667) (lf 7449960491) (lf 112158239719491) (lf 133603213631667)) (node (lf 581699) (lf 8523800679) (lf 13422755912) (lf 581699))))) (node (node (node (node (lf 90117) (lf 1613893) (lf 17114783927) (lf 139651667968076)) (node (lf 13758734477) (lf 131405666967755) (lf 3162407) (lf 9002857878166480322602)) (node (lf 26940786663461) (lf 1728715) (lf 3441021) (lf 26940786663461)) (node (lf 4094058533) (lf 16040943819) (lf 245784) (lf 4094058533))) (node (node (lf 2483134469) (lf 13893165191) (lf 16846250171) (lf 131949449314328)) (node (lf 1237015) (lf 16174948557) (lf 3506487) (lf 1153025970828460092)) (node (lf 101716168319113) (lf 876645) (lf 548894) (lf 101716168319113)) (node (lf 101717107957911) (lf 140203907735759) (lf 524318) (lf 101717107957911))) (node (node (lf 1006706695) (lf 128107132035269) (lf 1153061709118619838) (lf 1080977167783411776)) (node (lf 3959676955) (lf 1098997070630109380) (lf 3391829) (lf 3959676955)) (node (lf 95119232770189) (lf 15638241477) (lf 983075) (lf 95119232770189)) (node (lf 9224227823600260169882) (lf 141303419314385) (lf 14228488276) (lf 9224227823600260169882))) (node (node (lf 109962438189190) (lf 13893197963) (lf 3211535) (lf 6936777493816350752788)) (node (lf 1351843) (lf 1108004269683425430) (lf 3342703) (lf 1351843)) (node (lf 1071953479747289230) (lf 66528037642341) (lf 10939727902) (lf 1071953479747289230)) (node (lf 69823216705567) (lf 958549) (lf 139650460008506) (lf 69823216705567)))) (node (node (node (lf 1138821) (lf 125908377215173) (lf 1693419988264583256) (lf 139652204838996)) (node (lf 43432789794823) (lf 1071971074416623758) (lf 3162411) (lf 9002857882564526833714)) (node (lf 57727649128487) (lf 137453047988378) (lf 3359103) (lf 57727649128487)) (node (lf 7852154917) (lf 7315693645) (lf 12482723864) (lf 7852154917))) (node (node (lf 9463472261) (lf 57729259987013) (lf 1711434936395464764) (lf 954865381221548062)) (node (lf 12282159251) (lf 680003) (lf 3440961) (lf 8781587031169715273788)) (node (lf 128104984289417) (lf 1990885) (lf 12483584058) (lf 128104984289417)) (node (lf 9076653868811560468630) (lf 17114718439) (lf 14227767326) (lf 9076653868811560468630))) (node (node (lf 10134560903) (lf 128107132035209) (lf 17249067249) (lf 1080980466855444564)) (node (lf 12550627467) (lf 729171) (lf 3359063) (lf 12550627467)) (node (lf 8707709976289488486540) (lf 16443547845) (lf 17046683715) (lf 8707709976289488486540)) (node (lf 499771) (lf 9445818464107210014896) (lf 102266795671606) (lf 499771))) (node (node (lf 2885804043) (lf 100344827939109294114947140) (lf 3424537) (lf 828753601907441700)) (node (lf 1351717) (lf 8120901705) (lf 3375481) (lf 1351717)) (node (lf 62126769446953) (lf 108807456308923179341512744) (lf 102262634922019) (lf 62126769446953)) (node (lf 17114325179) (lf 16443539668) (lf 14227767360) (lf 17114325179)))) (node (node (node (lf 1204359) (lf 8412670172896167502018) (lf 2056315) (lf 131948911771672)) (node (lf 12013707411) (lf 62127843434569) (lf 3326251) (lf 140750106329148)) (node (lf 57727112224777) (lf 778319) (lf 3506559) (lf 57727112224777)) (node (lf 7852236821) (lf 1080994218402152620) (lf 13825064984) (lf 7852236821))) (node (node (lf 10000375941) (lf 44535120437257) (lf 14093884496544902529118) (lf 927841584031465526)) (node (lf 10330573011789929414664) (lf 1728707) (lf 3424585) (lf 1153049060572987452)) (node (lf 12550774955) (lf 1990891) (lf 548928) (lf 12550774955)) (node (lf 1515688) (lf 62129856946257) (lf 11544100904) (lf 1515688))) (node (node (lf 13356032135) (lf 8560262138234951729288) (lf 3293443) (lf 140750105600060)) (node (lf 1548437) (lf 680007) (lf 3318163) (lf 1548437)) (node (lf 11879669903) (lf 7047274535) (lf 10939269144) (lf 11879669903)) (node (lf 1564735) (lf 16443662515) (lf 139650191573046) (lf 1564735))) (node (node (lf 13624500363) (lf 1062963875027697860) (lf 3359007) (lf 1044936279626416164)) (node (lf 10847144912192706764834) (lf 14564368585) (lf 3473785) (lf 10847144912192706764834)) (node (lf 132503030833321) (lf 1080992019110232232) (lf 10939727936) (lf 132503030833321)) (node (lf 175926223028272) (lf 8121147495) (lf 112163608428616) (lf 175926223028272)))) (node (node (node (lf 7158066364012550996100) (lf 5302198343) (lf 17114816755) (lf 102262634922008)) (node (lf 5704458261) (lf 14027448521) (lf 3309873) (lf 140753327554668)) (node (lf 97318121824393) (lf 2105561) (lf 548888) (lf 97318121824393)) (node (lf 1499191) (lf 62129856929871) (lf 17046683672) (lf 1499191))) (node (node (lf 13221666949) (lf 99135754527523827993837576) (lf 141304358985967) (lf 1080966172667019322)) (node (lf 1261056275853246472) (lf 102762974726248130400632900) (lf 3359055) (lf 1153055657642852412)) (node (lf 12550758539) (lf 7047258181) (lf 13825065027) (lf 12550758539)) (node (lf 9224227824150620029098) (lf 62129722695761) (lf 12215222326) (lf 9224227824150620029098))) (node (node (lf 110512261111943) (lf 7181279307) (lf 3293449) (lf 8707709957593427836942)) (node (lf 10551960982613777367054) (lf 974871) (lf 3178857) (lf 10551960982613777367054)) (node (lf 12819194023) (lf 15638257831) (lf 107214866432030) (lf 12819194023)) (node (lf 35738356211743) (lf 8121131093) (lf 113262180548666) (lf 35738356211743))) (node (node (lf 11610988683) (lf 1695823) (lf 3178789) (lf 828759099599880230)) (node (lf 100616656707719) (lf 1007709) (lf 3219847) (lf 100616656707719)) (node (lf 837769598262853778) (lf 16040960235) (lf 1144026468625399884) (lf 837769598262853778)) (node (lf 614467) (lf 8523800631) (lf 139651399532616) (lf 614467))))) (node (node (node (node (lf 90119) (lf 46734412161093) (lf 16577781943) (lf 131955220676686)) (node (lf 918828891447050372) (lf 1071971074416656582) (lf 3211559) (lf 1044936280431722544)) (node (lf 22542605918217) (lf 2056395) (lf 3473789) (lf 22542605918217)) (node (lf 4094058517) (lf 16040943787) (lf 11274616856) (lf 4094058517))) (node (node (lf 4630618117) (lf 15503777927) (lf 1144052310303654074) (lf 100063611633694)) (node (lf 2080579607) (lf 16174948553) (lf 3350935) (lf 8707746011679214305340)) (node (lf 128105521160357) (lf 106994141370981130044981282) (lf 1597470) (lf 128105521160357)) (node (lf 135802505339063) (lf 17114734831) (lf 13422362654) (lf 135802505339063))) (node (node (lf 2617319431) (lf 114912455598217) (lf 1153061709118554302) (lf 1080980466318344256)) (node (lf 1269907) (lf 972894631594852500) (lf 3424597) (lf 1269907)) (node (lf 97318390243469) (lf 15638241445) (lf 983107) (lf 97318390243469)) (node (lf 1548349) (lf 141303419314353) (lf 16107536496) (lf 1548349))) (node (node (lf 109962438189188) (lf 8634004080183119200394) (lf 3293455) (lf 9002812830075578630164)) (node (lf 1368227) (lf 1777753) (lf 3457393) (lf 1368227)) (node (lf 1071961176731336846) (lf 66528037642313) (lf 139648916504606) (lf 1071961176731336846)) (node (lf 69823216672799) (lf 134706416615636) (lf 13422362688) (lf 69823216672799)))) (node (node (node (lf 1204357) (lf 117111478853765) (lf 13872496543863466164312) (lf 17046683768)) (node (lf 1216014781350232070) (lf 1712209) (lf 3195179) (lf 936852088934760508)) (node (lf 57727112241161) (lf 6241820749) (lf 3383707) (lf 57727112241161)) (node (lf 7852154901) (lf 132507057823949) (lf 524312) (lf 7852154901))) (node (node (lf 10000343173) (lf 40136939708425) (lf 1711434935858593852) (lf 102262634922014)) (node (lf 12282159239) (lf 942163) (lf 3522881) (lf 8707908141265799938108)) (node (lf 128105521160329) (lf 1876163) (lf 12482797626) (lf 128105521160329)) (node (lf 12416630952) (lf 17114718415) (lf 16107044894) (lf 12416630952))) (node (node (lf 11208302727) (lf 128107668906121) (lf 17249059056) (lf 134152767570015)) (node (lf 1269901) (lf 778329) (lf 3490135) (lf 1269901)) (node (lf 8707709974640019669132) (lf 16443547813) (lf 17047249022) (lf 8707709974640019669132)) (node (lf 532541) (lf 8892402629997261095088) (lf 12214337590) (lf 532541))) (node (node (lf 10403029131) (lf 100344827939109294114947084) (lf 3473689) (lf 828759099465662500)) (node (lf 10773348921001831055364) (lf 5973286937) (lf 3408249) (lf 10773348921001831055364)) (node (lf 167133284016168) (lf 132506789159081) (lf 102265521111098) (lf 167133284016168)) (node (lf 17114325175) (lf 2023543) (lf 16107044928) (lf 17114325175)))) (node (node (node (lf 1204363) (lf 8412634141899923931268) (lf 1040507) (lf 139646432690200)) (node (lf 1220629) (lf 62127843418185) (lf 3178801) (lf 1062953978012991550)) (node (lf 57727649128457) (lf 1040479) (lf 1335363) (lf 57727649128457)) (node (lf 7852040213) (lf 1080994218401956012) (lf 14227767320) (lf 7852040213))) (node (node (lf 11074117765) (lf 57729259970569) (lf 14093884496544902398014) (lf 100063611715638)) (node (lf 1261056275853262868) (lf 1990867) (lf 3457353) (lf 8781713131959281877052)) (node (lf 11611234443) (lf 1990851) (lf 1597504) (lf 11611234443)) (node (lf 1531963) (lf 62129856913489) (lf 102265856147496) (lf 1531963))) (node (node (lf 1122313) (lf 8560262142083443769480) (lf 3547567) (lf 1062965524495695952)) (node (lf 103364428988556) (lf 974931) (lf 3514795) (lf 103364428988556)) (node (lf 16040468651) (lf 7449927719) (lf 112163272884248) (lf 16040468651)) (node (lf 35738356244535) (lf 9224480056519836713138) (lf 12482773050) (lf 35738356244535))) (node (node (lf 147335430619140) (lf 936861435992506508) (lf 3440927) (lf 1062950678135930916)) (node (lf 10847144904496058220550) (lf 1777865) (lf 3506553) (lf 10847144904496058220550)) (node (lf 1466419) (lf 1080992018976014504) (lf 139648916504640) (lf 1466419)) (node (lf 175926223011888) (lf 8121147447) (lf 113263120072776) (lf 175926223011888)))) (node (node (node (lf 872488965) (lf 13893181639) (lf 17114816747) (lf 1144016568389681176)) (node (lf 14295408787) (lf 132505178595529) (lf 3391797) (lf 140753864425588)) (node (lf 101716168335497) (lf 2105553) (lf 1597464) (lf 101716168335497)) (node (lf 34638307680295) (lf 62129856897103) (lf 1409054) (lf 34638307680295))) (node (node (lf 13221798021) (lf 114912455614661) (lf 141304358953199) (lf 102262634971194)) (node (lf 1269787) (lf 102762974726248130400632852) (lf 3440975) (lf 1153055658179723332)) (node (lf 15772115115) (lf 7047258149) (lf 16107462768) (lf 15772115115)) (node (lf 9224227824150620029082) (lf 62129722499121) (lf 12483657786) (lf 9224227824150620029082))) (node (node (lf 92368171745412) (lf 13893214411) (lf 3195149) (lf 6567779561946705330196)) (node (lf 303139) (lf 103367511432038938879508502) (lf 3211625) (lf 303139)) (node (lf 11476983951) (lf 16577781927) (lf 10939269150) (lf 11476983951)) (node (lf 69823350956087) (lf 991349) (lf 116560715481146) (lf 69823350956087))) (node (node (lf 13758472331) (lf 61028331806735) (lf 3195173) (lf 1044936279760633894)) (node (lf 12282290311) (lf 761883) (lf 3375485) (lf 12282290311)) (node (lf 1089973376620322978) (lf 16846266603) (lf 116556286296099) (lf 1089973376620322978)) (node (lf 1614019) (lf 17114783987) (lf 113263388508236) (lf 1614019))))) (node (node (node (node (lf 77978150488493595035746308) (lf 97926681079912863791333380) (lf 13872496543863466164312) (lf 131955623329876)) (node (lf 1171471) (lf 936862535504150670) (lf 3227943) (lf 8707709976285125509168)) (node (lf 57727112241189) (lf 1663131) (lf 3506557) (lf 57727112241189)) (node (lf 7852236851) (lf 1941613) (lf 1409048) (lf 7852236851))) (node (node (lf 2483200005) (lf 8486430125394151096454) (lf 1711434936395595868) (lf 900822184887795742)) (node (lf 3691192343) (lf 1080978823360118984) (lf 3375425) (lf 8560226102284798001212)) (node (lf 101716705222793) (lf 1892581) (lf 1597612) (lf 101716705222793)) (node (lf 101717107859607) (lf 16175194319) (lf 13690830878) (lf 101717107859607))) (node (node (lf 2617368583) (lf 128106595131529) (lf 1153061708850118846) (lf 116556286296128)) (node (lf 1269899) (lf 1098997070630109332) (lf 3490133) (lf 1269899)) (node (lf 6936768500368374268044) (lf 16443613413) (lf 1597560) (lf 6936768500368374268044)) (node (lf 4362575931) (lf 132506789224625) (lf 1409144) (lf 4362575931))) (node (node (lf 1006739467) (lf 1679437) (lf 3375385) (lf 8707709960891962720276)) (node (lf 1400995) (lf 8120901717) (lf 3482023) (lf 1400995)) (node (lf 1071961176328683662) (lf 66528037642281) (lf 139651063988254) (lf 1071961176328683662)) (node (lf 12819325111) (lf 16443654372) (lf 13690830912) (lf 12819325111)))) (node (node (node (lf 1597573) (lf 125908377247941) (lf 1693419988264484952) (lf 102258473943064)) (node (lf 13892706439) (lf 44535523156041) (lf 3244331) (lf 1044938479991849020)) (node (lf 26940786647049) (lf 761941) (lf 3408255) (lf 26940786647049)) (node (lf 4093943829) (lf 132507057627309) (lf 13422362648) (lf 4093943829))) (node (node (lf 11074084997) (lf 57729259986953) (lf 14020074998952721350716) (lf 112158239719454)) (node (lf 100065692762246) (lf 679955) (lf 3547567) (lf 8781695117560772362300)) (node (lf 8560118009301034123428) (lf 1876131) (lf 13087752250) (lf 8560118009301034123428)) (node (lf 12416630952) (lf 1974385) (lf 983070) (lf 12416630952))) (node (node (lf 10134610055) (lf 8560262142083443769540) (lf 3187075) (lf 1062965523153518652)) (node (lf 1548443) (lf 974937) (lf 3539287) (lf 1548443)) (node (lf 8707709976289488437388) (lf 15369543845) (lf 10938990616) (lf 8707709976289488437388)) (node (lf 12685107373) (lf 16577896691) (lf 109963377180726) (lf 12685107373))) (node (node (lf 13624254603) (lf 114912724082885) (lf 3490073) (lf 6936777502612443775012)) (node (lf 1026913085091496068) (lf 8120901657) (lf 3424633) (lf 1026913085091496068)) (node (lf 11879686313) (lf 1080992019110461640) (lf 102262634995770) (lf 11879686313)) (node (lf 1441187619047702576) (lf 8121147507) (lf 983104) (lf 1441187619047702576)))) (node (node (node (lf 1335435) (lf 8412670170696942895236) (lf 1007675) (lf 100063611633688)) (node (lf 1677893651) (lf 12396716465226540220488) (lf 3211569) (lf 1062963873617641552)) (node (lf 92919941079177) (lf 778271) (lf 286744) (lf 92919941079177)) (node (lf 1387172460931465236) (lf 1080994217999302828) (lf 16107044888) (lf 1387172460931465236))) (node (node (lf 13221601413) (lf 57729796874249) (lf 14093884496544365527102) (lf 1144014369366474806)) (node (lf 10330573011789929414664) (lf 1728659) (lf 3375437) (lf 9003074060844199149628)) (node (lf 15772000427) (lf 1990819) (lf 13422362691) (lf 15772000427)) (node (lf 34638576115755) (lf 62129856913457) (lf 11274813480) (lf 34638576115755))) (node (node (lf 40134926082057) (lf 1663051) (lf 3178761) (lf 8707709954294892953608)) (node (lf 10551960965571011592206) (lf 974919) (lf 3195235) (lf 10551960965571011592206)) (node (lf 11879637135) (lf 16577798375) (lf 10939727896) (lf 11879637135)) (node (lf 35738356244511) (lf 2007157) (lf 109963645616186) (lf 35738356244511))) (node (node (lf 1207006482449645572) (lf 1062963875027697804) (lf 3490079) (lf 8707709969688055742500)) (node (lf 10847144912192639614982) (lf 778333) (lf 3539321) (lf 10847144912192639614982)) (node (lf 3959873587) (lf 7449976939) (lf 112158239719459) (lf 3959873587)) (node (lf 565315) (lf 8523800691) (lf 131954818023496) (lf 565315)))) (node (node (node (lf 1409359877) (lf 13490512007) (lf 17114816699) (lf 8053587992)) (node (lf 14295408773) (lf 16174948559) (lf 3424565) (lf 8707718990081450033212)) (node (lf 128104447402121) (lf 17181638864) (lf 286750) (lf 128104447402121)) (node (lf 11437512784544503578646) (lf 13503521126143666995278) (lf 12214255646) (lf 11437512784544503578646))) (node (node (lf 7231862348606289805445) (lf 114912455614601) (lf 141304358887615) (lf 927851479636181056)) (node (lf 2080595987) (lf 102762974708232082422267924) (lf 3211601) (lf 9003074071839315427408)) (node (lf 97318390292645) (lf 6778560549) (lf 16107044931) (lf 97318390292645)) (node (lf 9224227824150619963546) (lf 62129454063665) (lf 1409088) (lf 9224227824150619963546))) (node (node (lf 109960357789828) (lf 15772262603) (lf 3244301) (lf 6936714443421567451156)) (node (lf 319523) (lf 1777863) (lf 3342697) (lf 319523)) (node (lf 16040419495) (lf 15503777959) (lf 13086752798) (lf 16040419495)) (node (lf 69823350956063) (lf 8121131093) (lf 131953878499386) (lf 69823350956063))) (node (node (lf 11610988677) (lf 100949364644900102929465414) (lf 3227941) (lf 8707709970787567370278)) (node (lf 8486322021408760414342) (lf 1007643) (lf 3391869) (lf 8486322021408760414342)) (node (lf 1089971177395601554) (lf 15906726091) (lf 116556286296131) (lf 1089971177395601554)) (node (lf 1630403) (lf 16577880247) (lf 131955086458956) (lf 1630403))))))
set_option maxRecDepth 524288 in
private def p12384 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1c6e16d840a84bf097c19c470585fe10d2037c70500dd1bbe1ef809b0e651b2e178831e84eb00b402f407d80fa09d2286c3f1086914061eb874884eb098413a40ab815a02aa1d3c3a7051113ee19883e689f30fc4278c415086913be1a5821487d71cac15d43e987d60cac1f444e985d20f6c18782bd09861b2416d872689c70cf436044e1800e0c9226fc3430429135626a840689b300f436544d585ae08e225bc25904fd0c4e10e824e85b300b401882c4815702ac00d413184d609fc05d84b681eb030c16c40ed867e03b206fc0df01e903de06f80f681c30384098420783ee081a15fc2a9057d0a061898280857b0aa415e42bb85520aea21ac3150869035e18b80d681b70c5c06d4437862a10da219c315086509fe189827e899b1354266445989d21162267c4fb099d11f627d847c89af13c4277449f89e2127a24ec50109390c062868300894b129427144d3894a137a232c4d308c9116e269845a89a313e4270432589b20c92267c4d706490c06268830085bb133c16e44cd899a0b72273c0a901b30c5c06c448385e61c6a21cc315087111fe1fa86c287670c5c1d943d58562120a170c0e105c10ad6074847e842707f410940ff856a0f52072c0e501fd0b2615882c8858b0ac416242658402099210ac1fd0429089e0ff8226830303a40c0417f81d205fa0bdc0e902f505f6074817c812703a404944bf87fa1c7225dc2f5097d12e6052809b016912d638c840a88a700ac02e43698136114a02bc36900ad11be1c4869088db087417142c384820b8a11dc4d5097102c625d850680af0ac402b82ef01620b6c16b80b908da11bc27384d5096a13d411d841104060f5c161430989fe10aa16cc0a5061102c615882ef06d21bbc20782d909e613d427384d5096a11bc11d80b10406025416246ef85de015c1b480b90dde103a3a5c317014a03623a4c095058d12ce27884b28e5b0c5420c872c8a17103c275850d062a142c21a474788060e640f684488e8b0fd420747438e8207d2229c3df0985001e00384d308a5131e05280b480df0c5c0f2806e8977135426340bb8a1a12ea058c0bb05a202c23a0c0b508d612aa38dc2b10e35115e15884568e7f12b40fa44e589ce1392184c41707e20c2237bc3170ded1cc620584ff8e6213fa380c1d7014a07c437a87008e7b1b14397873b8e0612a2184c1e3062a0c2239cc3dd0e670bbc39947378e56102a384c3150e111cd612e830a8e1b1c342054733816a1bbc20547318a0213b2397c41707ba1c4a184c30901b11bc60f486f08e5b0fc40ec87088e571b24276472987be102a2fbc2b10bed11c6238819e89431434250472789da102a238c47109411c6638784ea8997143426582dc88e7076c23987188e4b0f74361470d832602d2382c2ff0e1912be1eb840a854b0a9417a831e88e711cc0e48704895b12bc256472387ba102a0bbc3f502ed04f6211813c8e430ad4185413d83ce06f40df8179027911e6257847888d713c423546fb83e2106406184a70a1a1bea37bc6f701b11c7e28084ff08591c1e0ba81bc83bb077438383fa8e3b0ad420d83d4858f0ac4163471b84120b0a38cc0a90e0112c615882c280cb12c405a4063814a1c02004c0630012019238bc3a508811c5620b81c908551bee18a86fa8e27072c21546fb88e6142c37d44c385d20aa42614711839a1bca387c50d0a150fee18a83fb03ba10d2386c31507f6079421a413d827a0ce2385c2fd08551c2621a87078a161c1628684a703e1095610e82548e07140427f4701862e075c06180d88dff131c26a85070855131627884c48dfb0c5420a86f3086a13fc280850e89870af405a84c30a0211a237dc0d905b610d237cc3d7085511de26a84768def07c437ac4730a1a129a379c415085503b601480ec89070bcc162445784120b121afc059090613e422b435d86be0d7417146f1883e100c22146ef89ea1bb626a846e8dc70d2c371431986820dc2170c3790dd90b7e16f82e106311bb603581308dd70d1c1f346e9843e006a373c06700e91b9617982e28dc70b041f5445d89f61172238c50d09d5115622a847081df038c1a280ee8dc3038c077405180a20b8a10cc1fd0431014e02982e28dbf117427d8496890f13e4241434f81c600f41a780ee889f113c241445188a2121a1bfc39106fb0df41bf830a8dbb120c27c8494889f113c36dc49502d91b66242848d89f6123236bc0c9037903c607180f08dab07f401e834f0429085e0fe803d069e085a079c0df01e5122e27c848a8bff031c06a446189a611822fbc2f3058d11fe1e98180872f13a423f4395872a0ca41cb45f58a1a11ca2f9c34306dd0a3e2fa85f3052a0a3c30245f58be617dc14885f48bfb0f8c30445f38bfa17fc14985f28da701cc18546d189de13c4255431986360c64220830505091b3e279837589ce12d21b9c375064e0dca366c2b105e20b8a211c42308420ce2365c0e3069e03c21c0c38307020c2a063c0c5018e006a364c5010985144e10e828a850f087414d8286888b107c22244bf85420c7a258c4730a1a119a184c43508ee135428941bb896213ec25f41b983760c240dc46c786a20de41cf46c5838e07c20bbc177033d1b0e177840a8767076c03742f7876a0ecc35642cd85520b3417b82bc80df02a406c406d80da01bc1854093812605fa360c0dd01d9) (ReplayFast.packedGroup 6 0x16d4395817301f20e940474263830216f212bc18102ca178a10fc44b07460a7c16f831e815b100c236821d053602b4055831f018e098c185843b0509072e22582a4810f021c06bc3690bd5021e23a863b010e0e242f640878baa0f7431d82f105f60ac418880a505de030c20e81cb0e5e08ac27e850707da0b542fa87130dda1d2c06b825704b202d40e98087012a1304163834b0e9e0f9c224830b066e10441068287018e087c319441185de0eb4208463b88961b2c14f85d506220bbc397822b09fa0b5438982590bd118e61b4864488eb175423a85f088230c4415481e105aa140c26b84110c7e09643a2863b06ca18e231fc64306ca18fa117c09b045d1c7e0f886f709520bfc38f450d8dda132a10fc0ad043d11c60ed80a5033e07c41fa80a508e2064c0c3875f099511c61fa80a508fe11c437544fb8c6e16fa250c3110ec10d362fa870f0a19067e1fa82ef094e12ac25084d708d6067c23f818d01690c0612c80bb06020b4c25b42c9865e0cdc1f342b585920d343a740fb802603ec05682b503550c9e19384fa8edb02943b0474d8156087a19ac76d04c90cb6196833507cd03961ae80e48a170d5c1b74471830a11c220cc3f10832078c285440b881613ac2fa870f0e0a1d2a33ac24b06e513be17884df858e13bc260421f843e19d20a3c0e301ce051a23cc47f04a711e43a642438486137a02dc21f00b6094a375c0a50e650ca6194833307cd0e461c886ea884b0f4421283290e9d1d56024805c885310542144745882e1c4c3aa4429885213e21c8c32b06660e42389c3170e89109e213840a88eb0c44389443587e210d2164c5f705910f961a383e480df11d403744af895e0b1a3adc4d70eb51db6055846c8e270f743b687128edf0fd4205437b82360134030422d86f608b41c8476d89fa078c38784f88ed30c2c1c087688da7107c36981be8ed70f743ad4769875a0992318c3690c611d9e3a783e702f206f2164c6d505911d960e683dd0eb213fc2044763838e1cb23b0c1cd03e21bdc25482ff0d371c0c25ac1cd07ba10aa1b4c4b505b60da212ac2f505360952233c73b03e906060e3870082cb02941f881df08ce17d4387869a826b077c37b82ff0e11023e31b840303da11240b08165030204d4047870d058e0b141a5874e8303100c0f6844902c2059420d81350122004c05681810355119e253846703e10da618683688e1b027404f801a88cf0bbc27584670e191d661ee838903c11a6e0ef850d8a1a0bfc3a546978d720c7435446938d360c7434b468d8d1a0c74349475387e20c4420a83dd0712101c213c4ff084d18de0f5841f01890ade1fa83f10c6d031606481cf0eb1005600a82b701891ca617387288813102416784108dfb0fc418883dd039a1bf21f5c30d05ce0d9410283eb08211d1606187528e57075c0ed85ca810b04ec09980848dcb0c441028176896b0bbc04d84b48d9f1044367823889cf042c273443387e210ca11ac3e30469094618882508d330bbc3a243fb882a0fea076c2e90e55037606e80ec89830bc4162428985160a2411184c08ceb0ac4372413184b204c217dc1fd066a0cb417d44318d321a440c88674845f0f8c11744298a1e1c0c213431385e212c217dc3e70961036616d80d8853b0a7418941e188520bec218406583c20192398c0e901ce07021d0c0470741047e08f87308ea3092c0304163809a01240b147498b621cde0eb85e28e630d6c02680e48d8f09f43634719808a1b7237fc3b706a20daa36fc0470dbb0d5406f462580d61232280c0210d8112361bc816d091a0382273c04709cd01e60b686df00f1139e1a983a182da1b7406f437b86f60e42110c3a104420a121c6c25d05320e3410782728967020c06a403d85d60d942594039807200f416244cd81920352261c4d708d6130a265c2ef0169130e177847f0a0202d2257c3e706960b12032c3f505de1d34061847500ca135c04a84ae88671054205871908651306131801a88af0bcc22b4033806600dc16244a3882e10aa0bec32b02f911de1b584d3090105fe006817e883b0fd411542a9881613fc21840a981520aa43a64235813608d2206c0a70c490f2e3a8840e82ef0f6c0bb4359874a0f2a128c389082e10b202ac05504a105de39b82ba815302a40bb42cd8436133215fc09b0ec10316062826506150aa623b84a2846b0c3c261406581520194273422f8dfe0af2116c41d089108ae1ee873081e300e41a680f0816f0aa411584c109921b24265845509da02dc117840c84570aa416682bf045a02dc2338455099613dc115422d845a08d426584eb08190d5e1ac835705c512d61ef830d0e9102c605886f2886b0f7420a84b50869189605286248ec30c3c3b04759826606fa398c7310e5d1236246849687ab03243ac420d841a027c1ea42198432093a3b0c0a707c6130a3afc19f0942119a10cc03104311d76100830a888f0e94223422b84561032222c3a5088901be288806e8eb70fc42054713882e1c4a3acc41f03791d5e11382e28eab13f42134753882e0c023a8c4cd09e911e623c84f68e9f0f441f344d5883e1122259c4d709661352183c30704ed0e9e14c825d074d03fe0bc80fe8e9b078406184e682ef07840bb47498e6e0af210ac0370429089611286cc8e570c3c04d83e3057912be25782c68e4f012402f471d816a)) (q (ReplayFast.packedGroup 6 0xa0637c80d6849f0254127410b8cda19cc085866a83ab0d743ab41c183aa1b120cfc1cd050103fe053819f03e102de1ff80fe81670bb405b407d85de1c7202ac209041a115c179807d012a02740e0805501650aa61d6829a853f03240e784b2853b020c1c7813302e2073c0a5429b83d6135214cc5f50e1e10dc21c82ff01b1079e0f38616852b10540e681dc851f1054216428780fa1c3206dc0a501b50a16159875c84ef0e3c13b428183be07c2139c365078109b605284ca8443075c07e40338562097414c82210065020604a84ae8073020401c4033871a00ca135c33908461c8212cc0c90e61093e1eb80d68477042438c41e9880607a426a81ab02be070a11cc349068e12c201fc293007d08be17783f507950846187822e807f086c11c403984220b6401c803e844f114436e42198412115c03e8218843b083c1894219841a1d34386421387d20c143a7820f068e09ca0b5c4ab09ae1022094c12906e5016e02d816b0e7e13da105c09b09d10806052823481fb07341ee81f10956135c07e876105fa1bda07ec2d10e35030e17583650831022e31b85c280df135c0374087880607a426a40858692084a03dc0c303ae071c03d82d10ded01ee0eb80c3038e1b1437b80fd095501ce228845e80db100c0f6828680b70d9c204403388460c2a003c0850066005c02d859505ce0f6c036859300f6165c1888389010e166c28d8517000e162c20f8291039a078415484fd05ae0fd405d84b70e8e1622036c017010a016c2ca83db05ea0c44019829b063e01b410f80730b2d02262fa83b280e70e2414d821d05ea099c14f876507d20d841df86bf04320d24127406d87b60b9c226859b07e2068c28785110d92135c15d840704060d8414e405b810a00cc00b82010b260f74158851b0a2e096403d8597000e162c064838900da166c20f830b0522147428c82f5062207343b281e106c20d9c28385030b0a08ec24f826b040607ac260805b012a1c340cb807302ea070a003c2910712096418883170186105c38a874509fa141c28182cb05a60b5415682af01760c0411d84d7080e0a041ce839b04d609b41b1808901160c94012800680f7072c03d4201810a083415880170a3a146417a803305361b2c100844d015a1624239858b0c6e161a100c21f00f5068e0ef84f881fb135c38d408783be10a2042c0850066005c142858e810b021400b8596810b0c440198017010a021c0ff858a810f075c39e40858066005c03dc59b00db077c37e40338b1a005e043806d006601ec0d181cb04ce005c0d8863703d60e241ca869503b616ea00bc41f04ce100c0f484490c6e0ea41d680fd002e021207ec3690b85005e17a80c905620bec1858265002e03f20d1c1cb0a8214f417a8267040207a41b486070562083404280ad01fb034c07e413b86ca1a6203dc03300da021c03d813b036218dc1d78267072a0e24349829508e2173a09dc07b075e021c019841f0192099c20181e90892068c0df83850c6e0eb409d839507120a9c14782650caa0c2a0d1c41f03d2100c22486f1075e032413381cf072a0ea41d683ab054e0a3c1c486930caa0c6c1858265002201cc11381c303460b8a03dc087006601b403d81ff040311c42e841ff889605860f5844481af0bc4163407b810e00cc20f80c904ce100c0f486f10892112c03d81bf070a18dc1d6813b04ca0c2c158863080f700cc04386f10896073c2e24033806601b404381650192099c06b85c907ba073c03d8160838307fc37440fd856203242fb84c106520c9c10583390e9e0f4c18581c302760992019c08700da03f401983dd04ae035a019c0c904ce00cc04a83dd02c3029426584690e06127418881cd085612840cb841303a61c1a07ec0a500da071412a8087039e172206bc3690c1501b604384fb00d90216064841f05620c2c100820d0e620bd420181e9015a112436981bf070a099203dc095010901b606b807b0822021c052826700da0adc04280950e71021610680c901aa13042fb820b0e9e0f9c1e98085038101b617780a504ce01b404a84cb08aa13dc07e41398272052a07ec76b0be101b617a82fb041a0ac406480d5098217dc10583290e9e0f9c398806d06160f3c19a407b80f6021c20880c901fa0f741f540fd814a099c01980950bca0f741b280fd081101ee03d8411010e0584043807b07d20f7431c844b0de207960d8869c82c303241338033012a17b41ee844b0de217341fa86ea81fb143427a407b80f60bbc2f885e506ca1d4a03dc411010e0bbc03d85be80670354178803309dd01ee13385310be214d42f285ed06220f7421a841507e210cc0e981e50dca109c1cc85cd0bd60e1c0998171018a052c0a4816100f60ad407e870c8823021c0e785be84ab0fc409a42198536087417a821904a90fae2f583eb0bc9102e09481b28747100c0f6844684af0bbc1f881df0815023e03d80aa810f021c0478256853f073414f42578302095a143c44b088d095e1b485dc811f021c15882f105f6023c106828704ad0b7e34d84ec853f119c3ac42878396060418882ef0a56177c1ee81cd0eda0e243b287590e560aa427e8509015a0b5c05d84ad0bb607d412c8291076e09fa12bc257010d023e0438181011e098c2eb828586ca1d92131c1810bbd023e043825705e20c4413182fb0302175c29580570eda) (q (ReplayFast.packedGroup 6 0x14bc29585b5046a074c395808b01f2100c01c84af01ae106c1e982af03560984055404f889a07140e7859d05e6107c0528235011600e425780d7055e0cdc1e982610b8e03fc02785ba826300cc226807b063605ec06981c5035e069c1ee82ef070616842d3831107121d641b4873d0456140c284808b03a60b5c26b84ad095e035c260832d081207d41018399075a0efc09885a8835f073c0ea407b806617140e780d3035e070c30c861300f6188a0e1c2630b5906be1eb80d7035d06a60ef81f105fa0d9a0d3c5e10e0216ba027c0ab03d100ce02785ef009e112c2f88033039e013c22582ac8067013c163804f0066168a0c3c1e30ba900ce02780cf01a607140e883f1062a14d4298858d05de02943778725011613d4112803308ae0be42f482cd0bc9013e0278187089618320c3c04f01a6032c0e285af0b32077c20a8367033e0bf40d484a8819710542cc82110115014e20a83f105be1c8a027c05301a6033c18d844b0702032c0e285b10a9215341818701014a178c07e823503a6076c04585d305620b1406b84af0066083c3a783cf02f2013c0e140cb8636034c17780cf038a1054184872d030e07740e981df038a1684290859f0116149415882c501ae12bc1128329064e0d2c3a783cf02f20c4413581c30b4e0974027405381a60c6c22581c5001e032c0e781a700a607141f884150e5a1c240ef85a0834f069c30a837d01f9069e00c872d0c1d032e00780d30636112c1c081a700a707142d8854906061c0405285e301fa08d40e981db01160e9c2e982b1058a035c01c8209041e12bc194832701960f3c0bc8052834f071420a81a7030d0e062cd83578032160a1a9c3f109f2144426b872485c70c242d842ad8be2168c2c680f50ba906a63818280834f077c2ce417b8702160a048c1a7035101ce01786e0801b00340bd4071841217ca025c1fd00960d5a028c06700e5013e038809100a2013c048424989160ab2072c04d0056039211fc02b009501ce00e8072840f04ac1e3867480e71b7c03980768233046407740df867a0d4c10384db09ba121c23e80df00021b020d4c1a905c503960258061047e0924072439580561d421c9c04301190ba617484b883e3007c379873b033d07be0f881ef094d0e3601580d4870b00ac3aa4255814a001c12a860281ff076c07f4205840a18aa1c1c701000e17621c0c599000e16421bfc5a50b5e0d942d643038c1a001c30142d183b2168215ec1df0e6d08e611c82bc84bf10541684225882a035c14083d70eb6140a00dc26104be089400d425f843a097a16dc2990a210a260f8828909560b6c23584ca81630b9c1ed80b082d705ac0fa428983e21b44361418f8606063a121c00f0511044e1da86c6804300840894037806e090a112c40504490df630e81d70c29032e065826104d5014e055805286e70dcc359424f849e1022078c4d901e10dbe149821b0d9d0c7e18f836e83231bc40c8808686e70c743534367814a1bda1aec70903e20b6c1678740868f0ac411c837e857b0df41c9428f83b2077c31642058c4e081431440b181620af213bc14901de052a139c2a304ed04d60528134817f0a4c139401f814a077c20a819f07b20f8425384a909561c2437b85f503de1c0c23582cf07f202fc06080db051e02e426383770086007c27040ef806a03ba1a1c0e901c6060a191c46509350c861908323073d0d0606481be866b0eac200829a865b106c1e7844886130c3c20a83f107b60c243944113867a044c360405380a606aa192c0950e650c7e1a1834109610c160068060825f0bc425740d981b213c2050c12f014216ca14bc02f02460172092c12501dd081e19e810706a60daa0ddc20703760a5a180c04704fa0bfe36f848908ca023217bc3510042044c11b82d588ee1b02157c2b106150a161bc87190db203820bbc30f02ed07f609682ae815b0bd405641e9883e07a20bbc2e702ed042e06586d2816f108405b40a183fa028408541fd85aa19aa050c103020e1a12007c00f0a6900660ef80fc801f0bfc2a3800705fe0bdc142841f0a8e07f429381cf0192003c00c83dd014212cc2bd82570aa90bde17b852e85ff07f42af854705ee156c2b083db061e0a1420f856707e21ca427687030e2108be053822e85ef14d428e81810a4903c626080f106250bce20f828581920a12108c2e9039a08420fec1fd065a0c4a0bec17d0dc10bb604a826c83ab16742e080070b8d014e02981d485b3127423442d58cfa044433d424384e2090a072c2e303520392025c04b00b90b4e122805e85a30ba410842cb85ce0f6c0e086d10edd0a6605384c283df077c14c406383de1bd4031426587060992156c35506f20ab203ec3dd00f90b1e2d180070bcd0ade2fe82b587be022a159c3dd07c6191a0d7c3dd07c6192a0c8c43b0ed1063e1c0828304c906360c682f70d4e0ec4354418d8d561abc1dd86b4805b00b40938754811717ac04585ab03021652045c5ab0116182c0ef80fd0c11022e04585dc8317076c07e4189859e1c120c3c3f10e1106161aa81030741060e0c28189031606440c18664830b061c0c28679031a19ba0c2c185032619c20c3c65d0cbe061c330418b8312198c0c58668831306540c781890d1506960d2812d035d0abe126800880d701ac170808d08ca1242156c0df000a038210ac34b0429) (ReplayFast.packedGroup 6 0x14cc28d81650a45014e00583e90ece0cac097404b81d20f4c099403b825a012a008c03b00f6004201dc0710076020418682e700a50206038803b000e0044005841506221bf40e683dd096a014c0e9850305ca0bbc1a081b9093e184421081750102065a038c0110076003c2d7807102f60734188841503be02940cf835d026a0d9c065871f094e12a425580950132025c16783f907ee03041bb838b0bea1c0c23580b901b60a04021857d0afe1382038c1df00160ae41f48415039a0a5410883e303ce1a82008c03b011e1bf404980710c3615ac2b7801080e3024c0e38070812700ec04786fd0b5d023e01d81df03b20a3c30782ef016100ee007803b001e00642d3403b8af215dc310862f003707340d4400f813e003c2f885ef0322168c07a815f0ba9003e0c8809f0546002c0a580e5010606240c18095007605cc0a780d3029203ac371800f0b62183413681cd07ba023a007c095001e16bc0ef80f0801f025400584e90ec6022c17880a1013a024c2d0859f001e02dc00d4191813e16342cd818f86ae1662078c0f1033d027e151844b0d96072c04f82170313020c0a582788307020c151814b04f20d3c04fc00b0106052c0a681488027144c009824280230c4420a81cd0022027c0cf40178b62005c306417d84ea0e3402f4179808a0d7c11d416b82f207841dd83bd02d505e6281850909ae12b420483bf03e9036602382fe804b08c4012833b04d206ea04fc4a7095217d438787030e160362038c1d70df500e604f8038801f003c03840e581ca01c20b9c27300e105c613b807082df0a7c038415f853a01c20aac4b300e1050e0a18070828b05140384083810601c209fc13f00e105060a08070826f04dc038414f82e601c20a6c17100e1052e1c780708293053c038407f890e0922007c00f00fd051e00781c08037003c00d40ad801e02b209cc00f0bfd031e00780c68267003c19c4131801e018c1f482c1050d01ee099807080c7018c005807b0a620b241a181310aa215b40e6855905de0254052874302d2034a098c1c70262075c38081468263071c0058343012a039c074854f0ac60f741448683036e1a2a03dc41f04b1018e0318131027215cc1a9855280c704c409c80630a9e0d4c2b14063827204c4005807b02d2038c19780e90292018c12c81f301e202543a7818280c7018c0b2856c80c7071c03141498262051e07e8556827b05bc0384139826215942ba80fd0b0104c600580e701d2074c0dc81310aea15c40eb85648263039c074800b03a606e4098856903c61572098c0e701d2002c0e981b903be07642ac40d381a60344098407b801604c4068807a8263051c038410b829201c2062c0c500e103c6255846b094e1c3c2fa874b0312131a076c63700e102d60a580708157053403840a3814602d2038c5870b8e082c038808a8143068c12b851107ae11ac17680d680e316742c385bf030216f40b280710b91024e16d83fa80e30324178800b0562107c0ff81eb061606fc0de81310156002c15881eb02160cd40ff80f10362024c1fe83d305360c4c0aa815f01420aa403882648127024c09740ab80160ac40f5810b083e096406481bd066a0bc417d8191027a1bc40bc820f063a04bc0688278811f0b640cc407f80fe04e4055407f80fe023a03ec46b09ae01f2072c08309660e3c183407b85920d0a006c00d02f9004e0098304809f013c03d40df823a0392067c10701bd02ce01882d2815f002c1b9409b80161a5a019c00b0d19007e00e86e6802b049c11f4011839a007a005c0ed006602cc04d82b10d960bc406780d3095e0b1419983fd08361104221830b0506063c00a80110016137c11e86cd03da02ba076c0330166026c0e281c303a2069c15986470c92190430f830d01da0e2415f84c50c6a140c378842f082e18f20d3c1d100660fa405981c5034e1bc40e741a7834e16620e8c09b02f6082c04541c38166070c0368599081a08d404541c3838606c41f4803301160f7c34e406383ae018a01fc03f0115070e03680b3838a026c05986010c1a16642a18545062216bc0f885ee8197077c0f740b3813607140bd82c704aa0bbc2d385b101630c44029409b8196026c05881d1035502c615685ee8137032c2f78033097617942c681c503b60acc1f4808b061e026c05885f10de217340d880a707ea193405940cb819616642c180190b3607740e140cb819607740e8808b041607962f081810b5d077601986f103b60fa40e7c2b703c9032e0ee81cf038a022c0f480cb0e020c242f140cb819618320f4c2e30b5d07760e281db0116026c076825f099218342d8845504d9073e0e780d3084a035a0edc1cf01a6108409741d587b60c3c39484ff094507460e780d3083604ba0e7c0330d960bc406780d3055e09bc16241c38442162a0e0c2a1043100fe178805a806700fc01985ed007e0c7418d80cf01a617bc2c681af03560bbc1ee82b101ae0b1422b82130406179439a836506de17a20d7c2c70bdd06ae2d1808b040216320c3c07b0be104c6158823880f7061c2d1405b853212ac0e0404f83be0b4201fc07b006604c418d80cf01a600fc027858b0b0608842cc404f839e161a01fc44d038a013c0d383dd05de016c0d585a1082e084404582b108ae12bc260837f0b4a106c10184090e6a13cc2d48375007d06ae0c080a501fa)))) (q (q (ReplayFast.packedGroup 6 0x2c00480150cae008408080230d2200941a2814d06e1009600580090cae055c33f8045004e1964198815302b21a0434f837900d20384247845101ee066c0ce868902fe0492011c00b002a195c356810d004900860058021028a1a1a010c00b0202045407786ac802b0024080802f0ea900260058677002a008c00480210cae01240158081029100ae00581010c9e0e543568107010d0086005810f020a00da004c00b002a008c00481490042195c02486870cee033405986a5067e037424084d3013208a412586ff0d590086005802b004219fa015c00b002a00240ae810a8043002c00481490d0e008c33b80210475009e00583550049002600586770012195c011801502ae054c33f80ab0e32008601084848013002c348800b0046005433b802d024e199c0138009075e055c0a9867f0d0201fc33a847b09c61ab2004c00b0cee00540168667004e008c004822904961ab419e835105a9002609380088047002c00a867707321aa40118657009202c4023802b005a049c01d86670d5a0634013833d06a2138c24084d306d608a4118806100621a92015c00b002a008c32b80b102920e14056800b002a1aa4011865701621a1c0a483b900be19dc356802b0e4e08a4067405f825a0e12023c00b0cee011c343810b02060272023c00b020219dc01d86ad020e009201dc00b005a199c3278153015600ac01d86b9078a0c6404786b6806f1a1c012c1570cfd008e0058677004a008c348402580161aa41cc86ad031a0cf417b40238016008c20586868047002c0b4810b0cee043c35483b9002a05740534015801619dc32d80150d0e008c32b810f00521aa413e83b902da126424a839709a20c84280402188fa002c01080dd0d5a00dc35240238016005434380230cee01dc0128041009a19fc08186dd090a11f406e86a504e2091410a80b6804b002c03b8047004600ac00a86870cee02a4356805f0016009203bc00b008e008c00a86870cb619dc1cc83cd00160ebc03b804d030a19fa03bc02b00be0db4229405188960042023c00b004600ac00a86870cb60e6401486a904fa0ee430285130516088c02f4029851a026a012c229048a0cf408886ff0d4a1374014847d0d81005600580230cb619dc32780250cae050434082e1091e114400a86a9008e01dc02880878cfe037c34840778016040408d80b880a3002c36f81070cea1ab2023c00b07921ae200ac14d0016009432b802302821a0432d82e10926129408986ad025600ac32786b9002a0d6c08f837b0482093404883190861005600583990c9e059c348801503fa021c0d282c2804b002c32d80230016010c0a0868100d609f404d40238016196c33b8659029202ac012804700ee195c1e3800b0086008c03381510cfe041406c86df04f6122422d805904520a9c133805080ef002c0a48207008f002c05581490cee1ab402381070175011e00580ab0292054400586770d5a1964011867f0dbe121423e84e2804b002c073865b0cb20e64354827d0182195c02386ad031a009435280770d21004e00985b880ef00c40938013029a1812023c00b0182195c32d86590d5209f4011806702a219fc023808d0d22118c22e809f0d4a09a403b409f848e021c04f40c18016196c32c806700161aa4060810501750306005865b060202ee0a8867e81731b7c33f40b78d6e002c04780d10ccd01e603c816d000a089c24c40b180161a42056c11d0cfd02a600583c30d71029e33f844f0475028e00581090139027e00586b8813b057433f4099801601240be4097829a0d62039c12300e5024e34386ad076e1ad2047c193032a19da043c3c5025101be2e68055014e17bc1fa85a3015217542f7805507ba06bc192816e80a717bc2d180110bda11340d784bb0bca06ac1b282eb0be20fc402985cd00de103a029c5f1018617541b282eb07e2032402a80a5081e13ac27a834d0dda074c265809500a6035a027c16300b9005e0278749030d00460078055035e004400b86028103054c055406d865612ba01fc05500da11cc2d781c907ea075401f406d80aa01b40c0859e80db015403884170392020403685ad080616bc00583dd0422022c17880870962023c2d383890d6e0d24116408f81ae025417882b10b5e0bbc290800b028e08741bf84090d6213d428586ed0145021e178806d080614840058327010e023c0a3831f06fe1a3a047c5ad0b4e0e442374087856216bc1ee806d0b5a100c02a82ef0a3e148400581b5007a06cc08080f901f6021c2d38391062209441c4867f045613f428182d707e60fbc05d84d701e61024242836306fe133c106825b015a16a4148839b04fd021e19382f10a42002c0a38039063e0dfc06386b302aa0c7409840818392002c2d881d9002211343514071830201562c6859900aa162c110858280ab0154076859a80ab063c2c6403d8a8a00f429f800f0a72001c291403d8a360bbc0fb803d01160c3c1ed82bb099211541748522807b01541fa852907da01c42a5851b0a6614540fb81f903f60ac42918181000e14b429c80c9083e021c39a8147073214ec29b83dd052609fc01e84bc80ab148c040851b03ee05dc04582ef0a2a0aac0fc8317014a001c18e82dd079614e422a836500aa14da040c51b03ee05dc04582ef055607e43658523062e029400383cb0a720d94150853680e3) (ReplayFast.packedGroup 5 0x3b400c85fa80030e2400040198bf2169400c85e48017002c266401780161b5a009c00b016900460058148801f002c1ea400d801604e2004c00b01a9001600586ba800701440088005054a003c0018013010a058400b808b054a003c00483db0019005e1f283d1079e1c5a006c00b0d761af40e4800d0409004e00183a302c20bc402a81cd002616bc00ac5a100b6167a009c05500e2172c07f85e0800b003c0d78011039a0012006c5d90392001c07685e0800b000c0028009889601542d7816103021782002c00b0006112c32986510396087c02a80050b52169410d809707460d84117859e800b0154225800f000e1c040b085d88007003c0d740018016000400180110003002c00280010d6a1ae421f844c800b002c002805500021ad41d680090a6217b42f785e90d7210f400683d703c2140c28284d709ca11fc05f85cd0bca06bc0a383e8801b002c1ee86b68013002c35c800b000a00fc00086b5075a10ec00480ed0bbd002604d80c50bc216842ed8007052605ac2ec85d707ae120c15b40058016113435c400380020e9435a40018016004c00080170cfd00060058009002a195c0178013000204843aa40018016000c32c80290d52003434383b902da126424b845108ba1b74000800500e9005600580030cb200a4354800d0012007400f867f002a1a1c1dc817900f208a411982670daa1a9200ac00b001204fc00a8680803f002c0098017802e055c34340178016004c0018169002d004e00580030cb200a4354800d00120e6432d806704fa036433f80130cae010c0358681027e1a1c1dc816d06460e4a009c0e3005e045c0094003801600a4354800d001205140a186870d020ee400186250cb5000e0058009028a1a1c0a1868100521aa41dc8035001a000c32b8755022e19fc03f86da8007002c00481450d0e050c34080290d520ee4006848d02da000c0028499092a116403f80590cfe08dc08c86ac802f057405a4015801600340048145050a01a432c400d801604040068017002a196c004813f0d020b842478451005e0174020804d0cfe0d5407b819b035a1a4200bc00b001a002400b813f0d01005e0058009001a005432d81450cae1964170849108c2007a006c00b02020024343800d002e195c08a86ad028605c200bc009001a00d408083990286013a006c00b0d22002c004800d0cae01cc0058009002a196c343800d0cae0e641a286ad0126139c33f804d052d00360058687016a002408a81090d221ab433f834506b6056c080800901c60e6403d81370266005c0d0800c802f002c34f8017065a12fa00ac00b0012005432b802100461a1c05180b48047)) (q (ReplayFast.packedGroup 4 0x6c22683dd001e0012004c05505e2018c004801b002a0bbc00881af00de00e4201801f028e102400c84f500ae1bb42db84c70106025400680d7001603ea008c01500360154052801d001f0154178801b06520c9c07e801103a601b4007804b0e9e005c15e401f8006006c2f681af00de0d940a38018801f0154178800300360604008806d0096003c00385de80230734177809501a209b403e874308d2140c0b4849d03c206641c38010803b015406b809501a209b4234846b093a1c0c25581cd03c207d40cc838702d200460758010802b0f7400d4007800e168400d80150ec616c200ac009007d001e02a801b030214ac00a808b0142001c2f1401584020152003c0550302001c0c585ca800f01540c080070bb2100c00a81470a0e140c00c86ed09ae0d94127826c802b0bc402a8181000e176401c80830806051c00c836500ae16d409e81cd07ba07840b58387006602bc09280108013007c00d81ed03a607ac07e80550012022c1788014801300741ed8007030213a42ec85cb0106025423f800909d602f4044401f800617b402a801b03da07ac2d185cd0baa007c00c82530275007e02a82f508f2019415a401b80361834076805503ca17ba00dc5af00aa17bc2a1803d003500762cf82cb0b4100662d2858f003217940c085d68033) (q (ReplayFast.packedGroup 1 0x2005c00907ba07340b78083012a01f4255850303ea07840b4838700f6004a004c0530b46006c02a820b0012022a002c00900a6073402a80a50006) (ReplayFast.packedGroup 0 0x2a8003003600240e6820b01160bc400285ad000e032400585a7068e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12384 : (runProg 5 (evenMask 217) (s12384,get4 s12384 0) p12384).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h62 h64 h78 h80 h87 h90 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u79 := (R u112 (R u80 (R u78 Z807 78) 80) 112)
  have u76 := (R u112 (R u80 (R u78 Z816 78) 80) 112)
  have u72 := (R u112 (R u80 (R u78 Z818 78) 80) 112)
  have u96 := (R u112 (R u80 (R u78 Z819 78) 80) 112)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u112 (R u109 (R u78 Z2359 78) 109) 112)
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s12384 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u113 (R u65 Z1723 65) 113),(R u107 Z3042 107),(R (R (R Z4880 u8 8) u72 72) u124 124)⟩,⟨(R u78 Z291 78),Z2018,Z3496,Z7601⟩,⟨Z989,(R u45 Z2312 45),Z3875,Z989⟩,⟨(R Z1305 u90 90),(R u113 Z2718 113),(R Z4726 u124 124),(R Z1305 u90 90)⟩⟩,⟨⟨(R u1 Z38 1),(R u107 Z1827 107),(R u109 Z3150 109),(R (R Z5033 u76 76) u124 124)⟩,⟨(R (R Z509 u76 76) u90 90),(R u112 Z2086 112),Z3572,Z7774⟩,⟨Z1027,(R u49 Z2490 49),(R (R (R Z3982 u8 8) u72 72) u79 79),Z1027⟩,⟨Z1388,Z2819,(R (R (R Z4773 u8 8) u72 72) u79 79),Z1388⟩⟩,⟨⟨Z88,Z1873,(R Z3258 u111 111),(R (R Z5765 u96 96) u124 124)⟩,⟨(R u45 Z633 45),Z2201,Z3707,(R u45 Z633 45)⟩,⟨Z1124,(R u113 Z2550 113),(R (R Z4036 u8 8) u72 72),Z1124⟩,⟨Z1517,(R Z2861 u64 64),(R (R (R Z4805 u8 8) u22 22) u72 72),Z1517⟩⟩,⟨⟨(R Z190 u72 72),(R u109 Z1925 109),Z3378,Z7200⟩,⟨(R u49 (R u1 Z849 1) 49),(R u107 Z2229 107),Z3818,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1196 87),Z2628,(R Z4232 u79 79),(R u87 Z1196 87)⟩,⟨Z1584,(R u62 (R u26 Z2964 26) 62),(R (R (R Z4856 u8 8) u72 72) u124 124),Z1584⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1768,(R (R Z3074 u28 28) u64 64),(R (R (R Z4891 u8 8) u72 72) u124 124)⟩,⟨Z315,(R Z2046 u111 111),Z3505,Z7701⟩,⟨Z995,(R u109 Z2327 109),Z3879,Z995⟩,⟨(R u26 Z1315 26),(R u62 Z2748 62),(R (R (R Z4739 u8 8) u72 72) u76 76),(R u26 Z1315 26)⟩⟩,⟨⟨(R u1 Z45 1),Z1837,(R (R u62 Z3180 62) u64 64),(R Z5260 u79 79)⟩,⟨(R u43 Z531 43),(R u45 (R u43 Z2103 43) 45),Z3615,Z7783⟩,⟨Z1033,(R u113 Z2507 113),(R (R Z4003 u8 8) u72 72),Z1033⟩,⟨Z1395,(R u87 Z2828 87),(R (R (R Z4777 u8 8) u72 72) u79 79),Z1395⟩⟩,⟨⟨(R u65 Z115 65),Z1881,(R Z3263 u111 111),(R (R Z5783 u96 96) u124 124)⟩,⟨(R u109 (R u78 Z654 78) 109),(R Z2206 u110 110),Z3715,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1143,(R u113 Z2554 113),(R (R Z4046 u8 8) u72 72),Z1143⟩,⟨(R u62 Z1523 62),Z2886,(R (R (R Z4812 u8 8) u22 22) u72 72),(R u62 Z1523 62)⟩⟩,⟨⟨(R u1 Z200 1),Z1956,Z3433,Z7263⟩,⟨(R u113 (R u65 Z876 65) 113),(R u43 Z2246 43),Z3854,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1201,Z2648,(R Z4514 u96 96),Z1201⟩,⟨Z1611,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z4861 u8 8) u72 72) u96 96),Z1611⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1775,(R (R Z3078 u28 28) u64 64),(R (R Z4931 u76 76) u79 79)⟩,⟨(R (R Z348 u72 72) u79 79),Z2052,Z3524,(R Z7737 u28 28)⟩,⟨Z1002,(R u62 (R u45 Z2337 45) 62),Z3883,Z1002⟩,⟨(R u26 Z1325 26),(R Z2781 u126 126),(R (R (R Z4743 u8 8) u72 72) u76 76),(R u26 Z1325 26)⟩⟩,⟨⟨(R u65 Z65 65),Z1849,(R (R u62 Z3184 62) u64 64),(R Z5495 u22 22)⟩,⟨(R (R Z586 u16 16) u28 28),(R u109 (R u107 Z2129 107) 109),Z3633,Z7789⟩,⟨(R (R Z1065 u22 22) u23 23),(R u113 Z2512 113),(R (R (R Z4010 u8 8) u72 72) u96 96),(R (R Z1065 u22 22) u23 23)⟩,⟨(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124),Z2841,(R (R (R Z4783 u8 8) u72 72) u79 79),(R (R (R (R Z1462 u76 76) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1885,Z3322,(R Z6597 u64 64)⟩,⟨(R u80 (R u78 Z708 78) 80),(R u43 Z2214 43),Z3733,(R u80 (R u78 Z708 78) 80)⟩,⟨(R u87 Z1175 87),(R u49 Z2576 49),(R Z4078 u76 76),(R u87 Z1175 87)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R u113 Z2924 113),(R (R Z4845 u8 8) u72 72),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u65 Z232 65),Z1982,Z3439,Z7442⟩,⟨(R Z934 u90 90),(R u112 (R u107 Z2269 107) 112),Z3861,(R Z934 u90 90)⟩,⟨(R u87 Z1231 87),(R Z2676 u124 124),Z4550,(R u87 Z1231 87)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),(R u43 Z3005 43),(R (R (R Z4867 u8 8) u72 72) u96 96),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1782,(R u45 Z3121 45),(R Z5008 u76 76)⟩,⟨(R u26 Z473 26),Z2078,Z3547,(R Z7764 u28 28)⟩,⟨Z1019,(R u112 (R u80 Z2479 80) 112),(R (R (R Z3974 u8 8) u72 72) u76 76),Z1019⟩,⟨(R (R u26 Z1333 26) u28 28),Z2787,(R (R (R (R Z4748 u8 8) u72 72) u76 76) u124 124),(R (R u26 Z1333 26) u28 28)⟩⟩,⟨⟨(R u65 Z69 65),Z1858,(R Z3236 u64 64),(R Z5708 u96 96)⟩,⟨(R (R Z590 u16 16) u28 28),Z2155,Z3677,(R Z7793 u64 64)⟩,⟨Z1076,(R u113 Z2521 113),(R (R Z4019 u8 8) u72 72),Z1076⟩,⟨Z1513,Z2850,(R (R Z4792 u8 8) u72 72),Z1513⟩⟩,⟨⟨(R Z164 u8 8),(R u45 Z1892 45),Z3353,Z7005⟩,⟨(R Z747 u16 16),(R u43 Z2223 43),Z3773,(R Z747 u16 16)⟩,⟨(R u87 Z1182 87),(R u113 Z2604 113),(R Z4210 u79 79),(R u87 Z1182 87)⟩,⟨Z1576,(R u62 (R u26 Z2953 26) 62),(R (R Z4851 u8 8) u72 72),Z1576⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z1995 u110 110),Z3467,Z7459⟩,⟨(R u87 Z967 87),(R u45 Z2298 45),Z3866,(R u87 Z967 87)⟩,⟨Z1293,(R u49 Z2694 49),(R Z4639 u124 124),Z1293⟩,⟨(R u49 (R u1 Z1694 1) 49),(R u43 Z3016 43),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u49 (R u1 Z1694 1) 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),Z1731,(R u107 Z3044 107),(R (R Z4882 u8 8) u72 72)⟩,⟨(R u78 Z293 78),Z2025,Z3498,Z7603⟩,⟨Z990,(R u109 Z2322 109),Z3876,Z990⟩,⟨(R u26 Z1312 26),(R u113 Z2719 113),(R (R (R (R Z4734 u8 8) u72 72) u76 76) u79 79),(R u26 Z1312 26)⟩⟩,⟨⟨(R u1 Z41 1),(R u107 Z1828 107),(R u109 Z3151 109),(R (R Z5051 u76 76) u124 124)⟩,⟨Z512,(R u112 Z2089 112),Z3578,(R Z7775 u64 64)⟩,⟨Z1029,(R u49 Z2491 49),(R (R (R Z3983 u8 8) u72 72) u79 79),Z1029⟩,⟨Z1389,Z2821,(R (R (R (R Z4774 u8 8) u72 72) u79 79) u96 96),Z1389⟩⟩,⟨⟨(R u1 Z89 1),Z1875,(R Z3260 u111 111),(R Z5770 u96 96)⟩,⟨(R u45 Z634 45),(R Z2202 u110 110),Z3708,(R u45 Z634 45)⟩,⟨Z1127,(R u113 Z2551 113),(R (R (R Z4037 u8 8) u72 72) u124 124),Z1127⟩,⟨Z1518,Z2883,(R (R (R Z4807 u8 8) u22 22) u72 72),Z1518⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R u109 Z1931 109),Z3384,Z7239⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R u107 Z2241 107) u111 111),Z3825,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1197 87),Z2639,(R (R Z4242 u79 79) u124 124),(R u87 Z1197 87)⟩,⟨Z1588,(R u62 (R u26 Z2965 26) 62),(R (R Z4858 u8 8) u72 72),Z1588⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1771,(R (R Z3075 u28 28) u64 64),(R (R Z4893 u8 8) u72 72)⟩,⟨Z318,(R Z2047 u111 111),Z3517,Z7703⟩,⟨Z996,(R (R (R u109 Z2328 109) u110 110) u111 111),Z3880,Z996⟩,⟨(R u26 Z1316 26),(R u62 Z2751 62),(R (R (R Z4740 u8 8) u72 72) u76 76),(R u26 Z1316 26)⟩⟩,⟨⟨(R u65 Z62 65),Z1840,(R (R u62 Z3181 62) u64 64),(R Z5262 u79 79)⟩,⟨(R u107 Z554 107),(R u45 (R u43 Z2113 43) 45),Z3616,Z7784⟩,⟨Z1034,(R u113 Z2508 113),(R (R Z4006 u8 8) u72 72),Z1034⟩,⟨Z1412,(R u87 Z2831 87),(R (R (R Z4778 u8 8) u72 72) u79 79),Z1412⟩⟩,⟨⟨(R u65 Z116 65),Z1882,(R u112 Z3298 112),(R Z5857 u124 124)⟩,⟨(R u109 Z664 109),(R u43 Z2210 43),Z3716,(R u109 Z664 109)⟩,⟨Z1145,(R u113 Z2556 113),(R (R Z4047 u8 8) u72 72),Z1145⟩,⟨(R u62 (R u26 Z1526 26) 62),Z2888,(R (R Z4838 u8 8) u72 72),(R u62 (R u26 Z1526 26) 62)⟩⟩,⟨⟨(R u1 Z206 1),Z1964,Z3434,(R Z7401 u28 28)⟩,⟨Z883,(R u43 Z2250 43),Z3858,Z883⟩,⟨Z1219,Z2651,(R Z4541 u124 124),Z1219⟩,⟨(R u87 Z1613 87),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z4862 u8 8) u72 72) u96 96),(R u87 Z1613 87)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1778,Z3105,(R (R Z4933 u76 76) u79 79)⟩,⟨(R u65 Z440 65),Z2055,Z3525,(R (R Z7740 u28 28) u64 64)⟩,⟨Z1005,(R u45 (R u43 Z2393 43) 45),Z3885,Z1005⟩,⟨(R u26 Z1326 26),(R Z2782 u126 126),(R (R (R Z4744 u8 8) u72 72) u76 76),(R u26 Z1326 26)⟩⟩,⟨⟨(R u65 Z66 65),Z1850,(R Z3232 u64 64),(R Z5665 u96 96)⟩,⟨(R Z587 u16 16),(R u109 (R u107 Z2139 107) 109),Z3654,(R Z7790 u64 64)⟩,⟨(R u87 Z1070 87),(R u113 Z2515 113),(R (R (R Z4011 u8 8) u72 72) u96 96),(R u87 Z1070 87)⟩,⟨(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124),Z2843,(R (R (R Z4784 u8 8) u22 22) u72 72),(R (R (R (R Z1465 u76 76) u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z130 65),Z1887,Z3325,(R Z6599 u64 64)⟩,⟨(R u80 (R u78 Z709 78) 80),(R u43 Z2216 43),Z3756,(R u80 (R u78 Z709 78) 80)⟩,⟨(R u87 Z1177 87),(R u49 Z2579 49),(R (R Z4082 u76 76) u96 96),(R u87 Z1177 87)⟩,⟨Z1572,(R u113 Z2928 113),(R (R Z4848 u8 8) u72 72),Z1572⟩⟩,⟨⟨(R u65 Z239 65),(R Z1990 u110 110),Z3460,(R Z7448 u28 28)⟩,⟨(R Z958 u23 23),(R u107 Z2270 107),Z3862,(R Z958 u23 23)⟩,⟨Z1240,(R Z2679 u124 124),(R (R Z4578 u96 96) u124 124),Z1240⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R u43 Z3007 43),(R (R Z4868 u8 8) u72 72),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u43 Z1789 43),(R u109 Z3143 109),(R (R Z5009 u76 76) u124 124)⟩,⟨(R u26 Z475 26),(R u112 Z2080 112),Z3550,(R (R Z7765 u28 28) u64 64)⟩,⟨Z1021,(R u112 (R u80 Z2480 80) 112),(R (R (R Z3975 u8 8) u72 72) u76 76),Z1021⟩,⟨Z1360,Z2790,(R (R (R Z4750 u8 8) u72 72) u76 76),Z1360⟩⟩,⟨⟨(R u65 Z70 65),Z1861,Z3239,(R Z5713 u96 96)⟩,⟨(R (R Z591 u16 16) u28 28),Z2176,Z3680,(R Z7796 u64 64)⟩,⟨(R u87 Z1082 87),(R u49 Z2525 49),(R (R Z4023 u8 8) u72 72),(R u87 Z1082 87)⟩,⟨Z1514,Z2852,(R (R (R Z4801 u8 8) u22 22) u72 72),Z1514⟩⟩,⟨⟨Z177,(R u45 Z1898 45),Z3357,Z7141⟩,⟨(R Z749 u16 16),(R u43 Z2224 43),Z3793,(R Z749 u16 16)⟩,⟨(R u87 Z1185 87),(R u113 Z2605 113),(R Z4212 u79 79),(R u87 Z1185 87)⟩,⟨Z1578,(R u62 Z2958 62),(R (R Z4852 u8 8) u72 72),Z1578⟩⟩,⟨⟨(R u78 Z281 78),Z1996,Z3488,(R Z7502 u28 28)⟩,⟨Z970,(R u45 Z2300 45),Z3868,Z970⟩,⟨(R Z1301 u90 90),(R u113 Z2708 113),Z4648,(R Z1301 u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R u43 Z3018 43),(R (R Z4875 u8 8) u72 72),(R u49 (R u1 Z1697 1) 49)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z1742,(R u107 Z3045 107),(R (R Z4885 u8 8) u72 72)⟩,⟨(R Z296 u72 72),(R Z2043 u111 111),Z3500,(R Z7647 u28 28)⟩,⟨Z992,(R u109 Z2325 109),Z3877,Z992⟩,⟨(R u26 Z1313 26),(R u113 Z2720 113),(R (R (R Z4735 u8 8) u72 72) u76 76),(R u26 Z1313 26)⟩⟩,⟨⟨(R u1 Z42 1),(R u107 Z1830 107),(R Z3153 u126 126),(R (R Z5255 u79 79) u124 124)⟩,⟨(R u43 Z519 43),(R u112 Z2092 112),Z3613,Z7778⟩,⟨Z1030,(R u49 Z2505 49),(R (R (R Z3984 u8 8) u72 72) u79 79),Z1030⟩,⟨Z1393,(R u87 Z2822 87),(R (R (R Z4775 u8 8) u72 72) u79 79),Z1393⟩⟩,⟨⟨(R u1 Z91 1),Z1876,(R Z3261 u111 111),(R Z5775 u96 96)⟩,⟨(R u109 (R u78 Z651 78) 109),(R Z2203 u110 110),Z3710,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1133,(R u113 Z2552 113),(R (R (R Z4039 u8 8) u72 72) u124 124),Z1133⟩,⟨Z1519,Z2884,(R (R (R Z4809 u8 8) u22 22) u72 72),Z1519⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z1939,Z3388,Z7246⟩,⟨(R u113 (R u65 Z872 65) 113),Z2242,Z3829,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1199 87),Z2645,(R Z4250 u79 79),(R u87 Z1199 87)⟩,⟨Z1591,(R (R Z2993 u124 124) u126 126),(R (R (R Z4859 u8 8) u72 72) u96 96),Z1591⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1772,(R Z3076 u28 28),(R (R (R Z4902 u8 8) u72 72) u124 124)⟩,⟨(R (R Z323 u8 8) u23 23),Z2049,Z3519,(R Z7735 u28 28)⟩,⟨Z999,(R u45 Z2334 45),Z3881,Z999⟩,⟨(R u26 Z1317 26),Z2772,(R (R (R (R Z4741 u8 8) u72 72) u76 76) u96 96),(R u26 Z1317 26)⟩⟩,⟨⟨(R u65 Z63 65),Z1841,(R (R u62 Z3182 62) u64 64),(R (R Z5265 u79 79) u124 124)⟩,⟨(R u107 Z558 107),(R u45 (R u43 Z2114 43) 45),Z3619,Z7787⟩,⟨Z1035,(R u113 Z2509 113),(R (R Z4007 u8 8) u72 72),Z1035⟩,⟨(R (R (R Z1460 u76 76) u90 90) u96 96),(R u87 Z2833 87),(R (R (R Z4780 u8 8) u72 72) u79 79),(R (R (R Z1460 u76 76) u90 90) u96 96)⟩⟩,⟨⟨(R u65 Z117 65),Z1883,(R (R (R Z3312 u96 96) u124 124) u126 126),(R Z6563 u28 28)⟩,⟨(R u80 (R u78 Z699 78) 80),(R u43 Z2211 43),Z3722,(R u80 (R u78 Z699 78) 80)⟩,⟨Z1146,(R u113 Z2557 113),(R (R Z4048 u8 8) u72 72),Z1146⟩,⟨(R u62 (R u26 Z1532 26) 62),Z2889,(R (R (R Z4839 u8 8) u72 72) u96 96),(R u62 (R u26 Z1532 26) 62)⟩⟩,⟨⟨(R u65 Z225 65),Z1967,Z3436,(R Z7424 u28 28)⟩,⟨(R Z906 u22 22),(R u43 Z2251 43),Z3859,(R Z906 u22 22)⟩,⟨(R (R (R Z1224 u8 8) u22 22) u23 23),Z2673,(R Z4542 u124 124),(R (R (R Z1224 u8 8) u22 22) u23 23)⟩,⟨(R u87 Z1616 87),Z2999,(R (R (R Z4864 u8 8) u72 72) u96 96),(R u87 Z1616 87)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1780,(R u62 (R u45 Z3108 45) 62),(R (R Z4936 u76 76) u79 79)⟩,⟨Z459,Z2061,Z3545,(R Z7744 u28 28)⟩,⟨Z1008,(R u45 (R u43 Z2394 43) 45),(R (R Z3895 u8 8) u72 72),Z1008⟩,⟨(R u26 Z1327 26),(R Z2784 u126 126),(R (R (R Z4745 u8 8) u72 72) u76 76),(R u26 Z1327 26)⟩⟩,⟨⟨(R u65 Z67 65),Z1853,(R Z3234 u64 64),(R (R Z5669 u96 96) u124 124)⟩,⟨(R (R Z588 u16 16) u28 28),(R u109 (R u107 Z2140 107) 109),Z3656,Z7791⟩,⟨(R u87 Z1071 87),(R u113 Z2518 113),(R (R (R Z4012 u8 8) u72 72) u96 96),(R u87 Z1071 87)⟩,⟨Z1466,Z2846,(R (R Z4788 u8 8) u72 72),Z1466⟩⟩,⟨⟨Z141,Z1888,Z3339,Z6658⟩,⟨(R (R u78 Z722 78) u110 110),(R u43 Z2217 43),Z3763,(R (R u78 Z722 78) u110 110)⟩,⟨(R u87 Z1178 87),(R u49 Z2588 49),(R Z4092 u76 76),(R u87 Z1178 87)⟩,⟨Z1573,Z2942,(R (R (R Z4849 u8 8) u72 72) u96 96),Z1573⟩⟩,⟨⟨(R (R (R Z268 u8 8) u14 14) u22 22),(R Z1991 u110 110),Z3463,(R Z7449 u28 28)⟩,⟨(R Z959 u23 23),(R u112 (R u107 Z2273 107) 112),Z3863,(R Z959 u23 23)⟩,⟨Z1254,(R Z2680 u124 124),(R Z4586 u96 96),Z1254⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),(R u43 Z3009 43),(R (R Z4869 u8 8) u72 72),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u107 Z1815 107),(R u109 Z3145 109),(R Z5011 u76 76)⟩,⟨(R u78 Z492 78),Z2081,Z3564,(R (R Z7768 u28 28) u64 64)⟩,⟨Z1023,(R u112 (R u80 Z2481 80) 112),(R (R (R Z3976 u8 8) u72 72) u76 76),Z1023⟩,⟨Z1371,Z2793,(R (R (R (R Z4769 u8 8) u22 22) u72 72) u79 79),Z1371⟩⟩,⟨⟨(R u65 Z71 65),Z1864,Z3242,(R (R Z5714 u96 96) u124 124)⟩,⟨Z618,Z2178,Z3683,(R Z7832 u64 64)⟩,⟨(R u87 Z1083 87),(R u49 Z2526 49),(R (R Z4034 u8 8) u72 72),(R u87 Z1083 87)⟩,⟨Z1515,Z2856,(R (R (R Z4802 u8 8) u22 22) u72 72),Z1515⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R u109 Z1918 109),Z3373,Z7191⟩,⟨(R u49 (R u1 Z840 1) 49),(R u43 Z2225 43),Z3794,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u87 Z1186 87),(R u113 Z2616 113),(R (R Z4214 u79 79) u96 96),(R u87 Z1186 87)⟩,⟨Z1579,(R u62 (R u26 Z2959 26) 62),(R (R Z4853 u8 8) u72 72),Z1579⟩⟩,⟨⟨(R u78 Z282 78),Z2006,Z3489,(R Z7526 u28 28)⟩,⟨(R u87 Z979 87),(R u45 Z2301 45),Z3873,(R u87 Z979 87)⟩,⟨(R Z1302 u90 90),(R u113 Z2712 113),(R Z4681 u124 124),(R Z1302 u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R u107 Z3037 107),(R (R Z4876 u8 8) u72 72),(R u113 (R u65 Z1714 65) 113)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z1754,(R Z3073 u64 64),(R (R Z4890 u8 8) u72 72)⟩,⟨Z300,(R Z2044 u111 111),Z3501,Z7656⟩,⟨Z993,(R u109 Z2326 109),Z3878,Z993⟩,⟨(R u26 Z1314 26),Z2734,(R (R (R (R Z4736 u8 8) u22 22) u72 72) u76 76),(R u26 Z1314 26)⟩⟩,⟨⟨(R u1 Z43 1),Z1833,(R (R u62 Z3179 62) u64 64),(R Z5259 u79 79)⟩,⟨(R u43 Z522 43),(R Z2098 u72 72),Z3614,Z7782⟩,⟨Z1032,(R u113 Z2506 113),(R (R (R Z3992 u8 8) u22 22) u72 72),Z1032⟩,⟨Z1394,(R u87 Z2823 87),(R (R (R Z4776 u8 8) u72 72) u79 79),Z1394⟩⟩,⟨⟨(R u1 Z100 1),Z1879,(R Z3262 u111 111),(R (R Z5776 u96 96) u124 124)⟩,⟨(R u109 (R u78 Z653 78) 109),(R Z2204 u110 110),Z3713,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1142,(R u113 Z2553 113),(R (R (R Z4040 u8 8) u72 72) u124 124),Z1142⟩,⟨(R u26 Z1520 26),Z2885,(R (R (R (R Z4810 u8 8) u22 22) u72 72) u124 124),(R u26 Z1520 26)⟩⟩,⟨⟨(R u1 Z195 1),Z1943,Z3432,Z7261⟩,⟨(R u113 (R u65 Z875 65) 113),(R u43 Z2245 43),Z3830,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1200 87),Z2646,(R Z4252 u79 79),(R u87 Z1200 87)⟩,⟨(R u87 Z1609 87),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z4860 u8 8) u72 72) u96 96),(R u87 Z1609 87)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1774,(R (R Z3077 u28 28) u64 64),(R (R Z4926 u76 76) u79 79)⟩,⟨(R u87 Z345 87),Z2050,Z3521,(R Z7736 u28 28)⟩,⟨Z1001,(R u62 (R u45 Z2335 45) 62),Z3882,Z1001⟩,⟨(R u26 Z1324 26),Z2776,(R (R (R Z4742 u8 8) u72 72) u76 76),(R u26 Z1324 26)⟩⟩,⟨⟨(R u65 Z64 65),Z1847,(R u62 Z3183 62),(R (R Z5289 u79 79) u124 124)⟩,⟨(R (R Z559 u76 76) u79 79),(R u45 (R u43 Z2115 43) 45),Z3620,Z7788⟩,⟨Z1037,(R u113 Z2510 113),(R (R Z4008 u8 8) u72 72),Z1037⟩,⟨(R (R (R Z1461 u90 90) u96 96) u124 124),Z2840,(R (R (R (R Z4781 u8 8) u72 72) u79 79) u124 124),(R (R (R Z1461 u90 90) u96 96) u124 124)⟩⟩,⟨⟨(R u65 Z125 65),Z1884,Z3318,Z6586⟩,⟨(R u80 (R u78 Z700 78) 80),(R u43 Z2213 43),Z3724,(R u80 (R u78 Z700 78) 80)⟩,⟨Z1147,(R u113 Z2558 113),(R (R Z4054 u76 76) u79 79),Z1147⟩,⟨(R u78 Z1553 78),(R u113 Z2921 113),(R (R Z4840 u8 8) u72 72),(R u78 Z1553 78)⟩⟩,⟨⟨(R u65 Z227 65),Z1970,Z3437,Z7435⟩,⟨(R Z933 u90 90),(R u43 Z2252 43),Z3860,(R Z933 u90 90)⟩,⟨(R u87 Z1228 87),(R Z2675 u124 124),(R Z4543 u124 124),(R u87 Z1228 87)⟩,⟨(R (R Z1646 u16 16) u28 28),(R u43 Z3002 43),(R (R (R (R Z4865 u8 8) u72 72) u96 96) u124 124),(R (R Z1646 u16 16) u28 28)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1781,(R u62 (R u45 Z3115 45) 62),(R (R Z4999 u76 76) u124 124)⟩,⟨(R u26 Z462 26),(R Z2072 u8 8),Z3546,(R Z7755 u28 28)⟩,⟨Z1018,(R u45 (R u43 Z2395 43) 45),(R (R (R Z3973 u8 8) u72 72) u76 76),Z1018⟩,⟨(R (R u26 Z1330 26) u28 28),(R Z2786 u126 126),(R (R (R Z4747 u8 8) u72 72) u76 76),(R (R u26 Z1330 26) u28 28)⟩⟩,⟨⟨(R u65 Z68 65),Z1856,(R Z3235 u64 64),(R Z5671 u96 96)⟩,⟨(R Z589 u28 28),(R u109 (R u107 Z2141 107) 109),Z3671,Z7792⟩,⟨(R u87 Z1072 87),(R u113 Z2519 113),(R (R Z4015 u8 8) u72 72),(R u87 Z1072 87)⟩,⟨Z1477,Z2847,(R (R (R Z4789 u8 8) u72 72) u96 96),Z1477⟩⟩,⟨⟨Z161,Z1890,Z3351,Z6852⟩,⟨(R Z746 u16 16),(R u43 Z2222 43),Z3767,(R Z746 u16 16)⟩,⟨(R u87 Z1180 87),(R u113 Z2603 113),(R (R Z4110 u76 76) u124 124),(R u87 Z1180 87)⟩,⟨Z1575,Z2946,(R (R Z4850 u8 8) u72 72),Z1575⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R Z1993 u110 110),Z3465,Z7457⟩,⟨(R Z962 u23 23),(R u45 Z2297 45),Z3864,(R Z962 u23 23)⟩,⟨(R u26 Z1255 26),(R u49 Z2682 49),(R Z4637 u124 124),(R u26 Z1255 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R u43 Z3011 43),(R (R Z4872 u8 8) u72 72),(R u49 (R u1 Z1688 1) 49)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u107 Z1819 107),(R u109 Z3147 109),(R (R (R Z5018 u76 76) u96 96) u124 124)⟩,⟨(R u78 Z503 78),(R u112 Z2083 112),Z3566,Z7772⟩,⟨Z1025,(R u112 (R (R Z2482 u110 110) u111 111) 112),(R (R (R Z3981 u8 8) u72 72) u79 79),Z1025⟩,⟨(R Z1383 u28 28),(R Z2810 u23 23),(R (R (R Z4772 u8 8) u72 72) u79 79),(R Z1383 u28 28)⟩⟩,⟨⟨Z87,Z1870,Z3246,(R Z5754 u96 96)⟩,⟨(R u45 Z631 45),Z2179,Z3690,Z7838⟩,⟨Z1122,(R u49 Z2532 49),(R (R Z4035 u8 8) u72 72),Z1122⟩,⟨Z1516,Z2859,(R (R (R (R Z4803 u8 8) u22 22) u72 72) u96 96),Z1516⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R u109 Z1924 109),Z3375,Z7193⟩,⟨(R u49 (R u1 Z846 1) 49),(R u107 Z2228 107),Z3800,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1187 87),(R u113 Z2617 113),(R (R Z4216 u79 79) u96 96),(R u87 Z1187 87)⟩,⟨Z1582,(R u26 Z2962 26),(R (R Z4855 u8 8) u72 72),Z1582⟩⟩,⟨⟨(R u78 Z290 78),Z2017,Z3491,Z7535⟩,⟨Z986,(R u45 Z2311 45),Z3874,Z986⟩,⟨(R Z1304 u90 90),(R u113 Z2713 113),(R Z4683 u124 124),(R Z1304 u90 90)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R u107 Z3041 107),(R (R Z4879 u8 8) u72 72),(R u113 (R u65 Z1720 65) 113)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12384 ok12384)
