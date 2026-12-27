import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s22364 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7600959357463881646096) (lf 57349) (lf 57349)) (node (lf 57727112241189) (lf 7674611221371986198536) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302198343) (lf 855775197255942182) (lf 5302198343) (lf 5302198343)) (lf 1925227)) (node (node (lf 110512261243017) (lf 112160789856286) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304812884139) (lf 846767993437601804) (lf 130304812884139) (lf 130304812884139)) (node (lf 100949364644900102929465414) (lf 1062977062656868400) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1040503)) (node (node (lf 3288473613) (lf 139650862661696) (lf 3288473613) (lf 3288473613)) (node (lf 4094058533) (lf 78073915899918) (lf 4094058533) (lf 4094058533)) (node (lf 1777863) (lf 1044949471350030416) (lf 1777863) (lf 1777863)) (lf 3375385)) (node (node (lf 253979) (lf 950363986388828202) (lf 253979) (lf 253979)) (node (lf 11585104751532353863706) (lf 6789167521225479897124) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 1843297) (lf 3440993))) (node (node (node (lf 2483134469) (lf 86871619387416) (lf 2483134469) (lf 2483134469)) (node (lf 57728185999369) (lf 9002839845076273135624) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259970569) (lf 7010564482205951082538) (lf 57729259970569) (lf 57729259970569)) (lf 13429720636300764741676)) (node (node (lf 909820593553129611) (lf 112161460944936) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 61027123601455) (lf 107756703318028) (lf 61027123601455) (lf 61027123601455)) (node (lf 44535523155985) (lf 8560226096787239862322) (lf 44535523155985) (lf 44535523155985)) (lf 13872528069060857626680)) (node (node (lf 12013723795) (lf 123158993305676) (lf 12013723795) (lf 12013723795)) (node (lf 11363716797751540088852) (lf 6789140490831622602772) (lf 11363716797751540088852) (lf 11363716797751540088852)) (lf 794713) (lf 3195179)) (node (node (lf 86441664369572064459407374) (lf 130856849883184) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228243487) (lf 1098968476816900132) (lf 4228243487) (lf 4228243487)) (lf 1990891) (lf 3342701))) (node (node (node (lf 4764852231) (lf 112160387203096) (lf 4764852231) (lf 4764852231)) (node (lf 3154485291) (lf 1062924287440945160) (lf 3154485291) (lf 3154485291)) (node (lf 7969930299079227113608) (lf 882798994043469866) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13503584176538181550126)) (node (node (lf 113809185431691) (lf 105564793733166) (lf 113809185431691) (lf 113809185431691)) (node (lf 105015105872015) (lf 1044936275599491084) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724066449) (lf 882806690624864312) (lf 114912724066449) (lf 114912724066449)) (lf 1148555360443678942)) (node (node (lf 1237015) (lf 950373879711924232) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 828743699055116308) (lf 100617327796375) (lf 100617327796375)) (lf 1827037) (lf 3506487)) (node (node (lf 6510092305) (lf 134154579607668) (lf 6510092305) (lf 6510092305)) (node (lf 1144019871287591070) (lf 846766898489557028) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 15638241445) (lf 3359103))) (node (node (node (lf 79791760605869320014209030) (lf 9371729702649489375262) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 747687700647411724) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162573) (lf 1062950674377408560) (lf 59928820162573) (lf 59928820162573)) (lf 16846332147)) (node (node (lf 7600842263877932630150) (lf 123157516910646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11215908654132681343016) (lf 1071986461069115404) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 102762089264516544363790356) (lf 8781695117560772362300) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3350935)) (node (node (lf 1677893641) (lf 1098959680724262932) (lf 1677893641) (lf 1677893641)) (node (lf 4362543129) (lf 882786899415564308) (lf 4362543129) (lf 4362543129)) (lf 6510321741) (lf 3457359)) (node (node (lf 10847144912192706764806) (lf 7674512142180183867400) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 11953940561512800755716) (lf 828753594659766310) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16577847527) (lf 86871082516496)))) (node (node (node (node (lf 1106053) (lf 112159850332176) (lf 1106053) (lf 1106053)) (node (lf 31338833174537) (lf 846751500763267080) (lf 31338833174537) (lf 31338833174537)) (node (lf 13893181639) (lf 1044926381605847078) (lf 13893181639) (lf 13893181639)) (lf 8255266859)) (node (node (lf 7379454317793297612932) (lf 123155906297886) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 129753983303844) (lf 801734195516096524) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912858300559) (lf 129750962896944) (lf 114912858300559) (lf 114912858300559)) (lf 17114783987)) (node (node (lf 44533509398537) (lf 8265069196502723313736) (lf 44533509398537) (lf 44533509398537)) (node (lf 7852154917) (lf 7674692289463813898254) (lf 7852154917) (lf 7852154917)) (node (lf 2023635) (lf 1062977063999078504) (lf 2023635) (lf 2023635)) (lf 3277089)) (node (node (lf 10671579283) (lf 1062965521945559082) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 8707628904894762926116) (lf 12953559213) (lf 12953559213)) (lf 1013431976714764496) (lf 3195235))) (node (node (node (lf 10000343173) (lf 7527091320773662916632) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 8781496930589865377800) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135754527527676485861384) (lf 801734200750653482) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 130307900154029)) (node (node (lf 9887797121270329483274) (lf 1376296) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 61026049810471) (lf 130849266073612) (lf 61026049810471) (lf 61026049810471)) (node (lf 53331750395977) (lf 9003074055346641010738) (lf 53331750395977) (lf 53331750395977)) (lf 1040507)) (node (node (lf 46730922074131) (lf 123159127523406) (lf 46730922074131) (lf 46730922074131)) (node (lf 93696104730989123407855638) (lf 9002749779680795328532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 14564368585) (lf 3178801)) (node (node (lf 999903581552459918) (lf 1098976173398679602) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115691372703) (lf 8560090981101837107236) (lf 106115691372703) (lf 106115691372703)) (lf 7852597349) (lf 3482023))) (node (node (node (lf 11208302727) (lf 116558433779736) (lf 11208302727) (lf 11208302727)) (node (lf 95669055742090) (lf 846754799297871884) (lf 95669055742090) (lf 95669055742090)) (node (lf 8560262142083443753096) (lf 9003074050948594499626) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 131407143362735)) (node (node (lf 96217938927759) (lf 116559910174766) (lf 96217938927759) (lf 96217938927759)) (node (lf 855780147877691534) (lf 882808885621522444) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 941365585509941392) (lf 1044936277210497080) (lf 941365585509941392) (lf 941365585509941392)) (lf 9408965512754617893054)) (node (node (lf 3691241495) (lf 122606552645644) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 6789203541226405904404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810587) (lf 3350935)) (node (node (lf 3020201989) (lf 765686706262343688) (lf 3020201989) (lf 3020201989)) (node (lf 4362592305) (lf 936838891037130788) (lf 4362592305) (lf 4362592305)) (lf 16443547845) (lf 3473791))) (node (node (node (lf 110510650499207) (lf 100066161770526) (lf 110510650499207) (lf 110510650499207)) (node (lf 33538393350181) (lf 828752495148040204) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323595) (lf 936852081955274800) (lf 130306155323595) (lf 130306155323595)) (lf 16846315699)) (node (node (lf 1187857) (lf 139650191573046) (lf 1187857) (lf 1187857)) (node (lf 11215908654132547092496) (lf 134149009473548) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 134704738771093) (lf 1062952874743267388) (lf 134704738771093) (lf 134704738771093)) (lf 3227913)) (node (node (lf 84628054252196339615170568) (lf 122606552743972) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 106115288604825) (lf 1062930884510711828) (lf 106115288604825) (lf 106115288604825)) (lf 1843421) (lf 3473749)) (node (node (lf 100616656707719) (lf 738665108900970504) (lf 100616656707719) (lf 100616656707719)) (node (lf 112713432342661) (lf 91268055433254) (lf 112713432342661) (lf 112713432342661)) (lf 15503777959) (lf 7600833256674315042832)))) (node (node (node (node (lf 1204359) (lf 116557896908816) (lf 1204359) (lf 1204359)) (node (lf 26940786647049) (lf 74775381016584) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893165191) (lf 828755793683021866) (lf 13893165191) (lf 13893165191)) (lf 15906726059)) (node (node (lf 1006739467) (lf 139648580960286) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 882798990016725004) (lf 26941189349415) (lf 26941189349415)) (node (lf 8781650092566125297862) (lf 9002839868166017318962) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943)) (node (node (lf 114358941237384) (lf 123158724870216) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825508373) (lf 846754803861651470) (lf 3825508373) (lf 3825508373)) (node (lf 2023623) (lf 1099009159552991342) (lf 2023623) (lf 2023623)) (lf 3309861)) (node (node (lf 12617728148) (lf 93467079073834) (lf 12617728148) (lf 12617728148)) (node (lf 4362592303) (lf 828752495148138532) (lf 4362592303) (lf 4362592303)) (lf 876645) (lf 3178857))) (node (node (node (lf 13221666949) (lf 8265006119719660945432) (lf 13221666949) (lf 13221666949)) (node (lf 128105521160357) (lf 855758704581525512) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107132035269) (lf 828755798514925610) (lf 128107132035269) (lf 128107132035269)) (lf 1067481769849749676)) (node (node (lf 25840603750411) (lf 7527172396562072010796) (lf 25840603750411) (lf 25840603750411)) (node (lf 61026049777679) (lf 855781789896425484) (lf 61026049777679) (lf 61026049777679)) (node (lf 12396644407632502259728) (lf 7231970454783723536440) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2089087)) (node (node (lf 5704425477) (lf 1736788) (lf 5704425477) (lf 5704425477)) (node (lf 135802102669491) (lf 747678910594203668) (lf 135802102669491) (lf 135802102669491)) (lf 14564270233) (lf 3326257)) (node (node (lf 4362330137) (lf 116010825809976) (lf 4362330137) (lf 4362330137)) (node (lf 140200686117023) (lf 7674674287159932289060) (lf 140200686117023) (lf 140200686117023)) (lf 7315693637) (lf 3408249))) (node (node (node (lf 11208417415) (lf 1245208) (lf 11208417415) (lf 11208417415)) (node (lf 128654538793098) (lf 765693303332175884) (lf 128654538793098) (lf 128654538793098)) (node (lf 13893214411) (lf 882803388063301680) (lf 13893214411) (lf 13893214411)) (lf 1076488969238724782)) (node (node (lf 113810124955787) (lf 139649654702126) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071961176664227982) (lf 103362683437068) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 1098979472739041336) (lf 1728595) (lf 1728595)) (lf 8657838145)) (node (node (lf 12282175639) (lf 129756532932620) (lf 12282175639) (lf 12282175639)) (node (lf 1515577) (lf 801722106122747924) (lf 1515577) (lf 1515577)) (lf 1728715) (lf 3293509)) (node (node (lf 94569275629700) (lf 882780298318807048) (lf 94569275629700) (lf 94569275629700)) (node (lf 8657575985) (lf 9003074047650059616292) (lf 8657575985) (lf 8657575985)) (lf 7986815079) (lf 7379382255796850196496))) (node (node (node (lf 92918464454789) (lf 8265006123018195828766) (lf 92918464454789) (lf 92918464454789)) (node (lf 59927477755949) (lf 936838887815544844) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960629957) (lf 1098981670956531760) (lf 130306960629957) (lf 130306960629957)) (lf 7852564565)) (node (node (lf 44531361898509) (lf 8265060184905422045248) (lf 44531361898509) (lf 44531361898509)) (node (lf 16241836211) (lf 8707601871202370748430) (lf 16241836211) (lf 16241836211)) (node (lf 8117540287063797563540) (lf 882809989159747646) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3178765)) (node (node (lf 119307280490633) (lf 122606553399332) (lf 119307280490633) (lf 119307280490633)) (node (lf 105565532782744) (lf 6789149506826970382372) (lf 105565532782744) (lf 105565532782744)) (lf 794719) (lf 3424599)) (node (node (lf 1035927981531660455) (lf 738665114269679624) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 117111747289221) (lf 6936804525309719674918) (lf 117111747289221) (lf 117111747289221)) (lf 128108608430249) (lf 100065222246416)))) (node (node (node (node (lf 872488965) (lf 1179664) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 801715509052981256) (lf 57727112224777) (lf 57727112224777)) (node (lf 40136939708425) (lf 1062942977795948586) (lf 40136939708425) (lf 40136939708425)) (lf 16846250155)) (node (node (lf 11476787339) (lf 105564391079976) (lf 11476787339) (lf 11476787339)) (node (lf 34637904994343) (lf 97859890708492) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092016033906830) (lf 9002866889763781591090) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 8658001977)) (node (node (lf 82814444134824463330082835) (lf 139651399532616) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7852236837) (lf 1098956382994857998) (lf 7852236837) (lf 7852236837)) (lf 1777753) (lf 3227943)) (node (node (lf 120958896783508) (lf 122608163455024) (lf 120958896783508) (lf 120958896783508)) (node (lf 69823350956063) (lf 936838887815643172) (lf 69823350956063) (lf 69823350956063)) (lf 1925349) (lf 3342697))) (node (node (node (lf 1006706695) (lf 8265042148516679974936) (lf 1006706695) (lf 1006706695)) (node (lf 1044936279962468516) (lf 8707800026287440527368) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 128107668971721) (lf 846770197024440362) (lf 128107668971721) (lf 128107668971721)) (lf 69826438094895)) (node (node (lf 81605370723237347941498886) (lf 116559775957036) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131403384971431) (lf 1098976173398310924) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858316945) (lf 9002857885863061717048) (lf 114912858316945) (lf 114912858316945)) (lf 115457138711704186097745982)) (node (node (lf 14295441557) (lf 139653010145376) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 8707628896098669903892) (lf 101717107859607) (lf 101717107859607)) (lf 761883) (lf 3522869)) (node (node (lf 6510092319) (lf 1071979319612260414) (lf 6510092319) (lf 6510092319)) (node (lf 140200551768223) (lf 828752499980042276) (lf 140200551768223) (lf 140200551768223)) (lf 6778560549) (lf 3539321))) (node (node (node (lf 40133852274697) (lf 92369580261406) (lf 40133852274697) (lf 40133852274697)) (node (lf 26941055131661) (lf 1044916484389896204) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 97865125216304) (lf 1679437) (lf 1679437)) (lf 1990771)) (node (node (lf 113811198697607) (lf 109963377180726) (lf 113811198697607) (lf 113811198697607)) (node (lf 35737416622097) (lf 1062963868517138444) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728659) (lf 882808889648119868) (lf 1728659) (lf 1728659)) (lf 3227907)) (node (node (lf 12282224791) (lf 122605076348942) (lf 12282224791) (lf 12282224791)) (node (lf 35737953558553) (lf 9002857866071852417044) (lf 35737953558553) (lf 35737953558553)) (lf 1663131) (lf 3408201)) (node (node (lf 125355869642884) (lf 639585917098639368) (lf 125355869642884) (lf 125355869642884)) (node (lf 12953567416) (lf 765703199339659302) (lf 12953567416) (lf 12953567416)) (lf 16040927463) (lf 7084261372214724771856))) (node (node (node (lf 110512261111941) (lf 8265042151815214858270) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926403915789) (lf 1098968476816801804) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464516) (lf 1062957271447273520) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16443654356)) (node (node (lf 44533509398543) (lf 116561118134336) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094107699) (lf 6936741461720796839950) (lf 4094107699) (lf 4094107699)) (node (lf 778329) (lf 1044942874280263748) (lf 778329) (lf 778329)) (lf 3326221)) (node (node (lf 972861642219094152) (lf 122606687617062) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4228210715) (lf 9002758795676143108132) (lf 4228210715) (lf 4228210715)) (lf 1843423) (lf 3391835)) (node (node (lf 1384489) (lf 8560036922513145774088) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 8560136018197622521894) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1049465172316979368) (lf 8265006115321614434320))))) (node (node (node (node (node (lf 90117) (lf 109960827043856) (lf 90117) (lf 90117)) (node (lf 31339370061863) (lf 8707628889501600137224) (lf 31339370061863) (lf 31339370061863)) (node (lf 6912811079) (lf 882796795020214310) (lf 6912811079) (lf 6912811079)) (lf 7449976939)) (node (node (lf 6198790635083801870468) (lf 112160789856286) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 130304812884133) (lf 1062940778772611084) (lf 130304812884133) (lf 130304812884133)) (node (lf 100948774286038799349235726) (lf 127551939608624) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 974903)) (node (node (lf 5435957261) (lf 139650862661696) (lf 5435957261) (lf 5435957261)) (node (lf 4094058517) (lf 801718807587864590) (lf 4094058517) (lf 4094058517)) (node (lf 2023641) (lf 1062963869859545168) (lf 2023641) (lf 2023641)) (lf 3490073)) (node (node (lf 1302683) (lf 950367284923760682) (lf 1302683) (lf 1302683)) (node (lf 1548349) (lf 6936741473815424745508) (lf 1548349) (lf 1548349)) (lf 8657838161) (lf 3490145))) (node (node (node (lf 4630618117) (lf 86871619387416) (lf 4630618117) (lf 4630618117)) (node (lf 101716168335525) (lf 828737106817253384) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729796874249) (lf 7674647268860702900266) (lf 57729796874249) (lf 57729796874249)) (lf 1639370194860736556)) (node (node (lf 9887652990688889487364) (lf 116559507521576) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 61026184060943) (lf 114354578391052) (lf 61026184060943) (lf 61026184060943)) (node (lf 53331750412361) (lf 936846587618525234) (lf 53331750412361) (lf 53331750412361)) (lf 13872483031964266987576)) (node (node (lf 12013756563) (lf 1671244) (lf 12013756563) (lf 12013756563)) (node (lf 11363716799950965997588) (lf 6936714443421567451156) (lf 11363716799950965997588) (lf 11363716799950965997588)) (lf 729161) (lf 3244331)) (node (node (lf 105014032031887) (lf 14161018928) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341871) (lf 90168543805476) (lf 8523341871) (lf 8523341871)) (lf 133056612319460) (lf 3162479))) (node (node (node (lf 2617434119) (lf 113259898847256) (lf 2617434119) (lf 2617434119)) (node (lf 25841543503883) (lf 1098953084459974664) (lf 25841543503883) (lf 25841543503883)) (node (lf 8560226109437932765320) (lf 936842189572014122) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203773485231)) (node (node (lf 87420906365063) (lf 105564793733166) (lf 87420906365063) (lf 87420906365063)) (node (lf 131404458746023) (lf 1062950674377408524) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085556881) (lf 8560226100085774745656) (lf 123709085556881) (lf 123709085556881)) (lf 1148555360443547838)) (node (node (lf 2080579607) (lf 1004417075240370184) (lf 2080579607) (lf 2080579607)) (node (lf 105015642742935) (lf 1062930883168043028) (lf 105015642742935) (lf 105015642742935)) (lf 1810643) (lf 3522871)) (node (node (lf 1297071879068254224) (lf 134155384914036) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 1144019320927797406) (lf 8707718976887310499876) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 16443613413) (lf 3383707))) (node (node (node (lf 79791760605869320014209028) (lf 7084369466302363254814) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 33538124898317) (lf 765702099425329164) (lf 33538124898317) (lf 33538124898317)) (node (lf 59928551661581) (lf 1098979471933243440) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 7600842271574581174410) (lf 123157516910646) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 11215841098488869093392) (lf 1099008059235991564) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 9003056046445689634876) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3547567)) (node (node (lf 3825410069) (lf 122605479657492) (lf 3825410069) (lf 3825410069)) (node (lf 106115288719529) (lf 936830094944108564) (lf 106115288719529) (lf 106115288719529)) (lf 6241820749) (lf 3293521)) (node (node (lf 100617059377319) (lf 8707529810309797806088) (lf 100617059377319) (lf 100617059377319)) (node (lf 11953940565910847266820) (lf 846767993437683750) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16040911047) (lf 86871082516496)))) (node (node (node (node (lf 1138821) (lf 112159850332176) (lf 1138821) (lf 1138821)) (node (lf 57728185999399) (lf 936823494652854280) (lf 57728185999399) (lf 57728185999399)) (node (lf 15503794375) (lf 1062940780115361830) (lf 15503794375) (lf 15503794375)) (lf 16040960235)) (node (node (lf 7379454317793767399558) (lf 123155906297886) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 129754989961386) (lf 828755793682972684) (lf 129754989961386) (lf 129754989961386)) (node (lf 131405666967751) (lf 130850474541104) (lf 131405666967751) (lf 131405666967751)) (lf 16577880247)) (node (node (lf 5436219409) (lf 113263120072776) (lf 5436219409) (lf 5436219409)) (node (lf 7852154901) (lf 8560136005003482988558) (lf 7852154901) (lf 7852154901)) (node (lf 1728663) (lf 1099005861018108008) (lf 1728663) (lf 1728663)) (lf 3178789)) (node (node (lf 10671579275) (lf 1071972721200316458) (lf 10671579275) (lf 10671579275)) (node (lf 12886450348) (lf 9002776810074652622884) (lf 12886450348) (lf 12886450348)) (lf 123709958095064) (lf 3228003))) (node (node (node (lf 11074084997) (lf 100065759117336) (lf 11074084997) (lf 11074084997)) (node (lf 128105521160359) (lf 9002857859474782650376) (lf 128105521160359) (lf 128105521160359)) (node (lf 128106595147973) (lf 7674674290458467172394) (lf 128106595147973) (lf 128106595147973)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 139649252048936) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 61027123585067) (lf 134148203610124) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388905489) (lf 1062947377185128498) (lf 44535388905489) (lf 44535388905489)) (lf 17114816755)) (node (node (lf 5704425491) (lf 1687630) (lf 5704425491) (lf 5704425491)) (node (lf 105015777091763) (lf 738671711339446292) (lf 105015777091763) (lf 105015777091763)) (lf 14564368537) (lf 3211569)) (node (node (lf 999903581552427150) (lf 116010423156786) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200686117047) (lf 8707664933691781955620) (lf 140200686117047) (lf 140200686117047)) (lf 7047258181) (lf 3391859))) (node (node (node (lf 13355786375) (lf 116558433779736) (lf 13355786375) (lf 13355786375)) (node (lf 128654538801323) (lf 936826793187459084) (lf 128654538801323) (lf 128654538801323)) (node (lf 5302231115) (lf 1062942979138617386) (lf 5302231115) (lf 5302231115)) (lf 140203773255855)) (node (node (lf 113810124972175) (lf 123156980039726) (lf 113810124972175) (lf 113810124972175)) (node (lf 1071961176664260774) (lf 936852081955274764) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1008921229322190992) (lf 9003074058645175894072) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 8658083937)) (node (node (lf 10268893331) (lf 116009885581324) (lf 10268893331) (lf 10268893331)) (node (lf 9076626847213796245654) (lf 6936777493816350752788) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827019) (lf 3547567)) (node (node (lf 10773348923201055662084) (lf 74770012012552) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 4362543153) (lf 8707908128071660404772) (lf 4362543153) (lf 4362543153)) (lf 16443547813) (lf 3539327))) (node (node (node (lf 92919001325703) (lf 100066161770526) (lf 92919001325703) (lf 92919001325703)) (node (lf 26941055082509) (lf 846766893925957644) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871749) (lf 1044938474622779440) (lf 130305886871749) (lf 130305886871749)) (lf 9224480056519836713138)) (node (node (lf 9346855575561) (lf 7822320312737077985344) (lf 9346855575561) (lf 9346855575561)) (node (lf 450611) (lf 666610818766503950) (lf 450611) (lf 450611)) (node (lf 134705007206549) (lf 9003083068043453907004) (lf 134705007206549) (lf 134705007206549)) (lf 3260681)) (node (node (lf 101715094462613) (lf 1062965521542905892) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565532897448) (lf 1098959681529741332) (lf 105565532897448) (lf 105565532897448)) (lf 14832804045) (lf 3490133)) (node (node (lf 127005875314855) (lf 7231862342004387381256) (lf 127005875314855) (lf 127005875314855)) (node (lf 125908377215173) (lf 8560090982201348735014) (lf 125908377215173) (lf 125908377215173)) (lf 9076870068535266164902) (lf 95667175669776)))) (node (node (node (node (lf 1204363) (lf 116557896908816) (lf 1204363) (lf 1204363)) (node (lf 57727649128485) (lf 7674647250169005228040) (lf 57727649128485) (lf 57727649128485)) (node (lf 1035941177416278150) (lf 846770192460939306) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16846282987)) (node (node (lf 2885787659) (lf 94569274638376) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 1062942977795899404) (lf 34637904994347) (lf 34637904994347)) (node (lf 8191291231262545068174) (lf 828760196561436722) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8658018409)) (node (node (lf 13959831694) (lf 123158724870216) (lf 13959831694) (lf 13959831694)) (node (lf 7852204069) (lf 882783600880680974) (lf 7852204069) (lf 7852204069)) (lf 1630359) (lf 3326245)) (node (node (lf 14765211796) (lf 122606956052522) (lf 14765211796) (lf 14765211796)) (node (lf 4362592287) (lf 846766893926055972) (lf 4362592287) (lf 4362592287)) (lf 876647) (lf 3211625))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (node (lf 128104447385737) (lf 7674728314962298044424) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912455598217) (lf 7010609518202224869418) (lf 114912455598217) (lf 114912455598217)) (lf 130307833036972)) (node (node (lf 43432789794827) (lf 7822320301741961707564) (lf 43432789794827) (lf 43432789794827)) (node (lf 61027123585039) (lf 936846584397053964) (lf 61027123585039) (lf 61027123585039)) (node (lf 12396644407632368042000) (lf 7674692312553558081592) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 69826975227967)) (node (node (lf 10268876947) (lf 139652204838996) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 765693303735009300) (lf 105015777091751) (lf 105015777091751)) (lf 1008925627771322520) (lf 3375413)) (node (node (lf 6509813785) (lf 122607895576632) (lf 6509813785) (lf 6509813785)) (node (lf 105015642808479) (lf 8560118002699601379364) (lf 105015642808479) (lf 105015642808479)) (lf 7315693605) (lf 3424633))) (node (node (node (lf 13356032135) (lf 139648178307096) (lf 13356032135) (lf 13356032135)) (node (lf 1417261) (lf 81367081844748) (lf 1417261) (lf 1417261)) (node (lf 13758980235) (lf 936846584397054000) (lf 13758980235) (lf 13758980235)) (lf 1144045712696787118)) (node (node (lf 113811198697611) (lf 105565330604086) (lf 113811198697611) (lf 113811198697611)) (node (lf 35737416622125) (lf 1062953972912341004) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 8781505966376422457404) (lf 696403) (lf 696403)) (lf 3162371)) (node (node (lf 10671546515) (lf 129757338238988) (lf 10671546515) (lf 10671546515)) (node (lf 4362543159) (lf 8707691946493453205524) (lf 4362543159) (lf 4362543159)) (lf 2056403) (lf 3342661)) (node (node (lf 125355869667493) (lf 936823494652559368) (lf 125355869667493) (lf 125355869667493)) (node (lf 106115691421881) (lf 1062939680603734052) (lf 106115691421881) (lf 106115691421881)) (lf 7047274567) (lf 8264825971336519286800))) (node (node (node (lf 110510650499205) (lf 105563719991326) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926672416781) (lf 1044925280483049484) (lf 59926672416781) (lf 59926672416781)) (node (lf 990906280989769924) (lf 103362683437104) (lf 990906280989769924) (lf 990906280989769924)) (lf 958549)) (node (node (lf 1140973577) (lf 112163071557696) (lf 1140973577) (lf 1140973577)) (node (lf 133053122240658) (lf 738668412804562958) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834406036) (lf 1062953974254895166) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3195149)) (node (node (lf 119309428007061) (lf 950352991003951142) (lf 119309428007061) (lf 119309428007061)) (node (lf 4228358187) (lf 6936723459416915230756) (lf 4228358187) (lf 4228358187)) (lf 778319) (lf 3473751)) (node (node (lf 1035923583082487942) (lf 747672308155727880) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 125908377182341) (lf 8560118003799113007142) (lf 125908377182341) (lf 125908377182341)) (lf 128108474212521) (lf 100065222246416)))) (node (node (node (node (lf 2483101701) (lf 139647641436176) (lf 2483101701) (lf 2483101701)) (node (lf 31339370061833) (lf 6936804508817045258248) (lf 31339370061833) (lf 31339370061833)) (node (lf 57729259986953) (lf 1098971775351783466) (lf 57729259986953) (lf 57729259986953)) (lf 15772246187)) (node (node (lf 13624270987) (lf 9371810772940340330536) (lf 13624270987) (lf 13624270987)) (node (lf 26941189316623) (lf 101158828245004) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 855781794325708850) (lf 1712209) (lf 1712209)) (lf 7852597305)) (node (node (lf 10134659219) (lf 113263388508236) (lf 10134659219) (lf 10134659219)) (node (lf 7852236821) (lf 6125057704176870785044) (lf 7852236821) (lf 7852236821)) (lf 6510288981) (lf 3309863)) (node (node (lf 14765490324) (lf 122608297689136) (lf 14765490324) (lf 14765490324)) (node (lf 4228309039) (lf 1044925280483147812) (lf 4228309039) (lf 4228309039)) (lf 1990885) (lf 3178861))) (node (node (node (lf 2617319431) (lf 109961363914776) (lf 2617319431) (lf 2617319431)) (node (lf 1044928033423917192) (lf 8781587002582412951560) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 119311039013001) (lf 8707718980185845383210) (lf 119311039013001) (lf 119311039013001)) (lf 13503584176538450182190)) (node (node (lf 81605370723245044590043146) (lf 123156845821996) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105015105904783) (lf 97865125216268) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858284177) (lf 846777893605834808) (lf 114912858284177) (lf 114912858284177)) (lf 115457101795695841518534718)) (node (node (lf 117108257235077) (lf 2080894) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669479) (lf 9002776801278559600660) (lf 135802102669479) (lf 135802102669479)) (lf 1007699) (lf 3359031)) (node (node (lf 4362280977) (lf 122608700883012) (lf 4362280977) (lf 4362280977)) (node (lf 864796144030826654) (lf 8560136017098110894116) (lf 864796144030826654) (lf 864796144030826654)) (lf 15906709733) (lf 3187075))) (node (node (node (lf 40134926082057) (lf 9371702681051725103134) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926672416811) (lf 1062930883167813644) (lf 59926672416811) (lf 59926672416811)) (node (lf 42336231399437) (lf 846777889042399280) (lf 42336231399437) (lf 42336231399437)) (lf 7852679219)) (node (node (lf 113811198828687) (lf 109963377180726) (lf 113811198828687) (lf 113811198828687)) (node (lf 35737416605713) (lf 114357799878668) (lf 35737416605713) (lf 35737416605713)) (node (lf 1744981) (lf 8560226102284798001212) (lf 1744981) (lf 1744981)) (lf 3252619)) (node (node (lf 12282159239) (lf 1004407180038225934) (lf 12282159239) (lf 12282159239)) (node (lf 3825655833) (lf 846758102396534804) (lf 3825655833) (lf 3825655833)) (lf 2056347) (lf 3424585)) (node (node (lf 10846928735012546469894) (lf 6936615357632695353352) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 12953551032) (lf 6936741474914936373286) (lf 12953551032) (lf 12953551032)) (lf 16577798375) (lf 7379409277394614468624))) (node (node (node (lf 92919001391241) (lf 109961766567966) (lf 92919001391241) (lf 92919001391241)) (node (lf 59927477723149) (lf 90168543707148) (lf 59927477723149) (lf 59927477723149)) (node (lf 1062970472298815684) (lf 107760730013744) (lf 1062970472298815684) (lf 1062970472298815684)) (lf 134706416615636)) (node (node (lf 1140957193) (lf 123158187999296) (lf 1140957193) (lf 1140957193)) (node (lf 3825623077) (lf 846754799298150414) (lf 3825623077) (lf 3825623077)) (node (lf 103367511432038938879508502) (lf 1062957272789778500) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 3162383)) (node (node (lf 972878684850667668) (lf 116009885630506) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 11584834534455200006170) (lf 747687706687225892) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1827023) (lf 3318163)) (node (node (lf 26940786663461) (lf 747672313524437000) (lf 26940786663461) (lf 26940786663461)) (node (lf 1026937276696404100) (lf 8781496947082539794470) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1049465172316979368) (lf 105562780467216))))) (node (node (node (node (node (lf 90119) (lf 109960827043856) (lf 90119) (lf 90119)) (node (lf 26940786663433) (lf 765686712033951752) (lf 26940786663433) (lf 26940786663433)) (node (lf 4899528711) (lf 936839990548758566) (lf 4899528711) (lf 4899528711)) (lf 7315742763)) (node (node (lf 7379382255801213173892) (lf 113260301500446) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 103365704237220) (lf 91268055351308) (lf 103365704237220) (lf 103365704237220)) (node (lf 100949364644899552838074382) (lf 1071986461069115440) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 8523800691)) (node (node (lf 44533509398541) (lf 112163608428616) (lf 44533509398541) (lf 44533509398541)) (node (lf 7852236851) (lf 828740405352136718) (lf 7852236851) (lf 7852236851)) (node (lf 1777815) (lf 1071971069114302544) (lf 1777815) (lf 1777815)) (lf 3522841)) (node (node (lf 1269907) (lf 950373881993625642) (lf 1269907) (lf 1269907)) (node (lf 532541) (lf 7010528450110397169700) (lf 532541) (lf 532541)) (lf 106390194929471084095537232) (lf 3514795))) (node (node (node (lf 4630683653) (lf 92369177608216) (lf 4630683653) (lf 4630683653)) (node (lf 92919941079177) (lf 7674692286165279014920) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877828) (lf 8707664936990316838954) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 13429720636300764741676)) (node (node (lf 9887797105876965343236) (lf 123156577386536) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34637770743847) (lf 127550328537100) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523123217) (lf 8707908135768241799218) (lf 44535523123217) (lf 44535523123217)) (lf 13872528069060052320312)) (node (node (lf 7748434236364146507923) (lf 139651667968076) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499191) (lf 8560027921910960783380) (lf 1499191) (lf 1499191)) (lf 729113) (lf 3309867)) (node (node (lf 999886538786652302) (lf 14966325296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 6789203550022498926628) (lf 8523341855) (lf 8523341855)) (lf 1876069) (lf 3285391))) (node (node (node (lf 9597689991) (lf 113259898847256) (lf 9597689991) (lf 9597689991)) (node (lf 10994736874783114616842) (lf 738668406630367244) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8560262138234951729288) (lf 8707908131370195288106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773452495)) (node (node (lf 96216999387271) (lf 9371810776238875213870) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403384938639) (lf 1098979471933243404) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085524113) (lf 936849886153408568) (lf 123709085524113) (lf 123709085524113)) (lf 1148555359906676926)) (node (node (lf 1677910023) (lf 122604674351112) (lf 1677910023) (lf 1677910023)) (node (lf 135802505322663) (lf 1098959680723877908) (lf 135802505322663) (lf 135802505322663)) (lf 1810635) (lf 3391803)) (node (node (lf 1351717) (lf 639585914816921608) (lf 1351717) (lf 1351717)) (node (lf 1581121) (lf 855774097744314404) (lf 1581121) (lf 1581121)) (lf 15906676933) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 7822239229252087496734) (lf 84122371432583) (lf 84122371432583)) (node (lf 59927477723179) (lf 90163174998028) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114947140) (lf 101163660148784) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846348531)) (node (node (lf 7600842271574581174406) (lf 1490998) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11215908654132681342992) (lf 129750962896908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 102762974708232082422267924) (lf 1044938476233752636) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3178761)) (node (node (lf 31337759285257) (lf 950352990869733412) (lf 31337759285257) (lf 31337759285257)) (node (lf 106115288719513) (lf 1044916486001197076) (lf 106115288719513) (lf 106115288719513)) (lf 15101305045) (lf 3375445)) (node (node (lf 96218610196615) (lf 666607520231620616) (lf 96218610196615) (lf 96218610196615)) (node (lf 11953940565911115702276) (lf 1044926379994775590) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 16040911015) (lf 92368640737296)))) (node (node (node (node (lf 1204357) (lf 113259361976336) (lf 1204357) (lf 1204357)) (node (lf 57727112241161) (lf 1044909887320358920) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490512007) (lf 1098969577134391334) (lf 13490512007) (lf 13490512007)) (lf 16846266603)) (node (node (lf 7379454317793767399556) (lf 1294366) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 129754989961380) (lf 846770192460890124) (lf 129754989961380) (lf 129754989961380)) (node (lf 131405666967695) (lf 134149009473584) (lf 131405666967695) (lf 131405666967695)) (lf 17114783975)) (node (node (lf 114908697059465) (lf 116561655005256) (lf 114908697059465) (lf 114908697059465)) (node (lf 4094107669) (lf 8781496933888400261134) (lf 4094107669) (lf 4094107669)) (node (lf 1827015) (lf 1071986462277091436) (lf 1827015) (lf 1827015)) (lf 3195173)) (node (node (lf 12684845205) (lf 1098994318964588586) (lf 12684845205) (lf 12684845205)) (node (lf 1564735) (lf 765702105196740644) (lf 1564735) (lf 1564735)) (lf 123709958095056) (lf 3309923))) (node (node (node (lf 13221568645) (lf 100065759117336) (lf 13221568645) (lf 13221568645)) (node (lf 128104447402121) (lf 846751505326768136) (lf 128104447402121) (lf 128104447402121)) (node (lf 128107132035271) (lf 8707691958588081111082) (lf 128107132035271) (lf 128107132035271)) (lf 130307833233612)) (node (node (lf 9887797121270329483268) (lf 100067101294636) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 61026049810447) (lf 8590327820) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750395921) (lf 1071954576439885874) (lf 53331750395921) (lf 53331750395921)) (lf 17114816747)) (node (node (lf 46730922074117) (lf 123159530176596) (lf 46730922074117) (lf 46730922074117)) (node (lf 101717107957927) (lf 8560036929110215540756) (lf 101717107957927) (lf 101717107957927)) (lf 15101272265) (lf 3244337)) (node (node (lf 8191210140077751713934) (lf 122607492923442) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691307167) (lf 9002812838871671652388) (lf 106115691307167) (lf 106115691307167)) (lf 7047258149) (lf 3252619))) (node (node (node (lf 11208351879) (lf 123155503644696) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981860438154) (lf 78073915621388) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7181279307) (lf 1098971776157646890) (lf 7181279307) (lf 7181279307)) (lf 1144045712696983758)) (node (node (lf 113811198713999) (lf 123156980039726) (lf 113811198713999) (lf 113811198713999)) (node (lf 1071952929991475342) (lf 1062952873400696844) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1008921229322158224) (lf 1062950675720011832) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 8658083905)) (node (node (lf 10671562903) (lf 14160363532) (lf 10671562903) (lf 10671562903)) (node (lf 9076653869361651826838) (lf 8707664924895688933396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 2056415) (lf 3178821)) (node (node (lf 95119098552453) (lf 828737101985054728) (lf 95119098552453) (lf 95119098552453)) (node (lf 70922862534705) (lf 9003056033251550101540) (lf 70922862534705) (lf 70922862534705)) (lf 15369543845) (lf 5829855753602429288464))) (node (node (node (lf 110511187370119) (lf 9371765731446508404766) (lf 110511187370119) (lf 110511187370119)) (node (lf 59926672416805) (lf 855774093314916364) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 1062952873400696880) (lf 130306155323589) (lf 130306155323589)) (lf 2007157)) (node (node (lf 1140973581) (lf 109964048269376) (lf 1140973581) (lf 1140973581)) (node (lf 942131) (lf 738668407435853838) (lf 942131) (lf 942131)) (node (lf 134704470204565) (lf 1071960073998024764) (lf 134704470204565) (lf 134704470204565)) (lf 3293449)) (node (node (lf 101715094462601) (lf 1062972118612672548) (lf 101715094462601) (lf 101715094462601)) (node (lf 105565532897432) (lf 747687701318516772) (lf 105565532897432) (lf 105565532897432)) (lf 1810645) (lf 3539285)) (node (node (lf 100617059360903) (lf 8560027915313891016712) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 8707664934791293583398) (lf 117111478853765) (lf 117111478853765)) (lf 7047028777) (lf 95667175669776)))) (node (node (node (node (lf 80273610948740) (lf 123154966773776) (lf 80273610948740) (lf 80273610948740)) (node (lf 31338833158153) (lf 8707664918298619166728) (lf 31338833158153) (lf 31338833158153)) (node (lf 1646665) (lf 855777391849898026) (lf 1646665) (lf 1646665)) (lf 16040943819)) (node (node (lf 2885804043) (lf 95668786282536) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 1098971775351734284) (lf 26941189349391) (lf 26941189349391)) (node (lf 8781650092566125297806) (lf 9002857882564526833714) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7986815033)) (node (node (lf 13959831688) (lf 9371954905720602493000) (lf 13959831688) (lf 13959831688)) (node (lf 7852204053) (lf 8707800029585975410702) (lf 7852204053) (lf 7852204053)) (lf 2023575) (lf 3162407)) (node (node (lf 120958896783508) (lf 122607492284464) (lf 120958896783508) (lf 120958896783508)) (node (lf 8523358271) (lf 855774093315014692) (lf 8523358271) (lf 8523358271)) (lf 1594336947366314084) (lf 3228009))) (node (node (node (lf 882795696851320965) (lf 105563317338136) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 128105521160329) (lf 882780302345797640) (lf 128105521160329) (lf 128105521160329)) (node (lf 119310502109321) (lf 8707709972986590625834) (lf 119310502109321) (lf 119310502109321)) (lf 1067481769849749676)) (node (node (lf 81604190059559036492267526) (lf 109962706092076) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015105904807) (lf 1044932977064558604) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858317001) (lf 8707709980683172020280) (lf 114912858317001) (lf 114912858317001)) (lf 115457138711704186634747998)) (node (node (lf 14295408787) (lf 139652204838996) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 6567806583544469602324) (lf 105015777091735) (lf 105015777091735)) (lf 778333) (lf 3391797)) (node (node (lf 4362330129) (lf 103362683625532) (lf 4362330129) (lf 4362330129)) (node (lf 140200551833775) (lf 8707691955289546227748) (lf 140200551833775) (lf 140200551833775)) (lf 7852564549) (lf 3449251))) (node (node (node (lf 7305658333200028598407) (lf 7084306415907579953182) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941055131685) (lf 801722100888010764) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 1062947375842476080) (lf 13893197963) (lf 13893197963)) (lf 1144045712428351662)) (node (node (lf 96217938911367) (lf 9371810780636921724982) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622121) (lf 104462195081228) (lf 35737416622121) (lf 35737416622121)) (node (lf 1745107) (lf 855787291883847740) (lf 1745107) (lf 1745107)) (lf 3187075)) (node (node (lf 12282159251) (lf 14966325260) (lf 12282159251) (lf 12282159251)) (node (lf 3825655833) (lf 9002839851673342902292) (lf 3825655833) (lf 3825655833)) (lf 1728667) (lf 3162439)) (node (node (lf 1026915284316102788) (lf 1062924286097981448) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 106115624304824) (lf 1071946879858491428) (lf 106115624304824) (lf 106115624304824)) (lf 7047274535) (lf 83572547584016))) (node (node (node (lf 92919001325701) (lf 105563719991326) (lf 92919001325701) (lf 92919001325701)) (node (lf 33538124849165) (lf 1062939679260966924) (lf 33538124849165) (lf 33538124849165)) (node (lf 1062963875027697860) (lf 1062953972912341040) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 134706416615636)) (node (node (lf 26939175854089) (lf 113262583201856) (lf 26939175854089) (lf 26939175854089)) (node (lf 16241811602) (lf 6936723447322287325198) (lf 16241811602) (lf 16241811602)) (node (lf 9002984002601856041108) (lf 1098982771273924670) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3244301)) (node (node (lf 119309428007049) (lf 122606686961702) (lf 119309428007049) (lf 119309428007049)) (node (lf 4094058539) (lf 8560036937906308562980) (lf 4094058539) (lf 4094058539)) (lf 1040479) (lf 3490135)) (node (node (lf 1035927981128999046) (lf 6936723444023752441864) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1026937276964864197) (lf 828753599491670054) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 128108541542600) (lf 9371765723749927010320)))) (node (node (node (node (lf 4630585349) (lf 7084261376612771282968) (lf 4630585349) (lf 4630585349)) (node (lf 57728186064937) (lf 7674674271766769500168) (lf 57728186064937) (lf 57728186064937)) (node (lf 57729796874309) (lf 93467078688810) (lf 57729796874309) (lf 57729796874309)) (lf 1941613)) (node (node (lf 11476885643) (lf 7822320299542938452008) (lf 11476885643) (lf 11476885643)) (node (lf 61026184060967) (lf 103358119936012) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535523156041) (lf 8707746006181656166450) (lf 44535523156041) (lf 44535523156041)) (lf 8657903673)) (node (node (lf 10403094675) (lf 113263388508236) (lf 10403094675) (lf 10403094675)) (node (lf 7852040213) (lf 738671705970737172) (lf 7852040213) (lf 7852040213)) (lf 5973385289) (lf 3326247)) (node (node (lf 1302559) (lf 129756532932656) (lf 1302559) (lf 1302559)) (node (lf 4228309023) (lf 1062939679261065252) (lf 4228309023) (lf 4228309023)) (lf 1925351) (lf 3244397))) (node (node (node (lf 4764803079) (lf 109961363914776) (lf 4764803079) (lf 4764803079)) (node (lf 1044936279962468488) (lf 9002947931467330224136) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 128107132035209) (lf 855777396279197738) (lf 128107132035209) (lf 128107132035209)) (lf 13503516619794991923246)) (node (node (lf 87420906365067) (lf 1409068) (lf 87420906365067) (lf 87420906365067)) (node (lf 131404458746027) (lf 846777889042399244) (lf 131404458746027) (lf 131404458746027)) (node (lf 123709085573265) (lf 855785092860592184) (lf 123709085573265) (lf 123709085573265)) (lf 140204578889967)) (node (node (lf 14295408773) (lf 116009886015530) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841255) (lf 765693309103718420) (lf 105015642841255) (lf 105015642841255)) (lf 1007643) (lf 3408183)) (node (node (lf 6509764625) (lf 116012436422736) (lf 6509764625) (lf 6509764625)) (node (lf 1144019871287656622) (lf 8707709969688055742500) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 79790579942186610048679940) (lf 6715398556030482104350) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124898341) (lf 1098959680723648524) (lf 33538124898341) (lf 33538124898341)) (node (lf 59928820162629) (lf 936849882931986480) (lf 59928820162629) (lf 59928820162629)) (lf 111830139851395719213236274)) (node (node (lf 6420178585566483398790) (lf 112162400469046) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416572945) (lf 1099005860212703244) (lf 35737416572945) (lf 35737416572945)) (node (lf 64327135043605) (lf 8707800054874742849596) (lf 64327135043605) (lf 64327135043605)) (lf 3293443)) (node (node (lf 6715326495144419672198) (lf 1071979316391034894) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 532537) (lf 9002866873271107174420) (lf 532537) (lf 532537)) (lf 9224371956932425629850) (lf 3457357)) (node (node (lf 10847144912193109426215) (lf 7674485120582419595272) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1613893) (lf 8707628905994274553894) (lf 1613893) (lf 1613893)) (lf 15638257863) (lf 7526983229984559317008))) (node (node (node (lf 110511187435657) (lf 109961766567966) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059301) (lf 765703198936973324) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 1062963868517138480) (lf 1695823) (lf 1695823)) (lf 134706416615636)) (node (node (lf 26939175837705) (lf 123158187999296) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825623061) (lf 936826793187737614) (lf 3825623061) (lf 3825623061)) (node (lf 1777875) (lf 1071964472044535876) (lf 1777875) (lf 1777875)) (lf 3293455)) (node (node (lf 972878684850667656) (lf 950357389318963242) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11585104751533025017898) (lf 765702099828031524) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 2089183) (lf 3375457)) (node (node (lf 31338833174565) (lf 765686706665242632) (lf 31338833174565) (lf 31338833174565)) (node (lf 1026937276964839556) (lf 9002857875967457067046) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 128108541313192) (lf 105562780467216))))) (node (node (node (node (node (lf 1161938600137375748) (lf 8265060158517142978576) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 57727649128487) (lf 828737101985349640) (lf 57727649128487) (lf 57727649128487)) (node (lf 12027736546106405347334) (lf 9003056034351061729318) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 7449960491)) (node (node (lf 7379454313395251101828) (lf 116558836432926) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 93461709930508) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 131405666967755) (lf 1099008059235991600) (lf 131405666967755) (lf 131405666967755)) (lf 8523800631)) (node (node (lf 3288473609) (lf 112163608428616) (lf 3288473609) (lf 3288473609)) (node (lf 3422855189) (lf 7231970431693979353102) (lf 3422855189) (lf 3422855189)) (node (lf 1728711) (lf 1098992666878574672) (lf 1728711) (lf 1728711)) (lf 3490079)) (node (node (lf 1269899) (lf 1044951123436044330) (lf 1269899) (lf 1269899)) (node (lf 499757) (lf 8560054952304818077732) (lf 499757) (lf 499757)) (lf 1013431976714764496) (lf 3162467))) (node (node (node (lf 4630814725) (lf 7084369463003828371480) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402149) (lf 8560136001704948105224) (lf 128104447402149) (lf 128104447402149)) (node (lf 99135164195684672269221896) (lf 9002812842170206535722) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1639370194458083372)) (node (node (lf 81000834017446539126980612) (lf 123156577386536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 25841409253391) (lf 129749620228108) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412305) (lf 1044932978675613746) (lf 53331750412305) (lf 53331750412305)) (lf 13872528067960540692536)) (node (node (lf 1220629) (lf 116562057658446) (lf 1220629) (lf 1220629)) (node (lf 34638307680295) (lf 8707601874500905631764) (lf 34638307680295) (lf 34638307680295)) (lf 15101272277) (lf 3326251)) (node (node (lf 999903581552459926) (lf 1062972119552196658) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691372719) (lf 6936777502612443775012) (lf 106115691372719) (lf 106115691372719)) (lf 7315726437) (lf 3342703))) (node (node (node (lf 10134560903) (lf 8265096191712208519192) (lf 10134560903) (lf 10134560903)) (node (lf 96218878664843) (lf 78068546912268) (lf 96218878664843) (lf 96218878664843)) (node (lf 8560262142083443769480) (lf 1044928580629102634) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773452463)) (node (node (lf 113809185431687) (lf 112161863598126) (lf 113809185431687) (lf 113809185431687)) (node (lf 131404458745999) (lf 101163660148748) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008921229322191048) (lf 9003056044246666379320) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1148553160883421374)) (node (node (lf 3691192343) (lf 116009482878988) (lf 3691192343) (lf 3691192343)) (node (lf 7010591510958326464662) (lf 81372450783252) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 2056413) (lf 3506491)) (node (node (lf 3020234789) (lf 738665108095467528) (lf 3020234789) (lf 3020234789)) (node (lf 35738356228145) (lf 8560226089090658467876) (lf 35738356228145) (lf 35738356228145)) (lf 15906676901) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 8264961087021922041886) (lf 92918464454791) (lf 92918464454791)) (node (lf 59926403964941) (lf 801730896981164044) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344237589254090412032012) (lf 882808885621522480) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880243)) (node (node (lf 7600842271574514024582) (lf 139650191573046) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11215908654132681310224) (lf 130850474541068) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 134704738771141) (lf 9003074060844199149628) (lf 134704738771141) (lf 134704738771141)) (lf 3211529)) (node (node (lf 3825410057) (lf 116009482977316) (lf 3825410057) (lf 3825410057)) (node (lf 101717107875993) (lf 9003074038853966594068) (lf 101717107875993) (lf 101717107875993)) (lf 15101305037) (lf 3391829)) (node (node (lf 127005338443943) (lf 6125057697579801018376) (lf 127005338443943) (lf 127005338443943)) (node (lf 117111747322053) (lf 1062940778772693030) (lf 117111747322053) (lf 117111747322053)) (lf 16577781927) (lf 7527046280379342618640)))) (node (node (node (node (lf 1138823) (lf 113259361976336) (lf 1138823) (lf 1138823)) (node (lf 31339370061861) (lf 1062924286098276360) (lf 31339370061861) (lf 31339370061861)) (node (lf 15503843527) (lf 801734195516145706) (lf 15503843527) (lf 15503843527)) (lf 15906726091)) (node (node (lf 1138699) (lf 139648580960286) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 855777391849848844) (lf 1433647) (lf 1433647)) (node (lf 131405532684431) (lf 8707691962986127622194) (lf 131405532684431) (lf 131405532684431)) (lf 17114783927)) (node (node (lf 9731948680) (lf 116561655005256) (lf 9731948680) (lf 9731948680)) (node (lf 7852236857) (lf 9002857862773317533710) (lf 7852236857) (lf 7852236857)) (node (lf 1826967) (lf 1099008060041363564) (lf 1826967) (lf 1826967)) (lf 3227941)) (node (node (lf 14832607381) (lf 93467078975530) (lf 14832607381) (lf 14832607381)) (node (lf 4362592311) (lf 801730896981262372) (lf 4362592311) (lf 4362592311)) (lf 843877) (lf 3342691))) (node (node (node (lf 11074183301) (lf 7527136356769936703512) (lf 11074183301) (lf 11074183301)) (node (lf 101716168319113) (lf 7674701293364533772296) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455614601) (lf 9002839863767970807850) (lf 114912455614601) (lf 114912455614601)) (lf 130307833233580)) (node (node (lf 1171471) (lf 105564659515436) (lf 1171471) (lf 1171471)) (node (lf 61027123585063) (lf 828760191729549324) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750363153) (lf 1098976174204158002) (lf 53331750363153) (lf 53331750363153)) (lf 139654823035114)) (node (node (lf 5704458261) (lf 123159530176596) (lf 5704458261) (lf 5704458261)) (node (lf 101717107957911) (lf 9002758786880050085908) (lf 101717107957911) (lf 101717107957911)) (lf 15101272217) (lf 3309873)) (node (node (lf 2080579601) (lf 1062972119954849848) (lf 2080579601) (lf 2080579601)) (node (lf 140200686117039) (lf 801730902215770148) (lf 140200686117039) (lf 140200686117039)) (lf 7852630117) (lf 3375481))) (node (node (node (lf 13355835527) (lf 123155503644696) (lf 13355835527) (lf 13355835527)) (node (lf 128654404575370) (lf 738671705165299724) (lf 128654404575370) (lf 128654404575370)) (node (lf 5167996939) (lf 828760191729549360) (lf 5167996939) (lf 5167996939)) (lf 1144045712696983726)) (node (node (lf 96217938911371) (lf 1425454) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 1071960072789655564) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1008921229187940496) (lf 1071957874974769208) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 70927023611969)) (node (node (lf 10268893319) (lf 14965669900) (lf 10268893319) (lf 10268893319)) (node (lf 9076653868811560468630) (lf 9002812830075578630164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1826971) (lf 3227973)) (node (node (lf 125905692598437) (lf 846751500762972168) (lf 125905692598437) (lf 125905692598437)) (node (lf 8657575993) (lf 1044925282094219300) (lf 8657575993) (lf 8657575993)) (lf 7449944167) (lf 7084234350616960499728))) (node (node (node (lf 84122371432581) (lf 7527136360068471586846) (lf 84122371432581) (lf 84122371432581)) (node (lf 33538393350157) (lf 882795691481792524) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960662733) (lf 1071960072789655600) (lf 130306960662733) (lf 130306960662733)) (lf 7852679253)) (node (node (lf 26939175854093) (lf 109964048269376) (lf 26939175854093) (lf 26939175854093)) (node (lf 12215279762) (lf 6936714440123032567822) (lf 12215279762) (lf 12215279762)) (node (lf 9003002018649834406084) (lf 1098981671762296892) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3326217)) (node (node (lf 101715094446217) (lf 116009483632676) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717040758936) (lf 6567788577942053109796) (lf 101717040758936) (lf 101717040758936)) (lf 1810637) (lf 3359063)) (node (node (lf 819750800968704134) (lf 8707601867903835865096) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 125908377247941) (lf 801732001727397926) (lf 125908377247941) (lf 125908377247941)) (lf 13282128667113555558440) (lf 8264961079325340647440)))) (node (node (node (node (lf 1089541) (lf 123154966773776) (lf 1089541) (lf 1089541)) (node (lf 57728185999397) (lf 9002812823478508863496) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729259987013) (lf 882798990016774186) (lf 57729259987013) (lf 57729259987013)) (lf 16040943787)) (node (node (lf 10403045515) (lf 105564391079976) (lf 10403045515) (lf 10403045515)) (node (lf 61026184060971) (lf 93467078639628) (lf 61026184060971) (lf 61026184060971)) (node (lf 8781650092566125265038) (lf 846774595070951474) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8658002025)) (node (node (lf 3422724115) (lf 1638472) (lf 3422724115) (lf 3422724115)) (node (lf 4093943829) (lf 1062927585975828494) (lf 4093943829) (lf 4093943829)) (lf 9076798002143725928598) (lf 3211559)) (node (node (lf 14765490330) (lf 122607894986800) (lf 14765490330) (lf 14765490330)) (node (lf 69823350956087) (lf 882795691481890852) (lf 69823350956087) (lf 69823350956087)) (lf 1892581) (lf 3309929))) (node (node (node (lf 1105927) (lf 7822320290746845429784) (lf 1105927) (lf 1105927)) (node (lf 828755251310133384) (lf 8560226073697495678984) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128106595131529) (lf 8781496949281563050026) (lf 128106595131529) (lf 128106595131529)) (lf 130307430383788)) (node (node (lf 81605370651179753903570950) (lf 112161729380396) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 96218744414351) (lf 1062947375842476044) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085573325) (lf 8781496956978144444472) (lf 123709085573325) (lf 123709085573325)) (lf 115457138711704186634616894)) (node (node (lf 10268876933) (lf 1835104) (lf 10268876933) (lf 10268876933)) (node (lf 135802505339063) (lf 6789167512429386874900) (lf 135802505339063) (lf 135802505339063)) (lf 1007709) (lf 3506485)) (node (node (lf 6509813777) (lf 103362683723836) (lf 6509813777) (lf 6509813777)) (node (lf 140200551833759) (lf 9002839860469435924516) (lf 140200551833759) (lf 140200551833759)) (lf 7852564517) (lf 3506553))) (node (node (node (lf 1122313) (lf 92369580261406) (lf 1122313) (lf 1122313)) (node (lf 33538393350187) (lf 828743699054886924) (lf 33538393350187) (lf 33538393350187)) (node (lf 1053955576194228362) (lf 1098976173398310960) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 9372022478413690945710)) (node (node (lf 113810124955783) (lf 8265042165009354391606) (lf 113810124955783) (lf 113810124955783)) (node (lf 26941189333009) (lf 107760730013708) (lf 26941189333009) (lf 26941189333009)) (node (lf 1990867) (lf 7674728343549600366652) (lf 1990867) (lf 1990867)) (lf 3219847)) (node (node (lf 10671546503) (lf 950352989393338382) (lf 10671546503) (lf 10671546503)) (node (lf 466999) (lf 828743703887020052) (lf 466999) (lf 466999)) (lf 2056395) (lf 3375433)) (node (node (lf 125355601207428) (lf 74775380721672) (lf 125355601207428) (lf 125355601207428)) (node (lf 12953567420) (lf 1098968477622763556) (lf 12953567420) (lf 12953567420)) (lf 7449927719) (lf 83572547584016))) (node (node (node (lf 110511187370117) (lf 9371810767442782191646) (lf 110511187370117) (lf 110511187370117)) (node (lf 59927477723173) (lf 1071946878649925644) (lf 59927477723173) (lf 59927477723173)) (node (lf 1062970472298815690) (lf 104462195081264) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 16443654372)) (node (node (lf 3288473615) (lf 116561118134336) (lf 3288473615) (lf 3288473615)) (node (lf 133053122240658) (lf 747675612059320334) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002017000365523092) (lf 936856483223175236) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293453)) (node (node (lf 828746454143238280) (lf 1004407181648838694) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4228276267) (lf 8707610890496253411364) (lf 4228276267) (lf 4228276267)) (lf 778271) (lf 3359067)) (node (node (lf 1035927981531652230) (lf 7674593206973476683784) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 954875284611965060) (lf 7010609516003201613862) (lf 954875284611965060) (lf 954875284611965060)) (lf 128108541542568) (lf 7527136352371890192400)))) (node (node (node (node (lf 1409392645) (lf 8264852997332330070040) (lf 1409392645) (lf 1409392645)) (node (lf 57727649128457) (lf 8707691939896383438856) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535120437257) (lf 6789203553321033809962) (lf 44535120437257) (lf 44535120437257)) (lf 1639370194860933164)) (node (node (lf 13624500363) (lf 7822338313941447966760) (lf 13624500363) (lf 13624500363)) (node (lf 34637904994319) (lf 104457765781516) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412365) (lf 882803392089980978) (lf 53331750412365) (lf 53331750412365)) (lf 7047159865)) (node (node (lf 12013707411) (lf 116561923440716) (lf 12013707411) (lf 12013707411)) (node (lf 11363716799950966112276) (lf 6567779561946705330196) (lf 11363716799950966112276) (lf 11363716799950966112276)) (lf 729173) (lf 3162411)) (node (node (lf 4228112399) (lf 129757338239024) (lf 4228112399) (lf 4228112399)) (node (lf 8523341879) (lf 1071946878650023972) (lf 8523341879) (lf 8523341879)) (lf 1990887) (lf 3309933))) (node (node (node (lf 2617368583) (lf 112160387203096) (lf 2617368583) (lf 2617368583)) (node (lf 1400875) (lf 1044909888931430408) (lf 1400875) (lf 1400875)) (node (lf 8560262142083443769540) (lf 8707746001783609655338) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13503584176538449985582)) (node (node (lf 96216999387275) (lf 7084369475098456277038) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384971407) (lf 936849882931986444) (lf 131403384971407) (lf 131403384971407)) (node (lf 123709085556937) (lf 9002893914660080746552) (lf 123709085556937) (lf 123709085556937)) (lf 140204578824383)) (node (node (lf 954846693886673028) (lf 950352988990685192) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 135802505322675) (lf 801722100888240148) (lf 135802505322675) (lf 135802505322675)) (lf 104576584825608356753915930) (lf 3424567)) (node (node (lf 6510092313) (lf 1099008066416705644) (lf 6510092313) (lf 6510092313)) (node (lf 1144019871287656606) (lf 9002857874867945439268) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 15638241477) (lf 3416479))) (node (node (node (lf 79791760605864921497911300) (lf 7084333437505344225310) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 24741897609229) (lf 81372450553868) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 1044936275599491120) (lf 44535388872717) (lf 44535388872717)) (lf 16577896691)) (node (node (lf 7600770206283894702214) (lf 116560447045686) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 91880723694654925561987088) (lf 127551939608588) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726248130400632900) (lf 936852085176664124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3318163)) (node (node (lf 1253401) (lf 950352989795991572) (lf 1253401) (lf 1253401)) (node (lf 466969) (lf 855765301651292180) (lf 466969) (lf 466969)) (lf 6510321749) (lf 3440975)) (node (node (lf 10847144907794660253702) (lf 639585922467348488) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 46734412161093) (lf 765703204708368422) (lf 46734412161093) (lf 46734412161093)) (lf 15638257831) (lf 8264852992934283558928))) (node (node (node (lf 110512261177481) (lf 8265060166213724373022) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 91262686642188) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028331806735) (lf 114357799878704) (lf 61028331806735) (lf 61028331806735)) (lf 16443539668)) (node (node (lf 44531361882121) (lf 1572928) (lf 44531361882121) (lf 44531361882121)) (node (lf 7852204083) (lf 1062927584633159694) (lf 7852204083) (lf 7852204083)) (node (lf 1827033) (lf 1098986069808808004) (lf 1827033) (lf 1827033)) (lf 3391763)) (node (node (lf 972878684850651272) (lf 950360687853895722) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 11585104751533025017882) (lf 6567806592340562624548) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 1826975) (lf 3408225)) (node (node (lf 22542605918217) (lf 6936741458422261956616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630279) (lf 846767998001184806) (lf 1630279) (lf 1630279)) (lf 128108407095464) (lf 7527172381168909221904))))))
set_option maxRecDepth 524288 in
private def p22364 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d3e2e3862e8e3f0f141b647058c321572371cd8105cd11c62da84dd07c911ae238846b0ab91b6e37187048daf17040eb46d58b8e075a31bc5df0bed1806029851685f31814049846305f1123e02681f286eb1bcc3de872a868b172c0e942f99a920912176c2ed05f2094c1a281d7001a123c51e86db1aa609fc1418a1314020dd4512448f85da0d140eb802f13c2274c00b800d05f2094c3ce8a3306160c6c5098a2505de09f41418d85140228e4300809308c60dce6a68244868b274c17c825305da171c3a78a01147218042d2879d14660d0e0118093061b118c6b542f985da282c0e985c71472362c31b42ed85f20bb450e8d991426354451e83151b390bb617c82ed0b960764006802f1aa627845098303144a0c345008377145e0f4c1c5430d8b9607644e980330016282c1278611147209cc6cf42ed85f228f41768a13061a28941a2831b14020d0c4f042ed846228dc2d4822313ee175417c81f905da0bac18589e1005e07642e38a390686280469c860503ba165438b87bd0f110d0e689802f049e366c6d0430d85f21f9c17c836307150be612982f914020d0c509830d143a088c1188d39146e0d14512828313a628e404986050b4e091438f86d50f36346a1a2c373145e0cac17882ef0cc6047c51e831b13c10c361a18a13061a28e41418da6861b0d441a18a1305f228041298605061a28944e98093068a28f418a89e1023e0bbc6c282450e3e1c8436a86d70e521c5c6be43458686284c0e78d7e86870be4500825305d60dd4512828313a628e404986050f42287417f8a3d05fa278412982f905d628041ba8a2513a6024c1418a390c0a0ddc51781cd039e282c4a089431b2e35ec1138a370b4e18843cd86d50e3e091414a829713ba28ec02685e51a320d0c1a2848e9af7280430281f913ee34e4122871f0e421b5436b879b0e2e07742c786208f4328040fc8223046227dc69c8a370baa0774370cd7b04890be60e6825303f209fc13e8a39144a274c1868a1306060be46ca830505d6278450e8a3d044608c46cb89f7146e17540ee85a70e3a189c187c6e10f410c361c281f914160c3c08f89e106360c3451e8a1d0cc6088c11882f113ee28dc192832b1b550c3e1c281f91416354c1778a3d064a0c3c50e822304620cac4fb8a371b5728bc2ea82991b47368c1704da98f761c526d3ca25061a0c3c4f08d55147936764f08d8d805e047c6c6474f8db618dc3a78a3c9b1709cc4e9479d806617340eb462588c6189231bca391ab2367451946018db628f451c8a0b0c02180c3028a3b14021d3c6ac81d11466002c12689d308ea0afc23186368e9f09f451283050636284c4f086f7805e047c6c581d68db728e42e581d303ae003400b8033005e274c51989e10db61814500827d144a0c0c6a98a128dbf17642fb46db947216c423185cb0c421e743cf86db0dbe1d3c37b83e509b602ac0498a0104fa28941818d471425369608080a69b3f367c5194da38e5a077438cc6db0e3136860ec85cd1466171c6cfca391b3b274c23a8463116d1e3e2ca86e10f1d366e1298a0b001607644e985c704e628e26ccc2fd05fe27846c88a3c9b2f11642318d2b146536561478a0b05f2287411189f7053a0a6c51d89dd1b27185c3d2c09904a11c263d2870885f30be417e82ff144a278451e827d1b2300bc6c7c5cb03b1123e33f84e909da145c221804f091e178c2094d8d83b2362e2cd82f49b1318b46c3c60d0c1e15726c2ca01141634e4149833d145d35f650e811f05ea19a4177802f03f2282c6c2833d1afa28ba6c2c3251282250c4fb81db006e00fc00a89dd0137026c04b8d83831e15726c0c7150f761ca26bfc6630ced35f61e382e09af71c5c6bcc7bd0e4135de00581d89aeb11ec3784d73806617341fc4d71806617341fd4d6f8b82074a23dc7bb0e3d11d623d854508e935b669481989ad718940558d698f3e359e3bd86f69acb14a46b1c56d09e535366a6871e9ac31bd46afc7ad0e9d353636a8d4c9abb048c0c84d5b8126099c0554d59806617340ea470f8f5a1c3a6abc61b013e093a6aac11f1aa7198c17a4d518b96198c17a800d03b1353e30886349a9b1bc40554d4b8e46181c3c5c6db0f1616526a4c6210e3e1eec3cd47e785de0bc4006859b03b118de4e989dd022203bc3f346338c66166431b40e5807e0a9c0ef40e381c6003c0724d478cc619ea252cd47094a202424e880c9a8f200c48284a1121535160c282f4894b12ac252891a9a8700ec2ea81de9a8334a400a811f032534fe0c3809f0ab934f627f84fd012e026c2ae4d3b8132184412845ff8bfe21ea69cc9f714160a445004d378af214b4262858890af030c69a45ff8bda215a2fec5ff0b2e17f24f6c20703f627b269ac183034934ce2bd8d1e9a630ae4697c6170ca134b6309864c8893062c00a4443889214042214d2b89da17241fe46158b9a0762309c6150c261572694c185030e0052693c53102f934963bf8d238f7e1d9a233c44b08cd34862bd840908a212d42494d1f8812125a25fc579097e159c2c346558cd20bd2329c61704a105fe32a859d0ca505de0bf850502ed347604e824e9a37181430f4d19858a07da68bc5bd0be914d6175832889f3134c27c853509c534560c181a69a271664537c02f03b127ae08f82f293a327ac010801b13a127ae537801913d5) (ReplayFast.packedGroup 6 0x393e34183570d4503460c580d10349393620985168ebb15a46f844678ac6119c3ae84de9c9716f46ca8d169c93114c23c4e478cc219da248c409092139160358e43829e05e2697c2bf1a5d3906281851502f138fe2e483fa89031004240477f8abe146c25483df0efd38f606380149c770fec2e284769c7306b471bc0cf01aa005271ac56f13d938ce03d81769c6305346da88571b5d38be22884989c5b17341fe4e2b829a34d2705c14f1c1538a620484ca8a23144424c4e27876e069a712cded09c5388e0a3835502d138862b481969c3f14540d34e1d8aae11e270dc68f076e1b2270cc0450109385e01480848eb31d6426f4e158da61c2a6facdd50d81378e22984729b4300b41fb4d438ad234da3c3c15b0f0d349669284de8ed315bc6f0446587be1384232875d8eba1da23ddc55f0ce61eea3bfc4e11a461dfc2c24d138ac60f7c6fa84e093db060c0c947c38ad237823dfc15300291ef62e483f88cff378c26f46798cfe166c33c47bb8b0a349427147b583061ece2b68192824b054c09247718c26194236ec6dd0ee11eb635486b68f571a3c361461580661852240c44b09011ea601883f88f4f11a42ae4007800e1bd23d1c7111ace02b23ccc029005a13c23c6c04b0a2d1e1e0aa8014875305641d442f984ce0be23c2c5b91b411dee2d88d128ef308144f6474b841a350a272c4d309c9120e2b9848289c7134c27144df89a6137a2c2c5710b091ade2ba86b6834315dc0d046b98aea1ae235ac5750d691aee2ba86ba890b15cc24244818ae6120239cc74b0e711b663c286d8800f1eb400346e98f5a1ba2386c7bd0e191d763d4875c8dff1ed437f47778f6a1eca32ec7bf0cb91d563df875482331efc08c47358f7e1cd229fc7c30a7d1d263a487a68eeb1d243cc47538e921d4a3b1c77b0ec51bf63bd86fc8ddb1dec37645958f761652203c7bb080d1b4e3dd86d28ee71eec3d146fb8f761bea32ec7ab0cb916563c385948ee31e342ca453f8eee14fa3aac7790a7d13ee3b984fa8dff1dc427d46d98eea13ea203c755080d046637f8118800f1b640034e138baa0782708c24b0b420924707c01305e913be294856b09dd38360c1814d034d36b62be8dac8b1315e42c44dc58a6237126cfc4d51b3d11c6012847090af15fc42b4d358afe34d2698c5e51a61049626c81248b1b15e42c645878af2161a27bc4d509ed13c626a84f089eb135427a44938af6124a24ac57b092912462bd8490892f15ec24b44998af61262364c57d0d911b062be86c08d8b15f436241ab8afe06aa0d2c57f0349069e2bf81a68d8715f436146c78afa1b1a335c6890cd512fe29684be9c1700546d7814b02f138262b4858b8af214b42c54e07805a11ca702c18302b20ecc0d6c57f035934562bf8d149c0715bc0c94e01802204fa6ffcdb5002906a62bf81a89bfb375c3504df98afa37e26fdc59f0bed37e60ac83b71a2936b63468dac9b6b15fc6da4df78b8217e26fac759084937ce05e80c300291d6e3da875a9b8b053403e81788f831f0c2ba87c10d6d1a1e3548575073e1a1c35b44bb8afe102425d8dc49a3f15fc06d8d1e89c3134c2704df18af2162a45ac5ed11691b76003877b0db937be11089f08ed71e143b54ddb8af2376a277c4d509dd1c5626a87149bdb378c350434988a215721a3c3470a2a0d226f5c13902a214ac0bd4de9891a038a6f3c0af021d379603e8d269bc7348c3d84de19a52064a6efc06f00ca00526eec6730d41359626a8d6486ff0dfc39e87458f7e1d1239dc7c30e75376e297858a9bb3190c6ea49438d42250c39d4dd79b621eba3b7c7c30ede13ea6eac6890d1a168a6e9c57d1b960ec428a86c29ac713546b147618f521d8229ac68306ae14d26dcc1831b7137462ef85f89b4f033c00a43a98afe0ea46dc8da703120052279c4d509e516262b384c30b11373e194873f8f6a1cfa6e6c57d07621b0c2ad81a69b9715f41d88d149b931ab435585a28cd7135c355866a9b8f0ab46374dc58196124a277c3e709dd370e2b784b908a211ca6e0c5bb0c5d1e0e26a84ee811b1e143c1408b811600240464dbf8bb236f62dd85f89b77190c32385a29b7315fc1d48159034d36de0c1819690af055c42b4db5831602f40d247438e961d0a6d9c611049936c63e187c09b5f04dc09980148ecf0bac18f47598ece1efc3ac4dad8bb21b02383c7850e0d36ae3c187850f6d369e0c581a69b43009c0e54d9f8a5215b427847158ad60f9c27846e580be1c543dd86e48bcf17a42f3851680a70dac19d85170bd2014a6cec5a11a891c0e3c287028e431c843de872b05c927de2e489f69b3716ec2fb4d9984a618ba6cbc5c30c5d36562cf86769b17168433b4d858b8618d26bec09d0ab935ee2d0862e9ad7181c15680950489353608f82ee9a730254153824489e71594279405380a607ca695c13f1a3315b40cb4d1388c60f923a8c77b0ea128f62dd862c9477170c33b4a398b7a19da51bc40d002928ce04980aa945f13741f146378b7608ac31b42f78b3a16840fb801105ed2876007801303ee167c17b4a13812203bc0514a0b8b7a35fa500c5290a2d27de276867e93c300c469547958f5a1e524eec60b0c5d274e20a84591ae51bce3de86f292871f0c3d7464f8756193a4a0c5a10c9d1b4e36980068f430adc026824d0b3a07da3c4c6110c5d)) (q (ReplayFast.packedGroup 6 0x54c0d3445788ae064a01ec0b1007a24ba1c0ce5707c100f6383805903f20d8c1b480b10e6a19e4097841b06a20e0439b888b11c600f46ae82ee8e6f19cc1e98b5d11c60e74445473581620d8c4718707025e19cc058805906c60bac33c8b4f05e20bbc090859f0b4200440098189034e0eb45a281f704a22cbc59d8291119904960c481248e0f0da4058884c83430e740a4832903021d0438381a08e6709ac13c8b428e070bac41646bb8bde017c37687968a6b123426545198aae1b1228ac1570f7d04662b3811886ff0bac1ce837f065112f625e858c89cb147c29188368987115c6f885030a0a373222bc5490a8e0ec470f83b10d8510663ab8426832b140c361411989861632058c36306d2016405889310a3e1a0c08c856906a219cc1758457025e051c33c8961032a1064399873b0a6a0e742c5887c88af19cc28f811908ae158c27283df09be12de3b2873b10460ca60a4832888af15a42c6851f09a6046422b8683104621042bb8149073a12dc29a88450e82100436c44e58ad2115e2c5883c8643061422b855c863f06141774195969e0c7c1778383030a065208cc569030639ac0ca40b186c6239202cc0590a2a0d8c058886b06c60da4058811911c505061c4828c823306cc41640b186d2106c28a81410cf20d8c6a68127111a02c449781b3109502c61b4835103f200f626981490aee1a0c28c884f0ce60bac0c0839d0a6a326439e8741075e1cd469181190e061c1c36c88cd0ece0c842728e23034202c43c2801d007a385228cc55f029219cc27187650e760ca61ce853482d306f43f1405986d215a46f885190b16145433c865d06c63534093835102d2385c02c8329105a39bc3eb82eb142e041c62b4329865206bc3f94329865206bc40943298d06050c2bb8673083206bc402405990d621f441187e3110e0bac02c8673142d05a61b485691be2146428a836306a22394428888d0d06050c093818105d60e7419487410e061c1c0b481a100ae379a28ac36902820ec40c181a91b9614540a9813f005e1aec28286790bba0d8c6a6812706a2374c2a386ad1b6e37c4127838308361cdc3dc89310ce6157c47182eb15722eb41358c568f7322e42af88ba8e6f1ee445688b905d619cc2718737063d1ee6498867309c61db439c83230d461ec6555825f183514e646f88c905d614e239fcd0719460c245e44701857e092236dc70f0de91aee1c48285051a065c69d8547057e1b2229cc39b048230820a0c14106d215a46f8852d0a320d8c0938e6d0cf235341a886bb0a7224d442988e91232051c17589a9083114e61b188e506c60da433c81271cda21443548d4d03f214e449846bb8d061a04474414183f20d8c1b481271a9a19e42ba83510702060c20d8dcf0d7624e433986a902811aee2af8e648aeb15d4471884f127224bc35486730a7115d6365893a87031aec1c0882d11d215d4471438188361b6c1c0892e8db71b2c42981b311210e0633984d30d06213c49c888b028e0e7c1c046bb8e021a0c38086bb1b9e1b6c44547019b9e238c36dc55f1ce51aee0a4839d1cee14dc35d87c70d6e236a35dc73f0a69097635d86db04ba304c13a8a868db7095413582691519097612e825f15391aee35d8b9314ca098c5be46bb8d76298c1378b828d77096412b8a6a8d4709541358a9482bb046c0ae465d801238022eec00b002604fa2bac5210d0206cc380441b8a42177220cc4d308321d943b68d230ede1b6c3d8816908361a8a1c0c1810d5215d429a82eb0e7a1d0439d873f0cba1cd43a287070db21ebc3e3876706420e040d086a30d7635ac2d685d31a951c06433886510da19cc74444f980620ff220cc4d309f2139420c81690e021b6c3b787b91cc5106620c84210ede1ebc35145dd8a3e149442344398ac6138a216c439085a145a2edc5dd0bb6145a3b3c3870ecd3a2e2e5867a8fdf0bac3f74e898d963a0a743c25d04d230723e0c7c10b093a160d78814878715fc2be83c28feb1a0434187f49d07157c7124e81828e14d273fc11f027d39f664680f7163139ee28f8e798ce6158c71248dd8ac6237273bce73125e39d642581b3110d39ce28f8e659cca237634188dc9ccb147c47486730d0238926d8c6a11b5736ac2c248dd8ce6389246dc9350abe24e23e5c6cb126d1e3e0d7888c8ed715bc0cb47438e861f2a0a0c51f0d023894350855f0ac61ebc3d887b71b62348c38186b709ca36c42698d9f0d0e0e342ba88e311ba0e9425f886b11b6069c0a08e6502d11cde3b587368a73051c26985251ce6138c27285390aea1a0c1a882eb073e39c464c873d0e821cec39f83d30e6a1d1432e86d90f5e1f1c64a832107021a8c35d83870b72181c2e987850f1e1c4a739c1470eca1cec738c39f0a6939be339884a9cdb19cc4984e6b9be20f4c28281a69b3f20b442986830a3e19cc6cf4dcf9096237c49a81470d061a1c1cf82eb1b9e1f1a6bccd790e5537f62ad85470325367e6fe86869a4f02041b381511a4d0fb61f6813d1b3d39a618786208f831f043be408580160212232c51d08c91e8604c87a09ccf12342664e6588321dba3a7c6110e9d398e20b86a29cc30ebc32586c68be7078c11c45f18be217cc2d14e5f8c16168a72ec2c50ca1396e6b083e09cb30eac6e486c29caf1d4c3894e5598f613745a34e538a5e1d72728c5c507f1) (q (ReplayFast.packedGroup 6 0x14c44f38139086605e2212c4d30ac61d52031c75908490186030800100c53b261ae86a7922e37b434188e48cff19fc35349438d06250c194413b93ce3b0c09d87bc9d8f054403d836702f901b60a7806d02f13b1609c81929bdb148c2b183df0ce637b2761c1391ac53b0643d81b5100539e6292812f1cf13afe41181b50fad3af6066864b092d21b60ac83b31a29207e1c7839510d91f4e40f81b503721f4a40fc81f03821f3275dc0c500ce043a6d5c2071b551cf6175873c86ff06041bf47bb8a421eea689c51d1a2535ae12c8d6a897b15a425e451b8abe146a1bec5c906f93ae62ec8d9a89cb14942724de38ade378a713c1591c4d1dee011877a8a7b149c29e46b78d021ada500c4d5140137b66f684de996332d455e8463196126fe4d3896d061226fa75bc07b0bf1279e2b689e69d6b149c2b2878296ab159c6f84a0d875e0f624fcc68100b122e64568b5505f62ca23bcc8b9141a1de45ba821113f13ab63478eac93cf14ac4f34eb383061572758ca9b1586096c5454a0d917228345cd81ff17c93abe2b684f09d5b054428b48d1993218b430686c08a37146c2c2453d8aca13c21bec4ed07f50dee1be853d06f51c0604c87008f9f06dc3e740e78012002c07348cb91a21b2c4654da7807e369a755c50f09fe05e2754c99704e626ba753c3330bbe07c2752c9a512aa09644c94ea38b8208cc01581d49d2b08b474a4ea18dda1c4274fc59d0c61380612c8e009163118c4584e9d859217943264e9b8bca07d274cc5df03e93a5e1ce887685f316c417c4e958bbe3a4e02481f49d2318141224e738c7224aa72ec5e503e126e602681ee9343180c310499b809207ca4aec04903dd256e075803900b90ace4ae895b05420aca4adc95b133525764ae89b9053e26824bbc6db014525d66b380a291370e9444d485b872a216a4acc03b1ce50ace14782b3055e256472e897492b70a3c151829d12b639744bb4e8f80760782746c6d112713a2621185ee9d03181c1224e778b9e17ba73ac16700b939ce2eb81de9ce302546e945a38c52168a735c5ef0eea1c7206fc04501bd399604a82951b9f373c16f4e638bca123a72ec57b0afe026402680e69c9f026415b824c9c47008c1f08e1f9ac2029270ac01b039502c62e780b09c03024c6e940b18b5a02c46ec4df38c1617942468e5c9bb300840e54dd7886635ca6e9c607052e0b8c6e7cd79048936ae01f8daa9b9b0b8c1ba80a69b5717546d3c29b05c636040ef4d9f8b1e164c31046ef8ea61bba6b5c093052209122c4c52f0b111ae631c86b89abb167c68b490b92162414251891a9a970c4417e8b8e9a33346418882fd175534665da8307191d242e24f84a912153266305862c984304342674437886e16fc01683fa823b047404b8014827714ac037813b02f12f4e09c87b297a32a745c9827918d92e0e146824a96bb00b42df843707f12ad630885c704fe18c24f9c27f0e891ad634086b493d300f41ea49e7827213c245cc8b90426081c10f89e6917322e410c820113e522e645c89e894b32e8c13a8aac93d72ad44f58a58916b22d44494b498052022250bcb49142e2a341308a6a942f099c50b4b49959a2ef412f8c34965f08041038b92942f09e45c149fd807a0dba4d4c2731875258612c8aae8edb0ae445d473998b2319417f82fd05f632345a38d9117450c8e3b68739064523a653c8bd104e62e8246fc30916d5236e5d18a7b04e62f4a352cdab0d4922ee30b824a80d701d40358014917308345b6473d83020ca41ce873c915b22b445c8bad062a2c7a45cc31306222d3a456cc9116920c745d248919122299c12a8a989123097c12c8b8e90fb2a24607826b16fd1d162e381d28e7b1cf43a2837a90cf1b6c0e548658aca149c6f8483f8faa12b441f484d8d8a1b1c3468dc88f5b1a043d648478ac21612422c3b10ae920de01784f68f7f00bc01984f08f7315b43c147af893604523c8c66314751d9e17886690cce1b0a0abc7070f6a34540c181a9027a055c6d347438cee172427846b58d42375c35a41ad892e1254289855903591c5629487148e770ec41eb419b8ada04f40cd47378ada36da2bac7070ae91cd64fe816116651b4e2dd823a8d0f34a468c45759be6112638381ab0352055c22444e39baa1b1a25bc0bf018a005222bc187030a106e0388067002906460c885490335105e2608114880f3724098c6c31bb21b12095c59b05e102f60658112816317bc3ba871280b31aa43e040418a0a144c222403d817a19cc095812f007a06cc1b480b1008201641b181f90cf204c4446870705de0bac5a741318ce604bc0d9886b0e0e0bbc5b5818308ae15d2095c36910a102ce6fe86c2808300f405e83690162106c1b183510d0e01046cf86cb10a501061a88363016200f41b4841b017a1a1c1d8882d0abe19cc4118041096e138a020c1f9029204ac09886830abe19cc26985710652068439e87410e76348c36c87af09be010472785ab082e174c2f78791080e02cc3694687871a1a1c1d881b310d619cc2af812f09c61d9439d8e808d0f19cc09786870abe138c3b2873b1d0223a2343c6811d1102f61b4803d06c602f434383b11ce91a1e49a83510d96373a29cc6870e8639c205ec03d00b20da41b1884b036606f4443881303061c1c0d480c9017a06441c488b904920bbc29c47078312) (ReplayFast.packedGroup 6 0x13ce2b58ec487df0fbc75a44e187da1d6c76a44df8a4236c2226c48b0a2d016e0dc805a87e73b6c02dc35d0eaa24dc2b48de10a5e016c22c8587089a3b244f387bd027213cc6b18d73001200b41f981910cda258c2fa838b09be08ec0878289056e07da26fc19d036a3b0429184e0889b161c6f089370a5e11341f681391c8a1f0a226c44d126e15a469b84de8b0f1d542268de100b611641b585870bfa3b0c33c88a31cda2432761c9e70f7a04e401681768b0f016c3aa836b1bc224dc29785690b0e34dc76189e7027210cc0bb47558eaa378449b852f0ad211640a88ed91d93113449847559bc224dc29785690b0e05443aa8d371d87113426fc1b5102113161ef84de889b3b6c33989371bc214bc2b48587089a3b0c2628ec89d873b0c226851f09c111363398de1126e15a4761852f0b0e14bc40c84c51d8e0d7448b844d11513b6e02d88fe9d87016c0da88fe89bf147c2b184de9287053c4a14b01955a28440758b0087eb17141fa406d8a5604e40364ebd99362d7c1838bc4925f19cc4974de180b6378273cc0a303be38f638c86f49a2710046894e2d83c608ea6f0cde110a138a629384f29c4b1bcc3734de1836223fa364c68f076a1b226cac68f0d81358e42287831ac600c47284d2384aa2f023c3c5bb0be91b963a5803b0dc9031e00a878703d2019c063841100a9331e32989e3030e15724fccd450325258e2cb8d948eb71e1c4a1405b80b6394c3ad490d998e17b448648d98bce07d23f8c59711b11f1622a8dae8bb7176c2fa46b7819a131a353c51f1c4901b61f6806d0ada378233fc97112c60c1c4d6405b8fe2016c3ad4577807a0f6a0c0c0331c5904a61fb80310321016e4288181025200f42b4858b011622a42fe89170bda016c51f4181825200f46a18351126222a448b856307be17b4339867e825327e40a185250aee350c498891709a6158c35383df12761a040c086a9074a1adc3e287c71a4604a2353cd4307b20eac41586a69bcb00bc0eb4dcb882200526e2c43d0bf9362e15d8d3a9acb00bc3a04d258b32166c3574a1f823e0bd20f8c26b159901460f781f100a2179a4fcc851035e20624f1c09f04a1250e2068a009267355c2ae492d8c22093a473c06703d208da3bfc3890c65058e0b1877e83db07b41a748e18b7623646cd44898912157246ec5bb0bea23662ce862c884b0eac1eb434b8a0a140c212834a91a7198435748478b32362a422c78114751fd633086af0b32391a3d5c3ab0f55058e0b1816713c50d1e1a3834d02aa0bd23f8c8650eb51f5e34786c68f8313fc2ae47bb8cc60dfa3dbc5c30b8a13da3c0c59b0b4218b23bfcb5302c2287a3adc3c500b11d0e308824a8e83171c0ec40c1818238f236cc0cd02251a862e581d68ce315b46b286708ceb170c33a4585987230741348b8c8933104424c45758ada15722b8c35f1cf113e62b6844f8e86358a226c5ed0ac60f7c33f442583d200521ffc09905a10ede06c801486b70e240c84149836e1f5a02cc14906b6016447d83b7024e04e471888f709f21fea1dbc5210ac238340c183ff0b0a1e043bb83b711a61a0c1ab875917a623da1ffc4a9095a23b46e287fa80b305346dc8dcb0ae21a0c1ff812702720164212892c80b304e409386831c1a0e342b08521089e01642568e31089901662908058889f0d5c22743ff926e15c434181830aea2f4c2908561122e24c41ff877f062a37b22bac5210ac205346e58e0d071a371449d88190d5212b43e04571829a372c6dc8e0d071a238447385610a421a0435487c1095212b446c87f10a7338c46e2435b82920d6c47f44bb893e23d21dbc521071a0edc4fc890086b712ec49b835b0ae21cf449888510a7204f40de83b10aea206229cc8511276051e0a385388ae31b641adc5210ac20d6c33983fe86b736e4472868306b620ea25dc4bb126d0d6e1ad8e78897712ec39e893110a20fb40a381bd0a722064422893a897719cc2908db90ae220ac36c873d0d061a843db808d108e12b424f881910ae24c44958ed508aa12ea39ecdb911c91b663da89308ae336e442888e506b61a0c73c4149829223fa29dc4451c52110a27cc4ad0f7510a62e284f88813012404343ff89520f7c692858486ff172c33b4329892a126420484ce829324dc44685610a421fd4428814906ca05446f58931036e20646f2891709521dfc1ef8585024e1e040bb8e330eb6015c45485ed08510526290857111ca1a0c0a481b7103223741c18389117a0ca429c873d06fe1d0449d82410a76023436c88cf108e0ffc24d849f1d7a24aa46ec8dd126204e40c848dd91ca0d5c3418e7b024e06423fac1b3126d19c66b984f689c31fc41ab8942889f239c46e8932889b1fc440887f5084b0d5c73d44038952200a096c52b1d8504a6270812d0252109437f84df089a113c20284030ce219bc36e482b86be0d5c4154ed982721ef43cc81789daf0bd41a74ed5826a04f400a4ed38ce623e2768c187032d3b3e127859903b10c8600984d906413b364198873035e1fea33fc51f0cfd3a7e6cd85bb1d3d1ef64f3852b0f7a3b0a705c5051c153b2e5748309157510e66608ccd08c62b1a191c323087131e655584dd14a5305e60b827304b230fa60bcc7904ce305a050c18708aa02826eeca5b149e09b452949a984b226a240fc393103d1d6628f8ddc8eab)))) (q (q (ReplayFast.packedGroup 6 0x8cc77f454d8aa6153428b4a8f951e09ac12f8c14951f2a7c12a8a8e8c831844727463f8c7e164c3204f2f958a1a7456e4f2d9b0e3702012c5a90842009262fc46315a12a2e08282e8923308bc35047c98c0a35aa3b2c6330c1618bc2cb85c51b8619423b0c3ad119d1d5e07b89da89f72a6c534825515150fde1fb8192815f15cc20084d307be1dbc27d87570ec202ba095c12b03ad1a0e0c1876a89031f243b0848083fb07f462f44278ce61a0c48c40af884e015c05744c58ede1d9426247bf8ace376a300c7bf1b1d179e30085e680c714741ef849d0802018a795c2eb19213ba60488d3897e700747744be197e6084c5f04f29898211da793cbe315f60a9c6094f258ab6069a72ec2c31cb93c8e1998e5c9e43061478fc029027d0fde01883f682af0eb40ab45fb8b3e17ea78ece5306dd3c6e2b4858c9e33219401e4e6b8a561e0a517c20d0baa10842d88e6b0e9500960128a2e83c300ec2ea820d03c120de2b5883693f3287c4fc4e57805a394231ac8470c691ffe22f87fe9c4f395c3c24e179c2e064a41bc033106d386e713855b1c353c5e0648e049e2b145428b40af880202ba28cc07b021d144632585190a213c4e32586c49e233b041638d209e0b15bc7824e0b9c1605f2787c56f030638c40c94f0d830e01b43de47c38ade1f0c23c46cb8d962292774c5ab1dd134e607d80a2823b175c30382a9023903966d4847b01ca164c69c4f0b9c6e0aec38341ef809a0adc0f746a78ce60d7c3534f099aae18446be824e9e0f132c27784cc9d5b0bec65443738c0a024c1b94ea387be32fa434c2eb10d13a6609b81929bc7377c72248878ce6221a42ec393071e0e4442e4da79ac202aa64ac0f301da272a5dfc4211c452e9e2be8eac829f053c3c64b7d88c6388a409c26716f910be2cb8812809710bc025841293b3276407d8a46917f217c1ce88be96b32d6469a83ba96b305440a683ba969f19cc4084489834612225a5cef911761b02594cb290d3a1a646714b2999de1a6c6724b238afa0eac34785170aa61b0a029c22b1d310146028833900a518f614e863c963f140c6f848cd82b23452461c2b70bbe123a318c2530c611c7646686d1118514862eb81fb1b4d0c6e36885208633003c0058086862f09fc751430586de0c0e0b7819086030c0c18b871d06320c045a74303860a0c0c5df830b174d0c0e181831b17590c1658f8b23060a2ca238ec31716960c245ac4317863a0c5c1838c948d4b2054365881a8107003c005808288830074352805e835b1c74393811d83be001412240738772192c06d81ac80d304540898197032201cc034811c87cf13041f6871507ce378c09a84411da93c161c48db68187053c06181a4827714ac036818702753c0e1e9836c90630cac177481d903a0c441838c92903b2d5c17d8b5083ff07fc1088be88fa714ec26747cf8fa620743e7883096b72d6c7818b2b06062eba781c31706022d425adcbc116b60c1c64b48c1945a108466c440b881611123f5c7eb05ba2302746ce8d12021b2c47d4e8d8d9a3a32750c2ef1a9a04840bc46a59d421e12290c5210d491bbe2d5842100c21bbc1f04f01801e1a1a77fc02b0dad3bf604c82489df7198c17840eb80720064075805e9d9f3b3c1468d8b05093b3e01786d503ae0a2c2cc8a6b81320aec12841f183e229aa1ffc24b07fe093a6f5c619049d2f4609b8190977b0d946f54bb384fa3bb417a80131d9d2c861098dd8807f00fc14d81de84ef2e445d9820716e109d6590830b176d06a60c181a883e309dc13a826903e109d613b8aa704ea2f4213bc27704f209b454e4a6b977a29ac532827b17a129ae1388a6a977b2e7453a826f1779179e2f38e4c9df318641254ef796d633441888bd69deb135426b867c9de71a3c12886190d813bc624985138a260692777c5bd12c617ea72cc3331cb13bb6006800b04fa093c2d082f49dd700642d384631dd310841f04e8384fe1d0272cc2c1044607ba0fbc2ef05e200442cf81f6943b3b2447d461b8c36093248cc3571231126606c849893fb27f41b649e38c36278a17bc33d056a287417b82508d0f066c34349198a3e3a0a477c68f1cb1231646284728a231444363434783c60d1a367c8ef0d9e2462773c28b0daa0a12535c27314d53b962e08a6e9dbf13b476f4ee39bc63b5224cc4510931381e70388ec9dc312e40884edf9b2e11e2413c35f06ae209a76eccc10842332276dc505069d3b2676488ec9db311e423a845109993b2625787fa9d8b114424a43498af60d22761c7151aaa13ba1dbc0d3076d3b0622884b509213afe34783ab0d8d391625b810e9c8715640c940af889602ba71dc1e3046d381e25188f49bc3126c089437d80620df26c0cd8103b536c63a4871c890700bc0e840af821e0454057849b0905358e10289589a6f00bc350405b80b623fa213c401093a109a5e9c04d03e924362e285c30f0523162e2862e91430e8446248138b3a18ba405c6111a3920162b785591c0e34a23e1c559032d1d6e30e8eb104ce09cc608475587ce11ca2f6c813100a0f7c40545899c7611ca2c3c68f076a1b0a240c49d090106d60ce81b11d7d016e0dc805b126d061e5e9852b0272279c0c3818507e200546ef8e4280b706d440c805b0362248c2c4885088830f9c2948a3700d21102297c07d082d148e48285ed1141) (q (ReplayFast.packedGroup 6 0xc6e23186ee82fb014c4b28c8502fa25fc49f831b12f50a860298965190a05f44bf893f12f60a8418dc5c1198e08c40e2898d1ade1e746f280171296094c141898312be03f44c4846308e20b4e3a986f901590a860298965190a24fc4bd8987043e252c07e802504a60a0c4c485a70542260c2108eeb08c61d443cf87971b3e17ba150c05312ca154426a84d90a8606046b8803308ee04fc260895f0faa04bc4084025930e014c4b2893f0a0e13f430a8983088a10841508b9f1aca2634012895e8543260c4a5897b0aa2150c4c4847904e622c2012c93f00a625940be897f0c2a260c210897b043e135426e8025113a22cc3a6803d044636a4475897305a61d2a0bec05312ca0d440be895f18fa0bf44be41c584621b5a0bec4d509b2142c27e802f02fa04fa0a2c5d5007d014e67b897f00a6397c2aa405392f624fc00d8d9304a633dc4bf821118f21c2c389870d1b521dd43958053130a04240a2898b090a0b8c4b9828f0542260455489870b5a108c73b4145927e014c4c281090036084463c870d0e561c4c3ba87110ec61bb46c98253127a13440e289870846051417481bf00c107162ec8d850ba1014e49f801b042231e4386872b0e221bb43858da9038a105437f898700a6255c01c80f500ba0c6c25989728637057c6c9825319ee25fc14d81db05be0c9438f4053927e071402984150036084463c87111ace37ec6c98253091a133426380e908b202b44a54053927e071437f8987131612c407a805312ad071649f801b042231e438886ed1b2633dc4bf81c51b06255c4a5828901fa017c01d89730ebe18dc4c34053930e126c49f801b042231e4386872b0e1636a46fd8d9304a633dc4bf855309aa262c24289730456177c026805303e6228c199828f0d922294455855f13020b84359831a8ebf364c12981c512960a246f980b113151bfe6c981c51cc60a222e9c05f000a028a2e8cd93038a0a22259ccf712fe08ac2fe44b18036084463c870d0e561c2c6d48d9304a633dc4bf848512e608ac2ef82e3051e0a8c2478956890b0a746b141458212084400d85ad0846360c2f784b100be018425985cf0ba61744292844b028a1bfc3af84849cc7135420a8421130611b41fa467b8b9219ea63ccd9304a631e40e54e5f89aa136472ac16f1e3d37ee2a184fd1be1364e4bd88bd04d6252a6c2c4d70b76397a449c285112515562aa85430325360e01c80f500bd33de26b831105f6257c50f897c998f16f477a4c858aaa150c0cb4c7d89ae136417a4c798b4a16dc77a898c8f8313f43e04c2d8de60292608cb8904ca296a5f2c25715990996129825b14de2942131c26317ca2a1c1328a9c97cb09ec1338c1284c72a9c60c826318d91d6e3ad8eb104b230b25f0c75b18c12e265f0826b04e609645c44be194c629d412a8a9294c7096c1368a6292d709ac139896a97970c4c7564b9f8b863bd2482c4af120915d626a857497373034685820d1485117622e8ad719ee118467d445d88ba340c22f8ae488bb11742318ada97030eec6ca83c092b312ac49046e18c0e0aa404986e112b12dde00c80ff00bd2dd619e82c103ed2dc663c8aa089f713ec5b88b9104b22e025b8c26b04be30425b6c42107c522fe42e88be8ddf00743774381804e0e024adc01912b5158e13e815680c7158c0314b4b8d1e2d2a590c26b16410f962dc83e48ec3096c3b0474f84fe1d3a5aac2c31e452c9e3058dc095c30cac1784aa984563a9a51cc65f147129de15e8652923300ac48c480b8502202a30dc09f0c350ade15b848f0b3a393a539c617198d11962b1846489e7156427943e5804e0f921fec56f0ada0ff21c0c5b907021e1252ec2c51cc5291e2d981ca8ec30a5404a8e908247048c6a943a9860e0c2c5eb42779caa3232105c4c916aa1332101c20714e629745e54201976a09cc53441fd840207f413b820304162e6a100c20117c2083c10b8be484032dc45b6821d16e907f60fd820103f909d62bf855d0a16069a085ce350f6a0e241d4810b03f2055c55482750ec218446c2476187b21d841d68efd1176291c53b4aa987a636e470689fc949f2c745278b2714bb09cc45e480d893e2032224c00b013211221d4c3a90492093c1d685a114af1c1c17a43a9801e002c00983a905dd055e0e981d10b32002c127410b87122aa4570810b1dfa055c01e83d894ab295c52e82ff14a92bfe2d98e1495b331545ce83071685042e554810b07b236e478e410b87122b8404c824f0c2216842cc8aa91dfa036c6f580c91aae224c383857f1b72060c68a82f30a16074c2ae856f09961f9456c810b02062994529830715312b665518101173209e463e4aa3954629c41368ad895c306a4554c3890ec20eb43a1824b1dfa092445d85990016291c0ec8a76948f22f4570826d04f229fc55482b1148d2b865708be7190a0ac457f4ae184d62a0c14e8ae094ef2ddc5cf8a7711792e7e5b68b9f05622bb253bc27314c20a7453b4b77973a2ddc14d8af09b03072c2c7803e8ae7360416f451f857e364a269c59b1bf513162b58ede8803147c269857308021312365c6cb11552e9e29487b8917314c45d348ad987231cc12d8ce88a7b14f46c88eb484eb22e445682ff061209d25c2c3af07a92a3e5478b95170a09645364bb7831a360a104c21b04122fa245cc8ad11720bf41838bb6982b) (ReplayFast.packedGroup 6 0x382446e8ce50bfe0fcc2914c5f90ca15dc70481290bfa33646728c5f0a451c164f187049c4f0aec66a431b8c66094c55a85c718723264049831b19d937fe6ba817c9af7166c6bd4dfb8c321aba6efc44912591e261298a6f03e21e2412e4dc7840a2dea4eac26b13a929d653a8309156d369647683df11e5364e326848d0591361613c8c889af307a411d4d778c0e00ec2eb82a91ac7077c6d8863a869b0dc452e834c9a9717f46354d2385b2225267bc5c719312a2e1398a8a8c7b175c31e4cc78b4e2682531c27314c52db62d58b6c92e7118c4b94b21809a39622d6c5ad16411d562b58754840707ec10144898af6122231ac5c30c691a9e09786a693bf03bc4ef453d8c2a14f2475c3b9026122760a68db5113904c64758130992f39cc46746139b3a184a35cc66b1b75120631c84810d71324e26a890d1b112e0e5c182868dfb1bf405a45a38c56168a1e3ccd5078e32ea221c5c5088501e603c823a98f30a043a14c2f8a0614146174c6184ae31ca61acafb1b8e304a3afc75f15f5052e008814b1c9930be79286c281af167c06b4c2d80fa0442613cb471a9a316260fc38f10d520ee251883a81af168432840d181a2035c00a4c1b875e3c4a600caad149a03e456d49358652132a3efc07d1d6d1aa635489348bcf0b0424745bf86760ce42f345658aca149c72585bf0fbd2f9671383e4912709744494b419682318c1858c4e8a2715642894be1991a2f5c1088a4297972f84533826d17952f8617d82ff11d11f663ec8c93175e0c4c6574bab863a315a533ca67171e09cc5d545fb8b3617ea448c3691c651f663ec8bb90612334243ec89110f913ee27d8be112f926e64dc895d021d2f8617d82ff13291aee01d85d50d752ed661b82a315f12e964ff8c37172312145ed4b8b939e2b3c2428a8084af095c61c826f152d095e12c825715a12b0e5618c0105262f7a561c291053230f22c2c5851586348c6394ac39d0e095c5d1427b971609ec54d8271158509ee13d826f18c12e2e62d8abd04e632d252cc22f07b509a65c58a5904d209bc53d4b8b95a22f041358c7284c7098c5c58b9104b22f925c8cb8b186a09bc5494b8b84e209cc12d8a8c97130a6c5ed46918b3e1a4476b4b5783a200ac0874b5580561d025a1cc4f174a09b46474b3b83a2120c45f42619712098259bc273181d2cd659a8b37185e0c2c60f4b35966a2cec17e8c26966b0c5417f8b34952b0bfc53c4a51966609cc5284a7998362a541398c48935f096c57149a7934e09641338b42934f294c12d8a5a932f092c12485991aed1d6e3ad8be08c0318043c1485d84aa09ac54b48139746307412f8aac84c321741308279102509865328261150d265653c8259171522c65aa89951291207640e88b1165526564ca826d134e0bec4d74995932e0bec4ca4b559d522d544b6c96d04e625a25aac2fb04f2269a54fca9f16aa2d041838c4e96ab0c4417d8b3e953f2e446a58b1c942f250454f49ef94f62e8c12c8b8c93ab09cc5da49c79dee26364c68313062a2caa4c6cb57063a2ee24c5c5990b36383c127498985d6326a4c3c2271add261601581d093070bc417785a10026093a4c0c98104da09cc4e3498193de09ac4ea494195a609b453646b591b609b41358ae4831715ac2bf818b08a61ad42ae862911a524ce2cf8940917f01bc0bb46b58ad6392229bc5370d6901ae1b4806b02ed21c60a6817890bb2e245ce8c1904be2a9a3ecc2fb05fe2f5a3e7c7cf0fb221740de81af10e121763e781bb0fb10e8668e89328737217445f839b0742218a4bec97d1302315c17d8ba093030c4c17f8b8e92ff2a6417f8aaa92fb318c5c88309189d25ee3318ae08ff305641d98e388fbf3ad43d48e288fb31f3c3ec81bf03621f7a3ecc7f903661f624b2c2bf008a1234086896492e716c401183e092cb026407046e7985a1b9a372c0190dc9257e2b5834892af34dc0c844078ca2101c326494b844e297249fc5c7050629ba49ec25b01ea0a543b083ef9af20b8a143c287142e22f21f5ceb507de0fac26448eb8d561ab46dd84e2918b335464b8377187122ce0b7877891632ee417e8bae818705340618dfe914b0eac45248ab86c617ca1a3c363068d16fe2df85bd0f0522961b283d891470a1444fc25d117922766ef81788ec714ac22746d7805e1b5a153c2a7055a2fea3afcbe3056231ba369c5c70da51d4e46286328e9328241068c6a8e3f0aec77e46ff81fa02b2258c29d09611bbe15182e28d930dd417146b39ace040405646258c06189231bc5e50ba30ae44cd4145840e05122afc22316a915561038e3d0289154615e827d1175150e2d386208a0f0ccc16089b889a308944cd44b38b2635aa258c5d703b911de303817d0b9e1c9c3a4863a88e31c946b38d38863705f4150c9750e4905f614b8e8080a70a5c30382450e4a359c6d2402580a625940128c1500a62594012802b12f6154426b84d509b2150c4c3817d1306252c150898d0636397c117895f0daa13744c4847908c6227c103830b12e625f419682f28637014c4b282a1131a25fc63e82ff12f90a8626b84d51d1505f626a805312ca35c40128433030232142a8854308ee0a0c30a4025990a25ec02989650aa2135c26a8543127e0a840af817d130e009410f82831296262407e831b130606046b8847709823a2c40886731319))) (q (ReplayFast.packedGroup 6 0x374c676831b05c61cb4394879508f609142c885930bdd0c6e14a829116222ffc1128a5c81630c5c66c828d0b8a2b445e080b104a6097c6a78c3881630c5c66c819916ba33945688021016e10cc66f841518e6041410985ad01621c443868ced1ace1cac05182e3011e024c14786531871066618b8cd9051a06640198c731d06095c56880b7051a0c5c66c85c5033200cc7418c39012628b463984df01fa0ff400c84150636337c2188ce501461bd437483dd00be16a401b8cef13c235b218dc28d145a066418b8cd90066060463984df15a203f405b85290b8a0ff400c84150936116c247872f088e0c6c20686f51ada1ba44f08b7716521b5401d8cbb04462ffa26fc1f90da9123e5168ad118e603f418b8cd9033200cc00c828d016e105422d872f06361bd43748b7700761b541138bfe8637028c047809305c630e41478e3283332b445168019062e336414685c5016e10545e08c7304d203f4108831b1782072c2db8cef13c22d6c3318d45033215b433e445b8032359c37687ff01450de600c8ee91c4a360a146c31719b202dc5688ce906f210cc7268cdf051a31cc082880900fe1e72146cce915a22f0413c828d116d0de6674831719b202dc20a8ad1145a00641bc80330b9a06041fe8c7301fa09cc22d8b11091e337c2188ce5043e169c35d8bff009a35b476a809905161852247ca2d15a202dc18b8cd919d20de4639827308b62c4407e85cd00660ff40c08019082a118405686f50dd2075c30a81f905162ddc04c80371daa35b222fc2530c29116e18b8cd90b9a00cc5688019016e105477486f50dd203ac0fc81d686f328b400c8415178209e463980fd04222bfc18dc7111ace1bb42e94317816e2b4418d85b9005631cc3168ce910ce02dc18d84150b722b44639862d19d20c5c21e8ce50b56126c01185230b022ad461c80930f7a15841bc8b11021a14d467682970c0e173c0be84770e461e546af878b1cee0f8c342821d0cde137a1bcc5ab01261ef422d8561004626d44db8a13052a1bd437887191abe11ec0a283e3048a05f45ff851b0c1233b411285e513361df4161853f06f2335218bcc7315a2337c247845f020a008c46080ad0b2216ac3788ce508f60c5c2208c388c5b105472685b112e609cc169875111821ef4077879f19be024c588862d187116e618d8ad1004602dc20a85230b022f042dc8c7304d2230466f843d19ca16b410987110e26359c3ba8a131cee2c44676810d0a692306011810508be396c05647bd8046369c1f0462d887a25946728cc719d9123e55a8c6087bb087c3ca86e91cee017c6c18ced00762c446f98bfe86372b4405b8c73082a28b41ee80fd05a633a4011831a8883024c6b5824517fe0a3c14a85df044e123c58842d3804609cc23182d312e50f765688c7301fa008c5e0826904221e142208711000a25d205bcad118e602dc1ee8cd91ae636840168b5d178209a43de8ce5004216b43888d67142618b45888cdf021a3862433c2530e811ebe08680868c6f30e4049817c8c4b18945e043dd87ba2b4401180b718e6148c2c08637156a30e412b87af19be133c074831a8f5f024c01181050c5a388c3788ce508f604a40be8cec8c6f2b440118c730a4616045e082690c4a1c446b38a13162218b46108cde8c5b041431680ac8c4b1e142d681f903f633945ff85bb1ba10f761ee8cdf15a233a423185b118e609cc01180b70a46160426780e9021a02b458886f10df211ec18787610c4a30e46768797025233946d58bff044a18da094c5d902511e5e5688c7319d209cc1fac28d11790f765688ce908c616c46398273004602dc0828e59015a33b437a8d5f12e6107467285d9116e0a34094c2331bed02de05b8cd907ea28b463980b719b235cc5e0821104d21e5c568801901fa33a41468aff0e22359c50980a31622023c0498c39032204a40188135096e092205bcad118e628b43d780b719d2337c00c80fd0a461604263847d07ba2ad461c82570126028c378847b0df605f4676848d162200e414a80b887bb0f745688a2d003231cc07e8bc104d208442dc81cb0e22359c37680a3000a024c02f8c391182184451e8ce490432b4400c8c7301fa2f0413482110b72219c05640b799be006407e85230b0209cc2d88463015a1bd437886f91abe1ba437d830f17e618946728ced098e11f42468b110072024405b80b9051e0a6c14f8bff19aa2aa465d821b0366256a3d7c7af0f2d1ffe0028b768f2f28b429185811cae1ffc4104793843e03f47008c390c22006421085ab1cee1aec3c9879717fe1c3437685ad01d62f04588827f1c9d1ffe6398ad101fa1ffc7284403880620223ffc41f0ffd395e5688a2d0a46395c6744e23883a388a72cc0ad1ad22682711c45f0b56388a5dfc5a708c62efa728ccd907eb0fd40cd8e509caf16042678cdf01fe1184404462d88c2117c6748e5719b1110e3168a3d08853936230846319be39262198cd89c730f1416a87ea8a3b3c641ed40af8a3a02ba719c27f1b6534be2468d2e9c5336ac5ff45238a46060c71089368c3318643d24d9d8192044a62fc3af07ad240630889e31afa0942447ced104a120be6ce855c9043133c66f41b5836a20640dd88208fef0fcc41781af0fed148e29185ff80b622322bbc577074a0e4c480457790e60e544474523926e317c67488650aee) (q (ReplayFast.packedGroup 6 0x2c45ff81fb010e337c22c80ab18722b440108105015a1bd4378870f08f6072c05dc5911ad502c62ec85bb0c1608b46df899b14ba34841ac40ab8122021c66f801b18e600b422c8ad10042041405686f50e1e1c6428f8b1101562ffc0fd8d808157176411685d08123029400d809104a62d541344091810e337c6398ced005a11640488c3915a2041404980ab02f9024604880a5003600ac74140ab872e1c92048c08719be31cc0168459178203ac5e0808719be31cc67680ab162203e4048852117fd02460438cdf18e62f040558b1101f233b400d85df1d2a08b44cd809107fa0b3c1078333197502466768c7316220a8c0438cdf08fe03e40168459056a3354568809101521bc46b386fb0ee61cbc05d863f07320b92055c08719be31cc676802d08b202ac5ff81fb053a2b4401081050d9202b2055cced003631cc016845901c230e4568802100a5021e00d8361014a00ac43380a506c2171c00d802b005a2b442368cd9004631cc22c80b119da182c0888ce50b560f8461c809301561ef437a84150e32021c5ff8145162204342468e190f7e1332043c02b009208942f2899b010e0b0c25c840687c3006c1b080b119da044467280a50b8e00ac0168ad108da33640118c7304fe25940ea8b11044a284c2aa8bfe816302941b085c7003600ac0168ad108da33640118c7308b2014c61c861104fe07540fc8225045e2ffc058829d049e1c7c0478b1101de3732029c09300a50d86052802d04d22f04568846d19b2008c639845907c233941b085ac87c30294016826915a211b466c8023003631cc22c843d0c4a0d86359871081c308b446140a5803631cc016845919d21e5c1b08ce50b4e038466f8ad104e604141f08ced014a2ffc10385d51b5602d4588851f18710f862d38cc71cb21e7c00183979ace02a2052cce918e6089452e85e51622266c15c8c39115a0292070cce906c233942d38c730f2e006c016845915a209cc1f080e119da0e5c5ff82070baa02d461c89651622107e0778daa872f08942f2899b116a0ae414540e199d200b400d879706c22b441f08c7304e6339422c86030b9e331c3cd879f061e36a423d87731ace1cc420f8bff040e0a740a2811d0c7a12c431d82e105c6077c5888c3908fa0e5c07480370132389c070441f805600b422c8049044a04a40438b1101d2024405443e1803631cc3168e4886f3094c0e843618f2e0a1660a801a825301143d74111887a04a2075cce501732b4408280210f4616b205ac605052239a40d640a58c0a35243b0403f82de2d2200dcc73005a1164516801b007e02d412980b919be042456882570c220294672821f084603ac58887011c9e33b45ff829d0dc903ae00c80910dce03aa052ca2d18e6006c01f80b504a602e466f8257130e2ffc2478205007600b4568801902121164242829d0e2e1c6c6d486f30dda1ca40528b7705ce023c048841f1b662c4466c82bb1ab208c41e340b984a6171c016845908da33645688257003a03f4308811119da1c0458880390122029437a86f11abe1bec5f98ce507c217645ff829b017211f420382bd0ca10446308802d15a211b466c87931b82339205ac03f003628b4639802d08b202d466f810915a2006405686f50de2359c38c86e908f61cbc088828519ca087c21182e916ee0de4030836100762c4465d8bff0883088c52e4285805a006c01f8c73145a02d4568801908b2337c08480ad0dea1c64378847b02220a1461c84410b260f845ff803b040a0a440ef43e18bb2182c2e3894b044e36fc690865106b30b0c2034285807e1d3c00d411195a228b46398ced090a2ffc31b8ced18e628b466f810904fe190458881111d8a11fc3f440b5805a11642368cd915a2007407e80ad0dea1bc46b387191abe1ba423d872f17e633941428bff007608142428ced016a30e422082910b26077a142cad108da336422c85df044e36f420a83e10b2211044f98c38807f006c5168c73005a11646748ad1003209cc07e80ad0dea1bc437c8d670f2a1c64374847b061e1cbc1428c39007e337c23a8d9f06b233942d3821f1d110d665688273003200b422c80fd015a1be418786f10dea1c643748d670e5e11ec1428c39007e337c6cf803308b62ffc01d82051d1e2a2c02e8359038a32ea22dc2270f390a1613986050882150c672403f88b209cc1428ced01fa02d4672821f1b3e0b8c174845b17fe00fc28f8b1088b7147c588895b053e0d8466a855f197502d637d80fd003217646978b110072024422d8bff040a0a6c02e82df036202d222dc5d90b8234c41138d210bf10a164d08485198e16c42d78bff19ca3364677822700661a82058cc73078e0f54457401b945a31cc01684591782006c108845b15a209a441080fd19b202b437a8d670e1e1cbc2d68e1519ca16dc67782850162123e5938cec816303f470080b118710a166398ad101fa09a45e08211050a02c467685d90b46198c4fb8b5a816302c41718b11051e34ea22dca2d18e62f04108801b005a1164674826d148e1c446b386ff15a110362d88b7c880710c46b943fd98e630e42c28e7086770cec28b43dd88060c5e2568904851b20344044199852217542f78775035902de2428db10c7902c607a86ee805b2b4405b8415062e33641468199086600b45ae8cdf19ca02c47418c39012631cc08284df18c2) (ReplayFast.packedGroup 6 0xc1416c41d587f215bc0ea864b0c8e190c0528263057a101c2e685cb1db22e9c14289e9011508ce25a85f483ab098c30b856f111d073e0e78e390fd60b5c3fd41cf8fca348c44b405587fa15f4044801b014a098c02a808b0ad21d740cb84fd0a06156c1f686c281170fd44548285011620641ed819107ae0eac1b7851f02de043a045c2d7119e0ae415f836080ab006c04483fd014a098c04585690a3a073c3ae84bd0322065c28085051a6200bc22b8d290a3e01520e7c61710320b6415e82bf0c96191c0ea8407046608bc0e7853d05b90b6640c88cf05b223fa045c01b0112098c052808b050a02ae1ed822f0a3e043a045c08907fa098c30b80a507aa0af415f864b0c8e101c0e788bd01160b8c05543d58112006c1fe826307aa0292211c25304950f562be82851032233c1ea86bf13c6147c32981d5013a08942ba829b1cda19e458743d587aa08bc28f81d48157206426580aa88070a1c30b8b8287fb022400d83f984c60e64134830583de0c121fac5c10dbd0fb615e8a7287a32b240778b06879f15fc78a43cd8a2a34d21cbc00f049908b611687fc86c303dc585820715e90c162bc85690eba13f40cb855b14e50b6e16d8af905222bd2171c22f07a90a6e077829b15010b6e14a8b888213042407e8aca84af15d433c41ef857a0f5a055c0ab144a03e44ed408985c6095c00d80a5011212fc16d851d03dd0b6e1cb8d4a83df0e6472984bf03de31ac34b8c710b961a7462d836d1c8e36520f7c1f90d6231b463786030b8208cc11385f514122f8c6d6803b03de098c14782b106090a2e3308dfa84af022400d80a504ae0a2c1b08c6a84af09a416d823104ae31aa182c61915f50b8e044801b014a0b8c635830506c10e5e34b8c710eba149c33c43618d2e255c638430598d60c1428e825707310c1613482578d2e31c42e5825706fd0b8e0448c6d014a2a74491846308c2319c2018c6885b70f6c62d83cf11fd0b5611883da83df175c6b140ad806611e2044c01b014a022416a83d1078a11640f780e90f86064408c83d704d217341d783e10f12233c0fc822305d202dc054c72b0de6000e0548003015907be0f784bf10ca35c43e141ef85b60f4413182e303221b5c0f742db87a214741318223045e09a440c81d501320b6c1d788cf020202da176c3af119d0b6e362884d039e37aa16ac3db0112006c16a82db073215bc58f86c085b7156c3b542d580360a1647f86d1126d09ee28485530d8102463568dc909c607ac0f383ba8117206416d88fe8113006c052809100560a1413d8e530116350c43282ed0111022e13d8e53050a022a13dc285060a09ec74688a911fe0b5438e83c706d50c1617183da85db19740c842e384d23afc18242a39c8e37d2142c22f07b608bc13dc8ff072e0f344918dd71961024600d80a5012209ec13183d107c216640878a6b07ad09ee048827b04c602941428e530ad206444328197005e0b8a142c2a3003607be13488191d7e07540f78297115102461fa827b0036029404880e9078a07e413183db0a3a088c01e810f022a06441eb819b1e0204d415d87a50492211c12988cf0d0e03041748037098e1cb420a86e9016e017c51386971455017e00c805e816f2b3c14e8a8081230fd428e827b0036098c052881904d2075404c83f9047a00f4176852907da14ec2e6828513c204d451b8447099611f404880b70d2e289a176c2ed08fa0d821fcc22307b50fd600d83d187a223fa1e3c3b50fad0e6647f86cd12750bb66b984a50992336c66b8acb19ba0bb4210839884f7029460a80a504f60a2e36b819084f7029411883db07ea02941188227051603a400d83c7086209ea1fac0a504620f6c1fa40e181c22fec14d8b0c87eb006c14580e9014a089c1188d7304f709ec1e688fe84f7286c55e827b196e32c45f88019090a38f4056428b814a170414583e19bca06421b0cd73099e0d844048803102a12a45658cdd08c6335a1b0c091139e0414176409181fa2b3c566809115010a2e052823105160f6c1e3428b814a08c41ed836084c70a2c13188bc878f08c400d839791fe0f344918abd196a1184659436180360294118822706c238241cb439981fa0b4a1cbc4c90aca392c23e8e6d016d0d8626788ff08620f346588922863703f451440b799ce33ac3018a2b19d602dc5fe42e3830a04fa045ce0901150b76736867919c61a7465c42a39152206416e88fe852f0a5c513820713e90a5e10f820517f10a16338825709f109a63e5893a84af391c34486c0823b27fc51489f505220b8439687290e3211ec08e422d8da2205a0eac1070ead05165da8297052a2c32088c2b507ad03ae11483da81c30a741518af481731a5c63840b1882a0fe2055c10901ea2c22052c1f107e9024630180b6805b097c0164087805a1b6c3c2402d804228ca00dcc73003602940438cdf012202ac01585c701623394016825303aa07e4112822f17fe2b4412b81050e022c440a2829b1b521ca417383c7057a1d0a016cc73010e337c0588ce501560244052801b005a11645688105017230e418d80930152359c39782e303f2081c10e8bff1976012474d855f065a231205cc5c7005609fc38081d51622089471440b1850a02ae1348bc118e602ac672808719be00b422c80b881572f0405280910156094c59340ab98e600b400d80a50122))))) (q (q (q (ReplayFast.packedGroup 6 0x15a425f804481e7060c0798d348573091c05042ad84f22e5212fce9d059d054e4a6825f12cd03ce0c981531e3d021634086b106ba03cc02a80850d52249c4648481123d021634080850ae20ab431c891c810b15c446340458306385c0428009008a0f32156c5250d021a9c33985368553321c1358ae2854f00a473f429d9da619e40a2429b853632544ec429b820e03dc08089c4852f0e941d1885e850f1fdc43742399a4a0c82116c99d12d625420eac89b10a901c60388101020e2732090c1211d2e2352090c3a502410516510810718c504861cf8862823b094c1c540f3920e39ec48740eb8cf21fcc5a78f2a815319e47378703192101c650380fb1535015641e884b1bda210200dc01b00e202a402a828507b6141c1eb405581e603ac05480551a76228a079c07104460ff2075c28500e202a416083d6815303cc08e80a900e203ac4cd895d0bca17a4090871d1d1a051413d8ef3010622e418c412180e203cc08e80eb133617944ae80a91d7e232c36586a505ae075208ec1210509044619c833a81d70a1403880eb01e702a4079881881cf0a3440a40a9850a039c0548071022209a475f89b8822301c408880a907f1039e03880a901e2015430588a30b8e039c08e822d01c23a32116c5e50ca2266c770411d81e233dc45140f185720b8a073c0710152015430583d70bca3974161864e81c700745b640a980e202a41fe40e18bca192c1ac40b79b4a23da054c229021d01c603882848117242c4888921093a24a2038c0b700aa01c40458eb9052d022e1f6807180e202dc045881901c202a428f88a281532964071408b81e2228c28f811280e304841348055016e01c404583d7055a0ec46f480a9052d022e0388055016e0484156860b03f2022c22c846d07b600f426d80e70476228c4b288cf1032092c129836107a20a6c5f28aee81f315f435f8a7281cf08bc08e881881531d3c16c88ce811701c402a80b702420ab4267853507b600f4294808b047610cc3c08a3b0f71022e11782a880e3015405b8121055a01c423780a901ce022c16e889281cf02a405b80550c16048403884b90ca2165c1f040a984d202dc02a812100e212e4260846f08da116407482ad078a15f40fc83db007a13541eb86bf1202228c1d8822f021e039c3a08253119e245c14e80f901520ba2038c055016e0484305828700aa02dc1348121055a191403882a700aa02dc09082ad00e212342e38ab505b208b444a407199ee08ec11c807b00e20f5c4518653002602744188d2b0f0228ec18042ad8c1617643c38651091a348451e42a9956a0b6407987ec850f1fc4328412198be09a207fc12105dd03c61ed822f0229038607080ff01e109fe01581d6845b0f8404540f995020a4454640e181f2292205bc055016e18441348285050e09fc0708d3b075e2e1436386c50a061a342a382a7007a243411642a79152366c04540e1850a038446782ed05a10a5e04588a8850f0ffc1d7824a845b362c42640f195f603c463440f9953a03e4565411d854e04741fa4085801e02120b6c00d05dd04261ad8f210ed503fe08280ef1611038e07180ff18d2042451240ff81fe0414504411d82020a9a071ca9d0212273a05bc8a3016e0a1452c83f8816f038c13486b1023a0a5c11680e9050a0f140b680b6845b038c13486b1023a0a5c11682a9057e100c467422d81c609a4358811d052e08b415f831b01fa0ab44ff82e7144d04765f18c1318de28241438d76816f0a5c08e80b681c7228c0718431050a0b54454443180aa07e46cd85fd082e1fc2201c2ad01fa2062071c8a301c608c41fec3db05090c6e18d8ace81c7015445185c704d2213414288e1075e038c46743f987da228a173c09304b211da08ec2e9023a1cb438c82e717f630dc67082910e950fb602a85c707c10b9e7008b9082db05b4173872d0e322e2c12c8ba4857f2b3c5408a8d1aee273a14ec3ed141105b60b682bf04b20a7205bca9d016e2a021fac107139d0a765ed829d186d0aa61d782ca82db2f8c60982a918dd022e0458be3165e31aa024c04902da0d940ba88d8828b051461a43ed98ce108463543978b2e16641cb81f287ab188c2c8862685db0bb4134436197262f9463340b7816e1b8c4e78485159d0a9e1538a0885b703d47324047808e1e3216cc2db1e4d0386070875e854f03ec54e42878e92081c1028a2680bf00ec02f40f385b2292407989ce81c7170436f85fd054e0a1c76083b101c50c162a38e1c85c717940f9800f0ca50b767688652855b27fc1568a2885b303b407d89da857f2b3c54082a915190ac62ba867c855f3be436242ad855227d2153c2ad054e2fec1528c36855b30cc66982a917ed0a9e15782ab17b50a1e1438bfb17b60ab457a4287850e0a9c1548b0c850f30dc1588af883df0af409840b98ffa1b3440d40898d9e244a02ac0550036022414381ef050a09a432383af0c96190c20385c10b9602e4635428783de0a1c1fa8c6b0d2e31c415f865304c50afe00586a0850f07bc14282631332185c16a8c6b0d2e31c42e5825113c6027433c8e470ae907be142828703de100a0eaca9d01da2bea055c42105a5022e04581fb040e2eea045cb7304262fe202ac089003601541fc81d5014a098c08c82850156022a0eac3f903aa192c3238643014a098c15e84070b9a1f0a0eac1d504c6) (q (ReplayFast.packedGroup 6 0x2642248dfb032604c44f085970b7a0fac3b6864b0d7a03b445481c70ef205bc01f8083082a03a40ae8a65040629820aec3df173a10345cb40ed80d237ac2a3855b032622f43bf8099001e198477c805506d20b0401e823b02ba13a42a68413009601fc073828d154603b440c43eb8262165c1688ebf03ea08a41eec29b021e2062145c3d904030f4c1e280691aae1dfc45e828b04020f74458825687bb063454f826b04da34646ee4201878a0a2c03483d30efe22f44588a6707ba063c5278a9f05fa08021eec069117a1dfc1f0884707410a2e0348ef9075e0a2a1e2c77f00d222f41e283d307490f160348d570efe22f41e28a6711d20c2c527818f031a0f741f0855d137e25a4139894887c3259c4b5894687bb1dfc0348deb013211241ee83df172a0f4457643df80d222f41398bc307a22bc21eeca6d07af29141e8c19f11190f1603488bd0efe0ec61d8826b04f2321c1848c5487630ea453a830904da2a621d4cae304da2aaa1d2c97d17962d0c4ea8ac5061229a21d1c961189d0e7e27d887c851b01a445e877f162a292c1398afc81cf0a3407384a1094e2482146c929051a12b448d439997b209cc53e4395982e2a4214ec29d0f622e8213acd570e3e37ac13a438990ae36d476a4289851222f20cbc055032d098e1d488df165508f63a28262846f08f4772823686df224403d8361826604dc72242ab983a322c1558c7684ef021413b891e86bf1b6c016435b971e2e841858b1c86b3015471043558ad201546db4347865a07fa19dc26718390afe2b582e7057e194219cc6150c010c862b5890c862f15ac7354301909e24e40a388e2842b08541ee8814842b0c5c4ac8910835f2c040d780f501fa29320f6c339110d068621388e480d30e2403483da82d31c1412841498236145a0a0cbcf1992085451f410980aa0f6a034c10900d20e240a0873b04d105060348f05078a066a084ce53071201a46dc873713f901a60a48389028201a4212826880d305040a4836306ca01a442c88a703662092034c35b071205246428363021205040b48149078a01a40cdc059124505060b4835b071205241b1836510ca350c32e803f060104262b6819b1e02065c773854f0ab604240a08901074e0f5a084c13506c61e743508de5002a1bdc3dc859902b6140c12883a703d901a61b2835b0cba0e2464283630ed60424034854f1a52045429985fd005e12e42df877882d305240b4878f103105a61b2885082930c840a4838906763c041ad813506de239444681a10836379a0a4c33b10ca05a444481691d0a05220b4c16902930c84427814910450cee19089fc80d315bc2608068867306dc5a743219ca60da41c4893706420d6c0b7830186020f5a190c819036e22320b6c4ad110104ae0b6812a86371e0417841ff86420c6c0ff8dc6864731dc51880fd15a90c8618d89f103f627ea18dca1103fe2e8a0b4c1b302d10c665f085c11735052e0a5889c8313129c47a414b829a15fc0c48125034a0bc4065859f0cce052a180cecf021d0bb62818689089d0b9e26a895e85c720ec42142dd958e1a6c574404986d2012207cc2bd01f1014e12c805284cb09cc13242d986ba209a16bc0550321062e26a818a829713640a5420d841a1aea132c26514c50b061d38346857f31f430942ad841a1b9214ec6a313290a5e1f58f06850f325c49d41bb9bf615720dac2730559051635a88db1b0a2ab2097c81310ba27ba085c395052d03ae0e08818816f15bc1a48770815301543e74071819a1442031c2591895016e3d0810a80ab394c428886500e2016c02a893080b712f440c405580b638242c0805509860a1c44683f3028602a448b8063125502a64328e6c80e3016c02a84c31ca601c44464063836a018a02dc0b710ca02a478d849b097a350c729814501d63b4c439805b11e620cc476812f11ee23d40a18d13036b1a4c20040eb816e394c0758850816f219405480551ca637e41b68d43028a15a40c183f70cf206d47698827016e32fa0dac35d1ca6219405480551bf20db46a181450ad2060c1fb86791cda248c4988ea3122d02a60548e531d9a394c0da40eb83622232054c569028a01546fc8f1b1c1213243ae8c2f09fa141469a84890d560bc4729836d008a02a4413829d0ff502a61ae8e53015206ec0754085955a021464442af91760aba097c8f7025e20ca0d7c9df13ad02e651a89d708c62902042c46318f5015602a81450706021472985691c120e242c6886509ca126c45e8819097a21444958923122e24c473683df0896119c097835f08ca09e41914085835e24ec1cc88ff0172060c2b4875d0a0a06940c98127019212f40d3838d0a5a149c7298145010902e63ae81830a5a05142b4852707ee015433c80b9169e17b467f41af873217fa02ac8651ca60154038c1af10a1015602a8e090ad222340748db9008a27f44158070850f051449140559ca60154419839910ca0154481805511f21a0407480550ae205142c089250d020a1c3ae81830a0a149c0d3891f071a1eb43e3877706be1d6202ac1bb0ad221942c582d7028a0d74429868100a905162b38ddb0232206442881af111a0b044328e6d0cf21d742828db903060afc0d3873d1e060d540a242c18582206216bc6cd10a50b06160885085ab0ed40984121903e0482160c1bb11fd0a1e0af8286857f) (ReplayFast.packedGroup 6 0xf4c0c381f90d8a03c430b87791a3a05bc70141d1807e0d94037806900aa018c1e981f91ab20d142418b57130a074c18283171c82165c3618bd304d239b418c418783f214bc2fe406f83f201a403785fd00fa061c20b8e9e830f07e403780691ade07c2037c1f900d20744037803f03f201a41818779056e043a037c1f900d208f444f403f87b60f640fc8069167600fc45e81870ade00441308d570e3e11e4794810f00de10dc1fd81fd056a0e5a0dec1bd11d107465e881d086df165c2cc824f001e07d20f8c1f111790d2e14287d88653042c450887685eb381c47d42f39d1a2072160c5c31a8d0ace02a857d1d1a19e4120c241136504166648bb918622b1c6678cc50426041470042b19746319417d8c58855f2ee41c08cc084cb3a343ec425d936625c417d89ac848325c418989c2847f2f241898d0682af2e8c63283131919037602a892e802301a46bd8a3b002102762ae83490afa1932041c97112aa09ac4d2401180c601a42b78083002235ec45e812f1016055c0c94083802201a46bd80630e9e171c49f862f0c1a183c03488bd1d4a15bc04e87390106096457480dd14bd08563ec8a1f138d055e50f87d882ab15ac51d84f681bb0c5418583a2813b15bc046cc7d105d020e012855d176e351459a401180d235ec45e8a3b011a020c1cf805500c601a42b788bd013a071c04682690afa35ec21782f118fa351417a8a1f1b723afc4778d871e5a004400981550f6e171445488ab0eca194406e8d2102ae2294299415780aa09a43d585571d7e018c591848b08e5020e02a808304d1027602a8269010602340348d7b07b201541348069117a0eac1d788e505e2233c175824116fd023602a826900d235ec51d842f117a1d043a785c7127e003431788ef1b920bcc30586c5166a0ebc12088ce8107283463c4077917a0e2c12e406380d2015401f8615010624dc03b8db9111a018c1b183d9075606cc0db885113ce349c134808d11223b1c537802f031e36340998d250a3234f41a5408d969e08542678d0680c7020c0318069007e18543bf88bd0906055c04e40778106018c034803f0c2a1dfc45e8077011a120c04ec67104ca24c2046c069011a0f4c041803f0c2a00f41b487b90a0a345404e4077811a0f4c0348055126e00fc0ab805b06d201da046c06900c62394175803f0fce015449b80830c2a1dfc1c183d9071a0abc11f81571aae265c38f855106f60ebc1d68747111a02340d981b710a2279c1b7881106521a94073851a855f01a445e82ad8eb60aa412d826712fd09961328a79072a1374528426584b6099c5b8409d80aa0272041c03f00d20d146c88d8f00160034035808310a1058e0b182a905fa099459942a9966e2a220b1c9a704b6099c17e8a9881071dfc01f806300d236446c7802b0b9622f40b189a70106099439a416380d2363c0158d91117a020c0b0c16102c61cd413989c882c7096c13389ca80c700fc03480631b22363c0058345001a01ac015877f1aa20aa40b18069117a0f64125871f0536043c3ea42a980d235446c7802b068a185445e83d30462088c04182a90519020e0348d8f0016020a154c26d04f20ddc5694279982e096463a8be7141e320415280fb04f109b660c8c3f18762f745018c4504da2a4a13cc4210559018e3bf803f00c609e41548069055e1f9c472867105d639b465442af80aa09a434780b2855309e40318069007e1dfc02a83d3045a1f9c1d5826884f300fc031877f04f10a6614c875a84f301a46c6848314de1694772805504f209a403488bd07b20ebc1d5899711ca0bac146427980d218541b1822f044623941758c55193a2adc50a8ca517da008c080827588420832031c069007e18543bf8cfb04f233341e98c8919e6018c118822f04e9092e3ad828d05fa092a116c22d0552323c1858cca855308b418a82fd19510a6614682ff190e2b8c12c8c48851b315455b8259184909e613c8d0f1b223544145cb6905fa32aa13cc31505fe2da46c68caa80c701a445e815700c509d61118ae514823424605826d8202108414c82ac80c7018c572424b934e2ce2116cb67169a0bfc5a942039786285c1358c7480b701a40c181a91b72112413a818f00b508063998ddc837b0ea413c82a882bb15042a7819281ef2edc4b68948807f01a43bf88bd028a01a407b803f1306262c03882d5169503de3bf806904c222f2076c7b30cf100fe03488bd0efe00fc130409d926e01de42881b3111901c602a8268807f00fc10083c500d21dfc45e814500e20abc034824b0b421664124809d11763bf46ab805511960acc158407180d222f43bf8145007e015403880ed02ba299449b88190b0603dc08381bd036e29c4522898110a2223426780771e1505760ae81011031057603488bd0efe051402a89370b062e642658c1b04d103b603488bd0efe00fc6ab80ed045a05741358ad9133e2eda0aec069117a03b41168d5712a62adc1838bb714b503b60348d57117a09e4136894d1532253c1838bb714a501c603483c500e2020e423824e80e301a445e820100aa0264087811300e2020c0e388a881070804041407180fe01c2041c77f013211240418113021e023c02a80ed00e3131c038826881db03a420a843302b9020e03488bd14ca0f5c4a0403f851608041e2877f00d222f42a3855b1df237ac330800f011e))) (q (ReplayFast.packedGroup 6 0x133a066c31b0062085c11b806900aa1e043f88a1f1a8a1ecc6fe816d0582161c74689c7065a0b24165860b0c9a033424680da82db01541da832b1d1a21144e3414d99ea2f1418e8b5e824b0b2c3698c9881ab03543c0886d05e1036e02a8e8d15b631fc6838101169d03560b68031046e062406d40cf8afe21b41b682d9136206a203ac0cf01aa05344368daf024a05ec0bc80751c6d06a640e87d911a62eda06dc0db019201542658bc919460c244228d0683130154213416d80d208dc2bf8e05030638ac69a81a90772142c02a8e8d06da099440e85c3031e36220a3cbc916c60c1c651411b863a2d4203ac07506d501ce0c18072811715b42948c92806300c41fa40899c6e0f32018c11b0372022c0e087e10062022c02a80e7023615bc0c181bf10a201ce71580d5019e0fb2018c031093601cc06d84950a26125a039c073023606e4045803105723b040b687dc80e7046c0dc808b0062126c03983f5095a022469984911a3e03642a28559037e1f343e2819281130fd424f84ad0116203a039c11b0372022c018849b042e01540348189036e12ac2508879121201cc06d8089122a0b3c71583b31072051c46b41b78116046c02a8817031306e4256849f095220043ed80db1c5606fc3e8411b80d20154018808b0207046c0818a1c823724dc25687fa820724dc0818ec111e5040e0c487fa8117126c6ce8113111a01a4066842f00aa06e40db852f080500c602a808b042a01a4746810304be192424d8237056611441cf856f08e61b6408d8ec9037200c40c9818305731f84257887a806315bc22880310b1204d41db82b91b96124a08dc4d70ade11446908f110eaa0fa416280d9076e34a41a486650cd219843ec8193023604cc1a789fc856723cc0dc8883093602f406d8e2b037e20fa081c25f00d2022c10a849b00aa3a341598417017a036c403810318010ace034849b042a015447e84510566036c0c18ef0856706e4157c0551115097e02a8937093601a425688ff103206e46ce888c842b022c10a860b0fe2193210ac08b0c1619342cf86af00aa24dc15782c704be0852157c055126e378410a425f842e022c305825f0c9a17942f185d90bc201540348e8d08b2126c11b80c9085e258c27782b3022a14c4282841500d201fc21a834d06e20b640fe82ae8567031421f844707d201fc03e84b706e21364159880508d5085649584a7103106de49b84bb11e5022e325860b093608dc02a8069036e166c0c885c3084a022c073807f00fa0a141b88214836f192c305805500d2375447588d1085e10c44398937036e100c29787fa886301a432588eb085e04c416380550372126c49b8885094e06fc3f08c2d10a110be02a82f5037224dc43d84a31109109e0348284884b0644221808a882f015443f81b911e107b60f680dc88272de458d830b16dd100e49b81b310a11006126819287ff078c16643fd86660b32063c0a1018d0fe609c876287ef30345bd830917dd06e60dc83f480f701ec72243f580aa24da168c3bf05a10fce22f847887db36bc0c943eb908e07421e7c24708f1013e09e84d51daa0f3402783ce81e703cc08743df8cda04b444343db9c8611e21ebca79190e099c55543c5981e0a341338a9884eb16ac13a43ad9576297c1858ae887572d1c62c830b1919065e2ad8547032d04ee0dc893681d703ac49b8e5310ca2122075c93110a22ef40a8813b01d623fa02cc05911e5094e12989dc80ef094c03b42b9857222f219cc253067101a603488bc8753094c21743a384a635ea1d0c2530a790e7e2d188bc873b094c4c2439784a6262a1cac2531b190e3612989968317062c45e438b84a61db21c1c25313050df612983a086f7094c6e0436f84a61d4a1b4c25312590d561298482868b094c31a432184a60d1218cc2531bd50c5e1298ef88607094c30d42b784a61312141c2531b1d0a061298d9684fb094c6b2426d84a61c02127c2530e8909361298d908493094c708424784a6355a11ec629117908de14188bc839b073445e41d984a6076210cc2531a39085e14088bc840709f445e41f1848e22f20e9c25304910746129824e836b094c12641918c5622f2032c93700ca206449b8e5310a20d543c7414b9c62052a0c3ca17036a080a0a5c539029505de12c826c828701a46ef83ad18f1050603488bd0402293a08cc67909da3b8a057c0690c2a24fc3a280111af6055401e40659a86245c432811906aa24c4032803f1276248c44688510d02050c0574065897a24aa01fc03f06d2019201fc03f115101961ed817700ca003c0a08137026601a445e8de3021e0924026823709060044130417780c605046d784530282063c09b813900d222f40088f2908f235c41fd837d04c2262c1d24141917e05dc03281910ed2018a078c0690c6501be0a0806f042e0864511406f9bde2ee201fc069007e07e4078874506ca01bc02a8063030e22f40e88269025e1844405862f1c060dbc45941d181e200fc03481f90e8a0d94037806307a6061c2be81d10d8a1b0c30585030a12375419080691af628ec03188bd0ade3c3c7848a8f053a221c1ce88e483a307e42a3855b1c063a640b781330ef2043c25b89b881e300fc037805506ca01a445e81d1028a09a447281c701e2151c35589f905d6299a078c069117a00fc03781d1028a0154134826100c6) (q (ReplayFast.packedGroup 6 0x25c025816b02e601a40208191047a00c406a846d06d604441cf864d09ae1a2c06f411180d21924205820b1e2e0202070c97117ca26ea06fc57b08990356234857d1b76191c6e484d7176d032604b804b02e600c4020823d032201a416185e5073e101c26b857b091604441b540bf813a00c404b804b008208f40c8823700aa01a4716823b05861794162839f09ae02fc0b9816b050a06ac07084070af6122c28b86670cbe046a05fc09700d20db2016c093005a1bd4378870f08f6072c2c88244813b01040348191047a012c04b809d0062085c06480bf03da353205fc041032208f401880690096025c04e80c9042e02fc1b6837104560b2c1d98148817f08dc0348041012e01540c8823d0096027474680310192085c0b78173017e0d9c0bd85f700ea177c0ff808081a726b44b88309138503262ec82330c9902fe04b806906d608ac0208191047a012c04e8173042e0b341658075077d02762be82d51a9a0dac1b6813902e605ac33c86b90cd609ec2f885da8063025c0258041047a06440188217046e0154034809d0ade063406480d30afa375416a80bf0232258c33c8d1712860db2069c45900aa3a340368bc915b6310c63f89bd11a60084029834912c6193468240c9808211640188217046e015403480c91d1a2f2456d8c4318fe035468040c98096010404e8097032201a416a80c90cd619e409c836c819301040c8823d1baa15bc04e804b006208dc0348dbb0d82155c23980d309da19d204ec04b023e025c020823d0322085c2b7818d18fa287c6a688310b3e19a40f68349080d025e025804108b200c41478217046e01a404e80c901be355404b40df81be2ec462e8abf1856035466140df81be29c45cc8bc702020f2c10e800306ea0b7a06fc2fb18a62acc6118ca101ab0d7c2d640cd80aa3a340f28bc9198a355417d8ca281930104025823d006208dc02a806908d2032474680cd012e1f62066cb9f1aaa0332064c04108d2012c11e8191046e01a40c6805505aa04c46a6834b0afa0a8c35f8256813b012c020818d047a064411b8069013a2e7c6aa80c908d203342be8e470099033602a8e8d04ba06a2064c069013a012c6aa8031046e01540648e8d19462f2417d8cc48193012c020809d00d228e45cf818d0ade08f40c8857d1476167c33083490aba032402a86c1080e23ac16380cc819313cc33c409d8082012c018823700d2025c02a834a812f063402a8c7d143e353433485871d1a09040f2804d88de1e9a025c05500d20a14020823d0322085c11b8069047e11bc234804d034635fc4e3804b0b3e135c3348097063e027204bc32d05aa0cac6c9404b808208fc237846d032201a411b8217047a01340d18d7f09ee271c02a839f15c217842f285d90c92178c164804b0afe032426682f1065e01cc1b881e700f2145c26c8e3680970bc427b8055065e012c04b837101aa38b204bc179021a037c04b81928097079c0ba804a83cf01541b88533087638b20d1c46f08da015440e807d0cee167c32f867909e21414295837106da0b540f1864d069e12e41d987ce809708ec025404d808208fc234846f08da064410b823700d2013440e807d0cfe2e7c33b86610aba015433c871509e23574295837106da078c0bd8e2d0596068c06a404d808208fc234846f08da085c11b806903ce167c26b86690cc6199c36089c703da097c16582cf009a2f4c1b68229006a3aac694855c84bf0efc2bf8eb283cf01040c88217046e01a41cf8677138e07b457081e7059508fe0208191006208dc5e48b63063a0c1c6838d7f1945085602a8e8c83db0cb419582ca83cf079c1b541e5847e33120bdc3fd059d024608682cf059a0ffc04883be81b738b41b840d980aa19e40f68e8d17c2020206ac10d0f9d02466ea80910d81033608987ce808301a411b8031019a010442280d380aa02fe142873e80db0154746873e80971de4040404181aa012c51e860f0082033411b805500d201b4265893501b2034c1428daf108e01f2036c04b11ba01a402580cd046e0154142806d0b761fc43ef87810cea0d8403e404b819a08dc02a806900960354422828501b605ec03e817302de10a411d81e50fa6043c05f8dae82f7211409640d581aa0526034812582f621d441181bf055d036e42287d88097010410b804b059a0b3c066805500d20a14422823700d21f6419981488097033411b805500d2012c14280c5908a01f2040c85903722262025c04b00aa036c066823700d2049405f80c51daa0a143c08675010106de0df887482f701540dc8835036623f2092c18d0f020154265857b011619d4142808186e21f62025c055026604dc25b83b7099501063f880cd042e08dc02a80690c16326451e85c50b860a140258df3058e036c2468535021a19340928041010205261b587d881031a3c1a7404b9932170c06680d5046e0154034804b0236192c26384cb0fb20dac1b68081021d046e11b806902d901f6131811a809732642e180cd01aa08dc034807d04c632642e1860b0fe21e0402a818d0096099432686af0af6121c5db85751cbe270408781ec80fb32642e1860b0fe21e0408d804b0c9a1abc4d689ab090e2eda025c18d0fe201542be868f0c96131c265808b021e012c014807d087604fc26c814882372ebc08d8cae82db04841df8cf5178a0c2464d40db8d6e) (ReplayFast.packedGroup 6 0x18645db407f823a009a03ccc9b16be0bf465e407582b203fa036c33d03ed019e20e85ab1181010607e80a2806b0ca4085839103722182016c35b005300a459f8309168900a61838baa804f08dc020802d031203142b789ed00d208dc0c4802d0082009c75e807d0b8628ec723865f0d8615da013c237008200b40c4807d173e19fc01a802900d2009c4228a3b0cf2051c2b7865f0e2a019c2ac818308e60eec21784e707e20cd428b84111a51019e016823700820624076807c808300b401a8189005208dc0348c7d00821e44033832b15c20ef41e1859f0cce19a43c080b70d81019e020814d00ce38341b6832f034d019e020839b0662019c0c940418ab606140c1831f024620c419886c30081019e2a3856d0d860b04020c041029a0f24194405392ee072a028cae114ad01065d18b47063a3232013c027006900c65d18c8d06123162016c041006235340168127006a0624014823700d205bc0b98051029604541cd83bb178a326c1848cf5004f009c42240518312015433c8e6d191a2ba46578101102206843f7404180d223fc4288055037e24da018c031005a01a40208ed301ba07045a74041806a01441b38069046e062401680410cf200c410b8055189a32345eb8ae90126040401087cf0146056468a86f50de20ccc387847b181a02ec6ec405180d200a40c4802d0cf200c473681cf1919013e07d8a10809731f402740418cf207e41b8816f1cda2f82018c02d031e063401a8189046e01540348679006204cc08f83710082045439f807f024a02f402582f48083136411b81890cf2034c6c38035004e05246c48df901e6032c11c4031805a19e40348055031a00d40c482371caa0454087802700821e0450f80d3006204dc1b8812502b2032c68a84c7066e0ccc03c842d009f26ac4b78309138100c609f836701860202016c0350312085c11b8069027204f409a836d06e2013c029803100da01d41f38027005a014408a832b00ce046439f40758afa04d409e818d00aa1e04422808b098e287c028873e80db0304063403180d204e401a836d009e014c1b88135027a06240148237078201d401688450f02287c0298135027a063c0c6805501a6022c64980510a0601b401884c70182043a016c1f900d200d40c48217046e11641f3802700a204545e48c7f15b6310c1148ac3005901d60348139006a0db40278053026a04f40c7818d046e1414287832f02b6324c1f3802702320144036405382b20e22027c03500d204e41b68055026a04f4014823700a637e40ac8d151a6a034419b832b02fe013c783806d0206039c277804b809624da027c84509d227dc0c5804e80a701a40544051893610bc0608112809706fc1714045826e36bc0a78e0a806b06240148217046e01a4025856d006a011402687d90cbe28ea026c667143d012e0c48217046e19e44e387d902ae09040c68c7d143e19a4736878108d633446268bd719fe2ba422c820f010d00d602a856d006a01140c6804b0fb2055c1208a1f0cd215d42cf8781057e0b9c234878703ca04141e582f4809715b4022818d09aa170c4228e47147635fc27482e704ba035c2ba804d0d82114c066804f085d01164e3881d0f6e35fa01ac035138e1c5442240358ada14a448680350cee27e43ec4035827215b4294890d09aa01543c084ef1d860f9c723825d176e114c02787ce805b0084016402788da116410b823700aa01a414280350cf201040228e6d19fe31345eb8ae90f0a024c01383810e161c4420a847b1ace05f40538d1101d2399c73e404597462ab460e808718f5010633c8055050a07e41b8836b00822e8c646831d06122d1c62c816f068d010633c8e6d03f22f5c5f082131b8a342a01ac06900aa0a14237846d08b200a411b84db006a13fc4d2897101c21e0c10881fb03f2258c4a2899b12f100d626a806900aa0a14237846d005208dc01a81f906e214ac278805102de07fa01ac46d00d200d44f38370806b01a4234846f08da064411b804109ee055427887151c8e14ac3e08d5d06da01540c187cf08ae00d411d81e90ed1010609a84d509b601a402a828508d211bc236819108b2085c11b8139176e0db472387830a02140c28280411b9207ac34886bf0bd608d40228be5171a29ec5ea8b7b0dc227c2020c46d08de064472387830a0a140c277806902720db426d8055050a08f422c8029042e08dc357859f126619a43c3803104760ccc68a87cf1b8601045f2804593a231ec6208cfd00a62b5a020c28717a900c609c8229069e0f041c480448053085c11b805500d2010422c8191047a012c04b803108da11bc2348075005205bc72f818d013a04fc26d828506da0dc43fc82d503f203845db86af0b3e1f3c6e18d2d01210276025809700ea05bc020803108d208f40c8823700d2027406a83c706d9027608f805500d23a34067814880eb0104018846d0192279c04b804b019205cc05f809d008200c4234846f08da08f410b823700aa01a403a8133026e01cc7508e4501b20e7c26b80a1099a11142868bb70d56234c746816c814304dc0998499076e02846d740d980aa102c266840f076e38ba03ac237042e02fc04b81ed00d20104064804b03220b540bd817300ea0d9c0998137096e0362064c09700d20db404e8097046e01a406d40bf812e01a405f8371046e027405f80c90ef2)))) (q (q (ReplayFast.packedGroup 6 0x4c41cb85c50116050c0058e830132003c01880a501862f14579819f10d1030e1358eca814b2aec1358bae81170f4c1b287d70bba0e2c04587b8801f016c63c808d07a604c42dd8597101603c42b7819306d2002c7418013001e239417580a5007a39540fa87791151029602d80f10ade18441238c79011a0f4c1b781310b8a16ec1cb859b1016064c06b812706d2002c741808f08b2136c3dc85031cc20a5c07480a50392030c6288a991c3e0f92061c26b15721a5c4f540a5975a1a5c5d4408d8022016e046805b07a602941d38383074a03b422f811b00c50296124838d074902361238679108e13542b6821903a2108c0098d53011a02942ba86ab0246018a046c0971162035c0ae405b811a063c02d814d00c5016e04683d900b6091c0c3814501860ec406e831901320f445768a4504e62bc2061c24700aa0e0c50f8105072e0d8c47786690d96071c06e408d87b2023422f8563021e19c401e408d82ba37f40de814102060c2c1f08a67070602341b2856d0185053612383f2825b1f646a689c6817b15b40348055029a0db409c852b10e204b478682ed017a391c36186c107760a14163810b835e042a0a6c069042a0db409c852b10e23c3409083bf064620620a4c05518ca33245638bf50f9e107c25b8b0481d7080c15a82bb03e203ac09a813d1daa04e41e683bf029a01541b881490f9d03ae15d8203042a136c06783bf024a057c075414d8be607f404040cf9c560ecc78180cf1df6271a0a5c02f038902960e888d3048e35f2032c0a500c9048e2ab83051bfa0adc33d411b80d2063c1e7409f82ce2142016cd4702461eca014c02d0052104c103809e816f31f405b40298052084c0fd811a80131a841bf80090b3e07ca084c66d025a04220a4c41b1af1044e08983d481e70a64156875b01e60bfc13983d682372cb45f5830b180d03fe0ea81b910b5027e5e68b2506162ea2046c2470119022602a8069050a03fc08d802704ba1f642de89f71dea391c33c89e7176e0a2409a813d00d2278c04f8089024903fe08d818f004e01a402a8d4d1aaa013450f8c7d0cd206241208149025a0a2407f80871daa13843e788e70bf5052608d8a1f0cd231f40268d551a9a063c0c682410aba051c4f1809f008a38ec2694045854e05c40224147804e0a2208dc11b0312271a08dca0b0312207208cc5b108c6045631081139ad2000a088c063021f15bc1ed410b8ff606e43f1410987be06e476941058b3a167c70781d082070c7410040ff9a7e0a2202ec01900b903de01185b10619010600c804081db08b4076827301ee2d02076c0ed14a903162b78478813b1ad4062809d15ca04141388ae715a209b42a88097149a2b5422f8ae9020603fc14f8ad703b2166c2e08bb315be2aec17f8ac70122088c4eb8a2f15090316139826f04b233a462580971a1e03140178eed01910316139826f19d2117c67d80971a1e096462581d906f2166c2e08bb31a1232ac17f8ccd0122088c52080c51815041635a809d15ca180c1388ad1012e117c5748ad70b5e040c07f81d90b3617045d98adf1576173c17f865b158e165411786730e9a038c4eb40ff805e03fa081c37906aa03fe77683ac81ef03dc18a82fd18ad03de5a282ff167d03d62b5833881e71d6c14c897f04b62a5415440ed81da2ae417e8ac481db0c541858aae81cf0154746807c81c3214449b8403036d037e0f786c081bb0f8407b40db8536206206cc2231a6d035e33c84eb09aa27dc4238351015e035c034806300d60c1423c80b50a960df206bc847015e033433c8055050a0db41b8813d026a21b406b8145051207c476a8ebb0f9d035e48c8e450f9d0096012815304aa09644a340d5820e007205bc0b70ab903461128e92819f015417940cd827219e2065c24703750236046837c819332ac1858b68817f30a459e830b189902f62cd84f8814b042403480a5017e00f41aa82d6814b02f402a80a4817b03c4034856700aa37c427e85030192171c05e81970d8502f6034857d075e02f445140c99b32094c35686c0818f06c44284047808e34a201cc2950ec203d401c86fd0e49031607d801c818727f46dc888701ba06cc73740658b020192060c0c115ba2b0434c8ade81830b7434b8f2e817f0e8403440bd86060c5c6be81d281770e4c60f401d803a09d205bc6691bf502d61308288815f0a0401340ad84b602d2050c2070331025e22f824d0cf23abc27f856d0b96391c42387bb1dea025c050835106fa092c1a2811d06a202bc1254097812e1874050824d0b961eec0b140a995760bf452f40a180d6047204eca9704b62b92045c5031db501ae190808b00d609343d9803c8117022c3ad80978506002c1f5408b8b96022c2b788470c61022e200806b80d60e8c1bf406b850600340058321049a0474035811d050615242ac80ad024600ac22f8321049a172c42382190eb6088c1b1823107a6025c04e808b078a305c050827918310286133839908c61cd41938828813b027460880a102c22142050c28d15060c9c472409d84e605da04bc8e505d60f144d48ab081170a0c01589cb049a294c00b800b0642117c5508aa70b620dfc2d086590cc62a6417e8117153608c41118aa514fe022c01d85d5051e06d4543860504861b72048c22f0739022e48c845f139628bc5504087831a056443681a513c6) (q (ReplayFast.packedGroup 6 0x118c07d8112801b00141a8866d0002002c08e802700e6060c3da8e3503020114028807504ee166c68a81a500a620c41958b21001a04ac0e281f900be312c5028a97188202260558c4680bf009c00080810b6a017c4eb801d950a007456f405f804e0004049802301461bd4374806714823424605842100bd020651a8c0315ae33ec00c807d8f92024c1504045800a047403987b51c6a060433683ad0756040401380c90b5e19b41d583ad001602fc03e8463008a0c2c64f40738212049202dc00114460bf450c405799920bf465340479c7a078201cc0950071010e0788837007900ae000800b140a099c5204001808600040058a97158e011c0158c15155a021c56f802715ca012c54282250d420302025c5a70c0a087414885d5035a0c3c30f40478002010c5638a7b06260c4417d8ae914be355455d404380e6000402380570086012c48c879d0b362ba41d6837102ea014427a805a808700040398a5f14f60c745748057008e010a002c00b0009015e005805680e7002c0b7804706e2015e0348091025d011e005822f000b04bc0a3400180160004002814680870dc433c817509aa13e42b687990f66057432f8046800b0004005812e8003002c0158c15010e009c00081d70f3a165c2d280050126015c07480810c0a020c08c807d19f211740868b131b56010c60183cb07920344268807319e20b0c0bd408181d2024c6448d0919f6388c0118d03014604343788d67162e11ec3978dab052a05f460582e51a1a13441e482c319e5019e231807c80af0014049802b0002075c2d2879d0d42021c0138c15010232246848d0f19f6015c01180670146340c37a86f11abe022420a83e309b62d3a044c4090252302c58b820701c90206002809300021e7401580870c0a0204041c0f718f5020600286050056021c000879d03ae16940498597020201f42318d1b0f3611ec12287c9051e266c601407d8c0a045202bc1011911010e3b082950e4100160158087004e002c62580050226002c0808c1c800300ac0438027182a015c00581f9045e0894039807d188e263c4c88c4b183a00045ef4005801600ac04380271896116423084631886375c62040018b4e175408083cb05d21cb439587950e321bcc2f783570d3e1a547098001000a010c20280a70ede1184231841880fb08bc039822503f200ac0438027182a02046418be91912181403e85a7010618843cd879f1b52359c1ab8e130002356a043c86700250206040829104b2009c117807303f230540438d090baa0d741ab8da2810f02041488259045e01cc11281f9182a01f43e487230e4e11ec38c830f0e520b841a981dd0b1e020c6cf408184b2009c1178073044a07e460a8c091816169c302807d0106188418787310101020e302826708b211846b98dd7082a340460280a118fd020608083cb05d101f613381f9044a01f463d8c030f920a4423d872906ba0b8203ec26700f718142d8834280e7002c6328c3104b2009c1448ccd00563054664807303ae1e742cb8cc105f20a44147899b17e901ce66685a70c0a07e41128bf50baa0284056841508b235cc21c405994be0c54563405382022b1c08389d7009708bc13f403f804e002c6878c4d15d200fc67f4045804e002c5b48a5f16c22cf401fc60502020462018c31518c9004e005809d19120cec556400b801601a402a8285006206e4009800b00d20154022804b0176222c43581bf05d6208c64d81090ece3bec01f404b808a00c400980551c1a012c18088e30ece0e3c4c4404b806206fc0188045002638340058069105a0d4c1c7836d1979011601881b9002623344464031801601a447f401380a6002c101806900aa0a1433c804b002601640c6818f006209043ec8083067e07c415d804507b900c6005820300aa01a414280530cf2004c02c804b06660cac1fb80d30062021c02d812517ae0d9c0fd808080b3271c195807c8027014c33c8055001601a41428203025a016403e82ef15c20bdc009859b0b4219a43338a7704a2037c15d80cf05a101660058069040604b41b589fd009606340c78d4d01a601645ac809902d1016609b813302de063c00580690576016403d810a80a7002c101806900aa014c15e82b500e60f1c1dc8285011604e409e813506da0b640448148811701540058069050a15b410182ed0d821aac178876306da2072039c00b00d2014c07582bb0ada080c04483dd046a0dc426983f880b301cc1d98f0280a715b426a800b040601a44f1808d00a60ef41e08183010e15d4041808a80a7002c034808d13c615b426a84db01f201640c18e1b02d215d4041808f01321aac715800b0406009c0348055050a0db416c812d05622c146668ac70cee1724077805319810166005806900aa016409c80e080b301540058069050a13542b6808d13c603e45c0855b01061aac101802700fa1d8c33b85c9126e214406281bf00b102362bf857d0781022e3fa80e680a7008c3bd8d610145008601080528107278c05b81690aba1aac707405b9da606e4443403f80aa3a341df812119e9003e33c8a3906e23bbc1b589e702a210ac500400b823a016c078880b0ade0da40098099011a064c00585dd1caa00fc06d400b801e016c40580f10ade0da40058e8300aa135413480830746032a007c05b06d2023440580f10ade064c63c80d707a6) (ReplayFast.packedGroup 6 0x8c3ce86a106fe007c00b8663000e03f401a897917be300c0078093177e302201ac11d004e00140048039001a0084011879d003e012c350801706fe198c003800b008a011c4c9800e800f002c60e8b47010a2fa462c80931ab600ec08b80068047012c013800b03f208c401a801f0032013c60e808517d2008c6ad404f801603f40238bdf1812300c0498bbe808f009c005804518820354623404580320a44028401f804e00040058a0513ca28444fd80b90522007c1b940358462073402585cb0002002c01a8a0513ca28444fd8a3f0c0a0a4400f85a706e6028422c80b0806b012c11881f90016006401a8c1d17d2024c69c80238016307401386f50de21c6423d8023009e0bac4bd8c58806b08c40058045181200d4623404581fa012c00585a7008e2f7c0228040808f00640e68001041a10546b980471c7d00e6004811d000a009c01080010016275c54b8ae5155a2a143028205007208c456f85a70baa035405080ad13a62b5a01cc11d000a2ab400089d700122a144aa800d0042012c3ce800f15ae035456f400980420014005822306d60cb41998009152e2b541bb8aba801300840028223001a04740258009051e1a8400b879d000200e402982c507b900e601380010016281401c8a4080a70034010811d000a012c1118009051e1a8400b879d004e002c029899318963074620800f01fa0222029c09300a232246868dff008101460498e9106e61c940428d670081012e0138001001631345218ae9191a343c04980410de211ec3b087c902fa2c6460684411a2100e605c83728067002c623809315bd008608e8020805b09646464021800a009c010800d0016012c01680a90516015c029803900660bf4614809300821bc423d87c902fa2fbc4a58cac8067014c013800b167a2d4401982270bbe0ddc2f380788073086c013828b0016014417e8b3d00722baa028c00b18522c0c01cc605007206e416d402d801a008402580510b8200b2028c0270002002c5b58c4d148632345748d0f02ca024c020821b0dea1bc4374847b12b61f240be8b19181a252c688404b804e0004005805116d631345218c8d15d2342c68782fd012601041108caf0de2012c49e847b181a2c647488b75052633d2028c7bb01520144029c00100b62792028c05300ae009c14585a701fa014202bcb4705fa3162028c00b00ae0bf40288b3c80af002c0288c2880a7015c5b24051812600640284021801a00040058cd1144630c408e8027199a181456380930042319402086f10df211ec18787c90ec205f45fa8b05199e252c66485a70c3d00860138ccd177216cc40e800b18622b1c0498001144600b407d85bd00de0082006c11d0019013600a8b4704b2016201bc02f010d00560058c31062a0c4c17f8b3d171a0e54614400d801a00040058015140a30c454b831506260bfc59e8b8d1852047c37b8655183a059c07d83cb009a00dc375870903860674039404d809a3534005833d0682078c61e8d1500a5005600680270002005451189d714820c5418982ff012618144f289f114321bdc0fc8a1102020f2c6e7828f05260a44518806d13f500ce5a38b69006a2cc200ac00d002a00ca01ac605008235d46b54033804e00cc02f8093003203ec05186f50de21ba423d8035006f03ec63e8005062a08240b3805d12b600dc01d8af712f22cc4017818f023e350432a809a80bf00cc5638059155a2a141048d4d020e0f2c01d8291064a15ca019c033158e0bfc55d4033804e024c00c80fb01461bd437886e908f600cc01acc6517ea1f24666403381f6082417f816717de00ec02e4015804e0034019805f0c0a00545638059155a0f2c10d82ff031e041c7328abb13f229346a686f7009a19a45ba81e30d86233401a8ad480bf0034666831505fe2da46558d4d023e1bdc026833d0caa078c4668cf300a71b0c01a4033801a19b44c687d91a9a0cf402f40158032024c002801508e23a4200ac60501260034005828f00a626944d18c65062a0bfc0418b4718b2309c019879d023e287c026806d03d207ac32a80150b420aac5db86c308aa195a02fc8cd00e5014e07e801900a501060498040809f2ab46448c7701260a9474840238076076c0f0829119050036002800d127e004c002800d029624fc017800b004617343ce81f90446013c54b8ae515be2ab454286050b5e02842ea8415015a11643d4404f8002013c09380010016017c60e8a1119062fa4049801901461bd438c81e1064a0bac613405f83f20004005805f140a27ec520829107de1f2202fc1f90016006402f8c4b1a12302c049803b0baa0a4473c405f8032002c02f8c4700fa302202fc5af00320004005805317be083420a83fb0f52011e05e8459064a011c00140538b5e024c028c0a3008b1be41878d1a80470014006814b127e00040228051004628d463d8cf919f603ec10f80811c0224f41118cfd14ba2c4a028c00d000a24fc0a580450002275c5728adf155a087c083893d00be29341118b2106d6297456a88cd0fae03fa011c0010046013e080804e80470034002893f029601140498001004628446448bbf1905008e0068005127e052c02280930046028c378847b0dea1ba46af85b5005e0004033817d14823424686842101c6087c03084db00be057c09f81250abe1c1a022c0010016312c5028a971882))) (q (ReplayFast.packedGroup 4 0xe0028003000201a400380098026021c021824e800f000c5748005000201a401b805880070014000809700d1000600380010006275c0838aac800f000c003800d15d227dc56b80cd0002275c0028009013e2b1a004c00d000e000c574800113ae052c06c801c80070014004807f000e0034000800b00062814521802b012618144fb80f71469000e07d800f0006001c0068d370f3a00fc646400383f2003c0048007001a002c00b89f70006307403d8c7a8007003c003800d001207e400b89f7003201fc005801f00760114620846305a610840018c470dea052c3748e751861007e0078007001a00240fc801713ee002c00f809317be310411382d3084200ca00fc00f000e003400481f9002e27dc03f80010016007c5ef80810c0a03da00fc00f000e003400481f9002e27dc06c8227003e3b742068cc0803f001c066809e802f002c6268c8d009601046688d6707961cbc174400f80fe004a004c07f000229046448007001a002c07e8005005e24fc0438c4b1a1e27dc0208d3719f61bd437881f90e321ba423d8009181603641138ccd1a12059c2108060801300ec148800e800f0004005811d004e002401c80071482312c6448c0b00820a44102803b0dea1bc438c847b001f12cc0ef4007807200240068021023a001402580270016) (q (ReplayFast.packedGroup 3 0x1a404b8867049e010c0084009800201a404b800b002203ca003ca7907ae09644d74001800a0024001800b016a001c1e9800101e215bc00682ed0165003600383d3074628ec1d48001007a22a46cd80b3000e0f4c2be85090d1e1d9c4fe802900923902000c18f031a15f400380010016000c1e980b5004a2a3c6c3837b015e0e8c14e8a1f10fa0ddc1848697170d001e003800980d2000a003c00b00ee002c00880b4800b01c4000400380aa0a14000c005000201a4001835100d60022001c00100d2117c001824d02220044000400380060004034800b002609f4003802d1899001e001800100d2005402682590061) (ReplayFast.packedGroup 2 0x20014446800902762232000c00303060d640008007033500060c18359070a0002002c00511fd002672980c6800f0a14002c06500d20e1c000c0010035000e3418001800a003400180690002025c22f80630016001c0878305072a002473683d3032a03d2006c0030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22364 : (runProg 6 (evenMask 217) (s22364,get4 s22364 0) p22364).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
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
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [40] 0 0 (by decide))
  have Z6447 := (m.poolC false [20, 63] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h56 h62 h70 h78 h88 h90 h93 h120 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4713 u56 56) u62 62) u120 120) u126 126)
  have u81 := (R (R (R (R Z4714 u56 56) u62 62) u120 120) u126 126)
  have u33 := (R (R (R (R Z4715 u56 56) u62 62) u120 120) u126 126)
  have u97 := (R (R (R (R Z4716 u56 56) u62 62) u120 120) u126 126)
  have u29 := (R (R (R (R (R Z5748 u56 56) u62 62) u93 93) u120 120) u126 126)
  have u60 := (R (R (R (R (R Z5869 u56 56) u62 62) u120 120) u124 124) u126 126)
  have good : Claims4 f s22364 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4869,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z993,Z6812,Z993,Z993⟩,⟨(R u43 Z1789 43),(R Z7545 u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2681⟩,⟨⟨Z187,(R (R Z5288 u56 56) u120 120),Z187,Z187⟩,⟨Z1130,(R Z6950 u70 70),Z1130,Z1130⟩,⟨Z2017,(R Z7678 u88 88),Z2017,Z2017⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u16 Z367 16),(R (R Z5785 u56 56) u120 120),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u26 Z1312 26),(R (R Z7117 u88 88) u128 128),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨(R u107 Z2228 107),(R Z7836 u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3432⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6418,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1492 29),Z7413,(R u29 Z1492 29),(R u29 Z1492 29)⟩,Z2435,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4933 u56 56) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1009,Z6846,Z1009,Z1009⟩,⟨Z1853,Z7580,Z1853,Z1853⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z244 u70 70),(R (R Z5393 u56 56) u120 120),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1157,(R (R Z6975 u70 70) u88 88),Z1157,Z1157⟩,⟨Z2053,Z7718,Z2053,Z2053⟩,(R u60 Z3075 60)⟩,⟨⟨(R u65 Z446 65),(R (R Z5828 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1331 26),Z7192,(R u26 Z1331 26),(R u26 Z1331 26)⟩,(R u60 (R u43 Z2248 43) 60),Z3519⟩,⟨⟨Z750,(R Z6484 u88 88),Z750,Z750⟩,⟨(R u29 Z1586 29),(R Z7432 u88 88),(R u29 Z1586 29),(R u29 Z1586 29)⟩,(R u113 Z2515 113),Z3817⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z5034 u62 62) u126 126),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u29 Z1044 29),(R Z6880 u128 128),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1885,(R Z7617 u128 128),Z1885,Z1885⟩,(R Z2812 u56 56)⟩,⟨⟨Z330,(R (R Z5547 u56 56) u120 120),Z330,Z330⟩,⟨Z1191,(R Z6996 u70 70),Z1191,Z1191⟩,⟨Z2088,(R Z7753 u128 128),Z2088,Z2088⟩,(R Z3258 u128 128)⟩,⟨⟨Z512,Z6006,Z512,Z512⟩,⟨Z1400,(R Z7228 u88 88),Z1400,Z1400⟩,(R u109 Z2313 109),Z3578⟩,⟨⟨(R u16 Z797 16),(R Z6710 u128 128),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1622 u93 93),(R Z7460 u128 128),(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u113 Z2552 113),Z3880⟩⟩,⟨⟨⟨Z166,Z5234,Z166,Z166⟩,⟨Z1102,(R Z6932 u70 70),Z1102,Z1102⟩,⟨Z1959,(R Z7648 u88 88),Z1959,Z1959⟩,(R u113 Z2924 113)⟩,⟨⟨Z349,(R (R Z5698 u56 56) u120 120),Z349,Z349⟩,⟨(R Z1223 u56 56),(R Z7031 u70 70),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z2177,Z7788,Z2177,Z2177⟩,Z3328⟩,⟨⟨(R u16 Z576 16),Z6227,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u60 Z1432 60),(R Z7277 u128 128),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 Z2331 45),Z3684⟩,⟨⟨(R Z960 u17 17),Z6758,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R Z1754 u33 33),(R Z7502 u88 88),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2612 113),(R (R Z4780 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4879 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z997,(R Z6820 u88 88),Z997,Z997⟩,⟨(R u107 Z1815 107),(R Z7560 u128 128),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2699 49)⟩,⟨⟨Z191,(R (R Z5303 u56 56) u120 120),Z191,Z191⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z6960 u70 70),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2026,(R (R Z7684 u88 88) u128 128),Z2026,Z2026⟩,(R u107 Z3037 107)⟩,⟨⟨Z372,Z5797,Z372,Z372⟩,⟨(R u26 Z1316 26),Z7139,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2233 107),(R Z7845 u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3472⟩,⟨⟨(R u109 Z657 109),Z6434,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u78 Z1559 78),Z7419,(R u78 Z1559 78),(R u78 Z1559 78)⟩,(R Z2483 u80 80),Z3767⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4994,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1023,Z6853,Z1023,Z1023⟩,⟨Z1863,(R Z7587 u128 128),Z1863,Z1863⟩,Z2770⟩,⟨⟨(R Z271 u14 14),(R (R (R (R Z5413 u56 56) u62 62) u120 120) u126 126),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1161,(R (R Z6979 u70 70) u88 88),Z1161,Z1161⟩,⟨Z2060,Z7728,Z2060,Z2060⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z463,(R (R Z5843 u56 56) u120 120),Z463,Z463⟩,⟨Z1383,Z7200,Z1383,Z1383⟩,(R u107 Z2270 107),Z3545⟩,⟨⟨(R Z774 u80 80),Z6527,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1604,Z7439,Z1604,Z1604⟩,(R u49 Z2524 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5043 u56 56) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z6892 u70 70),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨Z1889,Z7628,Z1889,Z1889⟩,Z2832⟩,⟨⟨Z334,(R (R Z5575 u62 62) u126 126),Z334,Z334⟩,⟨(R Z1195 u88 88),(R Z7002 u70 70),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2098 u120 120),(R Z7762 u128 128),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3263⟩,⟨⟨(R u43 Z531 43),(R Z6044 u70 70),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1408,Z7238,Z1408,Z1408⟩,(R u109 Z2317 109),Z3613⟩,⟨⟨(R u26 Z900 26),(R Z6718 u70 70),(R u26 Z900 26),(R u26 Z900 26)⟩,⟨(R u16 Z1633 16),(R Z7478 u128 128),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2556 113),Z3884⟩⟩,⟨⟨⟨Z174,(R (R Z5254 u56 56) u120 120),Z174,Z174⟩,⟨Z1106,(R Z6936 u70 70),Z1106,Z1106⟩,⟨Z1972,(R Z7654 u88 88),Z1972,Z1972⟩,(R u113 Z2937 113)⟩,⟨⟨Z353,(R (R Z5707 u62 62) u126 126),Z353,Z353⟩,⟨(R Z1227 u56 56),(R (R Z7036 u70 70) u128 128),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2197,(R Z7793 u128 128),Z2197,Z2197⟩,Z3353⟩,⟨⟨Z589,(R Z6304 u88 88),Z589,Z589⟩,⟨Z1456,(R Z7289 u128 128),Z1456,Z1456⟩,(R u109 (R u78 Z2359 78) 109),Z3712⟩,⟨⟨Z970,(R Z6781 u88 88),Z970,Z970⟩,⟨Z1770,(R (R Z7511 u88 88) u128 128),Z1770,Z1770⟩,(R u113 Z2617 113),Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4890 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1001,(R (R Z6828 u88 88) u128 128),Z1001,Z1001⟩,⟨(R u107 Z1828 107),(R Z7568 u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2714 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z5312 u62 62) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R Z6964 u70 70),Z1149,Z1149⟩,⟨Z2043,Z7695,Z2043,Z2043⟩,(R u107 Z3045 107)⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5807 u56 56) u120 120),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u26 Z1321 26),(R Z7144 u128 128),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2238 107),(R Z7852 u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z6447 u128 128),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨(R u29 Z1574 29),(R Z7424 u88 88),(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u49 Z2491 49),Z3793⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5016,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1030,(R Z6862 u128 128),Z1030,Z1030⟩,⟨Z1875,(R Z7596 u128 128),Z1875,Z1875⟩,(R Z2783 u120 120)⟩,⟨⟨Z314,Z5473,Z314,Z314⟩,⟨Z1167,(R Z6984 u70 70),Z1167,Z1167⟩,⟨(R Z2074 u56 56),Z7734,(R Z2074 u56 56),(R Z2074 u56 56)⟩,Z3211⟩,⟨⟨(R u26 Z479 26),(R (R (R (R Z5858 u56 56) u62 62) u120 120) u126 126),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1390,(R Z7214 u128 128),Z1390,Z1390⟩,(R u107 Z2277 107),Z3551⟩,⟨⟨(R u16 Z783 16),(R Z6566 u128 128),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1608,Z7447,Z1608,Z1608⟩,(R u49 Z2528 49),Z3859⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5052 u56 56) u62 62) u120 120) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1094 u81 81) u93 93),(R Z6904 u70 70),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u109 Z1918 109),(R Z7636 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2836 u120 120)⟩,⟨⟨Z341,(R (R Z5583 u56 56) u120 120),Z341,Z341⟩,⟨(R Z1199 u88 88),(R (R Z7008 u70 70) u128 128),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2102,(R Z7768 u128 128),Z2102,Z2102⟩,(R u60 Z3283 60)⟩,⟨⟨(R u107 Z548 107),(R Z6086 u70 70),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1413,(R Z7247 u128 128),Z1413,Z1413⟩,(R u109 Z2322 109),Z3639⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z6724 u70 70),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u16 Z1645 16),Z7484,(R u16 Z1645 16),(R u16 Z1645 16)⟩,(R u49 Z2577 49),Z4742⟩⟩,⟨⟨⟨Z179,Z5272,Z179,Z179⟩,⟨Z1110,(R Z6940 u70 70),Z1110,Z1110⟩,⟨Z1986,(R Z7658 u88 88),Z1986,Z1986⟩,(R u60 Z2960 60)⟩,⟨⟨Z357,Z5763,Z357,Z357⟩,⟨(R (R (R Z1302 u81 81) u90 90) u93 93),Z7078,(R (R (R Z1302 u81 81) u90 90) u93 93),(R (R (R Z1302 u81 81) u90 90) u93 93)⟩,⟨Z2203,(R Z7802 u128 128),Z2203,Z2203⟩,Z3372⟩,⟨⟨Z606,(R Z6348 u128 128),Z606,Z606⟩,⟨(R (R Z1465 u90 90) u124 124),Z7401,(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,(R u45 (R u43 Z2383 43) 45),Z3719⟩,⟨⟨(R Z984 u81 81),(R Z6792 u128 128),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1775,Z7522,Z1775,Z1775⟩,Z2664,(R (R Z4845 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4899 u56 56) u62 62) u120 120) u126 126),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z6838 u128 128),Z1005,Z1005⟩,⟨Z1841,(R Z7574 u88 88),Z1841,Z1841⟩,(R u113 Z2725 113)⟩,⟨⟨(R u65 Z232 65),(R (R Z5380 u62 62) u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1153,(R (R Z6971 u70 70) u88 88),Z1153,Z1153⟩,⟨Z2048,Z7710,Z2048,Z2048⟩,(R u60 Z3065 60)⟩,⟨⟨Z429,(R (R Z5816 u62 62) u126 126),Z429,Z429⟩,⟨(R u26 Z1325 26),(R Z7172 u128 128),(R u26 Z1325 26),(R u26 Z1325 26)⟩,Z2242,Z3501⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z6460 u88 88),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨Z1582,(R Z7428 u88 88),Z1582,Z1582⟩,(R u113 Z2507 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5024,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1037 u88 88),Z6870,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1880,(R Z7604 u128 128),Z1880,Z1880⟩,Z2807⟩,⟨⟨Z323,(R (R Z5497 u62 62) u126 126),Z323,Z323⟩,⟨Z1187,(R Z6990 u70 70),Z1187,Z1187⟩,⟨Z2079,Z7739,Z2079,Z2079⟩,Z3235⟩,⟨⟨(R u78 Z498 78),(R (R Z5868 u62 62) u126 126),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1394,Z7223,Z1394,Z1394⟩,(R u45 Z2301 45),Z3570⟩,⟨⟨(R u16 Z787 16),Z6620,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1618,(R Z7452 u128 128),Z1618,Z1618⟩,(R u49 Z2532 49),Z3864⟩⟩,⟨⟨⟨Z159,(R (R Z5206 u62 62) u126 126),Z159,Z159⟩,⟨Z1098,(R Z6912 u70 70),Z1098,Z1098⟩,⟨Z1943,(R (R Z7642 u88 88) u128 128),Z1943,Z1943⟩,Z2893⟩,⟨⟨Z345,(R (R Z5676 u56 56) u120 120),Z345,Z345⟩,⟨Z1209,(R Z7023 u70 70),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7781 u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3321⟩,⟨⟨(R u107 Z557 107),(R Z6124 u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1419,Z7263,Z1419,Z1419⟩,(R u109 Z2326 109),Z3653⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z6736 u88 88),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u128 128),(R Z7489 u88 88),(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R (R Z1676 u80 80) u88 88) u128 128)⟩,(R u113 Z2602 113),Z4774⟩⟩,⟨⟨⟨Z183,Z5280,Z183,Z183⟩,⟨Z1114,(R Z6944 u70 70),Z1114,Z1114⟩,⟨(R Z1994 u70 70),(R Z7669 u88 88),(R Z1994 u70 70),(R Z1994 u70 70)⟩,(R (R (R Z2995 u90 90) u124 124) u126 126)⟩,⟨⟨Z363,(R (R Z5777 u62 62) u126 126),Z363,Z363⟩,⟨(R u26 Z1308 26),Z7098,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u43 Z2211 43),(R Z7826 u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,Z3380⟩,⟨⟨(R Z613 u80 80),(R Z6400 u128 128),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1480 29),Z7409,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u109 (R u107 Z2409 107) 109),Z3735⟩,⟨⟨Z989,Z6801,Z989,Z989⟩,⟨(R Z1780 u97 97),Z7534,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R Z2677 u120 120),Z4863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4872 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z994,Z6814,Z994,Z994⟩,⟨(R u43 Z1792 43),(R Z7551 u128 128),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u49 Z2682 49)⟩,⟨⟨Z188,(R (R Z5290 u62 62) u126 126),Z188,Z188⟩,⟨Z1139,(R Z6955 u70 70),Z1139,Z1139⟩,⟨Z2018,(R (R Z7681 u88 88) u128 128),Z2018,Z2018⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨(R u16 Z368 16),(R (R Z5788 u62 62) u126 126),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u26 Z1313 26),(R Z7127 u128 128),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R u107 Z2229 107),(R Z7839 u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3437⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6422,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1519,Z7414,Z1519,Z1519⟩,(R u16 Z2455 16),Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4935 u62 62) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1017,(R Z6847 u128 128),Z1017,Z1017⟩,⟨Z1856,Z7582,Z1856,Z1856⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨(R Z268 u14 14),(R (R Z5404 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1158,(R (R Z6976 u70 70) u88 88),Z1158,Z1158⟩,⟨Z2054,(R Z7722 u128 128),Z2054,Z2054⟩,(R u60 Z3076 60)⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5833 u56 56) u62 62) u120 120) u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u26 Z1333 26),Z7193,(R u26 Z1333 26),(R u26 Z1333 26)⟩,(R u60 (R u43 Z2250 43) 60),Z3521⟩,⟨⟨Z764,(R (R Z6490 u88 88) u128 128),Z764,Z764⟩,⟨(R u29 Z1587 29),(R (R Z7433 u88 88) u128 128),(R u29 Z1587 29),(R u29 Z1587 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3818⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5038 u56 56) u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1045,(R Z6883 u128 128),Z1045,Z1045⟩,⟨Z1886,(R Z7622 u128 128),Z1886,Z1886⟩,Z2828⟩,⟨⟨Z331,(R (R Z5549 u62 62) u126 126),Z331,Z331⟩,⟨Z1192,(R Z6997 u70 70),Z1192,Z1192⟩,⟨Z2090,Z7754,Z2090,Z2090⟩,(R Z3260 u128 128)⟩,⟨⟨(R u43 Z519 43),Z6008,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1403,(R Z7234 u88 88),Z1403,Z1403⟩,(R u109 Z2314 109),Z3579⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R Z6712 u128 128),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1624 u93 93),Z7464,(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2553 113),Z3881⟩⟩,⟨⟨⟨Z167,Z5248,Z167,Z167⟩,⟨Z1103,(R Z6933 u70 70),Z1103,Z1103⟩,⟨Z1962,(R Z7650 u88 88),Z1962,Z1962⟩,(R u113 Z2928 113)⟩,⟨⟨Z350,(R (R Z5700 u62 62) u126 126),Z350,Z350⟩,⟨(R Z1224 u56 56),(R Z7032 u70 70),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z2178,Z7789,Z2178,Z2178⟩,Z3339⟩,⟨⟨(R u16 Z577 16),(R Z6232 u128 128),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1444,(R Z7282 u128 128),Z1444,Z1444⟩,(R u45 Z2334 45),Z3694⟩,⟨⟨Z967,Z6760,Z967,Z967⟩,⟨(R Z1755 u33 33),(R Z7503 u88 88),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2613 113),(R (R Z4782 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4881 u62 62) u126 126),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z998,(R Z6823 u88 88),Z998,Z998⟩,⟨(R u107 Z1818 107),(R Z7563 u128 128),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2708 113)⟩,⟨⟨Z192,(R (R Z5305 u62 62) u126 126),Z192,Z192⟩,⟨(R (R Z1145 u70 70) u88 88),(R Z6961 u70 70),(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2028,(R (R Z7686 u88 88) u128 128),Z2028,Z2028⟩,(R u107 Z3041 107)⟩,⟨⟨(R u16 Z373 16),(R (R Z5798 u56 56) u120 120),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R u26 Z1317 26),Z7140,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2234 107),(R Z7848 u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3488⟩,⟨⟨(R u109 Z659 109),Z6438,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1567 u90 90) u93 93) u126 126),Z7421,(R (R (R Z1567 u90 90) u93 93) u126 126),(R (R (R Z1567 u90 90) u93 93) u126 126)⟩,(R (R Z2484 u80 80) u128 128),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4998 u56 56) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1024,Z6854,Z1024,Z1024⟩,⟨Z1866,Z7591,Z1866,Z1866⟩,Z2779⟩,⟨⟨(R Z272 u14 14),(R (R Z5414 u56 56) u120 120),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1163,(R (R Z6980 u70 70) u88 88),Z1163,Z1163⟩,⟨Z2062,(R Z7729 u128 128),Z2062,Z2062⟩,(R u109 Z3143 109)⟩,⟨⟨(R u26 Z469 26),(R (R (R (R Z5848 u56 56) u62 62) u120 120) u126 126),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1387,(R Z7201 u128 128),Z1387,Z1387⟩,(R u107 Z2272 107),Z3546⟩,⟨⟨(R Z775 u80 80),(R Z6530 u128 128),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1605,Z7440,Z1605,Z1605⟩,(R u49 Z2525 49),Z3835⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5045 u62 62) u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1090 u81 81) u93 93),(R Z6895 u70 70),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u45 Z1892 45),(R Z7629 u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2833⟩,⟨⟨Z335,(R (R Z5577 u56 56) u120 120),Z335,Z335⟩,⟨(R Z1196 u88 88),(R Z7003 u70 70),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2099 u120 120),Z7764,(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u60 Z3270 60)⟩,⟨⟨(R u107 Z542 107),(R Z6050 u70 70),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1410,Z7239,Z1410,Z1410⟩,(R u109 Z2319 109),Z3620⟩,⟨⟨(R Z906 u17 17),(R (R Z6719 u70 70) u88 88),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u16 Z1642 16),Z7479,(R u16 Z1642 16),(R u16 Z1642 16)⟩,(R u113 Z2557 113),Z3886⟩⟩,⟨⟨⟨Z175,(R (R Z5256 u62 62) u126 126),Z175,Z175⟩,⟨Z1107,(R Z6937 u70 70),Z1107,Z1107⟩,⟨Z1975,(R Z7655 u88 88),Z1975,Z1975⟩,Z2942⟩,⟨⟨Z354,Z5755,Z354,Z354⟩,⟨(R u29 (R u26 Z1255 26) 29),(R Z7052 u128 128),(R u29 (R u26 Z1255 26) 29),(R u29 (R u26 Z1255 26) 29)⟩,⟨Z2200,Z7794,Z2200,Z2200⟩,Z3355⟩,⟨⟨Z594,Z6334,Z594,Z594⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z7292 u128 128),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,(R u109 Z2360 109),Z3713⟩,⟨⟨Z971,Z6786,Z971,Z971⟩,⟨Z1771,Z7517,Z1771,Z1771⟩,Z2626,(R (R Z4822 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4892 u62 62) u126 126),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1002,Z6833,Z1002,Z1002⟩,⟨(R Z1833 u97 97),(R Z7569 u88 88),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2718 113)⟩,⟨⟨(R u1 Z200 1),(R (R Z5323 u56 56) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R Z6967 u70 70),Z1150,Z1150⟩,⟨Z2044,(R Z7696 u128 128),Z2044,Z2044⟩,(R u60 Z3057 60)⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R (R Z5809 u62 62) u126 126),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1322 26),(R Z7157 u128 128),(R u26 Z1322 26),(R u26 Z1322 26)⟩,(R u107 Z2239 107),Z3496⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z6448 u128 128),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨(R u29 Z1575 29),(R Z7425 u88 88),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u49 Z2495 49),Z3794⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5017 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1031,Z6863,Z1031,Z1031⟩,⟨Z1876,Z7597,Z1876,Z1876⟩,(R (R Z2784 u120 120) u126 126)⟩,⟨⟨Z315,Z5475,Z315,Z315⟩,⟨Z1168,(R Z6986 u70 70),Z1168,Z1168⟩,⟨(R Z2075 u56 56),Z7735,(R Z2075 u56 56),(R Z2075 u56 56)⟩,Z3229⟩,⟨⟨(R u78 Z486 78),(R (R Z5859 u56 56) u120 120),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R Z7215 u88 88),Z1391,Z1391⟩,(R Z2294 u124 124),Z3563⟩,⟨⟨(R u16 Z784 16),(R Z6568 u128 128),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1615,Z7448,Z1615,Z1615⟩,(R u49 Z2529 49),Z3860⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5056 u62 62) u126 126),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z6905 u70 70) u88 88),Z1095,Z1095⟩,⟨(R u109 Z1925 109),(R Z7637 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2837 u120 120)⟩,⟨⟨Z342,(R (R Z5668 u56 56) u120 120),Z342,Z342⟩,⟨Z1203,(R Z7012 u70 70),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3317⟩,⟨⟨(R u107 Z551 107),(R Z6088 u70 70),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u26 Z1414 26),Z7253,(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u109 Z2323 109),Z3641⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z6725 u70 70),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1652,(R Z7485 u128 128),Z1652,Z1652⟩,(R u49 Z2578 49),Z4746⟩⟩,⟨⟨⟨Z180,(R (R Z5273 u56 56) u120 120),Z180,Z180⟩,⟨Z1111,(R Z6941 u70 70),Z1111,Z1111⟩,⟨(R Z1991 u70 70),(R (R Z7659 u88 88) u128 128),(R Z1991 u70 70),(R Z1991 u70 70)⟩,(R u60 (R u26 Z2962 26) 60)⟩,⟨⟨(R u16 Z358 16),(R (R Z5764 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1304 u81 81) u90 90),(R Z7081 u128 128),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2204,(R Z7814 u128 128),Z2204,Z2204⟩,Z3373⟩,⟨⟨Z607,Z6350,Z607,Z607⟩,⟨(R u29 Z1468 29),Z7402,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 (R u43 Z2393 43) 45),Z3721⟩,⟨⟨(R Z985 u81 81),(R Z6794 u88 88),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1777,Z7526,Z1777,Z1777⟩,Z2670,(R (R Z4847 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4903 u62 62) u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1006,Z6839,Z1006,Z1006⟩,⟨Z1847,(R Z7576 u88 88),Z1847,Z1847⟩,(R u113 Z2726 113)⟩,⟨⟨(R u65 Z233 65),Z5381,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1154,(R (R Z6972 u70 70) u88 88),Z1154,Z1154⟩,⟨Z2049,(R Z7711 u128 128),Z2049,Z2049⟩,(R u60 Z3067 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5819 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u26 Z1326 26),Z7188,(R u26 Z1326 26),(R u26 Z1326 26)⟩,(R u43 Z2243 43),Z3505⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z6464 u88 88),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨(R u29 Z1583 29),(R Z7429 u88 88),(R u29 Z1583 29),(R u29 Z1583 29)⟩,(R u113 Z2508 113),Z3810⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5025 u56 56) u120 120),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1038 u88 88),Z6871,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1881,Z7608,Z1881,Z1881⟩,(R Z2809 u56 56)⟩,⟨⟨Z324,(R (R Z5501 u62 62) u126 126),Z324,Z324⟩,⟨Z1188,(R (R Z6991 u70 70) u128 128),Z1188,Z1188⟩,⟨Z2082,(R Z7740 u128 128),Z2082,Z2082⟩,Z3237⟩,⟨⟨Z500,(R (R (R (R Z5871 u56 56) u62 62) u120 120) u126 126),Z500,Z500⟩,⟨Z1395,Z7225,Z1395,Z1395⟩,(R u45 Z2307 45),Z3572⟩,⟨⟨(R u16 Z794 16),(R Z6652 u128 128),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R Z1619 u93 93),Z7456,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u113 Z2549 113),Z3866⟩⟩,⟨⟨⟨Z161,Z5207,Z161,Z161⟩,⟨Z1099,(R Z6913 u70 70),Z1099,Z1099⟩,⟨Z1950,(R Z7643 u88 88),Z1950,Z1950⟩,(R u49 Z2902 49)⟩,⟨⟨Z346,(R (R Z5678 u62 62) u126 126),Z346,Z346⟩,⟨Z1215,(R (R Z7026 u70 70) u128 128),Z1215,Z1215⟩,⟨Z2155,Z7782,Z2155,Z2155⟩,Z3322⟩,⟨⟨(R u107 Z558 107),Z6140,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u60 Z1423 60),(R Z7264 u128 128),(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u109 Z2327 109),Z3654⟩,⟨⟨(R Z957 u17 17),Z6739,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u128 128),Z7492,(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z1677 u80 80) u88 88) u128 128)⟩,(R u113 Z2603 113),Z4775⟩⟩,⟨⟨⟨Z184,(R (R Z5281 u56 56) u120 120),Z184,Z184⟩,⟨Z1115,(R (R Z6945 u70 70) u128 128),Z1115,Z1115⟩,⟨(R Z1995 u70 70),(R (R Z7672 u88 88) u128 128),(R Z1995 u70 70),(R Z1995 u70 70)⟩,(R (R Z2996 u90 90) u124 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z5779 u56 56) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u26 Z1309 26),(R Z7109 u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2225 43),(R Z7829 u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3382⟩,⟨⟨(R Z614 u80 80),(R Z6402 u88 88),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1487 29),(R Z7410 u128 128),(R u29 Z1487 29),(R u29 Z1487 29)⟩,(R u109 (R u107 Z2419 107) 109),Z3756⟩,⟨⟨Z990,(R Z6805 u128 128),Z990,Z990⟩,⟨(R Z1781 u97 97),Z7536,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R Z2678 u124 124),(R (R Z4864 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4874 u62 62) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z995,(R Z6817 u128 128),Z995,Z995⟩,⟨(R u43 Z1793 43),(R Z7556 u128 128),(R u43 Z1793 43),(R u43 Z1793 43)⟩,(R u49 Z2688 49)⟩,⟨⟨Z189,(R (R Z5294 u56 56) u120 120),Z189,Z189⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z6958 u70 70) u128 128),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2022,(R Z7682 u88 88),Z2022,Z2022⟩,(R u43 Z3011 43)⟩,⟨⟨Z369,(R (R Z5792 u56 56) u120 120),Z369,Z369⟩,⟨(R u26 Z1314 26),(R Z7136 u128 128),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R u107 Z2230 107),(R Z7841 u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3439⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6426,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u29 (R u26 Z1520 26) 29),Z7415,(R u29 (R u26 Z1520 26) 29),(R u29 (R u26 Z1520 26) 29)⟩,Z2456,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4950 u62 62) u126 126),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1018,Z6850,Z1018,Z1018⟩,⟨Z1858,Z7584,Z1858,Z1858⟩,(R Z2759 u62 62)⟩,⟨⟨(R Z269 u14 14),(R (R Z5408 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1159,(R (R Z6977 u70 70) u88 88),Z1159,Z1159⟩,⟨Z2056,Z7723,Z2056,Z2056⟩,(R u60 Z3077 60)⟩,⟨⟨Z455,(R (R Z5837 u62 62) u126 126),Z455,Z455⟩,⟨Z1360,Z7197,Z1360,Z1360⟩,(R u60 (R u43 Z2252 43) 60),Z3524⟩,⟨⟨(R Z772 u80 80),(R (R Z6492 u88 88) u128 128),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1588 29),Z7434,(R u29 Z1588 29),(R u29 Z1588 29)⟩,Z2522,Z3823⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5040 u62 62) u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1065 u17 17),(R Z6886 u70 70),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨Z1887,Z7623,Z1887,Z1887⟩,Z2830⟩,⟨⟨Z332,Z5550,Z332,Z332⟩,⟨Z1193,(R Z6999 u70 70),Z1193,Z1193⟩,⟨Z2093,(R Z7758 u128 128),Z2093,Z2093⟩,(R Z3261 u128 128)⟩,⟨⟨(R u43 Z521 43),(R Z6028 u128 128),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1404,(R Z7236 u88 88),Z1404,Z1404⟩,(R u109 Z2315 109),Z3591⟩,⟨⟨Z883,(R Z6713 u70 70),Z883,Z883⟩,⟨Z1625,(R Z7467 u128 128),Z1625,Z1625⟩,(R u113 Z2554 113),Z3882⟩⟩,⟨⟨⟨Z172,Z5252,Z172,Z172⟩,⟨Z1104,(R (R Z6934 u70 70) u88 88),Z1104,Z1104⟩,⟨Z1964,(R (R Z7651 u88 88) u128 128),Z1964,Z1964⟩,(R u113 Z2930 113)⟩,⟨⟨Z351,(R (R (R (R Z5703 u56 56) u62 62) u120 120) u126 126),Z351,Z351⟩,⟨(R Z1225 u56 56),(R (R Z7033 u70 70) u128 128),(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2179,(R Z7790 u128 128),Z2179,Z2179⟩,Z3351⟩,⟨⟨Z579,Z6298,Z579,Z579⟩,⟨Z1445,(R Z7286 u128 128),Z1445,Z1445⟩,(R u109 Z2356 109),Z3707⟩,⟨⟨Z968,(R Z6763 u128 128),Z968,Z968⟩,⟨(R Z1756 u33 33),(R Z7507 u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2614 113),(R (R Z4795 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4885 u56 56) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z999,(R Z6824 u88 88),Z999,Z999⟩,⟨(R u107 Z1819 107),(R Z7566 u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2712 113)⟩,⟨⟨Z193,(R (R (R (R Z5308 u56 56) u62 62) u120 120) u126 126),Z193,Z193⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z6962 u70 70),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2032,(R (R Z7687 u88 88) u128 128),Z2032,Z2032⟩,(R u107 Z3042 107)⟩,⟨⟨Z386,(R (R Z5803 u56 56) u120 120),Z386,Z386⟩,⟨(R u26 Z1319 26),Z7142,(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨(R u107 Z2235 107),(R Z7850 u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3489⟩,⟨⟨(R u78 Z703 78),Z6442,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1572,(R Z7422 u128 128),Z1572,Z1572⟩,(R (R Z2485 u80 80) u128 128),Z3773⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5000 u62 62) u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1025,(R Z6855 u128 128),Z1025,Z1025⟩,⟨Z1869,Z7593,Z1869,Z1869⟩,(R (R Z2781 u120 120) u126 126)⟩,⟨⟨(R Z273 u14 14),(R (R Z5452 u62 62) u126 126),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1164,(R (R (R Z6981 u70 70) u88 88) u128 128),Z1164,Z1164⟩,⟨Z2064,(R Z7731 u128 128),Z2064,Z2064⟩,(R u109 Z3145 109)⟩,⟨⟨Z474,(R (R Z5853 u56 56) u120 120),Z474,Z474⟩,⟨Z1388,Z7210,Z1388,Z1388⟩,(R u107 Z2273 107),Z3547⟩,⟨⟨Z776,(R Z6532 u128 128),Z776,Z776⟩,⟨Z1606,Z7442,Z1606,Z1606⟩,(R u49 Z2526 49),Z3854⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5047 u56 56) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1091 u81 81),(R (R Z6900 u70 70) u128 128),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u45 Z1898 45),(R Z7632 u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2834 u120 120)⟩,⟨⟨Z336,(R (R Z5579 u62 62) u126 126),Z336,Z336⟩,⟨(R Z1197 u88 88),(R Z7005 u70 70),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2100 u120 120),(R Z7765 u128 128),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u60 Z3271 60)⟩,⟨⟨(R u107 Z545 107),(R (R Z6054 u70 70) u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1411,Z7244,Z1411,Z1411⟩,(R u109 Z2320 109),Z3632⟩,⟨⟨Z921,(R Z6721 u70 70),Z921,Z921⟩,⟨Z1643,Z7481,Z1643,Z1643⟩,(R u113 Z2558 113),Z4734⟩⟩,⟨⟨⟨Z176,Z5257,Z176,Z176⟩,⟨Z1108,(R Z6938 u70 70),Z1108,Z1108⟩,⟨Z1981,(R Z7656 u88 88),Z1981,Z1981⟩,Z2946⟩,⟨⟨(R u16 Z355 16),(R (R Z5757 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u29 (R u26 Z1261 26) 29),(R Z7070 u88 88),(R u29 (R u26 Z1261 26) 29),(R u29 (R u26 Z1261 26) 29)⟩,⟨Z2201,(R Z7795 u128 128),Z2201,Z2201⟩,Z3357⟩,⟨⟨Z599,Z6336,Z599,Z599⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7399 u88 88),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u109 (R u78 Z2362 78) 109),Z3715⟩,⟨⟨Z979,Z6788,Z979,Z979⟩,⟨Z1772,Z7518,Z1772,Z1772⟩,(R u60 Z2648 60),(R (R Z4824 u62 62) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4894 u56 56) u120 120),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1003,Z6835,Z1003,Z1003⟩,⟨Z1837,(R Z7570 u88 88),Z1837,Z1837⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z206 1),(R (R Z5336 u56 56) u120 120),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,(R Z6969 u70 70),Z1151,Z1151⟩,⟨Z2046,Z7703,Z2046,Z2046⟩,(R u60 Z3061 60)⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z5810,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1323 26),Z7159,(R u26 Z1323 26),(R u26 Z1323 26)⟩,(R u107 Z2240 107),Z3498⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z6452 u88 88),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u29 Z1576 29),(R Z7426 u88 88),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3795⟩⟩,⟨⟨⟨(R Z87 u70 70),(R (R Z5019 u62 62) u126 126),(R Z87 u70 70),(R Z87 u70 70)⟩,⟨Z1035,(R Z6868 u128 128),Z1035,Z1035⟩,⟨Z1878,Z7601,Z1878,Z1878⟩,(R Z2785 u126 126)⟩,⟨⟨Z321,(R (R Z5477 u56 56) u120 120),Z321,Z321⟩,⟨Z1185,(R Z6987 u70 70),Z1185,Z1185⟩,⟨Z2076,Z7737,Z2076,Z2076⟩,Z3232⟩,⟨⟨(R u78 Z492 78),(R (R Z5862 u62 62) u126 126),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1392,Z7216,Z1392,Z1392⟩,(R u45 Z2297 45),Z3564⟩,⟨⟨(R u16 Z785 16),(R Z6597 u128 128),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1616,Z7449,Z1616,Z1616⟩,(R u49 Z2530 49),Z3861⟩⟩,⟨⟨⟨Z139,Z5198,Z139,Z139⟩,⟨Z1096,(R Z6906 u70 70),Z1096,Z1096⟩,⟨(R u109 Z1931 109),(R Z7639 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2838 u120 120)⟩,⟨⟨Z343,Z5671,Z343,Z343⟩,⟨Z1206,(R (R Z7015 u70 70) u128 128),Z1206,Z1206⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7775 u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3318⟩,⟨⟨(R u107 Z554 107),(R (R Z6100 u70 70) u128 128),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u26 Z1416 26),Z7255,(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u109 Z2324 109),Z3642⟩,⟨⟨(R Z932 u81 81),(R Z6727 u70 70),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z7487 u128 128),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,(R u49 Z2579 49),(R (R Z4747 u56 56) u120 120)⟩⟩,⟨⟨⟨Z181,(R (R Z5275 u62 62) u126 126),Z181,Z181⟩,⟨Z1112,(R Z6942 u70 70),Z1112,Z1112⟩,⟨(R Z1992 u70 70),(R Z7663 u88 88),(R Z1992 u70 70),(R Z1992 u70 70)⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z359,(R (R Z5770 u56 56) u120 120),Z359,Z359⟩,⟨(R (R (R Z1305 u81 81) u90 90) u93 93),Z7086,(R (R (R Z1305 u81 81) u90 90) u93 93),(R (R (R Z1305 u81 81) u90 90) u93 93)⟩,⟨Z2205,(R Z7817 u128 128),Z2205,Z2205⟩,Z3375⟩,⟨⟨Z611,(R Z6356 u88 88),Z611,Z611⟩,⟨(R u29 Z1471 29),Z7406,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 (R u43 Z2394 43) 45),Z3722⟩,⟨⟨(R Z986 u81 81),Z6797,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1778 u97 97),(R Z7530 u128 128),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R (R Z2675 u120 120) u124 124),Z4848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4927,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1007,Z6842,Z1007,Z1007⟩,⟨Z1849,(R (R Z7577 u88 88) u128 128),Z1849,Z1849⟩,Z2734⟩,⟨⟨(R u65 Z237 65),Z5384,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1155,(R (R Z6973 u70 70) u88 88),Z1155,Z1155⟩,⟨Z2050,Z7714,Z2050,Z2050⟩,(R u60 Z3070 60)⟩,⟨⟨(R u65 Z437 65),(R (R Z5821 u62 62) u126 126),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u26 Z1327 26),(R Z7190 u88 88),(R u26 Z1327 26),(R u26 Z1327 26)⟩,(R u43 Z2244 43),Z3506⟩,⟨⟨Z724,(R Z6478 u88 88),Z724,Z724⟩,⟨(R u29 Z1584 29),(R Z7430 u88 88),(R u29 Z1584 29),(R u29 Z1584 29)⟩,(R u113 Z2511 113),Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5027 u62 62) u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1040 u88 88),Z6872,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1882,(R Z7611 u128 128),Z1882,Z1882⟩,(R Z2810 u56 56)⟩,⟨⟨Z328,(R (R (R (R Z5504 u56 56) u62 62) u120 120) u126 126),Z328,Z328⟩,⟨Z1189,(R Z6992 u70 70),Z1189,Z1189⟩,⟨Z2084,(R Z7747 u128 128),Z2084,Z2084⟩,Z3248⟩,⟨⟨(R u78 Z503 78),Z5903,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1397,(R Z7226 u128 128),Z1397,Z1397⟩,(R u45 Z2311 45),Z3574⟩,⟨⟨(R u16 Z795 16),(R Z6670 u128 128),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1620 u93 93),Z7457,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨Z162,Z5223,Z162,Z162⟩,⟨Z1100,(R Z6915 u70 70),Z1100,Z1100⟩,⟨Z1955,(R Z7646 u88 88),Z1955,Z1955⟩,Z2916⟩,⟨⟨Z347,(R (R Z5685 u62 62) u126 126),Z347,Z347⟩,⟨Z1218,(R Z7029 u70 70),Z1218,Z1218⟩,⟨Z2175,Z7783,Z2175,Z2175⟩,Z3325⟩,⟨⟨Z559,Z6160,Z559,Z559⟩,⟨(R u60 (R u26 Z1426 26) 60),Z7270,(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,(R u109 Z2328 109),Z3675⟩,⟨⟨(R Z958 u17 17),Z6742,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1731,Z7497,Z1731,Z1731⟩,(R u113 Z2604 113),Z4776⟩⟩,⟨⟨⟨Z185,(R (R Z5283 u62 62) u126 126),Z185,Z185⟩,⟨Z1126,(R Z6946 u70 70),Z1126,Z1126⟩,⟨Z1996,(R Z7674 u88 88),Z1996,Z1996⟩,(R (R Z2997 u90 90) u126 126)⟩,⟨⟨Z365,(R (R Z5781 u62 62) u126 126),Z365,Z365⟩,⟨(R u26 Z1310 26),(R Z7112 u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u107 Z2226 107),(R Z7831 u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3388⟩,⟨⟨(R Z616 u80 80),Z6406,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1488 29),(R Z7411 u88 88),(R u29 Z1488 29),(R u29 Z1488 29)⟩,(R u109 (R u107 Z2420 107) 109),Z3758⟩,⟨⟨Z991,(R Z6806 u88 88),Z991,Z991⟩,⟨(R Z1782 u97 97),Z7537,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R (R Z2679 u120 120) u124 124),(R (R Z4866 u62 62) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4878,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z996,(R Z6819 u88 88),Z996,Z996⟩,⟨(R Z1807 u33 33),Z7559,(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u49 Z2694 49)⟩,⟨⟨Z190,(R (R Z5301 u62 62) u126 126),Z190,Z190⟩,⟨(R Z1143 u88 88),(R (R Z6959 u70 70) u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2025,(R Z7683 u88 88),Z2025,Z2025⟩,(R u43 Z3018 43)⟩,⟨⟨(R u16 Z370 16),(R (R Z5794 u62 62) u126 126),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u26 Z1315 26),Z7138,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2232 107),(R Z7842 u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3465⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6430,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u29 (R u26 Z1524 26) 29),Z7418,(R u29 (R u26 Z1524 26) 29),(R u29 (R u26 Z1524 26) 29)⟩,(R Z2482 u128 128),Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4992,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1019,Z6851,Z1019,Z1019⟩,⟨Z1859,Z7586,Z1859,Z1859⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨Z270,(R (R Z5410 u62 62) u126 126),Z270,Z270⟩,⟨Z1160,(R (R Z6978 u70 70) u88 88),Z1160,Z1160⟩,⟨Z2058,(R Z7726 u128 128),Z2058,Z2058⟩,(R u60 Z3078 60)⟩,⟨⟨Z459,(R (R Z5841 u62 62) u126 126),Z459,Z459⟩,⟨Z1371,Z7198,Z1371,Z1371⟩,(R u107 Z2269 107),Z3525⟩,⟨⟨(R Z773 u80 80),Z6520,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1603,Z7435,Z1603,Z1603⟩,(R u49 Z2523 49),Z3825⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5042,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1071,(R (R Z6889 u70 70) u88 88),Z1071,Z1071⟩,⟨Z1888,(R Z7626 u128 128),Z1888,Z1888⟩,Z2831⟩,⟨⟨Z333,(R (R Z5564 u62 62) u126 126),Z333,Z333⟩,⟨Z1194,(R (R Z7000 u70 70) u128 128),Z1194,Z1194⟩,⟨(R Z2096 u120 120),Z7761,(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u43 Z522 43),(R Z6042 u70 70),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1407,(R (R Z7237 u88 88) u128 128),Z1407,Z1407⟩,(R u109 Z2316 109),Z3595⟩,⟨⟨(R u26 Z894 26),(R Z6716 u70 70),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1630,Z7474,Z1630,Z1630⟩,(R u113 Z2555 113),Z3883⟩⟩,⟨⟨⟨Z173,Z5253,Z173,Z173⟩,⟨Z1105,(R Z6935 u70 70),Z1105,Z1105⟩,⟨Z1965,(R Z7653 u88 88),Z1965,Z1965⟩,(R u113 Z2934 113)⟩,⟨⟨Z352,(R (R Z5704 u56 56) u120 120),Z352,Z352⟩,⟨(R Z1226 u56 56),(R (R Z7035 u70 70) u128 128),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z2195,Z7792,Z2195,Z2195⟩,Z3352⟩,⟨⟨(R u16 Z582 16),(R Z6302 u88 88),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1447,Z7288,Z1447,Z1447⟩,(R u109 Z2357 109),Z3708⟩,⟨⟨Z969,Z6779,Z969,Z969⟩,⟨Z1768,(R Z7508 u88 88),Z1768,Z1768⟩,(R u113 Z2616 113),Z4805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4887 u62 62) u126 126),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1000,(R Z6825 u88 88),Z1000,Z1000⟩,⟨(R u107 Z1827 107),(R Z7567 u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2713 113)⟩,⟨⟨Z194,(R (R Z5309 u56 56) u120 120),Z194,Z194⟩,⟨Z1148,(R Z6963 u70 70),Z1148,Z1148⟩,⟨Z2041,Z7693,Z2041,Z2041⟩,(R u107 Z3044 107)⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z5805 u62 62) u126 126),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u26 Z1320 26),Z7143,(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨(R u107 Z2237 107),(R Z7851 u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3491⟩,⟨⟨(R u78 Z716 78),(R Z6445 u128 128),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u29 Z1573 29),(R Z7423 u88 88),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u49 Z2490 49),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5013,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1029,Z6857,Z1029,Z1029⟩,⟨Z1870,Z7595,Z1870,Z1870⟩,(R (R Z2782 u120 120) u126 126)⟩,⟨⟨Z300,(R (R Z5469 u56 56) u120 120),Z300,Z300⟩,⟨Z1166,(R Z6982 u70 70),Z1166,Z1166⟩,⟨Z2067,(R Z7732 u128 128),Z2067,Z2067⟩,(R (R Z3153 u93 93) u126 126)⟩,⟨⟨(R u26 Z475 26),(R (R Z5855 u62 62) u126 126),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1389,Z7213,Z1389,Z1389⟩,(R u107 Z2275 107),Z3550⟩,⟨⟨(R u16 Z782 16),Z6556,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1607,(R Z7443 u128 128),Z1607,Z1607⟩,(R u49 Z2527 49),Z3858⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5049 u62 62) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1093 u81 81) u93 93),(R Z6902 u70 70),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u45 Z1899 45),(R Z7633 u88 88),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R Z2835 u120 120)⟩,⟨⟨Z340,(R (R (R (R Z5582 u56 56) u62 62) u120 120) u126 126),Z340,Z340⟩,⟨(R Z1198 u88 88),(R Z7006 u70 70),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2101 u120 120),(R Z7767 u128 128),(R Z2101 u120 120),(R Z2101 u120 120)⟩,Z3274⟩,⟨⟨(R u107 Z547 107),(R (R Z6056 u70 70) u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1412,Z7246,Z1412,Z1412⟩,(R u109 Z2321 109),Z3635⟩,⟨⟨Z922,(R Z6722 u70 70),Z922,Z922⟩,⟨(R u16 Z1644 16),(R Z7482 u128 128),(R u16 Z1644 16),(R u16 Z1644 16)⟩,(R u49 Z2576 49),Z4741⟩⟩,⟨⟨⟨Z178,Z5269,Z178,Z178⟩,⟨Z1109,(R Z6939 u70 70),Z1109,Z1109⟩,⟨Z1983,(R Z7657 u88 88),Z1983,Z1983⟩,(R u60 Z2949 60)⟩,⟨⟨Z356,(R (R Z5759 u62 62) u126 126),Z356,Z356⟩,⟨(R (R (R Z1301 u81 81) u90 90) u93 93),Z7073,(R (R (R Z1301 u81 81) u90 90) u93 93),(R (R (R Z1301 u81 81) u90 90) u93 93)⟩,⟨Z2202,(R Z7796 u128 128),Z2202,Z2202⟩,Z3359⟩,⟨⟨Z605,(R Z6346 u128 128),Z605,Z605⟩,⟨(R (R Z1463 u90 90) u124 124),Z7400,(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,(R u109 (R u78 Z2364 78) 109),Z3716⟩,⟨⟨(R Z983 u81 81),Z6789,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1774,(R Z7521 u128 128),Z1774,Z1774⟩,(R Z2651 u56 56),Z4844⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4896 u62 62) u126 126),Z35,Z35⟩,⟨Z1004,Z6837,Z1004,Z1004⟩,⟨Z1840,(R Z7571 u88 88),Z1840,Z1840⟩,(R u113 Z2720 113)⟩,⟨⟨(R u65 Z231 65),(R (R Z5378 u56 56) u120 120),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1152,(R (R Z6970 u70 70) u128 128),Z1152,Z1152⟩,⟨Z2047,(R Z7704 u128 128),Z2047,Z2047⟩,(R u60 Z3063 60)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5812 u56 56) u62 62) u120 120) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u26 Z1324 26),(R Z7169 u128 128),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u107 Z2241 107),Z3500⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),(R Z6456 u88 88),(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1579,(R Z7427 u88 88),Z1579,Z1579⟩,(R u113 Z2506 113),Z3799⟩⟩,⟨⟨⟨Z88,Z5023,Z88,Z88⟩,⟨(R Z1036 u88 88),Z6869,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1879,Z7602,Z1879,Z1879⟩,(R (R Z2786 u120 120) u126 126)⟩,⟨⟨Z322,(R (R Z5484 u56 56) u120 120),Z322,Z322⟩,⟨Z1186,(R Z6988 u70 70),Z1186,Z1186⟩,⟨Z2077,Z7738,Z2077,Z2077⟩,Z3234⟩,⟨⟨(R u78 Z496 78),(R (R (R (R Z5864 u56 56) u62 62) u120 120) u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1393,Z7217,Z1393,Z1393⟩,(R u45 Z2300 45),Z3569⟩,⟨⟨(R u16 Z786 16),(R Z6599 u128 128),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1617,Z7451,Z1617,Z1617⟩,(R u49 Z2531 49),Z3863⟩⟩,⟨⟨⟨Z141,(R (R Z5204 u56 56) u120 120),Z141,Z141⟩,⟨Z1097,(R Z6907 u70 70),Z1097,Z1097⟩,⟨(R Z1939 u97 97),(R Z7641 u88 88),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2839⟩,⟨⟨Z344,Z5675,Z344,Z344⟩,⟨Z1207,(R (R Z7021 u70 70) u128 128),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7776,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3320⟩,⟨⟨(R u107 Z556 107),Z6118,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 (R u26 Z1417 26) 60),(R Z7256 u128 128),(R u60 (R u26 Z1417 26) 60),(R u60 (R u26 Z1417 26) 60)⟩,(R u109 Z2325 109),Z3652⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z6730 u70 70) u128 128),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R Z7488 u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,(R u49 Z2588 49),(R (R Z4749 u62 62) u126 126)⟩⟩,⟨⟨⟨Z182,Z5276,Z182,Z182⟩,⟨Z1113,(R Z6943 u70 70),Z1113,Z1113⟩,⟨(R Z1993 u70 70),(R (R Z7666 u88 88) u128 128),(R Z1993 u70 70),(R Z1993 u70 70)⟩,(R (R (R Z2994 u90 90) u124 124) u126 126)⟩,⟨⟨(R u16 Z361 16),(R (R Z5775 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z7094 u128 128),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2206,(R Z7822 u128 128),Z2206,Z2206⟩,Z3378⟩,⟨⟨(R Z612 u80 80),Z6372,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1477 29),Z7407,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u43 Z2395 43) 45),Z3733⟩,⟨⟨(R Z988 u81 81),Z6800,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1779 u97 97),Z7531,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R (R Z2676 u120 120) u124 124),Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4932,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1008,Z6844,Z1008,Z1008⟩,⟨Z1850,Z7578,Z1850,Z1850⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R u65 Z239 65),Z5391,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1156,(R (R Z6974 u70 70) u88 88),Z1156,Z1156⟩,⟨Z2051,(R Z7717 u128 128),Z2051,Z2051⟩,(R u60 Z3072 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5824 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1330 26),Z7191,(R u26 Z1330 26),(R u26 Z1330 26)⟩,(R u60 (R u43 Z2245 43) 60),Z3517⟩,⟨⟨(R u16 Z732 16),(R Z6480 u88 88),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u29 Z1585 29),(R Z7431 u88 88),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u113 Z2512 113),Z3816⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5032 u56 56) u120 120),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1042,(R Z6877 u128 128),Z1042,Z1042⟩,⟨Z1884,Z7614,Z1884,Z1884⟩,(R Z2811 u56 56)⟩,⟨⟨Z329,Z5522,Z329,Z329⟩,⟨Z1190,(R Z6995 u70 70),Z1190,Z1190⟩,⟨Z2086,Z7752,Z2086,Z2086⟩,Z3252⟩,⟨⟨(R Z509 u90 90),Z5978,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1399,(R Z7227 u88 88),Z1399,Z1399⟩,(R u45 Z2312 45),Z3575⟩,⟨⟨(R u16 Z796 16),Z6696,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1621 u93 93),Z7459,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2551 113),Z3875⟩⟩,⟨⟨⟨Z164,Z5225,Z164,Z164⟩,⟨Z1101,(R (R Z6916 u70 70) u128 128),Z1101,Z1101⟩,⟨Z1956,(R Z7647 u88 88),Z1956,Z1956⟩,(R u113 Z2921 113)⟩,⟨⟨Z348,(R (R Z5696 u62 62) u126 126),Z348,Z348⟩,⟨Z1222,(R (R Z7030 u70 70) u128 128),Z1222,Z1222⟩,⟨Z2176,(R Z7786 u128 128),Z2176,Z2176⟩,Z3326⟩,⟨⟨Z565,Z6182,Z565,Z565⟩,⟨(R u60 (R u26 Z1429 26) 60),(R Z7271 u128 128),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,(R u45 Z2330 45),Z3683⟩,⟨⟨(R Z959 u17 17),(R Z6747 u128 128),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1742,(R Z7500 u128 128),Z1742,Z1742⟩,(R u113 Z2605 113),Z4779⟩⟩,⟨⟨⟨Z186,Z5287,Z186,Z186⟩,⟨Z1128,(R (R Z6947 u70 70) u88 88),Z1128,Z1128⟩,⟨Z2006,(R (R Z7677 u88 88) u128 128),Z2006,Z2006⟩,(R (R (R Z2998 u90 90) u124 124) u126 126)⟩,⟨⟨Z366,(R (R (R (R Z5784 u56 56) u62 62) u120 120) u126 126),Z366,Z366⟩,⟨(R u26 Z1311 26),(R Z7114 u88 88),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2227 107),(R Z7832 u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3403⟩,⟨⟨(R Z617 u80 80),Z6410,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1489 29),Z7412,(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u109 (R u107 Z2421 107) 109),Z3759⟩,⟨⟨Z992,Z6809,Z992,Z992⟩,⟨Z1784,(R Z7538 u128 128),Z1784,Z1784⟩,(R (R Z2680 u120 120) u124 124),Z4868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22364 ok22364)
