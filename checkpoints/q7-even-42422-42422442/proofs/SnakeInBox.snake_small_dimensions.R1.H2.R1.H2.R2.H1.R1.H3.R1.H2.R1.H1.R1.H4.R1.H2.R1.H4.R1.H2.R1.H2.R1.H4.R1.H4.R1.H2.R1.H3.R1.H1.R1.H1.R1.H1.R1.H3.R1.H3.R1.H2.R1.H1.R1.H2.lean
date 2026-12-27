import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s10111 : Store4 := (node (node (node (node (node (lf 1106053) (lf 2056415) (lf 134149546344456) (lf 1106053)) (node (lf 14295441557) (lf 1941613) (lf 129753110380600) (lf 14295441557)) (node (lf 401445) (lf 3408225) (lf 401445) (lf 401445)) (node (lf 44535120437257) (lf 116007872430092) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 9597689991) (lf 1040479) (lf 8707601870102859120652) (lf 9597689991)) (node (lf 1302683) (lf 62129856913489) (lf 1062939679261130788) (lf 1302683)) (node (lf 16443138197) (lf 100065222246416) (lf 16443138197) (lf 16443138197)) (node (lf 1062970472097464516) (lf 1062972118612672548) (lf 1062970472097464516) (lf 1062970472097464516))) (node (node (lf 900803498022609028) (lf 15906709733) (lf 9395699724) (lf 900803498022609028)) (node (lf 15302172804) (lf 2007157) (lf 8707718980185845383210) (lf 15302172804)) (node (lf 12819259547) (lf 2080894) (lf 12819259547) (lf 12819259547)) (node (lf 62128917192783) (lf 1728592) (lf 62128917192783) (lf 62128917192783))) (node (node (lf 43432789811215) (lf 8121032777) (lf 1062930883168108564) (lf 43432789811215)) (node (lf 3825508361) (lf 16712122600) (lf 1062957271447273528) (lf 3825508361)) (node (lf 2089151) (lf 8855365006862502707272) (lf 2089151) (lf 2089151)) (node (lf 9003002017000365523092) (lf 8560027915313891016712) (lf 9003002017000365523092) (lf 9003002017000365523092)))) (node (node (node (lf 1204363) (lf 1728667) (lf 78074720927756) (lf 1204363)) (node (lf 10671562903) (lf 131957302051044) (lf 15973220462) (lf 10671562903)) (node (lf 303117) (lf 3375485) (lf 303117) (lf 303117)) (node (lf 127556839309448) (lf 1098994316951322636) (lf 127556839309448) (lf 127556839309448))) (node (node (lf 13356032135) (lf 1826975) (lf 7010528436916257636364) (lf 13356032135)) (node (lf 8191210140627843104918) (lf 62129722695729) (lf 129753378816036) (lf 8191210140627843104918)) (node (lf 16376021140) (lf 100065759117336) (lf 16376021140) (lf 16376021140)) (node (lf 8707854107422429315212) (lf 122606687027238) (lf 8707854107422429315212) (lf 8707854107422429315212))) (node (node (lf 13624254603) (lf 15906676901) (lf 107761535320076) (lf 13624254603)) (node (lf 126456052375686) (lf 16712114389) (lf 134151828045866) (lf 126456052375686)) (node (lf 12013887643) (lf 131954818023496) (lf 12013887643) (lf 12013887643)) (node (lf 62128917192777) (lf 16376291444) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 44531361898505) (lf 1117024664621465828) (lf 90170691354660) (lf 44531361898505)) (node (lf 7046897713) (lf 17114816747) (lf 15838576696) (lf 7046897713)) (node (lf 1556656) (lf 8855446073854818779212) (lf 1556656) (lf 1556656)) (node (lf 1728663) (lf 8560036922513145774088) (lf 1728663) (lf 1728663)))) (node (node (node (lf 10000343173) (lf 9224371956932425629850) (lf 81373255860236) (lf 10000343173)) (node (lf 12282224791) (lf 131957302001868) (lf 91270471270436) (lf 12282224791)) (node (lf 1450033) (lf 3383707) (lf 1450033) (lf 1450033)) (node (lf 44535388872717) (lf 1826976) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 4899151881) (lf 15101313184) (lf 7231916387398939181068) (lf 4899151881)) (node (lf 10805829777) (lf 132507192074417) (lf 1062940778772758566) (lf 10805829777)) (node (lf 855784546461073558) (lf 7527091320773662916632) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999912930287337614) (lf 122607358115888) (lf 999912930287337614) (lf 999912930287337614))) (node (node (lf 7453250302387237781643) (lf 16040927463) (lf 129751768203276) (lf 7453250302387237781643)) (node (lf 7046750245) (lf 16712130791) (lf 1062946276331094064) (lf 7046750245)) (node (lf 137451705614490) (lf 136355548954736) (lf 137451705614490) (lf 137451705614490)) (node (lf 1728659) (lf 630578718380752904) (lf 1728659) (lf 1728659))) (node (node (lf 97316510998665) (lf 16040960235) (lf 91270202982438) (lf 97316510998665)) (node (lf 3288686629) (lf 958573) (lf 129755526299716) (lf 3288686629)) (node (lf 117111747322053) (lf 1004392885984198664) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023575) (lf 8560054936911655288840) (lf 2023575) (lf 2023575)))) (node (node (node (lf 13221601413) (lf 15101305037) (lf 6125057699778824273932) (lf 13221601413)) (node (lf 87971199107220) (lf 1144045712696983758) (lf 93469494558756) (lf 87971199107220)) (node (lf 1466515) (lf 112159850332176) (lf 1466515) (lf 1466515)) (node (lf 130305886871693) (lf 1004399484933111844) (lf 130305886871693) (lf 130305886871693))) (node (node (lf 684626317392527492) (lf 1925351) (lf 882782497342423052) (lf 684626317392527492)) (node (lf 15100813465) (lf 132507124990128) (lf 134151559610406) (lf 15100813465)) (node (lf 1107989974220062870) (lf 1687630) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53331750412365) (lf 127558314950712) (lf 53331750412365) (lf 53331750412365))) (node (node (lf 79174300680324) (lf 16577781927) (lf 765699907515662356) (lf 79174300680324)) (node (lf 7046750217) (lf 2039929) (lf 8781713125362212110384) (lf 7046750217)) (node (lf 1564735) (lf 7600977402648716738632) (lf 1564735) (lf 1564735)) (node (lf 1098999269653364932) (lf 81372987424776) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 12013707411) (lf 16040943787) (lf 1062942981286101034) (lf 12013707411)) (node (lf 7315218469) (lf 1148555359906676926) (lf 15838576720) (lf 7315218469)) (node (lf 1026937276964839556) (lf 950349690724188172) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1810643) (lf 107761266884616) (lf 1810643) (lf 1810643))))) (node (node (node (node (lf 1138821) (lf 1826971) (lf 6272532573176966791180) (lf 1138821)) (node (lf 14295408773) (lf 7584194637) (lf 1310800) (lf 14295408773)) (node (lf 401421) (lf 3490145) (lf 401421) (lf 401421)) (node (lf 127556839325892) (lf 950367282910494732) (lf 127556839325892) (lf 127556839325892))) (node (node (lf 11208302727) (lf 1843423) (lf 90169349013516) (lf 11208302727)) (node (lf 1269907) (lf 62129856913457) (lf 11006312484) (lf 1269907)) (node (lf 16443023509) (lf 109960827043856) (lf 16443023509) (lf 16443023509)) (node (lf 990904631520952460) (lf 14161313828) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 9597722763) (lf 16443580645) (lf 8707718963693170966540) (lf 9597722763)) (node (lf 12215181446) (lf 136905641320661) (lf 107763548586026) (lf 12215181446)) (node (lf 16845889715) (lf 112162400469046) (lf 16845889715) (lf 16845889715)) (node (lf 53331750395977) (lf 1099008065611399276) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 711647915559436422) (lf 136905372803303) (lf 9932570644) (lf 711647915559436422)) (node (lf 7046897701) (lf 16712106216) (lf 13153894456) (lf 7046897701)) (node (lf 12819292319) (lf 8855446071655795523656) (lf 12819292319) (lf 12819292319)) (node (lf 974937) (lf 8707601867903835865096) (lf 974937) (lf 974937)))) (node (node (node (lf 80273610948740) (lf 2056395) (lf 720657313635139596) (lf 80273610948740)) (node (lf 10268893319) (lf 1080994218402152652) (lf 747687701855387684) (lf 10268893319)) (node (lf 892965) (lf 3416479) (lf 892965) (lf 892965)) (node (lf 13893214411) (lf 14966423564) (lf 13893214411) (lf 13893214411))) (node (node (lf 7305658333200028598407) (lf 1843297) (lf 765688907835981836) (lf 7305658333200028598407)) (node (lf 8191210140627843072142) (lf 62129722499121) (lf 134151425392676) (lf 8191210140627843072142)) (node (lf 16375906452) (lf 112160387203096) (lf 16375906452) (lf 16375906452)) (node (lf 1062970472097415308) (lf 1062965521945559082) (lf 1062970472097415308) (lf 1062970472097415308))) (node (node (lf 10403045515) (lf 16443547845) (lf 9395896332) (lf 10403045515)) (node (lf 3288653861) (lf 16443547861) (lf 8707746005082144538672) (lf 3288653861)) (node (lf 16845791403) (lf 136352864600136) (lf 16845791403) (lf 16845791403)) (node (lf 101553901283135817486237712) (lf 16376389748) (lf 101553901283135817486237712) (lf 101553901283135817486237712))) (node (node (lf 44531361882121) (lf 1080992019110461640) (lf 1044925284241702948) (lf 44531361882121)) (node (lf 7046897673) (lf 2089211) (lf 16375513144) (lf 7046897673)) (node (lf 1556640) (lf 8855446074954330406990) (lf 1556640) (lf 1556640)) (node (lf 2023647) (lf 8707610875103090622472) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11074084997) (lf 6510321749) (lf 882793497290637324) (lf 11074084997)) (node (lf 31337759285257) (lf 140203907735787) (lf 6494019616045590200356) (lf 31337759285257)) (node (lf 16174686353) (lf 83572547584016) (lf 16174686353) (lf 16174686353)) (node (lf 59928820162573) (lf 1004393987374891044) (lf 59928820162573) (lf 59928820162573))) (node (node (lf 84122371432583) (lf 1892581) (lf 8707655913298387664908) (lf 84122371432583)) (node (lf 15100813471) (lf 132507057856689) (lf 11140530214) (lf 15100813471)) (node (lf 1107989974220161190) (lf 1294366) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1071978770998050958) (lf 1044957720908464176) (lf 1071978770998050958) (lf 1071978770998050958))) (node (node (lf 5167521805) (lf 15638257863) (lf 134149814779916) (lf 5167521805)) (node (lf 3825606695) (lf 16712130743) (lf 1071953475720052784) (lf 3825606695)) (node (lf 137451705548954) (lf 136350046027806) (lf 137451705548954) (lf 137451705548954)) (node (lf 64327135043605) (lf 8559919828922833928200) (lf 64327135043605) (lf 64327135043605))) (node (node (lf 97317584773261) (lf 16846266603) (lf 1044926383753330726) (lf 97317584773261)) (node (lf 401451) (lf 1711434936395595868) (lf 1062977062656868432) (lf 401451)) (node (lf 954875284611965060) (lf 1004399483054063624) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 1108007568218308758) (lf 1044909887320424456) (lf 1108007568218308758) (lf 1108007568218308758)))) (node (node (node (lf 11074183301) (lf 14832804045) (lf 6272631652368769122316) (lf 11074183301)) (node (lf 84122707067016) (lf 62129856946281) (lf 8707655926492527198244) (lf 84122707067016)) (node (lf 1990835) (lf 123154966773776) (lf 1990835) (lf 1990835)) (node (lf 130306960629957) (lf 122606552809508) (lf 130306960629957) (lf 130306960629957))) (node (node (lf 7379382255801213173892) (lf 1990891) (lf 76971183112204) (lf 7379382255801213173892)) (node (lf 15100813457) (lf 132507124957360) (lf 8707655929791062081578) (lf 15100813457)) (node (lf 8120639543) (lf 1736788) (lf 8120639543) (lf 8120639543)) (node (lf 62127843434573) (lf 14966833214) (lf 62127843434573) (lf 62127843434573))) (node (node (lf 112159850864778) (lf 15503777959) (lf 93468420816916) (lf 112159850864778)) (node (lf 3825606693) (lf 66528306077753) (lf 9003074054247129382960) (lf 3825606693)) (node (lf 69823216672799) (lf 8265060189303468556360) (lf 69823216672799) (lf 69823216672799)) (node (lf 990909030104334484) (lf 1062937482117349384) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 1220629) (lf 16846250155) (lf 1098971778305130538) (lf 1220629)) (node (lf 352269) (lf 3227973) (lf 8781713156148537688168) (lf 352269)) (node (lf 13893181639) (lf 1004392886252634124) (lf 13893181639) (lf 13893181639)) (node (lf 1810635) (lf 8707908112678497615880) (lf 1810635) (lf 1810635))))) (node (node (node (node (lf 1138823) (lf 1728715) (lf 639588116658765836) (lf 1138823)) (node (lf 954846693886673028) (lf 132507057873101) (lf 1062977066146562152) (lf 954846693886673028)) (node (lf 892977) (lf 3514795) (lf 892977) (lf 892977)) (node (lf 110514207752328) (lf 1062965519932293132) (lf 110514207752328) (lf 110514207752328))) (node (node (lf 13355786375) (lf 1827023) (lf 91268860657676) (lf 13355786375)) (node (lf 1269899) (lf 62129856716849) (lf 11006509092) (lf 1269899)) (node (lf 11946721428) (lf 136349106503696) (lf 11946721428) (lf 11946721428)) (node (lf 1062962225558880396) (lf 14966620196) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 10403029131) (lf 15638241445) (lf 104463000387596) (lf 10403029131)) (node (lf 15436529831) (lf 16712114419) (lf 127554758180906) (lf 15436529831)) (node (lf 12819194011) (lf 136351656640566) (lf 12819194011) (lf 12819194011)) (node (lf 62127843418185) (lf 15839420524) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 1187857) (lf 136905372803301) (lf 747687708834709540) (lf 1187857)) (node (lf 7046733833) (lf 1040507) (lf 15570108472) (lf 7046733833)) (node (lf 12819292319) (lf 8265069198701746569292) (lf 12819292319) (lf 12819292319)) (node (lf 1728711) (lf 90169080578056) (lf 1728711) (lf 1728711)))) (node (node (node (lf 4630585349) (lf 1663131) (lf 6493920523659648335884) (lf 4630585349)) (node (lf 12282175639) (lf 131957302051020) (lf 8560036937906308562980) (lf 12282175639)) (node (lf 7315169293) (lf 3506557) (lf 7315169293) (lf 7315169293)) (node (lf 15772262603) (lf 1062965520469164052) (lf 15772262603) (lf 15772262603))) (node (node (lf 1677860873) (lf 1585320401457348696) (lf 8707628891700623392780) (lf 1677860873)) (node (lf 8191210140077751713934) (lf 62129454063665) (lf 93469628776486) (lf 8191210140077751713934)) (node (lf 31339772796967) (lf 136349643374616) (lf 31339772796967) (lf 31339772796967)) (node (lf 61028331806735) (lf 14161362986) (lf 61028331806735) (lf 61028331806735))) (node (node (lf 11476787339) (lf 16443547813) (lf 127552744914956) (lf 11476787339)) (node (lf 3825524773) (lf 1117027414004498644) (lf 107763951239216) (lf 3825524773)) (node (lf 104465551409306) (lf 123158993305676) (lf 104465551409306) (lf 104465551409306)) (node (lf 696403) (lf 6051162634893771505672) (lf 696403) (lf 696403))) (node (node (lf 97316511015053) (lf 1117024664621465800) (lf 1062939682751217700) (lf 97316511015053)) (node (lf 15771984011) (lf 2056435) (lf 129755123646526) (lf 15771984011)) (node (lf 1441952) (lf 950336496316022792) (lf 1441952) (lf 1441952)) (node (lf 2023623) (lf 91268592222216) (lf 2023623) (lf 2023623)))) (node (node (node (lf 10000375941) (lf 794717) (lf 1098966279404814348) (lf 10000375941)) (node (lf 88520954929301) (lf 140203907735783) (lf 765702101975515172) (lf 88520954929301)) (node (lf 16107577488) (lf 83572547584016) (lf 16107577488) (lf 16107577488)) (node (lf 59928551661581) (lf 950352990869733412) (lf 59928551661581) (lf 59928551661581))) (node (node (lf 84122371432581) (lf 1925349) (lf 9002803818478277361676) (lf 84122371432581)) (node (lf 10805780625) (lf 132507124990184) (lf 127554489745446) (lf 10805780625)) (node (lf 1107989974220161174) (lf 1638472) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8781650092016033906830) (lf 14161412144) (lf 8781650092016033906830) (lf 8781650092016033906830))) (node (node (lf 112709673787531) (lf 15638257831) (lf 765690007347609614) (lf 112709673787531)) (node (lf 3825524745) (lf 17114783987) (lf 8707908134668730171440) (lf 3825524745)) (node (lf 137450900242586) (lf 116561923440716) (lf 137450900242586) (lf 137450900242586)) (node (lf 102762974726248130400632852) (lf 8707493781512778776584) (lf 102762974726248130400632852) (lf 102762974726248130400632852))) (node (node (lf 97317584773257) (lf 15906726091) (lf 1062940782262845478) (lf 97317584773257)) (node (lf 3288686605) (lf 14093884496544902398014) (lf 1071984262045827152) (lf 3288686605)) (node (lf 1026932878649892996) (lf 122604673761288) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510288981) (lf 1062924286098341896) (lf 6510288981) (lf 6510288981)))) (node (node (node (lf 13221666949) (lf 123160135106764) (lf 738667308461096972) (lf 13221666949)) (node (lf 87971199107208) (lf 62129856946257) (lf 96768029491236) (lf 87971199107208)) (node (lf 12013838485) (lf 136349106503696) (lf 12013838485) (lf 12013838485)) (node (lf 130305886822541) (lf 1044957720103157796) (lf 130305886822541) (lf 130305886822541))) (node (node (lf 900799099506311300) (lf 133056612319460) (lf 1062926485121597452) (lf 900799099506311300)) (node (lf 1008894837821472912) (lf 132506990739632) (lf 96768432144426) (lf 1008894837821472912)) (node (lf 8120639513) (lf 1835104) (lf 8120639513) (lf 8120639513)) (node (lf 53331750412361) (lf 1062965523690389572) (lf 53331750412361) (lf 53331750412361))) (node (node (lf 112159649513604) (lf 8121098345) (lf 8707655917696434176020) (lf 112159649513604)) (node (lf 3288637449) (lf 16712122612) (lf 129754184122416) (lf 3288637449)) (node (lf 1564855) (lf 8855355999663247949896) (lf 1564855) (lf 1564855)) (node (lf 1098999269653364884) (lf 6125057697579801018376) (lf 1098999269653364884) (lf 1098999269653364884))) (node (node (lf 10268876947) (lf 15772246187) (lf 11409817642) (lf 10268876947)) (node (lf 892971) (lf 3244369) (lf 129757942218856) (lf 892971)) (node (lf 15503843527) (lf 950350790235832332) (lf 15503843527) (lf 15503843527)) (node (lf 2056413) (lf 127552476479496) (lf 2056413) (lf 2056413))))) (node (node (node (node (lf 1204359) (lf 2056403) (lf 639588118269378572) (lf 1204359)) (node (lf 10268893331) (lf 132507057823949) (lf 15839002732) (lf 10268893331)) (node (lf 7315267597) (lf 3252619) (lf 7315267597) (lf 7315267597)) (node (lf 1044945627757707400) (lf 1062972117002059788) (lf 1044945627757707400) (lf 1044945627757707400))) (node (node (lf 11208351879) (lf 2089183) (lf 6494019602851450667020) (lf 11208351879)) (node (lf 88521357615247) (lf 62129722695761) (lf 127554355527716) (lf 88521357615247)) (node (lf 16376021156) (lf 139647641436176) (lf 16376021156) (lf 16376021156)) (node (lf 1062970472097464460) (lf 1004399485067329574) (lf 1062970472097464460) (lf 1062970472097464460))) (node (node (lf 11476770955) (lf 16443613413) (lf 8707745985290935238668) (lf 11476770955)) (node (lf 15436406918) (lf 16712114405) (lf 129753781469226) (lf 15436406918)) (node (lf 16845889707) (lf 112163608428616) (lf 16845889707) (lf 16845889707)) (node (lf 62128917192781) (lf 15839518828) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 9346855575561) (lf 136905372803273) (lf 765702107344224292) (lf 9346855575561)) (node (lf 3825606665) (lf 17114816755) (lf 1099008059235991608) (lf 3825606665)) (node (lf 12819243169) (lf 8855365009061525962828) (lf 12819243169) (lf 12819243169)) (node (lf 2023635) (lf 747672308692598792) (lf 2023635) (lf 2023635)))) (node (node (node (lf 9463472261) (lf 2056347) (lf 8707529812508821061644) (lf 9463472261)) (node (lf 10671546503) (lf 130307833233612) (lf 8707610890496253411364) (lf 10671546503)) (node (lf 892941) (lf 3359103) (lf 892941) (lf 892941)) (node (lf 59928820162629) (lf 14161182740) (lf 59928820162629) (lf 59928820162629))) (node (node (lf 4899086345) (lf 15101313244) (lf 93467883945996) (lf 4899086345)) (node (lf 10805829785) (lf 132507192107185) (lf 1044926379994841126) (lf 10805829785)) (node (lf 34638441930791) (lf 109961363914776) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071978770998051014) (lf 14966669354) (lf 1071978770998051014) (lf 1071978770998051014))) (node (node (lf 13624500363) (lf 15369543845) (lf 9003074034455920082956) (lf 13624500363)) (node (lf 2617548809) (lf 16712130803) (lf 1044931877553176624) (lf 2617548809)) (node (lf 137451705614506) (lf 136353133035596) (lf 137451705614506) (lf 137451705614506)) (node (lf 1745107) (lf 6124949611188743929864) (lf 1745107) (lf 1745107))) (node (node (lf 97316511015049) (lf 1117024664621449416) (lf 11007164452) (lf 97316511015049)) (node (lf 15704875146) (lf 2056427) (lf 13153992772) (lf 15704875146)) (node (lf 11953940561512800755716) (lf 1004379691844468744) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1630359) (lf 765686707202113544) (lf 1630359) (lf 1630359)))) (node (node (node (lf 11074117765) (lf 15101305045) (lf 10738565132) (lf 11074117765)) (node (lf 88520954912905) (lf 1144046262788374758) (lf 8707628904894762926116) (lf 88520954912905)) (node (lf 1499315) (lf 1179664) (lf 1499315) (lf 1499315)) (node (lf 130305886871749) (lf 950356289404665892) (lf 130305886871749) (lf 130305886871749))) (node (node (lf 110511187435657) (lf 1990885) (lf 96766418878476) (lf 110511187435657)) (node (lf 123705863905425) (lf 1085498367919587504) (lf 129753513033766) (lf 123705863905425)) (node (lf 1107986125593821334) (lf 1671244) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 44535523156041) (lf 14966718512) (lf 44535523156041) (lf 44535523156041))) (node (node (lf 112709673787525) (lf 16040911015) (lf 1062927584633421838) (lf 112709673787525)) (node (lf 7046897703) (lf 17114783975) (lf 8781695110963702595632) (lf 7046897703)) (node (lf 1126004372394033306) (lf 136353267253326) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 134704470204565) (lf 76974940848136) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 10403094675) (lf 15906726059) (lf 882798996190953514) (lf 10403094675)) (node (lf 352293) (lf 1148555360443547838) (lf 1071986461069115472) (lf 352293)) (node (lf 1026937276696404100) (lf 950340894631034892) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1827037) (lf 9127264264) (lf 1827037) (lf 1827037)))) (node (node (node (lf 13221798021) (lf 794719) (lf 738667310071709708) (lf 13221798021)) (node (lf 87971199090824) (lf 62129856946225) (lf 1044925280483213348) (lf 87971199090824)) (node (lf 16443138213) (lf 86871082516496) (lf 16443138213) (lf 16443138213)) (node (lf 130306960629901) (lf 1062965521542905892) (lf 130306960629901) (lf 130306960629901))) (node (node (lf 900803498022609030) (lf 7315693637) (lf 1071933684510556172) (lf 900803498022609030)) (node (lf 1351717) (lf 16443662515) (lf 11408965674) (lf 1351717)) (node (lf 12819259563) (lf 1966192) (lf 12819259563) (lf 12819259563)) (node (lf 62127843434569) (lf 14161576004) (lf 62127843434569) (lf 62127843434569))) (node (node (lf 112159850864772) (lf 7584161865) (lf 96766955749396) (lf 112159850864772)) (node (lf 7046832165) (lf 136905708437736) (lf 134152230699056) (lf 7046832165)) (node (lf 1564831) (lf 8265069196502723313736) (lf 1564831) (lf 1564831)) (node (lf 1098995421161226388) (lf 738665109437841416) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 10268876933) (lf 9224444023324234301610) (lf 127554087092280) (lf 10268876933)) (node (lf 7315218445) (lf 3391829) (lf 134156257230956) (lf 7315218445)) (node (lf 13893165191) (lf 950357387305697292) (lf 13893165191) (lf 13893165191)) (node (lf 1810587) (lf 129751499767816) (lf 1810587) (lf 1810587))))))
set_option maxRecDepth 524288 in
private def p10111 : Prog := (q (q (ReplayFast.packedGroup 6 0x20404c41df843e078c11041578102077a0a7c14f02ad0e960fe827e86e311cc0718464860b02d418240b7816e088a1a9c271055e0a2a113c22706a503e607e80f908ce0a04299837105e211ea02fc00500b1010e021805e81f303e423e43a188ce03f4236432b821603dc23c43138656014c189437581f611f21a7c31d00a60d3a11dc23b051d021e08f814c80fb021c03e8098846308cc1ba4201859a08c2063c2d30a2102ae0ae80c7011a04c4169811705d205ac17082c70a6209541004011802202aa063c2d30a2500a601480c6873b07a404d41cb850e08f20b7c18f030205ba0d6c29d035a072a01ec005000600f21c9c005000600e2025c421021e03f420d4021816a05b2008c09d01320084008804a820f0e4c083427384ee09cc0a9439b835e06cc0bf806287330a4400280c687270404085810908650e46095850303bd0e1e0ae816a86f7073c2954357831a09fa113c06106ad0176022805c82cb089c0b240e988fa03f4243401d803a03a2042c01501090dd611c828886b3005c023835901dd087e10a821e82f304ac12382be803f007c0bc4373820212a2141c283090d0b3611a823b05990dc6126829486cf091c1664361897a040424c42e782c205a216bc0010006018a130c49b01ee12ea12ec26104b90b5621a81d308190a4e275846303a6138a0e0c277051501de0dc8076837707040dd424b802214da074c24b01d1089e16b82d505ce0a4c11342bf8256049415f82cc842f085c0ec429f89e6133c14f84f4830f061c04e4203883e125205fc0bf02161082100c2ed02a1075e10b81da81d3075c0bb40cb8196039e101820101ce03a41b041f784aa091426640e783ee09dc07780030a6a011c073838a83ef0f1c0fb82010406042c1e583a5023e05421b0c1f70775036e06d837b02160e1a1aec0470a090d6e00b853486b308d406042c5848a0a5600b80c081e30e941d780f1076d072612a80c481cf04241d240df848a037600980c081b7042408783a0819309540644027804e030a069c20304020a52065c0df01a6032c1d880cd01c20b12069c0df07320e6c06980e7072607241b840cb8196036c06e83a903920dd2162c0df074e07241b940238046031a0fbc167072107260118255018d071e0fb811d023e07720e1c2e105ba098c16240e982b2054a06fc0e907720ec406f839a81d303a41d980e3073103a606d80e9073906fe09381d7024906f613b850e80ef01dc1ae81bd06cd06e60e381b8837706ec0df835a837307040e4835880ef06e40e18360809701dc025800a86930d2424f848d01aa0f821a4c349019a03841f4434987e6033c257425d84ba0d2229dc53b093a042421b453b8202040c211453989821264084842e898303ec07b8422883f03ec07b841e892b10ac08484948887105c084846e8843108407d8109092d108621680f70841002600180090109001e00080070109029e053804b00c510a621484c101f6110a214c0fd021e10a229bc097007114d612480c0820f12742118107095114ce20b848701fe11f2295c0450a560162298c0a1017914be0fe81ff02a514b612c80c88a57005400c81da8a53082c0d0452782be02840a8418783de061a292c0f7020212f21e5c3c705e20f2a291c15d022e145a290c0bd0a3f044c0b4403b800600ea28ec01700b1058e12082e28123058c048419b84ee066a28dc04701dd09f615982e2809f09f402780ee899b030400080c688bf13340e9845e849f07c404c4179849e05e217cc1f1013901ee160807a85ef061c0f682e085eb005402c40918142045c0488151029a0bbc287414b82960842056c0a10159094e02682908463091c144422185ca0882098c117026105d60ec801d02e9089610b822e8443088417a40a9811202a20f0c1cf03c1076e0e781da836308940d84223844608c20d9c225036506be11281ae836b08940da4227844e0be2114c08d013902ae11480aa815308a40544165844e0bda048c165012102b611480ac8487023404d422d83120614121825304d1087e10f822c80af015c00541d5824e146409441cd81d60f9203dc1cd00f6075228cc01b0181003e007805882e3073c0b8413583e20b72048c22901220284056413383de07b409a4131826207c4099451783fa07fc0a84515806a00cc0054305822605b2117c223045d0ba616982dc85a30b44167823c85cf0ba4173823c83bf073c0ef41dd839e0772181c241051107660e781d880830c14181403f807e000402042c5858a0b1c11e4311822e053214ac11702a10a4e149829504790c3e188830e8a27045c09a451185920b720b8c21b02e2076a12dc0470521096612d825903e50a5e13c829680db005402e405f80da016202dc05b0006017a287c04d01dd06660cc819f0421028e05280a30015066e1248288832f066c0cb82108a1b009c063450b84e609d410845098a1203040d5c233046a06aa284c0010006031c283c23901dd141613b80ee860f007c12781768357031c00280ee834b06ac0fd81a485f70c1c17d4503803e093c060429184f203ba146c28d046a0a42280c3f705b61002137c271053109b6137823304d90c2e023805885ff09ec07742ed85de0bb411e421386160bfa107c223043208ba0c5c18b0341053e13e8210829b053c107814c8093087c0fa82130459011602280490421) (q (ReplayFast.packedGroup 6 0xa604682d30051020e0d281a304920634144407b812201ec1548082816b140c0d2409f847209ba04cc2c90721023e0ae831080b3017c02c80a3008e054a03fc3ad01e603dc1cb407d80e2003a035c06b02060414223844f03a6103a037c1f301f611dc22c81d308f501ae09c810f047d00de13c823c8043075c19e401d803a008405a809f05f200dc047405d821e128424780d507c50146085805107ea03341f5405181c2033c258403784c2146201ac03502160f54070843c806b0f3420c80d5083900ce1e680cd079d008e1fd810f01fa0f4c28d83f0804301fc00e8305016a023c06082330492091401084fd09ca03f413485090989008605a8305003a023c281807f018209140c381fc803b00840378035006e00cc0388305016a05ac05b801d021a140c06e8215049a039c0ab821d0a66013c0518161028e05f410881b7078100761828037003a09b405a82370462008c054401d804202dc037803700e20c140f1821702c600741458353038209d40d981b7040500761828021042e01741828021042e02d4037807105c207c404c82e103d6079c0b18035006e00740fd806a803b0b8c01b82e1049e00740b181a3051209dc03e8050842f078c03881a0811f06d404781cd84b2073407180e507ed07360e684a2842b01c40d241fd84ba0d4412f834a81eb0e9c0ef80f503eb114c10b844883bf132422d81d3098506fe0f582dc836b0a6c1d080d504fd06860d08423021e12a20d0c10b034106b623780f708f906860848450832b07f4294413382161272088c133097a03f426e407b822201ec041413381e6041426340f181e212a407e849881e303dc08584c681a704fc07840918122133c26a829d09ad024604882a705421362048c1df09a1020e14f82a5055613ea03dc2a3055a13da03bc10f09b90176118824104d5012602e833b03ea0854024405d812201dc0ae8523022e034c18881a1039e04cc09381250596020c0d6811300f6017417782ff051e065202ec05d014a09dc08341a7844e0c92063c1070616040203bc091018e01dc11541338a06088203bc15d02620c441c381170a46095c1d7813305be06d40b4807300ea0c3c284832f034e049c0df822d00ed08ae0d081ad845606b2086c46f090e043420b4041842a0b9402082f282b7056c193429b89660fb40708490852f0f241df81d3071d056e0ad831e80f304ac03c812684d30a5c06a80e1096a09a4248429787da0ff4066826907c909fe06683e484b3129c27280e107f9056e0ad832082fb06c40d9817d052d090e20083f903a60f62109c45105e2114a0d6c0bd070d068604081170a46090c09281ad01b901ee0ae811705be0c44291807b0a0606fa03dc1a106ba068a024c11702ba04c418880490602084c284807a83bf0a6c26941cb87ae1104075844c8393113422082db08a506e600b8258836f06e40db41c7859e09fa0bac1c70195053e11a8174815b0bbc0a7408f83be0722013c0270186023c056417785720aec13181ca80830c24020830c8273117426581d309b503fe112833a80d705dc09c405580aa0692034c3d101fe0fba033c067085601a4201406780ce01ac22a430f84ee06ac1444239846608e414741bb84ee092417d405180a214520dbc07706c60da40db836a837306e40dd4025804a060a01dc0050075058e123816284af095c1cc405f8002017a163c0470a39078e06e80df049a0b8a018c1e300620c52161c0c5018608cc00080c08433030c06280050a0d062e10c818a84ff0b0c16e4259858a030416382e280c30184199401f844a007a11dc27905f508de12480dc805f0c640178346838b0cdc19c81b7066906ee0dd835f038a0d92018c0310645018618b8061067107ce205841303a6105209cc1a50346083409c41dd846e08ea0b7c05b04360dea006c00d02dd070e0a4821082eb09fc1ab81fb02ea077209cc50b051101ee03d8126813b0b440e14029805204e2044c08b0066027203dc07b024900a60f98259005101fe03f808885fb114407e842e85bf082c106815084d700dc13541cb850a072a130c245049a0b7a12ac53b03ff0d7412940578a4205aa02ac05500ad034606883e681ff03fc1fa405183f607fc02842298452095425e425386c21494079849c8203040412980f3020a125a129c49b01fa124a080c101021609820d7c1af04a6013c0d842fb81de0bae00180c085ab0ae412882bc84ab03ec21b422981e6040c2174191832203cc08281030859077e12a8023045102a6054837108e102a6054847f019a11aa054c0d101ae11a2044c0b5006a027a008c0af01120044054416585d60592020c30f0082077a052c0ef009e02941084045808a01b2134c24504d106b616581dc832b011c0834193871a0f0c0e983bc831f063c1cf80fd0729063e08580f7075505be034818f02dd06460c8810f01fa109a0c8c43301f612ea0c0c181089213bc0c984f08303060427c819108a106060c7819508950136026806282df05bc0c082fb05fa06b211fc2d5086105be11f816e875f143411c850e8753127c06c848a874f117c26f43a187ee033c251432f889613e408684a486571224241829d090d08860ec812303b5078608e811f03c1085e0e9841083af02ec11140bf83ae048c10b404b817e012a10fc32b074105c6040817083c700b4017832e8133) (ReplayFast.packedGroup 6 0x1bc0214071841e00b428180bf049a047c16680c10006019c0b380ef0299019e07781908047019c14a82350a360d6c0b5815d0586008a036c16700cf105c08780fb090e06ec23e40658452013c0e7821b04220194081838a80cb0ed41db80a4808b011409780b6807701b408b811f0376142403280550076037c02280a10426043c25b8067025e0d1201dc03b0142084c08780d5096d01b6032852f011601b41068503034600b2036c02d0a5e054c10585030345019608f806d0092039c08e8167027e05040a1808b005a065c051806480ab047c08e811705c606fc12280df0132140c0608001019201b4038833b0526090c02a816b027e03540ef80fb0849015608a80490a0604640b38055005a066c297808280ab0154045821d0292013c0a5407185c60acc005406d82d204fc114402381f2008a02ec10502650116276810f0889010e05081cb021e02cc1ff400d841e003201bc1230a76048c0ff402b81e202340d040198032042c087837880170b8c05d82c50256005403c826704c609940df813500160b740e381ed05a60b44176816f006e0ac40218071018a053c0158076806f040402e804702ee01b2005c0bb058a002c0808265024e046c01b82b8801702ec162812b002a01e4131826505620114023800b010a02440398088808b063c0df812b013a024c1768357008902ee131826505d203140d080df0182006c04c81a10a06006c0d2818106aa0a4c12180d5016f109408784b68117022c263810f085d022e07d808a801f0e4c007406980d20d2405b80d107bd02de07283a8816703ac27e407b80f60cfa029c053032102c612380af84ee0a22028c52d036900e601c8050814f057c0a640a384360782034c34901c601a201fc07301d100e6081810508a10096195833e8027140c06f8013007e009401c40a189d2043c220409f84ce0bda049c1fb0749024614a808d808e0bd4095406981ae03ac1ee406789fe0b6c27e405d84f209c4080405384f20ada024c05d00a6023400180170a0a01a40e78049060e082410383ad02aa047c07d838300ce0dda046c53500a501a600f805380a6047402981cf00920c1c08f829680cf074c1c44053878a082410380530a120552029c0530122048c087806680a70244046806900a50236048839d03ce07a409b8209040e08140fc809f0142028c0968329021e0ddc049808c8147043c1c040a1821e0dfa04fc10f06f9024600b8209040e07440f281e902aa02442848047046a002c06e80430055024610482070a360552029c1cf00920c1c02940498a06012203bc047001501be12281d480d3093406e406785e20e22029c05d0326014c087838880bb073c19d40538326043c1bb81d3070501260f2818501be060a019c35d00cd00b6037803300ee059c016852f045d00ce03b8033005a03ec02e8053009208e414682b3018a12fc26280d70959017603b81130519014e1a68053063500ce0168069051a00cc1578228806701dc034802d00660a3403781670226017414780c10002000c04882750566053408f81c904e60284053839b034e1022048c08704f902060b3822880ef01a4016822880bb0924019c02d00d20172016c06f00d209dc03b80b1015e020404f828d051e0924120809104fa072428281ab065a0c74016839300660f4204fc277048e0a3a040c277051e091c120824900de01dc058806902c602041a74077801a0a3403b8277013e0abc0de82b3009e06cc034828f048e058c04081a7069e102204fc0690a7502060e48109094612ac16d84a680ef09dc1478069051a044c048406f80de09dc147824900d2110a037c06906ea105a034c35b06ba094c02d80730359019e1d680f7074500c604081da8047120423a80230062033406f846c80cb01bc19d402380461202018c48108ea03541ed402388ea035c242401f8492146200cc38502120e7a003c0070445003613b8249051d001e003800d016602ec107801f003209dc173828f013e090415d401f8176083c02d80070451003605d820f00b602cc0c8801905720b5413c82e70531001e00382b30176083c02d81a10172001c11280ff05660ac40b380bb041e016c059801f03ee037c122816501820b5c01881310852056c0118069001a03ec03340318182006c16c82fb02620b34011800d021e139c27081d308c1003621e843f080a10e41e8800d0875008e0c0813d02760cc2003c167017602e403280770a0602fc19d8023000e002408e801b01460bfc0a840238376008c11d82b48047140c28481bb046a09340778393016e008c0c48030816f140414982db01b212e203bc0650176083c02d80b905b208940d08505001205e2032c0bb041e016c05c82d900ca140c05f807705fa077411b8367031200c428083d2811703f4228407781f60c4c09e84be80cb02ec107805b0a710176260842e80a301dc21b4035806a014402e4061841e016a026c06500c100ee20082f107fd00661078018805f07bc045804d0361006600c804f00b608940d7833b02fe05ec111822f009a02e40d982790522000c004803b02e602dc0b382af0a2e033c08f8181005e090a067c05b034102de02d82bd051e0246124853a8033013c0d7817f009a06cc13c82b10032091417d40198122041c063805b0032062a048c27704820a3a046c36d06de084201bc251006d))) (q (ReplayFast.packedGroup 5 0x1e00183590002001c01f8111000f0d6c001c0010006044c003807300ea068429c8277015e0c0c0d58068800f00040018113000e087c086825b0049001e0b580010006044c00581ac800b075c000400384aa0032000c001000a03c4003804f000a000401580030342011c02d851b05ea0bfc1668125039e05d410d81c2800f00141078006800b00b4107800502da0044159816b02ba003c0008539043202a2008c00502d6003c0008539001704fc0588126800b003c0088115001e00440058277000600b40008287056603bc0e6800504960e4c01e8171057d0046000853a8017002c007c00106ba06b40078001000600b40ce819f0022076c0bc4011801e0d740168001033a067c17a805f0022025c04a808f019600cc0284011817a0024053812103b1003e016819f045d0036006805d06e5003602e84dc8017000429c400780b6001a001c003022a000c000800b001a041c0b180ae801b002c000804705ea05a409f81248017000412940038002000c0b4800b01a604fc0a0814300fe040411481990059002e0928127006e041c00a80c68007000c016828502c60272003c0010341000e00081a10002000c0af80110156009c00781b4800700040d08003000201f402380f080070004001805f0156030c0da40038032036c001815d0052015a001c04b043200d2000c5030046001c00980030092059c07381e30372003402a81bb05be145c0d48017013e002c126812305f6030413d80ed015a0004293853100c6026c0178317009a0714203810f08ad005e00980070372010a006c0230006059c0098007001a0454005811f0a2e08ba001c017048a030400980030a0a0b1401c40178026001c00b801b0376007a00dc19b05c6093406080030036019a00fc05305c6019c12682ea803709e403d401786b2004e00381b90046004c04080168027004c107802c802f01540a64013800e06e40454007802e018400b8503017e0cec003801b0026140c0c8801f040203d200dc023002e02e428180bf000e003408a833b0a0600c4035801b0012030411a80668063093416680c10006019a00bc0070046005c01d80310087066c08a8038806302040a6401786b60b1c0888013822a001e003801304920d6c01d81d500260d6c01181bb0102021a009c0230026093414a80170322059c0434017802609340608003000e0a5408f80230a060bec17f82cd0a4e02f4018851702ce00e2009c01302220b1c01c4013800e008c28181670026005c02d819500b1004e011816700760754094806f029a08d407780050496010a003c0230a0602fc05c820f000e0cec1a78013005a016c03881f5023a) (q (ReplayFast.packedGroup 2 0x140cd806d045100160068281001600140018007000200ec00e8113050a08a40a281470a0a0194004812905820084005816102b201041a0400d8006001c05a400b80160014001800700760b7c0a68517001a066c28181a8801b147c000400b800a000c003803b029a1424281802d026202840c080450685) (ReplayFast.packedGroup 0 0x4003800b000600b401c811302ce0cfc14183368007002c0018007001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10111 : (runProg 5 (evenMask 217) (s10111,get4 s10111 0) p10111).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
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
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h108 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u94 := (R u30 Z1519 30)
  have u32 := (R u62 (R u30 (R u22 Z1534 22) 30) 62)
  have u26 := (R u62 (R u30 (R u22 Z1537 22) 30) 62)
  have u14 := (R u62 (R u30 (R u22 Z1539 22) 30) 62)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R (R (R (R Z4134 u14 14) u23 23) u78 78) u87 87)
  have u33 := (R (R (R (R Z4135 u14 14) u23 23) u78 78) u87 87)
  have u97 := (R (R (R (R Z4136 u14 14) u23 23) u78 78) u87 87)
  have u20 := (R (R (R (R (R Z5074 u14 14) u23 23) u78 78) u84 84) u87 87)
  have u90 := (R (R (R (R (R Z5102 u14 14) u23 23) u26 26) u78 78) u87 87)
  have u96 := (R (R (R (R (R Z5105 u14 14) u23 23) u32 32) u78 78) u87 87)
  have good : Claims4 f s10111 := ⟨⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z2320 109),(R (R Z6883 u64 64) u128 128),(R u65 Z19 65)⟩,⟨(R u90 Z501 90),Z2734,(R (R Z7358 u16 16) u92 92),(R u90 Z501 90)⟩,⟨(R u30 (R u22 Z1106 22) 30),Z3759,(R u30 (R u22 Z1106 22) 30),(R u30 (R u22 Z1106 22) 30)⟩,⟨Z1850,(R Z6062 u92 92),Z1850,Z1850⟩⟩,⟨⟨(R u65 Z115 65),(R u45 (R u43 Z2394 43) 45),Z6942,(R u65 Z115 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z2846,(R Z7449 u92 92),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u90 Z1343 90),(R (R Z4814 u23 23) u87 87),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R Z1990 u104 104),Z6336,(R Z1990 u104 104),(R Z1990 u104 104)⟩⟩,⟨⟨(R Z193 u84 84),(R u113 Z2549 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z193 u84 84)⟩,⟨(R (R (R Z932 u81 81) u84 84) u86 86),Z2946,Z7608,(R (R (R Z932 u81 81) u84 84) u86 86)⟩,⟨(R u93 Z1504 93),(R (R (R (R Z5114 u14 14) u23 23) u78 78) u87 87),(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨Z2057,(R (R (R Z6670 u64 64) u104 104) u128 128),Z2057,Z2057⟩⟩,⟨⟨Z309,(R u20 Z2648 20),(R Z7253 u92 92),Z309⟩,⟨(R u20 Z1003 20),(R (R (R Z3103 u92 92) u108 108) u128 128),(R Z7750 u92 92),(R u20 Z1003 20)⟩,⟨(R u96 (R u93 Z1602 93) 96),Z5798,(R u96 (R u93 Z1602 93) 96),(R u96 (R u93 Z1602 93) 96)⟩,⟨Z2206,Z6788,Z2206,Z2206⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z2324 109),(R (R Z6900 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u107 Z545 107),(R (R Z2782 u86 86) u126 126),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z545 107)⟩,⟨(R u30 (R u22 Z1112 22) 30),Z3873,(R u30 (R u22 Z1112 22) 30),(R u30 (R u22 Z1112 22) 30)⟩,⟨(R (R Z1889 u104 104) u108 108),Z6094,(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z130 65),(R u109 (R u107 Z2421 107) 109),Z6963,(R u65 Z130 65)⟩,⟨Z773,Z2853,(R (R Z7485 u64 64) u128 128),Z773⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R Z4909 u14 14) u78 78),(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨Z1994,(R Z6364 u92 92),Z1994,Z1994⟩⟩,⟨⟨(R u65 Z227 65),(R u113 Z2555 113),(R (R Z7021 u64 64) u128 128),(R u65 Z227 65)⟩,⟨(R (R Z988 u81 81) u87 87),(R u90 Z2988 90),(R (R Z7632 u64 64) u128 128),(R (R Z988 u81 81) u87 87)⟩,⟨(R u93 Z1509 93),(R (R Z5161 u14 14) u78 78),(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨Z2066,(R (R Z6710 u64 64) u128 128),Z2066,Z2066⟩⟩,⟨⟨Z360,(R Z2676 u84 84),(R (R Z7297 u16 16) u92 92),Z360⟩,⟨(R u20 Z1007 20),(R u109 Z3145 109),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u20 Z1007 20)⟩,⟨(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),Z5828,(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1673 u92 92) u94 94) 96) u128 128)⟩,⟨(R u107 Z2234 107),Z6801,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u109 Z2328 109),(R (R Z6916 u64 64) u128 128),(R u65 Z63 65)⟩,⟨(R u107 Z557 107),(R (R Z2786 u86 86) u126 126),(R (R Z7410 u64 64) u128 128),(R u107 Z557 107)⟩,⟨Z1201,Z3881,Z1201,Z1201⟩,⟨Z1956,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1956,Z1956⟩⟩,⟨⟨(R u20 Z161 20),(R (R (R Z2486 u104 104) u108 108) u128 128),Z6975,(R u20 Z161 20)⟩,⟨(R u96 Z811 96),Z2873,(R Z7527 u92 92),(R u96 Z811 96)⟩,⟨(R Z1407 u92 92),Z4994,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R Z2044 u104 104),(R Z6456 u92 92),(R Z2044 u104 104),(R Z2044 u104 104)⟩⟩,⟨⟨Z244,(R u113 Z2602 113),(R (R Z7033 u64 64) u128 128),Z244⟩,⟨(R u20 Z993 20),(R u107 Z3033 107),(R Z7674 u104 104),(R u20 Z993 20)⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z5187 u14 14) u78 78),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6721 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩⟩,⟨⟨Z391,(R u113 Z2708 113),(R (R Z7310 u16 16) u92 92),Z391⟩,⟨(R u22 Z1096 22),(R u62 (R u30 Z3176 30) 62),(R (R Z7829 u64 64) u128 128),(R u22 Z1096 22)⟩,⟨Z1768,Z5972,Z1768,Z1768⟩,⟨(R u107 Z2240 107),Z6813,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u109 Z2357 109),Z6932,(R u65 Z68 65)⟩,⟨(R (R Z614 u92 92) u108 108),(R Z2839 u87 87),(R (R Z7422 u64 64) u128 128),(R (R Z614 u92 92) u108 108)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R Z4760 u14 14) u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z1979,Z6304,Z1979,Z1979⟩⟩,⟨⟨(R Z188 u84 84),(R u113 Z2511 113),(R Z6994 u92 92),(R Z188 u84 84)⟩,⟨(R u96 Z822 96),(R (R Z2890 u104 104) u128 128),(R (R Z7566 u64 64) u128 128),(R u96 Z822 96)⟩,⟨(R Z1411 u92 92),(R (R (R (R Z5108 u14 14) u23 23) u78 78) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2051,(R Z6552 u92 92),Z2051,Z2051⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R u113 Z2616 113),(R Z7175 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R u20 Z999 20),Z3052,Z7682,(R u20 Z999 20)⟩,⟨Z1572,Z5789,Z1572,Z1572⟩,⟨(R Z2202 u108 108),(R (R Z6763 u64 64) u128 128),(R Z2202 u108 108),(R Z2202 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R u113 Z2720 113),(R Z7328 u16 16),(R u65 Z440 65)⟩,⟨(R u22 Z1102 22),(R Z3261 u128 128),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u22 Z1102 22)⟩,⟨(R Z1782 u97 97),Z6042,(R Z1782 u97 97),(R Z1782 u97 97)⟩,⟨(R u109 Z2314 109),(R (R Z6868 u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z2321 109),Z6888,(R u65 Z20 65)⟩,⟨(R u90 Z505 90),(R u22 Z2750 22),(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),(R u90 Z505 90)⟩,⟨(R u30 (R u22 Z1109 22) 30),Z3762,(R u30 (R u22 Z1109 22) 30),(R u30 (R u22 Z1109 22) 30)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6074,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z117 65),(R u109 (R u107 Z2409 107) 109),(R (R Z6945 u64 64) u128 128),(R u65 Z117 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z2847,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u90 Z1353 90),(R (R Z4817 u23 23) u87 87),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z1991 u104 104),(R (R Z6346 u64 64) u128 128),(R Z1991 u104 104),(R Z1991 u104 104)⟩⟩,⟨⟨(R u65 Z221 65),(R u113 Z2550 113),Z7012,(R u65 Z221 65)⟩,⟨(R (R (R Z983 u81 81) u84 84) u87 87),Z2975,(R (R Z7617 u64 64) u128 128),(R (R (R Z983 u81 81) u84 84) u87 87)⟩,⟨(R u93 Z1505 93),(R (R Z5130 u14 14) u78 78),(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨Z2060,Z6694,Z2060,Z2060⟩⟩,⟨⟨(R Z347 u87 87),Z2659,(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z347 u87 87)⟩,⟨(R u20 Z1004 20),(R (R (R Z3104 u92 92) u108 108) u128 128),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u20 Z1004 20)⟩,⟨(R u96 Z1604 96),Z5807,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u43 Z2213 43),Z6789,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u109 Z2325 109),(R Z6901 u16 16),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u107 Z547 107),(R Z2783 u86 86),(R Z7401 u92 92),(R u107 Z547 107)⟩,⟨(R u30 (R u22 Z1113 22) 30),Z3875,(R u30 (R u22 Z1113 22) 30),(R u30 (R u22 Z1113 22) 30)⟩,⟨(R u109 Z1918 109),(R (R Z6100 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩⟩,⟨⟨Z139,Z2435,(R Z6965 u104 104),Z139⟩,⟨Z775,Z2856,(R (R Z7488 u64 64) u128 128),Z775⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R Z4913 u14 14) u78 78),(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R Z1995 u104 104),Z6434,(R Z1995 u104 104),(R Z1995 u104 104)⟩⟩,⟨⟨(R u65 Z231 65),(R u113 Z2556 113),(R (R (R Z7026 u64 64) u104 104) u128 128),(R u65 Z231 65)⟩,⟨(R u20 Z990 20),(R u90 Z2992 90),Z7669,(R u20 Z990 20)⟩,⟨(R u93 Z1510 93),(R (R Z5162 u14 14) u78 78),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨Z2072,(R (R Z6712 u64 64) u128 128),Z2072,Z2072⟩⟩,⟨⟨Z366,(R Z2677 u84 84),(R Z7302 u16 16),Z366⟩,⟨(R u20 Z1009 20),(R u109 (R u93 Z3147 93) 109),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u20 Z1009 20)⟩,⟨(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),Z5843,(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1674 u92 92) u94 94) 96) u128 128)⟩,⟨(R u107 Z2236 107),Z6802,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u45 Z2330 45),(R Z6925 u16 16),(R u65 Z64 65)⟩,⟨Z579,Z2815,Z7411,Z579⟩,⟨(R u96 Z1247 96),(R (R Z4733 u14 14) u78 78),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z1959,Z6296,Z1959,Z1959⟩⟩,⟨⟨Z172,(R u113 Z2506 113),Z6978,Z172⟩,⟨(R u96 Z813 96),Z2879,(R (R (R Z7530 u64 64) u92 92) u128 128),(R u96 Z813 96)⟩,⟨(R Z1408 u92 92),(R (R (R (R Z5059 u14 14) u23 23) u78 78) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R Z2046 u104 104),Z6476,(R Z2046 u104 104),(R Z2046 u104 104)⟩⟩,⟨⟨(R u22 Z263 22),(R u113 Z2604 113),(R (R Z7036 u64 64) u128 128),(R u22 Z263 22)⟩,⟨(R u20 Z994 20),(R u107 Z3035 107),(R Z7675 u104 104),(R u20 Z994 20)⟩,⟨(R (R u93 Z1516 93) u94 94),(R (R Z5232 u23 23) u87 87),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,⟨Z2175,Z6726,Z2175,Z2175⟩⟩,⟨⟨Z393,(R u113 Z2712 113),(R Z7315 u16 16),Z393⟩,⟨(R u30 (R u22 Z1097 22) 30),(R (R u62 Z3179 62) u64 64),(R Z7833 u104 104),(R u30 (R u22 Z1097 22) 30)⟩,⟨(R Z1779 u97 97),Z5984,(R Z1779 u97 97),(R Z1779 u97 97)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6843 u92 92),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u109 Z2360 109),Z6933,(R u65 Z69 65)⟩,⟨(R (R Z615 u92 92) u108 108),Z2841,Z7430,(R (R Z615 u92 92) u108 108)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z4763 u14 14) u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨Z1986,(R Z6312 u92 92),Z1986,Z1986⟩⟩,⟨⟨Z189,(R u113 Z2515 113),(R (R Z6995 u92 92) u104 104),Z189⟩,⟨(R u96 Z823 96),(R (R Z2891 u104 104) u128 128),Z7574,(R u96 Z823 96)⟩,⟨(R u20 Z1422 20),(R (R (R (R Z5109 u14 14) u23 23) u78 78) u87 87),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨Z2052,(R (R Z6628 u64 64) u128 128),Z2052,Z2052⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R u113 Z2617 113),(R (R Z7226 u64 64) u128 128),(R (R Z297 u78 78) u86 86)⟩,⟨(R u20 Z1000 20),Z3067,Z7683,(R u20 Z1000 20)⟩,⟨Z1591,Z5791,Z1591,Z1591⟩,⟨(R Z2203 u108 108),(R Z6775 u16 16),(R Z2203 u108 108),(R Z2203 u108 108)⟩⟩,⟨⟨Z459,(R u113 Z2725 113),(R Z7330 u16 16),Z459⟩,⟨(R u30 (R u22 Z1103 22) 30),Z3635,Z7843,(R u30 (R u22 Z1103 22) 30)⟩,⟨(R u107 Z1815 107),Z6044,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u109 Z2315 109),Z6874,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z2322 109),(R Z6891 u92 92),(R u65 Z24 65)⟩,⟨(R Z507 u78 78),Z2763,(R Z7388 u16 16),(R Z507 u78 78)⟩,⟨(R u30 (R u22 Z1110 22) 30),Z3763,(R u30 (R u22 Z1110 22) 30),(R u30 (R u22 Z1110 22) 30)⟩,⟨(R (R Z1885 u104 104) u108 108),Z6086,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z118 65),(R u109 (R u107 Z2419 107) 109),(R (R Z6958 u64 64) u128 128),(R u65 Z118 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2850,(R (R (R Z7478 u64 64) u104 104) u128 128),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R Z4823 u23 23) u87 87),(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R Z1992 u104 104),(R (R Z6348 u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩⟩,⟨⟨(R u65 Z225 65),(R u113 Z2552 113),(R (R Z7015 u64 64) u128 128),(R u65 Z225 65)⟩,⟨(R (R (R Z984 u81 81) u84 84) u87 87),(R u90 Z2976 90),(R (R Z7626 u64 64) u128 128),(R (R (R Z984 u81 81) u84 84) u87 87)⟩,⟨(R u93 Z1506 93),(R (R Z5135 u14 14) u78 78),(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨Z2061,(R (R Z6698 u64 64) u128 128),Z2061,Z2061⟩⟩,⟨⟨Z353,Z2665,(R Z7293 u16 16),Z353⟩,⟨(R u20 Z1005 20),(R u62 (R u45 Z3108 45) 62),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u20 Z1005 20)⟩,⟨(R u93 Z1610 93),Z5818,(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u107 Z2232 107),(R (R Z6792 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u109 Z2326 109),Z6905,(R u1 Z39 1)⟩,⟨(R u107 Z548 107),(R (R Z2784 u86 86) u126 126),Z7406,(R u107 Z548 107)⟩,⟨(R u22 Z1114 22),Z3878,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u109 Z1924 109),Z6218,(R u109 Z1924 109),(R u109 Z1924 109)⟩⟩,⟨⟨(R u20 Z158 20),(R (R Z2458 u16 16) u64 64),Z6967,(R u20 Z158 20)⟩,⟨Z776,Z2859,(R (R Z7500 u64 64) u128 128),Z776⟩,⟨Z1362,(R (R Z4918 u14 14) u78 78),Z1362,Z1362⟩,⟨Z2006,(R (R Z6446 u64 64) u128 128),Z2006,Z2006⟩⟩,⟨⟨(R u65 Z232 65),(R u113 Z2557 113),(R (R Z7030 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R u20 Z991 20),(R Z2993 u126 126),(R (R Z7672 u64 64) u128 128),(R u20 Z991 20)⟩,⟨(R (R u93 Z1513 93) u94 94),(R (R Z5167 u14 14) u78 78),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6716,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩⟩,⟨⟨Z382,(R Z2679 u84 84),(R Z7303 u16 16),Z382⟩,⟨(R u93 Z1088 93),(R u109 (R u93 Z3150 93) 109),(R (R Z7814 u64 64) u128 128),(R u93 Z1088 93)⟩,⟨(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),Z5954,(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128),(R (R u96 (R (R Z1677 u92 92) u94 94) 96) u128 128)⟩,⟨(R u107 Z2238 107),(R (R Z6805 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u62 (R u45 Z2332 45) 62),(R Z6930 u16 16),(R u65 Z66 65)⟩,⟨Z592,Z2818,(R Z7417 u104 104),Z592⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R Z4737 u23 23) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨Z1962,Z6298,Z1962,Z1962⟩⟩,⟨⟨Z178,(R u113 Z2507 113),Z6980,Z178⟩,⟨(R u96 Z820 96),(R (R Z2887 u104 104) u128 128),(R (R Z7560 u64 64) u128 128),(R u96 Z820 96)⟩,⟨(R Z1409 u92 92),(R (R (R (R Z5106 u14 14) u23 23) u78 78) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2048,(R (R Z6490 u64 64) u128 128),Z2048,Z2048⟩⟩,⟨⟨Z277,(R u113 Z2605 113),(R Z7101 u104 104),Z277⟩,⟨(R u20 Z997 20),(R u107 Z3037 107),Z7678,(R u20 Z997 20)⟩,⟨(R (R u93 Z1517 93) u94 94),(R (R Z5560 u23 23) u87 87),(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,⟨Z2178,Z6727,Z2178,Z2178⟩⟩,⟨⟨Z396,(R u113 Z2713 113),(R Z7316 u16 16),Z396⟩,⟨(R u22 Z1098 22),(R Z3234 u64 64),(R Z7834 u104 104),(R u22 Z1098 22)⟩,⟨(R Z1780 u97 97),(R Z5992 u92 92),(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨(R u43 Z2243 43),(R Z6844 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z2381 u78 78) u126 126),(R Z6936 u92 92),(R u65 Z70 65)⟩,⟨(R (R Z616 u92 92) u108 108),Z2843,(R (R Z7433 u64 64) u128 128),(R (R Z616 u92 92) u108 108)⟩,⟨(R u90 Z1341 90),(R (R Z4765 u14 14) u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1988,Z6332,Z1988,Z1988⟩⟩,⟨⟨(R Z190 u84 84),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6997 u92 92),(R Z190 u84 84)⟩,⟨(R Z825 u78 78),(R (R Z2892 u104 104) u128 128),(R (R Z7577 u64 64) u128 128),(R Z825 u78 78)⟩,⟨(R u20 Z1433 20),(R (R (R (R Z5110 u14 14) u23 23) u78 78) u87 87),(R u20 Z1433 20),(R u20 Z1433 20)⟩,⟨Z2054,Z6638,Z2054,Z2054⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R u20 Z2646 20),Z7234,(R (R Z298 u78 78) u86 86)⟩,⟨(R u20 Z1001 20),(R (R (R Z3101 u92 92) u108 108) u128 128),(R (R Z7684 u64 64) u128 128),(R u20 Z1001 20)⟩,⟨(R u96 (R u93 Z1599 93) 96),Z5792,(R u96 (R u93 Z1599 93) 96),(R u96 (R u93 Z1599 93) 96)⟩,⟨(R Z2204 u108 108),Z6779,(R Z2204 u108 108),(R Z2204 u108 108)⟩⟩,⟨⟨(R u90 Z488 90),(R u113 Z2726 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u90 Z488 90)⟩,⟨(R u30 (R u22 Z1104 22) 30),Z3691,(R (R Z7845 u64 64) u128 128),(R u30 (R u22 Z1104 22) 30)⟩,⟨(R u107 Z1827 107),Z6046,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u109 Z2316 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z2323 109),(R Z6895 u104 104),(R u65 Z25 65)⟩,⟨(R u107 Z542 107),Z2772,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u107 Z542 107)⟩,⟨(R u22 Z1111 22),Z3854,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨(R Z1887 u108 108),Z6088,(R Z1887 u108 108),(R Z1887 u108 108)⟩⟩,⟨⟨(R u65 Z126 65),(R u109 (R u107 Z2420 107) 109),Z6959,(R u65 Z126 65)⟩,⟨Z752,Z2852,(R (R Z7482 u64 64) u128 128),Z752⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R Z4825 u23 23) u87 87),(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R Z1993 u104 104),Z6356,(R Z1993 u104 104),(R Z1993 u104 104)⟩⟩,⟨⟨(R u65 Z226 65),(R u113 Z2553 113),Z7018,(R u65 Z226 65)⟩,⟨(R (R (R Z985 u81 81) u84 84) u87 87),(R u90 Z2987 90),(R (R Z7629 u64 64) u128 128),(R (R (R Z985 u81 81) u84 84) u87 87)⟩,⟨(R u93 Z1507 93),(R (R Z5157 u14 14) u78 78),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨Z2063,(R (R Z6700 u64 64) u128 128),Z2063,Z2063⟩⟩,⟨⟨Z354,Z2671,(R Z7294 u16 16),Z354⟩,⟨(R u20 Z1006 20),(R u109 Z3143 109),(R Z7764 u92 92),(R u20 Z1006 20)⟩,⟨(R u96 Z1659 96),Z5819,(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨(R u107 Z2233 107),(R Z6796 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u109 Z2327 109),Z6913,(R u65 Z62 65)⟩,⟨(R u107 Z556 107),(R (R Z2785 u86 86) u126 126),Z7407,(R u107 Z556 107)⟩,⟨(R u30 (R u22 Z1115 22) 30),Z3880,(R u30 (R u22 Z1115 22) 30),(R u30 (R u22 Z1115 22) 30)⟩,⟨Z1955,(R (R Z6230 u64 64) u128 128),Z1955,Z1955⟩⟩,⟨⟨(R u20 Z160 20),(R (R (R Z2482 u104 104) u108 108) u128 128),(R (R Z6970 u64 64) u128 128),(R u20 Z160 20)⟩,⟨(R u96 Z809 96),Z2870,(R Z7526 u92 92),(R u96 Z809 96)⟩,⟨Z1365,(R (R Z4970 u23 23) u87 87),Z1365,Z1365⟩,⟨(R Z2043 u104 104),(R (R Z6448 u64 64) u128 128),(R Z2043 u104 104),(R Z2043 u104 104)⟩⟩,⟨⟨(R u65 Z239 65),(R u113 Z2558 113),Z7032,(R u65 Z239 65)⟩,⟨(R u20 Z992 20),(R u107 Z3028 107),(R Z7673 u104 104),(R u20 Z992 20)⟩,⟨(R (R u93 Z1514 93) u94 94),(R (R Z5169 u14 14) u78 78),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6717,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩⟩,⟨⟨Z385,(R Z2680 u84 84),(R (R (R Z7306 u16 16) u64 64) u128 128),Z385⟩,⟨(R (R (R Z1091 u81 81) u86 86) u87 87),(R u109 (R u93 Z3151 93) 109),(R (R (R Z7822 u64 64) u104 104) u128 128),(R (R (R Z1091 u81 81) u86 86) u87 87)⟩,⟨(R Z1754 u33 33),Z5956,(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u107 Z2239 107),(R Z6808 u92 92),(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u109 Z2356 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z602,(R Z2835 u87 87),Z7419,Z602⟩,⟨(R u93 (R u90 Z1281 90) 93),(R (R (R (R Z4754 u14 14) u23 23) u78 78) u87 87),(R u93 (R u90 Z1281 90) 93),(R u93 (R u90 Z1281 90) 93)⟩,⟨Z1975,Z6302,Z1975,Z1975⟩⟩,⟨⟨Z185,(R u113 Z2508 113),(R (R Z6981 u64 64) u128 128),Z185⟩,⟨Z821,(R Z2888 u128 128),(R (R Z7563 u64 64) u128 128),Z821⟩,⟨(R Z1410 u92 92),(R (R (R (R Z5107 u14 14) u23 23) u78 78) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2050,(R (R Z6492 u64 64) u128 128),Z2050,Z2050⟩⟩,⟨⟨Z286,(R u113 Z2614 113),(R Z7159 u104 104),Z286⟩,⟨(R u20 Z998 20),(R u107 Z3042 107),Z7679,(R u20 Z998 20)⟩,⟨(R u93 Z1518 93),(R (R Z5569 u23 23) u87 87),(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨Z2201,(R (R Z6730 u64 64) u128 128),Z2201,Z2201⟩⟩,⟨⟨(R u65 Z437 65),(R u113 Z2714 113),(R Z7325 u16 16),(R u65 Z437 65)⟩,⟨(R u30 (R u22 Z1100 22) 30),(R Z3260 u128 128),(R Z7837 u104 104),(R u30 (R u22 Z1100 22) 30)⟩,⟨(R Z1781 u97 97),Z6034,(R Z1781 u97 97),(R Z1781 u97 97)⟩,⟨(R u109 Z2313 109),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u45 (R u43 Z2383 43) 45),(R Z6940 u104 104),(R u65 Z71 65)⟩,⟨(R (R Z617 u92 92) u108 108),Z2844,(R Z7448 u92 92),(R (R Z617 u92 92) u108 108)⟩,⟨(R u90 Z1342 90),(R (R Z4770 u23 23) u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1989,Z6334,Z1989,Z1989⟩⟩,⟨⟨(R Z192 u84 84),(R u49 Z2528 49),(R Z6998 u92 92),(R Z192 u84 84)⟩,⟨Z883,(R u113 Z2928 113),(R (R (R Z7596 u64 64) u92 92) u128 128),Z883⟩,⟨(R u93 Z1503 93),(R (R (R (R Z5111 u14 14) u23 23) u78 78) u87 87),(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2055,(R (R Z6650 u64 64) u128 128),Z2055,Z2055⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R u20 Z2647 20),(R (R Z7237 u64 64) u128 128),(R (R Z299 u78 78) u86 86)⟩,⟨(R u20 Z1002 20),(R (R Z3102 u92 92) u108 108),(R (R Z7687 u64 64) u128 128),(R u20 Z1002 20)⟩,⟨(R u96 (R u93 Z1601 93) 96),Z5797,(R u96 (R u93 Z1601 93) 96),(R u96 (R u93 Z1601 93) 96)⟩,⟨(R Z2205 u108 108),(R Z6783 u92 92),(R Z2205 u108 108),(R Z2205 u108 108)⟩⟩,⟨⟨(R u90 Z499 90),Z2731,(R (R Z7357 u16 16) u92 92),(R u90 Z499 90)⟩,⟨(R u22 Z1105 22),Z3708,(R (R Z7851 u64 64) u128 128),(R u22 Z1105 22)⟩,⟨(R u107 Z1828 107),Z6058,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u109 Z2317 109),(R (R Z6880 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10111 ok10111)
