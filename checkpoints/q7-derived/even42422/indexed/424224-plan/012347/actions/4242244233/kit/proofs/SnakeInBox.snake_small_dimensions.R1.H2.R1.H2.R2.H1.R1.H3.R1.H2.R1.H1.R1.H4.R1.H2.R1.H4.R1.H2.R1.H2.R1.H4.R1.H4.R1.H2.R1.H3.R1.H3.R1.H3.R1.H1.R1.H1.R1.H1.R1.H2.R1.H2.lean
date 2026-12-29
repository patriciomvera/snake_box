import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s35179 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206093) (lf 17624184446032) (lf 3589)) (node (lf 85667) (lf 24467500056) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 23385371694) (lf 17071677) (lf 17071677)) (node (lf 114383) (lf 15971287879740) (lf 114383) (lf 114383))) (node (node (lf 4758337232222555140) (lf 200005) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 31855037069) (lf 88184) (lf 31855037069) (lf 31855037069)) (node (lf 31329718921) (lf 14596209420366) (lf 31329718921) (lf 31329718921)) (node (lf 31773257) (lf 8174062599686152) (lf 31773257) (lf 31773257))) (node (node (lf 23526186635) (lf 37783056) (lf 23526186635) (lf 23526186635)) (node (lf 16654319568018) (lf 33876408396) (lf 16654319568018) (lf 16654319568018)) (node (lf 8389164252632206) (lf 14521858541582) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 55913) (lf 6626913899537428) (lf 55913) (lf 55913))) (node (node (lf 28635900563) (lf 17482178690124) (lf 28635900563) (lf 28635900563)) (node (lf 8202769947) (lf 13765133242398) (lf 8202769947) (lf 8202769947)) (node (lf 126675) (lf 34418280484) (lf 126675) (lf 126675)) (node (lf 13378667733366844) (lf 17623369175082) (lf 13378667733366844) (lf 13378667733366844)))) (node (node (node (lf 75403) (lf 205089) (lf 75403) (lf 75403)) (node (lf 15691169481860) (lf 7050088977301528) (lf 15691169481860) (lf 15691169481860)) (node (lf 5840189336935760900) (lf 8879680097648692) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124645) (lf 16247776925758) (lf 124645) (lf 124645))) (node (node (lf 71179) (lf 218453) (lf 71179) (lf 71179)) (node (lf 16539151) (lf 47215668) (lf 16539151) (lf 16539151)) (node (lf 8247326714725514) (lf 14522125405192) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 28087851) (lf 8316586795498504) (lf 28087851) (lf 28087851))) (node (node (lf 7258857692533894) (lf 47793718) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 47539877) (lf 34157427836) (lf 47539877) (lf 47539877)) (node (lf 21273105) (lf 16246153730062) (lf 21273105) (lf 21273105)) (node (lf 16271059509) (lf 7329778860313636) (lf 16271059509) (lf 16271059509))) (node (node (lf 41759383) (lf 25807585296) (lf 41759383) (lf 41759383)) (node (lf 21732014455348) (lf 12392873352232) (lf 21732014455348) (lf 21732014455348)) (node (lf 31765065) (lf 16247770634278) (lf 31765065) (lf 31765065)) (node (lf 9024618900871388) (lf 8317829383233586) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 18106885) (lf 207147) (lf 18106885) (lf 18106885)) (node (lf 15829951136902) (lf 26885001246) (lf 15829951136902) (lf 15829951136902)) (node (lf 60658375) (lf 14043226085430) (lf 60658375) (lf 60658375)) (node (lf 30726757) (lf 16383609986128) (lf 30726757) (lf 30726757))) (node (node (lf 53302923) (lf 203117) (lf 53302923) (lf 53302923)) (node (lf 32128196263) (lf 47759414) (lf 32128196263) (lf 32128196263)) (node (lf 31864494789) (lf 15972884860936) (lf 31864494789) (lf 31864494789)) (node (lf 34019333805) (lf 17616113525772) (lf 34019333805) (lf 34019333805))) (node (node (lf 21242381) (lf 99960) (lf 21242381) (lf 21242381)) (node (lf 8470160935) (lf 14591655979038) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 15350788818964) (lf 124627) (lf 124627)) (node (lf 33354359) (lf 17617730436132) (lf 33354359) (lf 33354359))) (node (node (lf 14863981684872) (lf 13213483683856) (lf 14863981684872) (lf 14863981684872)) (node (lf 17062723127) (lf 25195560) (lf 17062723127) (lf 17062723127)) (node (lf 6237280849675981850) (lf 15971283161130) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 34291445439) (lf 17620152655932) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 10235399) (lf 210231) (lf 10235399) (lf 10235399)) (node (lf 10492234942923786) (lf 54041640) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877871624) (lf 7191381591232576) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 118375) (lf 34421712492) (lf 118375) (lf 118375))) (node (node (lf 11839114384516) (lf 221561) (lf 11839114384516) (lf 11839114384516)) (node (lf 33297) (lf 28504533056) (lf 33297) (lf 33297)) (node (lf 14919441935) (lf 15349712975884) (lf 14919441935) (lf 14919441935)) (node (lf 17074789935) (lf 6697969033705486) (lf 17074789935) (lf 17074789935))) (node (node (lf 13380115) (lf 34142509182) (lf 13380115) (lf 13380115)) (node (lf 25683644055) (lf 7190140077239326) (lf 25683644055) (lf 25683644055)) (node (lf 8599858840176788) (lf 14525085546532) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33356411) (lf 8175715893671974) (lf 33356411) (lf 33356411))) (node (node (lf 8139281) (lf 13213492084752) (lf 8139281) (lf 8139281)) (node (lf 25954184863) (lf 12531149073460) (lf 25954184863) (lf 25954184863)) (node (lf 113245) (lf 14527773581362) (lf 113245) (lf 113245)) (node (lf 199939) (lf 17623374417982) (lf 199939) (lf 199939))))) (node (node (node (node (lf 9735) (lf 203023) (lf 17624190737512) (lf 9735)) (node (lf 13569905189) (lf 27420301336) (lf 13569905189) (lf 13569905189)) (node (lf 50691773) (lf 8950048037044270) (lf 50691773) (lf 50691773)) (node (lf 52837) (lf 16383604743228) (lf 52837) (lf 52837))) (node (node (lf 20573393543) (lf 211273) (lf 20573393543) (lf 20573393543)) (node (lf 16241060825228) (lf 24473267246) (lf 16241060825228) (lf 16241060825228)) (node (lf 8177644761352328) (lf 17345794850900) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 31333140680) (lf 8174200038640648) (lf 31333140680) (lf 31333140680))) (node (node (lf 27821153927) (lf 42807320) (lf 27821153927) (lf 27821153927)) (node (lf 8201201173) (lf 54063182) (lf 8201201173) (lf 8201201173)) (node (lf 10892384841) (lf 15347297571854) (lf 10892384841) (lf 10892384841)) (node (lf 124531) (lf 8316450967156756) (lf 124531) (lf 124531))) (node (node (lf 28635900549) (lf 51179616) (lf 28635900549) (lf 28635900549)) (node (lf 16525325867) (lf 8880501778585630) (lf 16525325867) (lf 16525325867)) (node (lf 114327) (lf 15348377609254) (lf 114327) (lf 114327)) (node (lf 34560407229) (lf 17624979793962) (lf 34560407229) (lf 34560407229)))) (node (node (node (lf 99987) (lf 204069) (lf 99987) (lf 99987)) (node (lf 7394316839) (lf 8879676339552280) (lf 7394316839) (lf 7394316839)) (node (lf 30791799493) (lf 14592713467956) (lf 30791799493) (lf 30791799493)) (node (lf 124647) (lf 16797532743742) (lf 124647) (lf 124647))) (node (node (lf 11279883) (lf 218455) (lf 11279883) (lf 11279883)) (node (lf 14910510631) (lf 27696077876) (lf 14910510631) (lf 14910510631)) (node (lf 14651005509) (lf 14523736024072) (lf 14651005509) (lf 14651005509)) (node (lf 62248619) (lf 8317823746088968) (lf 62248619) (lf 62248619))) (node (node (lf 7259959083209862) (lf 50415168) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32930883237) (lf 21221625886) (lf 32930883237) (lf 32930883237)) (node (lf 25469457) (lf 16795909548046) (lf 25469457) (lf 25469457)) (node (lf 6705727163172169780) (lf 17615046071332) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 48049811) (lf 28491950096) (lf 48049811) (lf 48049811)) (node (lf 34006723245) (lf 17340694551592) (lf 34006723245) (lf 34006723245)) (node (lf 56994457) (lf 16797526452262) (lf 56994457) (lf 56994457)) (node (lf 8918858818762940) (lf 17624176581682) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 51712645) (lf 203057) (lf 51712645) (lf 51712645)) (node (lf 14103629349) (lf 41467934) (lf 14103629349) (lf 14103629349)) (node (lf 60657287) (lf 24459132982) (lf 60657287) (lf 60657287)) (node (lf 30722597) (lf 16248990390376) (lf 30722597) (lf 30722597))) (node (node (lf 9434636550935556) (lf 216433) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16380782793894) (lf 50364474) (lf 16380782793894) (lf 16380782793894)) (node (lf 31867640517) (lf 16385201724424) (lf 31867640517) (lf 31867640517)) (node (lf 31869737645) (lf 17618529454092) (lf 31869737645) (lf 31869737645))) (node (node (lf 41489) (lf 66668158) (lf 41489) (lf 41489)) (node (lf 10915272581735446) (lf 11978420542494) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 15725791765) (lf 16246155302932) (lf 15725791765) (lf 15725791765)) (node (lf 64874167) (lf 8600951750447140) (lf 64874167) (lf 64874167))) (node (node (lf 41760395) (lf 17336668016656) (lf 41760395) (lf 41760395)) (node (lf 8471211567) (lf 25795002408) (lf 8471211567) (lf 8471211567)) (node (lf 128733) (lf 16385210637354) (lf 128733) (lf 128733)) (node (lf 9024756338244798) (lf 17623373893692) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 43848327) (lf 220471) (lf 43848327) (lf 43848327)) (node (lf 16103756617378) (lf 66123816) (lf 16103756617378) (lf 16103756617378)) (node (lf 31327621831) (lf 8950600208781376) (lf 31327621831) (lf 31327621831)) (node (lf 27037223) (lf 34422242926) (lf 27037223) (lf 27037223))) (node (node (lf 14041895736452) (lf 212349) (lf 14041895736452) (lf 14041895736452)) (node (lf 7932765715) (lf 34141699136) (lf 7932765715) (lf 7932765715)) (node (lf 6020685853485732878) (lf 14527763619852) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 34288279215) (lf 17617456232462) (lf 34288279215) (lf 34288279215))) (node (node (lf 47001235) (lf 14594749278262) (lf 47001235) (lf 47001235)) (node (lf 48065177) (lf 8878989950086174) (lf 48065177) (lf 48065177)) (node (lf 61017) (lf 14526159292452) (lf 61017) (lf 61017)) (node (lf 66451187) (lf 17617730960422) (lf 66451187) (lf 66451187))) (node (node (lf 25443857) (lf 7191375148781584) (lf 25443857) (lf 25443857)) (node (lf 34276212383) (lf 27425544250) (lf 34276212383) (lf 34276212383)) (node (lf 24422989) (lf 16383602121778) (lf 24422989) (lf 24422989)) (node (lf 206083) (lf 8601367556971582) (lf 206083) (lf 206083))))) (node (node (node (node (lf 71301) (lf 205077) (lf 17624997095532) (lf 71301)) (node (lf 10280713976038404) (lf 39907352) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 35395) (lf 17340694589486) (lf 35395) (lf 35395)) (node (lf 54887) (lf 34409063996) (lf 54887) (lf 54887))) (node (node (lf 27015844485) (lf 212301) (lf 27015844485) (lf 27015844485)) (node (lf 89647) (lf 27426068526) (lf 89647) (lf 89647)) (node (lf 20748875) (lf 14518635730952) (lf 20748875) (lf 20748875)) (node (lf 61197512) (lf 7330599735944200) (lf 61197512) (lf 61197512))) (node (node (lf 23529856651) (lf 42810398) (lf 23529856651) (lf 23529856651)) (node (lf 15717393941) (lf 55636052) (lf 15717393941) (lf 15717393941)) (node (lf 21274185) (lf 15349713500174) (lf 21274185) (lf 21274185)) (node (lf 64349875) (lf 17620142170132) (lf 64349875) (lf 64349875))) (node (node (lf 7471476828873860) (lf 10464698314768) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 5660817894048289818) (lf 14589766969374) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8670640303869078) (lf 15349988228134) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 34560404205) (lf 8386823738390578) (lf 34560404205) (lf 34560404205)))) (node (node (node (lf 5509637) (lf 200999) (lf 5509637) (lf 5509637)) (node (lf 5299825134215644166) (lf 20432601112) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8036632798268098) (lf 17478939361332) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120515) (lf 16247778498628) (lf 120515) (lf 120515))) (node (node (lf 37558923) (lf 211297) (lf 37558923) (lf 37558923)) (node (lf 14910508559) (lf 33870116916) (lf 14910508559) (lf 14910508559)) (node (lf 5984022775292528652) (lf 14525346642952) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65918635) (lf 8600947992350728) (lf 65918635) (lf 65918635))) (node (node (lf 10876100109) (lf 53577292) (lf 10876100109) (lf 10876100109)) (node (lf 64322229) (lf 14177439076382) (lf 64322229) (lf 64322229)) (node (lf 28105347729) (lf 14522128550932) (lf 28105347729) (lf 28105347729)) (node (lf 34021419701) (lf 8597240898675748) (lf 34021419701) (lf 34021419701))) (node (node (lf 78361) (lf 34129116176) (lf 78361) (lf 78361)) (node (lf 17343127578796) (lf 13768073439272) (lf 17343127578796) (lf 17343127578796)) (node (lf 47691) (lf 14525087119402) (lf 47691) (lf 47691)) (node (lf 13449173917023294) (lf 8386962519522364) (lf 13449173917023294) (lf 13449173917023294)))) (node (node (node (lf 43330181) (lf 202035) (lf 43330181) (lf 43330181)) (node (lf 10766857) (lf 88104) (lf 10766857) (lf 10766857)) (node (lf 14114132549) (lf 17343110479930) (lf 14114132549) (lf 14114132549)) (node (lf 61196997) (lf 16798746208360) (lf 61196997) (lf 61196997))) (node (node (lf 18427024513540) (lf 207221) (lf 18427024513540) (lf 18427024513540)) (node (lf 17063465) (lf 55617594) (lf 17063465) (lf 17063465)) (node (lf 8318658068976836) (lf 34418266120) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16317982808236) (lf 17624166620172) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 28089588361) (lf 26894700584) (lf 28089588361) (lf 28089588361)) (node (lf 48064151) (lf 7190002638284830) (lf 48064151) (lf 48064151)) (node (lf 32940337861) (lf 16797521733652) (lf 32940337861) (lf 32940337861)) (node (lf 17487962426550) (lf 17624978221092) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 5155429569463331854) (lf 14179335445520) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062196783) (lf 14595931543592) (lf 17062196783) (lf 17062196783)) (node (lf 114331) (lf 34418283562) (lf 114331) (lf 114331)) (node (lf 67501308) (lf 17624179203132) (lf 67501308) (lf 67501308)))) (node (node (node (lf 52240007) (lf 198973) (lf 52240007) (lf 52240007)) (node (lf 25412589221) (lf 47798326) (lf 25412589221) (lf 25412589221)) (node (lf 31327621829) (lf 8881056097806400) (lf 31327621829) (lf 31327621829)) (node (lf 61197991) (lf 7327988395808776) (lf 61197991) (lf 61197991))) (node (node (lf 10615529999) (lf 210303) (lf 10615529999) (lf 10615529999)) (node (lf 5516420680164066322) (lf 52478024) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 28105870991) (lf 16246153205772) (lf 28105870991) (lf 28105870991)) (node (lf 17486886575278) (lf 6274108103346196) (lf 17486886575278) (lf 17486886575278))) (node (node (lf 11415071237) (lf 26894712904) (lf 11415071237) (lf 11415071237)) (node (lf 50425012) (lf 14177439085598) (lf 50425012) (lf 50425012)) (node (lf 60951) (lf 15972892200996) (lf 60951) (lf 60951)) (node (lf 17488635880682) (lf 17623368126502) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 25461273) (lf 14038125811728) (lf 25461273) (lf 25461273)) (node (lf 34275679903) (lf 14595954616396) (lf 34275679903) (lf 34275679903)) (node (lf 66435797) (lf 34415141938) (lf 66435797) (lf 66435797)) (node (lf 198921) (lf 17620154753092) (lf 198921) (lf 198921))))) (node (node (node (node (lf 71303) (lf 213279) (lf 71303) (lf 71303)) (node (lf 30783396517) (lf 20426280984) (lf 30783396517) (lf 30783396517)) (node (lf 100933) (lf 24184386612) (lf 100933) (lf 100933)) (node (lf 54851) (lf 15350799829054) (lf 54851) (lf 54851))) (node (node (lf 13763258682500) (lf 218447) (lf 13763258682500) (lf 13763258682500)) (node (lf 29122091) (lf 45674542) (lf 29122091) (lf 29122091)) (node (lf 61709003) (lf 14519709476872) (lf 61709003) (lf 61709003)) (node (lf 32299627) (lf 8175711867140104) (lf 32299627) (lf 32299627))) (node (node (lf 27824823943) (lf 88227) (lf 27824823943) (lf 27824823943)) (node (lf 15717386773) (lf 66123872) (lf 15717386773) (lf 15717386773)) (node (lf 13040392777) (lf 15350787246094) (lf 13040392777) (lf 13040392777)) (node (lf 8813030826419378) (lf 17624168717332) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 8139287) (lf 23391656976) (lf 8139287) (lf 8139287)) (node (lf 16794286651) (lf 17475986571294) (lf 16794286651) (lf 16794286651)) (node (lf 23374361) (lf 15352404156454) (lf 23374361) (lf 23374361)) (node (lf 34021432029) (lf 8316592432643122) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 9705989) (lf 197931) (lf 9705989) (lf 9705989)) (node (lf 31050256007) (lf 24200636446) (lf 31050256007) (lf 31050256007)) (node (lf 8036632797480068) (lf 17341768299574) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 8530729332999330) (lf 34418296900) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 40705675) (lf 218465) (lf 40705675) (lf 40705675)) (node (lf 25681548943) (lf 26891292726) (lf 25681548943) (lf 25681548943)) (node (lf 31863445189) (lf 14527762571272) (lf 31863445189) (lf 31863445189)) (node (lf 32823909) (lf 8601360309214216) (lf 32823909) (lf 32823909))) (node (node (lf 21242383) (lf 49187) (lf 21242383) (lf 21242383)) (node (lf 32932981397) (lf 17338547064862) (lf 32932981397) (lf 32932981397)) (node (lf 28105085072) (lf 14525081352212) (lf 28105085072) (lf 28105085072)) (node (lf 16868812368052) (lf 8175715625236516) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 40185481) (lf 10877019896848) (lf 40185481) (lf 40185481)) (node (lf 8740697631) (lf 24452820008) (lf 8740697631) (lf 8740697631)) (node (lf 63059) (lf 14526160865322) (lf 63059) (lf 63059)) (node (lf 34560931567) (lf 17618542037052) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 69127) (lf 212277) (lf 69127) (lf 69127)) (node (lf 87595) (lf 29736) (lf 87595) (lf 87595)) (node (lf 14114132489) (lf 28479367226) (lf 14114132489) (lf 14114132489)) (node (lf 62245541) (lf 16386966215788) (lf 62245541) (lf 62245541))) (node (node (lf 23257750149) (lf 214393) (lf 23257750149) (lf 23257750149)) (node (lf 24081) (lf 66649146) (lf 24081) (lf 24081)) (node (lf 8318657665534092) (lf 15346760174604) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122479) (lf 17614503431182) (lf 122479) (lf 122479))) (node (node (lf 27955371148) (lf 24472798774) (lf 27955371148) (lf 27955371148)) (node (lf 64847543) (lf 12390743697438) (lf 64847543) (lf 64847543)) (node (lf 32939281045) (lf 15346766466084) (lf 32939281045) (lf 32939281045)) (node (lf 13237654830239832) (lf 8597241167111206) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 15281266963606) (lf 13213483693072) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062194719) (lf 28479367208) (lf 17062194719) (lf 17062194719)) (node (lf 128715) (lf 14525357653042) (lf 128715) (lf 128715)) (node (lf 67501248) (lf 8177093504442430) (lf 67501248) (lf 67501248)))) (node (node (node (lf 70153) (lf 197951) (lf 70153) (lf 70153)) (node (lf 31859235499) (lf 53565516) (lf 31859235499) (lf 31859235499)) (node (lf 31325522569) (lf 7473269960645704) (lf 31325522569) (lf 31325522569)) (node (lf 64868007) (lf 8595175556261896) (lf 64868007) (lf 64868007))) (node (node (lf 4866635141830415366) (lf 217471) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32662972051) (lf 27702369356) (lf 32662972051) (lf 32662972051)) (node (lf 32132404879) (lf 16797519636492) (lf 32132404879) (lf 32132404879)) (node (lf 56941) (lf 17614236567572) (lf 56941) (lf 56941))) (node (node (lf 9716666117399556) (lf 14595952257100) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 50423960) (lf 17475986551838) (lf 50423960) (lf 50423960)) (node (lf 111303) (lf 16385209064484) (lf 111303) (lf 111303)) (node (lf 16807934525) (lf 8175716430542890) (lf 16807934525) (lf 16807934525))) (node (node (lf 20003) (lf 39866392) (lf 20003) (lf 20003)) (node (lf 17480567053470) (lf 12530323844142) (lf 17480567053470) (lf 17480567053470)) (node (lf 49759) (lf 14526165583932) (lf 49759) (lf 49759)) (node (lf 198925) (lf 8389851421921360) (lf 198925) (lf 198925)))))) (node (node (node (node (node (lf 5637) (lf 208141) (lf 17624989755472) (lf 5637)) (node (lf 87715) (lf 39875608) (lf 87715) (lf 87715)) (node (lf 17071677) (lf 17340694557742) (lf 17071677) (lf 17071677)) (node (lf 130783) (lf 15972898492476) (lf 130783) (lf 130783))) (node (node (lf 4758337233296296964) (lf 202053) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 31859235469) (lf 66148476) (lf 31859235469) (lf 31859235469)) (node (lf 8177645701663940) (lf 27680358478) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 31773225) (lf 17614233421832) (lf 31773225) (lf 31773225))) (node (node (lf 27821153931) (lf 51191824) (lf 27821153931) (lf 27821153931)) (node (lf 16654588003474) (lf 34144844876) (lf 16654588003474) (lf 16654588003474)) (node (lf 8389164252630158) (lf 14522126978062) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 55889) (lf 8597238751192084) (lf 55889) (lf 55889))) (node (node (lf 24333593221) (lf 27700019278) (lf 24333593221) (lf 24333593221)) (node (lf 16524801579) (lf 7262020650440734) (lf 16524801579) (lf 16524801579)) (node (lf 108183) (lf 14522670142502) (lf 108183) (lf 108183)) (node (lf 13378667731269692) (lf 8601227433662506) (lf 13378667731269692) (lf 13378667731269692)))) (node (node (node (lf 83595) (lf 198949) (lf 83595) (lf 83595)) (node (lf 15692243223684) (lf 7190826466705432) (lf 15692243223684) (lf 15692243223684)) (node (lf 28642218693) (lf 7473129837336628) (lf 28642218693) (lf 28642218693)) (node (lf 117443) (lf 16383605267518) (lf 117443) (lf 117443))) (node (node (lf 3938827) (lf 210263) (lf 3938827) (lf 3938827)) (node (lf 29130287) (lf 25817022516) (lf 29130287) (lf 29130287)) (node (lf 105037) (lf 15346759126024) (lf 105037) (lf 105037)) (node (lf 62773995) (lf 17617723096072) (lf 62773995) (lf 62773995))) (node (node (lf 7259957204161670) (lf 51211318) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 47539861) (lf 11978407432222) (lf 47539861) (lf 47539861)) (node (lf 25469513) (lf 16247764342798) (lf 25469513) (lf 25469513)) (node (lf 16807938645) (lf 8174203796737060) (lf 16807938645) (lf 16807938645))) (node (node (lf 40185479) (lf 26881331216) (lf 40185479) (lf 40185479)) (node (lf 25953659565) (lf 12530312829992) (lf 25953659565) (lf 25953659565)) (node (lf 23368217) (lf 16383598976038) (lf 23368217) (lf 23368217)) (node (lf 9024618900871356) (lf 17620150034482) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 37032581) (lf 208171) (lf 37032581) (lf 37032581)) (node (lf 8104935922943110) (lf 27421874206) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 52792967) (lf 14180665039926) (lf 52792967) (lf 52792967)) (node (lf 28625477) (lf 16385220598864) (lf 28625477) (lf 28625477))) (node (node (lf 7118946179815563) (lf 209261) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 32123997839) (lf 47771702) (lf 32123997839) (lf 32123997839)) (node (lf 28105345677) (lf 16246152157192) (lf 28105345677) (lf 28105345677)) (node (lf 31871310509) (lf 8316449893414924) (lf 31871310509) (lf 31871310509))) (node (node (lf 21242381) (lf 66143868) (lf 21242381) (lf 21242381)) (node (lf 8470154775) (lf 6415534129699870) (lf 8470154775) (lf 8470154775)) (node (lf 108179) (lf 14527765717012) (lf 108179) (lf 108179)) (node (lf 31780407) (lf 8176265381054500) (lf 31780407) (lf 31780407))) (node (node (lf 79387) (lf 14038120550416) (lf 79387) (lf 79387)) (node (lf 8740691487) (lf 34124362792) (lf 8740691487) (lf 8740691487)) (node (lf 114397) (lf 15972893773866) (lf 114397) (lf 114397)) (node (lf 34291441343) (lf 8319479992864828) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 18632199) (lf 213303) (lf 18632199) (lf 18632199)) (node (lf 23533541003) (lf 55617576) (lf 23533541003) (lf 23533541003)) (node (lf 28104298181) (lf 7472856570040384) (lf 28104298181) (lf 28104298181)) (node (lf 27577895) (lf 34421718636) (lf 27577895) (lf 27577895))) (node (node (lf 14038137640068) (lf 199555) (lf 14038137640068) (lf 14038137640068)) (node (lf 20899322941456) (lf 50380864) (lf 20899322941456) (lf 20899322941456)) (node (lf 14918913551) (lf 15349981412364) (lf 14918913551) (lf 14918913551)) (node (lf 34288293551) (lf 8175712672446478) (lf 34288293551) (lf 34288293551))) (node (node (lf 39660179) (lf 14044991363118) (lf 39660179) (lf 39660179)) (node (lf 33201942183) (lf 7260508821941278) (lf 33201942183) (lf 33201942183)) (node (lf 8600133718083732) (lf 15349719267364) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32831035) (lf 8316453383075878) (lf 32831035) (lf 32831035))) (node (node (lf 17055257) (lf 13213498376208) (lf 17055257) (lf 17055257)) (node (lf 34276212407) (lf 24204309556) (lf 34276212407) (lf 34276212407)) (node (lf 25475669) (lf 15971285258290) (lf 25475669) (lf 25475669)) (node (lf 201987) (lf 8390123883911230) (lf 201987) (lf 201987))))) (node (node (node (node (lf 9739) (lf 206095) (lf 17624996046952) (lf 9739)) (node (lf 13566757381) (lf 27688737816) (lf 13566757381) (lf 13566757381)) (node (lf 67470015) (lf 14179591298094) (lf 67470015) (lf 67470015)) (node (lf 54885) (lf 16385215355964) (lf 54885) (lf 54885))) (node (node (lf 27015844487) (lf 214345) (lf 27015844487) (lf 27015844487)) (node (lf 16243074880652) (lf 45642798) (lf 16243074880652) (lf 16243074880652)) (node (lf 8177645701663880) (lf 17345794863188) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 61197540) (lf 8596412506852360) (lf 61197540) (lf 61197540))) (node (node (lf 23529857679) (lf 51195928) (lf 23529857679) (lf 23529857679)) (node (lf 15719492147) (lf 33876932686) (lf 15719492147) (lf 15719492147)) (node (lf 13040393805) (lf 14523737596942) (lf 13040393805) (lf 13040393805)) (node (lf 30729779) (lf 8597925945964564) (lf 30729779) (lf 30729779))) (node (node (lf 12389946041476) (lf 33874049120) (lf 12389946041476) (lf 12389946041476)) (node (lf 5658706694147429402) (lf 14177450105886) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126663) (lf 14525086070822) (lf 126663) (lf 126663)) (node (lf 34023009005) (lf 6697973865543730) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 6836920372497540) (lf 207141) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 13838864935) (lf 8950045084254232) (lf 13838864935) (lf 13838864935)) (node (lf 28641168005) (lf 8881054487193652) (lf 28641168005) (lf 28641168005)) (node (lf 118467) (lf 34418293822) (lf 118467) (lf 118467))) (node (node (lf 19668491) (lf 210267) (lf 19668491) (lf 19668491)) (node (lf 8468059663) (lf 28501387316) (lf 8468059663) (lf 8468059663)) (node (lf 10891856397) (lf 15348369744904) (lf 10891856397) (lf 10891856397)) (node (lf 65920747) (lf 8388192490790920) (lf 65920747) (lf 65920747))) (node (node (lf 74257) (lf 51216448) (lf 74257) (lf 74257)) (node (lf 32930883221) (lf 13215362732062) (lf 32930883221) (lf 32930883221)) (node (lf 28105874121) (lf 34415123470) (lf 28105874121) (lf 28105874121)) (node (lf 34021435093) (lf 6626916047021092) (lf 34021435093) (lf 34021435093))) (node (node (lf 41758343) (lf 37797904) (lf 41758343) (lf 41758343)) (node (lf 25819441324) (lf 17478134029352) (lf 25819441324) (lf 25819441324)) (node (lf 56988313) (lf 34415135782) (lf 56988313) (lf 56988313)) (node (lf 9024618093459644) (lf 17624981891122) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 39131781) (lf 207153) (lf 39131781) (lf 39131781)) (node (lf 10767881) (lf 41480222) (lf 10767881) (lf 10767881)) (node (lf 8106588688450694) (lf 17341768319030) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 26511909) (lf 16248993536104) (lf 26511909) (lf 26511909))) (node (node (lf 9434636550935556) (lf 218023) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16378768215182) (lf 52465722) (lf 16378768215182) (lf 16378768215182)) (node (lf 29715958413) (lf 16795907975176) (lf 29715958413) (lf 29715958413)) (node (lf 34019318445) (lf 17623361310732) (lf 34019318445) (lf 34019318445))) (node (node (lf 19499129481) (lf 66684542) (lf 19499129481) (lf 19499129481)) (node (lf 10915272581729302) (lf 11978426833950) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128983214411523140) (lf 16247765915668) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 66973415) (lf 17623367602212) (lf 66973415) (lf 66973415))) (node (node (lf 21247108234) (lf 17474107494416) (lf 21247108234) (lf 21247108234)) (node (lf 8471211551) (lf 17343110479912) (lf 8471211551) (lf 8471211551)) (node (lf 113307) (lf 16795916888106) (lf 113307) (lf 113307)) (node (lf 9024755801373886) (lf 8390123615475772) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 52236935) (lf 210235) (lf 52236935) (lf 52236935)) (node (lf 8245123388097674) (lf 66649128) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 28104298121) (lf 14182007217216) (lf 28104298121) (lf 28104298121)) (node (lf 62771943) (lf 34423809652) (lf 62771943) (lf 62771943))) (node (node (lf 14041896524420) (lf 213919) (lf 14041896524420) (lf 14041896524420)) (node (lf 15450533427) (lf 27432884296) (lf 15450533427) (lf 15450533427)) (node (lf 6020685853485730830) (lf 15352397340684) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17486886587598) (lf 17620140597262) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 47003283) (lf 13770118172736) (lf 47003283) (lf 47003283)) (node (lf 50687641) (lf 8949358694788126) (lf 50687641) (lf 50687641)) (node (lf 45591) (lf 14527769911332) (lf 45591) (lf 45591)) (node (lf 66451179) (lf 8177090283216934) (lf 66451179) (lf 66451179))) (node (node (lf 25461279) (lf 7261743893483536) (lf 25461279) (lf 25461279)) (node (lf 25683648159) (lf 14045661927496) (lf 25683648159) (lf 25683648159)) (node (lf 32815701) (lf 16385212734514) (lf 32815701) (lf 32815701)) (node (lf 207763) (lf 17624179727422) (lf 207763) (lf 207763))))) (node (node (node (node (lf 75397) (lf 206101) (lf 17624997619822) (lf 75397)) (node (lf 5263726380768838660) (lf 33862776856) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 101059) (lf 12531119189044) (lf 101059) (lf 101059)) (node (lf 58983) (lf 34415147068) (lf 58983) (lf 58983))) (node (node (lf 27017941637) (lf 210255) (lf 27017941637) (lf 27017941637)) (node (lf 12342823) (lf 27694505006) (lf 12342823) (lf 12342823)) (node (lf 20223499) (lf 15343269451784) (lf 20223499) (lf 20223499)) (node (lf 61196488) (lf 17616112477192) (lf 61196488) (lf 61196488))) (node (node (lf 27824823947) (lf 51199006) (lf 27824823947) (lf 27824823947)) (node (lf 8201194005) (lf 33878505556) (lf 8201194005) (lf 8201194005)) (node (lf 25469519) (lf 14525348215822) (lf 25469519) (lf 25469519)) (node (lf 65924851) (lf 8600949602963476) (lf 65924851) (lf 65924851))) (node (node (lf 14592727393412) (lf 21244165136) (lf 14592727393412) (lf 14592727393412)) (node (lf 5660817893911712794) (lf 8881051534403614) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 25473621) (lf 14526159816742) (lf 25473621) (lf 25473621)) (node (lf 34560404157) (lf 8597929972496434) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 9703941) (lf 202023) (lf 9703941) (lf 9703941)) (node (lf 5299825683971458054) (lf 41439262) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 7473132551373956) (lf 13218583966774) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 120483) (lf 16383606840388) (lf 120483) (lf 120483))) (node (node (lf 40704651) (lf 213345) (lf 40704651) (lf 40704651)) (node (lf 25681548967) (lf 34138553396) (lf 25681548967) (lf 25681548967)) (node (lf 5984586550283113484) (lf 15349980363784) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 61707947) (lf 17623360262152) (lf 61707947) (lf 61707947))) (node (node (lf 4464137) (lf 54101582) (lf 4464137) (lf 4464137)) (node (lf 47532693) (lf 14589757509662) (lf 47532693) (lf 47532693)) (node (lf 28105611464) (lf 14522665423892) (lf 28105611464) (lf 28105611464)) (node (lf 17350255036628) (lf 17616119817252) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 6564361) (lf 10877015178256) (lf 6564361) (lf 6564361)) (node (lf 97855) (lf 14592710305832) (lf 97855) (lf 97855)) (node (lf 63069) (lf 15349720840234) (lf 63069) (lf 63069)) (node (lf 13449173914926142) (lf 8598068753628220) (lf 13449173914926142) (lf 13449173914926142)))) (node (node (node (lf 51718789) (lf 205107) (lf 51718789) (lf 51718789)) (node (lf 27546149) (lf 45636648) (lf 27546149) (lf 27546149)) (node (lf 10890807817) (lf 17480549957690) (lf 10890807817) (lf 10890807817)) (node (lf 61196965) (lf 16798749354088) (lf 61196965) (lf 61196965))) (node (node (lf 23257750155) (lf 203659) (lf 23257750155) (lf 23257750155)) (node (lf 12341777) (lf 49210) (lf 12341777) (lf 12341777)) (node (lf 7754883078391948) (lf 15343538936844) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17349179185324) (lf 17624971929612) (lf 17349179185324) (lf 17349179185324))) (node (node (lf 19498866824) (lf 27431573544) (lf 19498866824) (lf 19498866824)) (node (lf 64843443) (lf 7260371382986782) (lf 64843443) (lf 64843443)) (node (lf 29181184661) (lf 34415126548) (lf 29181184661) (lf 29181184661)) (node (lf 13237654830239832) (lf 6697285060158502) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 21381328527) (lf 23123247120) (lf 21381328527) (lf 21381328527)) (node (lf 17062196767) (lf 27405621288) (lf 17062196767) (lf 17062196767)) (node (lf 108235) (lf 14525089216562) (lf 108235) (lf 108235)) (node (lf 34560669888) (lf 17624984512572) (lf 34560669888) (lf 34560669888)))) (node (node (node (lf 43855495) (lf 203069) (lf 43855495) (lf 43855495)) (node (lf 23264578189) (lf 88122) (lf 23264578189) (lf 23264578189)) (node (lf 28104297097) (lf 17343110508608) (lf 28104297097) (lf 28104297097)) (node (lf 64872167) (lf 17611012184072) (lf 64872167) (lf 64872167))) (node (node (lf 10615537167) (lf 211867) (lf 10615537167) (lf 10615537167)) (node (lf 5516420955041973266) (lf 52490312) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 32132931215) (lf 16383592160268) (lf 32132931215) (lf 32132931215)) (node (lf 17486885526702) (lf 6625951826855956) (lf 17486885526702) (lf 17486885526702))) (node (node (lf 11422413333) (lf 26894725192) (lf 11422413333) (lf 11422413333)) (node (lf 25817606296) (lf 21231596574) (lf 25817606296) (lf 25817606296)) (node (lf 6165082517612825622) (lf 16246159497252) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 129661) (lf 17623904999462) (lf 129661) (lf 129661))) (node (node (lf 25461265) (lf 8880499899537424) (lf 25461265) (lf 25461265)) (node (lf 13219822918814) (lf 17482172660812) (lf 13219822918814) (lf 13219822918814)) (node (lf 66435789) (lf 34418287666) (lf 66435789) (lf 66435789)) (node (lf 200969) (lf 17623375990852) (lf 200969) (lf 200969))))) (node (node (node (node (lf 75399) (lf 217375) (lf 75399) (lf 75399)) (node (lf 30781295237) (lf 11977605274648) (lf 30781295237) (lf 30781295237)) (node (lf 11428729413) (lf 7050092735397940) (lf 11428729413) (lf 11428729413)) (node (lf 6381115388755739682) (lf 15352410447934) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13764332424324) (lf 211285) (lf 13764332424324) (lf 13764332424324)) (node (lf 16539175) (lf 33868544046) (lf 16539175) (lf 16539175)) (node (lf 53843595) (lf 15344343197704) (lf 53843595) (lf 53843595)) (node (lf 28628523) (lf 8316449356544008) (lf 28628523) (lf 28628523))) (node (node (lf 27829018247) (lf 100012) (lf 27829018247) (lf 27829018247)) (node (lf 10840916898629652) (lf 66649184) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 21273161) (lf 15352397864974) (lf 21273161) (lf 21273161)) (node (lf 125557) (lf 17624974026772) (lf 125557) (lf 125557))) (node (node (lf 14430743) (lf 24196966416) (lf 14430743) (lf 14430743)) (node (lf 16793237045) (lf 17338547105822) (lf 16793237045) (lf 16793237045)) (node (lf 25473609) (lf 15971282112550) (lf 25473609) (lf 25473609)) (node (lf 34021431997) (lf 8386961177345074) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 18094597) (lf 199979) (lf 18094597) (lf 18094597)) (node (lf 12530342511750) (lf 24469072926) (lf 12530342511750) (lf 12530342511750)) (node (lf 101959) (lf 17479207777334) (lf 101959) (lf 101959)) (node (lf 117349) (lf 15972903735376) (lf 117349) (lf 117349))) (node (node (lf 44899979) (lf 220075) (lf 44899979) (lf 44899979)) (node (lf 32128196267) (lf 27428165686) (lf 32128196267) (lf 32128196267)) (node (lf 27567950477) (lf 14311929716744) (lf 27567950477) (lf 27567950477)) (node (lf 32823885) (lf 17624970881032) (lf 32823885) (lf 32823885))) (node (node (lf 4463113) (lf 83552) (lf 4463113) (lf 4463113)) (node (lf 32930876053) (lf 17475986542622) (lf 32930876053) (lf 32930876053)) (node (lf 43603) (lf 14525349788692) (lf 43603) (lf 43603)) (node (lf 8883330578753716) (lf 8316453114640420) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 40184457) (lf 6766276462525456) (lf 40184457) (lf 40184457)) (node (lf 17062723131) (lf 24459111464) (lf 17062723131) (lf 17062723131)) (node (lf 63051) (lf 15350794586154) (lf 63051) (lf 63051)) (node (lf 34560931519) (lf 8177093236006972) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 3936775) (lf 214325) (lf 3936775) (lf 3936775)) (node (lf 10488934797427722) (lf 50364456) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 5912387943877872708) (lf 31506490) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 64342725) (lf 16386969361516) (lf 64342725) (lf 64342725))) (node (node (lf 27552717445) (lf 215971) (lf 27552717445) (lf 27552717445)) (node (lf 17060369) (lf 26893914176) (lf 17060369) (lf 17060369)) (node (lf 8318658068973708) (lf 14522663326732) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 33349199) (lf 6626363338413070) (lf 33349199) (lf 33349199))) (node (node (lf 27955371144) (lf 45172282) (lf 27955371144) (lf 27955371144)) (node (lf 48058007) (lf 8878852511131678) (lf 48058007) (lf 48058007)) (node (lf 8600134121530564) (lf 14522669618212) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 25854794584152) (lf 17616120341542) (lf 25854794584152) (lf 25854794584152))) (node (node (lf 15281266963598) (lf 17474107503632) (lf 15281266963598) (lf 15281266963598)) (node (lf 17062190623) (lf 31506472) (lf 17062190623) (lf 17062190623)) (node (lf 104091) (lf 15349991373874) (lf 104091) (lf 104091)) (node (lf 67500224) (lf 17620153180222) (lf 67500224) (lf 67500224)))) (node (node (node (lf 9808650761) (lf 209815) (lf 9808650761) (lf 9808650761)) (node (lf 31855040141) (lf 54089806) (lf 31855040141) (lf 31855040141)) (node (lf 31329723081) (lf 14595397822536) (lf 31329723081) (lf 31329723081)) (node (lf 60657319) (lf 5851894024521736) (lf 60657319) (lf 60657319))) (node (node (lf 4866635143709728266) (lf 219519) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 12531150963858) (lf 28507678796) (lf 12531150963858) (lf 12531150963858)) (node (lf 32132402831) (lf 34415122444) (lf 32132402831) (lf 32132402831)) (node (lf 56937) (lf 8174201649253396) (lf 56937) (lf 56937))) (node (node (lf 9716666118187524) (lf 14595960645708) (lf 9716666118187524) (lf 9716666118187524)) (node (lf 8471737907) (lf 7261196016713758) (lf 8471737907) (lf 8471737907)) (node (lf 126681) (lf 16795915315236) (lf 126681) (lf 126681)) (node (lf 16805837373) (lf 8316453919946794) (lf 16805837373) (lf 16805837373))) (node (node (lf 22051) (lf 45166616) (lf 22051) (lf 22051)) (node (lf 8950050333482142) (lf 12530330135598) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 48719) (lf 15350799304764) (lf 48719) (lf 48719)) (node (lf 199949) (lf 17623379136592) (lf 199949) (lf 199949)))))) (node (node (node (node (node (lf 9733) (lf 197903) (lf 8390129521055848) (lf 9733)) (node (lf 91811) (lf 25809682456) (lf 91811) (lf 91811)) (node (lf 33343) (lf 17478134035502) (lf 33343) (lf 33343)) (node (lf 114335) (lf 16246165788732) (lf 114335) (lf 114335))) (node (node (lf 4758337233298133510) (lf 206149) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 12942525941900) (lf 66672766) (lf 12942525941900) (lf 12942525941900)) (node (lf 7614145052117128) (lf 17482429022286) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 27562537) (lf 6626087655197704) (lf 27562537) (lf 27562537))) (node (node (lf 21378702983) (lf 23128252432) (lf 21378702983) (lf 21378702983)) (node (lf 92725) (lf 28508203086) (lf 92725) (lf 92725)) (node (lf 8389164117101710) (lf 15346760698894) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 53841) (lf 17616115622932) (lf 53841) (lf 53841))) (node (node (lf 28628560517) (lf 28505325652) (lf 28628560517) (lf 28628560517)) (node (lf 8471209515) (lf 14040004859934) (lf 8471209515) (lf 8471209515)) (node (lf 114375) (lf 15347303863334) (lf 114375) (lf 114375)) (node (lf 13378666925963324) (lf 17623906048042) (lf 13378666925963324) (lf 13378666925963324)))) (node (node (node (lf 99979) (lf 199973) (lf 99979) (lf 99979)) (node (lf 8034429470852228) (lf 7472301445513240) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 30789702341) (lf 14042957649972) (lf 30789702341) (lf 30789702341)) (node (lf 117411) (lf 16385215880254) (lf 117411) (lf 117411))) (node (node (lf 11278859) (lf 213335) (lf 11278859) (lf 11278859)) (node (lf 29122063) (lf 26890768436) (lf 29122063) (lf 29122063)) (node (lf 14649955909) (lf 14522662278152) (lf 14649955909) (lf 14649955909)) (node (lf 65919723) (lf 7331836686534664) (lf 65919723) (lf 65919723))) (node (node (lf 7259959083474570) (lf 83514) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 64318131) (lf 12390725865502) (lf 64318131) (lf 64318131)) (node (lf 13040390673) (lf 16383592684558) (lf 13040390673) (lf 13040390673)) (node (lf 16807930421) (lf 8596416264948772) (lf 16807930421) (lf 16807930421))) (node (node (lf 48050839) (lf 27418204176) (lf 48050839) (lf 48050839)) (node (lf 34007775925) (lf 14179586563112) (lf 34007775925) (lf 34007775925)) (node (lf 31765017) (lf 16385209588774) (lf 31765017) (lf 31765017)) (node (lf 9024618900863164) (lf 17623371272242) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 39129733) (lf 198961) (lf 39129733) (lf 39129733)) (node (lf 10767909) (lf 27690310686) (lf 10767909) (lf 10767909)) (node (lf 60661447) (lf 14592981903414) (lf 60661447) (lf 60661447)) (node (lf 28625445) (lf 16795926849616) (lf 28625445) (lf 28625445))) (node (node (lf 72205) (lf 205711) (lf 72205) (lf 72205)) (node (lf 32128196239) (lf 33870641206) (lf 32128196239) (lf 32128196239)) (node (lf 29717011085) (lf 16247762769928) (lf 29717011085) (lf 29717011085)) (node (lf 34019330765) (lf 17617455708172) (lf 34019330765) (lf 34019330765))) (node (node (lf 8713) (lf 66123843) (lf 8713) (lf 8713)) (node (lf 10911423350197270) (lf 11978410581022) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 109141) (lf 15971277393940) (lf 109141) (lf 109141)) (node (lf 33353271) (lf 8177090014781476) (lf 33353271) (lf 33353271))) (node (node (lf 15482395) (lf 14175560028176) (lf 15482395) (lf 15482395)) (node (lf 17062723119) (lf 13769684058152) (lf 17062723119) (lf 17062723119)) (node (lf 113363) (lf 16246161070122) (lf 113363) (lf 113363)) (node (lf 9024756340350174) (lf 8389848737566780) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 37556871) (lf 214327) (lf 37556871) (lf 37556871)) (node (lf 31587130027) (lf 49192) (lf 31587130027) (lf 31587130027)) (node (lf 31325523653) (lf 13769696645184) (lf 31325523653) (lf 31325523653)) (node (lf 29150759) (lf 16799551514734) (lf 29150759) (lf 29150759))) (node (node (lf 7189451020506244) (lf 201607) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 91699) (lf 50393152) (lf 91699) (lf 91699)) (node (lf 6020685853485732934) (lf 14526153000972) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 34288291503) (lf 8316450161850382) (lf 34288291503) (lf 34288291503))) (node (node (lf 40708755) (lf 14594747181102) (lf 40708755) (lf 40708755)) (node (lf 8668436843023510) (lf 12528176360478) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45651) (lf 14525353983012) (lf 45651) (lf 45651)) (node (lf 33355323) (lf 8597928361883686) (lf 33355323) (lf 33355323))) (node (node (lf 25443865) (lf 8879675265810448) (lf 25443865) (lf 25443865)) (node (lf 25954180767) (lf 24204341300) (lf 25954180767) (lf 25954180767)) (node (lf 25475661) (lf 16246163167282) (lf 25475661) (lf 25475661)) (node (lf 203659) (lf 8601230118017086) (lf 203659) (lf 203659))))) (node (node (node (node (lf 4650039322884967428) (lf 198933) (lf 8601373730987116) (lf 4650039322884967428)) (node (lf 10277415441155076) (lf 28494047256) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 67470013) (lf 17340694577198) (lf 67470013) (lf 67470013)) (node (lf 58981) (lf 16795921606716) (lf 58981) (lf 58981))) (node (node (lf 27017941639) (lf 216393) (lf 27017941639) (lf 27017941639)) (node (lf 8316454338906252) (lf 25815449646) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 8177645701662856) (lf 33855434848) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 31333140680) (lf 17614501858312) (lf 31333140680) (lf 31333140680))) (node (node (lf 27824824975) (lf 14040690628632) (lf 27824824975) (lf 27824824975)) (node (lf 7126927893) (lf 34145369166) (lf 7126927893) (lf 7126927893)) (node (lf 21274189) (lf 15348371317774) (lf 21274189) (lf 21274189)) (node (lf 64875251) (lf 17617457805332) (lf 64875251) (lf 64875251))) (node (node (lf 14588969297028) (lf 33874049144) (lf 14588969297028) (lf 14588969297028)) (node (lf 5660817894048293930) (lf 8880639217540126) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 102039) (lf 15349719791654) (lf 102039) (lf 102039)) (node (lf 34023008957) (lf 8175717504284722) (lf 34023008957) (lf 34023008957)))) (node (node (node (lf 68101) (lf 208165) (lf 68101) (lf 68101)) (node (lf 5298136284355380230) (lf 14588955371544) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 30791801541) (lf 24190697524) (lf 30791801541) (lf 30791801541)) (node (lf 118435) (lf 15971289976900) (lf 118435) (lf 118435))) (node (node (lf 11286027) (lf 212315) (lf 11286027) (lf 11286027)) (node (lf 14914706987) (lf 47235124) (lf 14914706987) (lf 14914706987)) (node (lf 14651005453) (lf 14525078206472) (lf 14651005453) (lf 14651005453)) (node (lf 62772939) (lf 8599298724896776) (lf 62772939) (lf 62772939))) (node (node (lf 2285640201) (lf 52528712) (lf 2285640201) (lf 2285640201)) (node (lf 49638053) (lf 13765120643102) (lf 49638053) (lf 49638053)) (node (lf 28105874065) (lf 34418269198) (lf 28105874065) (lf 28105874065)) (node (lf 34021427925) (lf 6697284791723044) (lf 34021427925) (lf 34021427925))) (node (node (lf 48053911) (lf 37810192) (lf 48053911) (lf 48053911)) (node (lf 33873296052) (lf 24174422056) (lf 33873296052) (lf 33873296052)) (node (lf 29180924056) (lf 34418281510) (lf 29180924056) (lf 29180924056)) (node (lf 130687) (lf 8175856285416508) (lf 130687) (lf 130687)))) (node (node (node (lf 43326085) (lf 197939) (lf 43326085) (lf 43326085)) (node (lf 27546151) (lf 33864349726) (lf 27546151) (lf 27546151)) (node (lf 102985) (lf 17479207796790) (lf 102985) (lf 102985)) (node (lf 62247653) (lf 16386429344872) (lf 62247653) (lf 62247653))) (node (node (lf 18427024513546) (lf 219505) (lf 18427024513546) (lf 18427024513546)) (node (lf 16380782793870) (lf 53516346) (lf 16380782793870) (lf 16380782793870)) (node (lf 31863442061) (lf 16797518587912) (lf 31863442061) (lf 31863442061)) (node (lf 17349179197644) (lf 8601223407130636) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 28089589389) (lf 23128259614) (lf 28089589389) (lf 28089589389)) (node (lf 50163379) (lf 8878440194268190) (lf 50163379) (lf 50163379)) (node (lf 6128138514200037396) (lf 16383594257428) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 66973367) (lf 17623904475172) (lf 66973367) (lf 66973367))) (node (node (lf 81439) (lf 11980312173584) (lf 81439) (lf 81439)) (node (lf 17062196791) (lf 17480549957672) (lf 17062196791) (lf 17062196791)) (node (lf 114379) (lf 16797527500842) (lf 114379) (lf 114379)) (node (lf 8989227831901374) (lf 8601229849581628) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 39657095) (lf 212283) (lf 39657095) (lf 39657095)) (node (lf 16103487915146) (lf 45701166) (lf 16103487915146) (lf 16103487915146)) (node (lf 31325523593) (lf 14594324080704) (lf 31325523593) (lf 31325523593)) (node (lf 64869095) (lf 34423815796) (lf 64869095) (lf 64869095))) (node (node (lf 73231) (lf 215421) (lf 73231) (lf 73231)) (node (lf 5514450355327091730) (lf 27701320776) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 28105873039) (lf 15971275296780) (lf 28105873039) (lf 28105873039)) (node (lf 17486886587566) (lf 17623898707982) (lf 17486886587566) (lf 17486886587566))) (node (node (lf 7400970914441363) (lf 14045667956808) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 50686617) (lf 13215362741278) (lf 50686617) (lf 50686617)) (node (lf 42567) (lf 15352403632164) (lf 42567) (lf 42567)) (node (lf 66975475) (lf 17620146888742) (lf 66975475) (lf 66975475))) (node (node (lf 17052177) (lf 13763247902736) (lf 17052177) (lf 17052177)) (node (lf 34275684015) (lf 14595417745480) (lf 34275684015) (lf 34275684015)) (node (lf 32815693) (lf 16795918985266) (lf 32815693) (lf 32815693)) (node (lf 209815) (lf 17624985036862) (lf 209815) (lf 209815))))) (node (node (node (node (lf 83589) (lf 218393) (lf 83589) (lf 83589)) (node (lf 10280715586651140) (lf 34131213336) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 102083) (lf 12531129150516) (lf 102083) (lf 102083)) (node (lf 52803) (lf 34409070140) (lf 52803) (lf 52803))) (node (node (lf 27017945737) (lf 215375) (lf 27017945737) (lf 27017945737)) (node (lf 16539179) (lf 28499814446) (lf 16539179) (lf 16539179)) (node (lf 28089931) (lf 14518904167432) (lf 28089931) (lf 28089931)) (node (lf 120427) (lf 6697968228399112) (lf 120427) (lf 120427))) (node (node (lf 27829018251) (lf 83496) (lf 27829018251) (lf 27829018251)) (node (lf 15719492133) (lf 34146942036) (lf 15719492133) (lf 15719492133)) (node (lf 13040393745) (lf 15349981936654) (lf 13040393745) (lf 13040393745)) (node (lf 64874163) (lf 17623363407892) (lf 64874163) (lf 64874163))) (node (node (lf 14592728181380) (lf 37769232) (lf 14592728181380) (lf 14592728181380)) (node (lf 96829) (lf 21237907486) (lf 96829) (lf 96829)) (node (lf 23374409) (lf 15350793537574) (lf 23374409) (lf 23374409)) (node (lf 34560400061) (lf 17617465669682) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 18092549) (lf 204071) (lf 18092549) (lf 18092549)) (node (lf 24607805063) (lf 45169694) (lf 24607805063) (lf 24607805063)) (node (lf 8036082504795268) (lf 24452822070) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 124611) (lf 16795923703876) (lf 124611) (lf 124611))) (node (node (lf 44898955) (lf 215393) (lf 44898955) (lf 44898955)) (node (lf 23533014671) (lf 47739958) (lf 23533014671) (lf 23533014671)) (node (lf 28105348805) (lf 14526151952392) (lf 28105348805) (lf 28105348805)) (node (lf 8812479994762410) (lf 8601222870259720) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 8719) (lf 55658068) (lf 8719) (lf 8719)) (node (lf 64318117) (lf 21231587358) (lf 64318117) (lf 64318117)) (node (lf 28105611408) (lf 15347299144724) (lf 28105611408) (lf 28105611408)) (node (lf 17350255036596) (lf 6697971986495524) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 9857674860046344) (lf 11840994163728) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 8740697655) (lf 24184383528) (lf 8740697655) (lf 8740697655)) (node (lf 47643) (lf 14525355555882) (lf 47643) (lf 47643)) (node (lf 13449173378055230) (lf 17617736727612) (lf 13449173378055230) (lf 13449173378055230)))) (node (node (node (lf 51726981) (lf 207155) (lf 51726981) (lf 51726981)) (node (lf 14103628297) (lf 47212584) (lf 14103628297) (lf 14103628297)) (node (lf 11964549641) (lf 27405621306) (lf 11964549641) (lf 11964549641)) (node (lf 64346853) (lf 34420663912) (lf 64346853) (lf 64346853))) (node (node (lf 27552717451) (lf 211321) (lf 27552717451) (lf 27552717451)) (node (lf 24105) (lf 61498) (lf 24105) (lf 24105)) (node (lf 8317833031813260) (lf 14519710525452) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 8882779749193900) (lf 17612087502862) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 14313150027912) (lf 26218158126) (lf 14313150027912) (lf 14313150027912)) (node (lf 50163367) (lf 7471477617092638) (lf 50163367) (lf 50163367)) (node (lf 32940337813) (lf 34418272276) (lf 32940337813) (lf 32940337813)) (node (lf 25854794590312) (lf 8175028698899494) (lf 25854794590312) (lf 25854794590312))) (node (node (lf 25677346447) (lf 7259957187075088) (lf 25677346447) (lf 25677346447)) (node (lf 8470158879) (lf 27674057768) (lf 8470158879) (lf 8470158879)) (node (lf 128723) (lf 15349722937394) (lf 128723) (lf 128723)) (node (lf 34560669888) (lf 8317006360119358) (lf 34560669888) (lf 34560669888)))) (node (node (node (lf 52252295) (lf 205117) (lf 52252295) (lf 52252295)) (node (lf 31855040165) (lf 50419776) (lf 31855040165) (lf 31855040165)) (node (lf 31329718981) (lf 7262026287585352) (lf 31329718981) (lf 31329718981)) (node (lf 62770887) (lf 7328125834763272) (lf 62770887) (lf 62770887))) (node (node (lf 4865508142411944966) (lf 213375) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 5516420955310408722) (lf 33875359816) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 32132404935) (lf 16385202773004) (lf 32132404935) (lf 32132404935)) (node (lf 8953285932850350) (lf 8174064210298900) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 9714463336047620) (lf 17481641819208) (lf 9714463336047620) (lf 9714463336047620)) (node (lf 47802520) (lf 21237888030) (lf 47802520) (lf 47802520)) (node (lf 111315) (lf 16247770109988) (lf 111315) (lf 111315)) (node (lf 16809519725) (lf 8315766725174314) (lf 16809519725) (lf 16809519725))) (node (node (lf 19799807111184) (lf 14175564766224) (lf 19799807111184) (lf 19799807111184)) (node (lf 17480567057582) (lf 12392884889646) (lf 17480567057582) (lf 17480567057582)) (node (lf 33880910028) (lf 14525360274492) (lf 33880910028) (lf 33880910028)) (node (lf 201993) (lf 17623912863812) (lf 201993) (lf 201993))))) (node (node (node (node (lf 83591) (lf 218399) (lf 83591) (lf 83591)) (node (lf 12392634598532) (lf 6767377047903256) (lf 12392634598532) (lf 12392634598532)) (node (lf 5840188786643076100) (lf 7472305203609652) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118501) (lf 15971288404030) (lf 118501) (lf 118501))) (node (node (lf 13764334260870) (lf 212309) (lf 13764334260870) (lf 13764334260870)) (node (lf 12340751) (lf 34136980526) (lf 12340751) (lf 12340751)) (node (lf 54367883) (lf 14521856968712) (lf 54367883) (lf 54367883)) (node (lf 29152811) (lf 17617454659592) (lf 29152811) (lf 29152811))) (node (node (lf 27829026447) (lf 51207214) (lf 27829026447) (lf 27829026447)) (node (lf 10844766129644564) (lf 66123896) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 25469517) (lf 15971275821070) (lf 25469517) (lf 25469517)) (node (lf 16808995413) (lf 6274247689784356) (lf 16808995413) (lf 16808995413))) (node (node (lf 14433815) (lf 24465402896) (lf 14433815) (lf 14433815)) (node (lf 16794286645) (lf 8954169058195486) (lf 16794286645) (lf 16794286645)) (node (lf 31769177) (lf 15972892725286) (lf 31769177) (lf 31769177)) (node (lf 34021423805) (lf 17617734106162) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 9710085) (lf 203051) (lf 9710085) (lf 9710085)) (node (lf 15829952974498) (lf 41448478) (lf 15829952974498) (lf 15829952974498)) (node (lf 20746823) (lf 13218592358454) (lf 20746823) (lf 20746823)) (node (lf 27576901) (lf 16246171031632) (lf 27576901) (lf 27576901))) (node (node (lf 53288587) (lf 202083) (lf 53288587) (lf 53288587)) (node (lf 32123999887) (lf 27696602166) (lf 32123999887) (lf 32123999887)) (node (lf 31863445133) (lf 15352396292104) (lf 31863445133) (lf 31863445133)) (node (lf 12815647313021004) (lf 7328126371634188) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 10876099081) (lf 99936) (lf 10876099081) (lf 10876099081)) (node (lf 8597930391455892) (lf 12392632707102) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 109267) (lf 15349983509524) (lf 109267) (lf 109267)) (node (lf 17350251358388) (lf 8597928093448228) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 56963733) (lf 8947707548285968) (lf 56963733) (lf 56963733)) (node (lf 8740695599) (lf 17479207775272) (lf 8740695599) (lf 8740695599)) (node (lf 38427) (lf 14527771484202) (lf 38427) (lf 38427)) (node (lf 34560929471) (lf 8317830725410876) (lf 34560929471) (lf 34560929471)))) (node (node (node (lf 10228231) (lf 219445) (lf 10228231) (lf 10228231)) (node (lf 10492234943714850) (lf 52465704) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5912387942937561096) (lf 34124382266) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 64342693) (lf 16799283079276) (lf 64342693) (lf 64342693))) (node (node (lf 27560059533) (lf 217465) (lf 27560059533) (lf 27560059533)) (node (lf 33321) (lf 27430787136) (lf 33321) (lf 33321)) (node (lf 106063) (lf 14523737072652) (lf 106063) (lf 106063)) (node (lf 33349167) (lf 17615040304142) (lf 33349167) (lf 33349167))) (node (node (lf 27955370120) (lf 45172344) (lf 27955370120) (lf 27955370120)) (node (lf 64843431) (lf 12528166399006) (lf 64843431) (lf 64843431)) (node (lf 7755433910044820) (lf 14523743364132) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 25854794059864) (lf 6697972254930982) (lf 25854794059864) (lf 25854794059864))) (node (node (lf 15281266961550) (lf 7050087903559696) (lf 15281266961550) (lf 15281266961550)) (node (lf 5730834862954798110) (lf 33855422504) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 128667) (lf 14526162962482) (lf 128667) (lf 128667)) (node (lf 197891) (lf 8319480261300286) (lf 197891) (lf 197891)))) (node (node (node (lf 9808654857) (lf 222127) (lf 9808654857) (lf 9808654857)) (node (lf 25412586125) (lf 55662676) (lf 25412586125) (lf 25412586125)) (node (lf 29180138121) (lf 14183617829964) (lf 29180138121) (lf 29180138121)) (node (lf 8671741968485542) (lf 6625950216243208) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 4866635143709728262) (lf 221567) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 16654588274338) (lf 53526604) (lf 16654588274338) (lf 16654588274338)) (node (lf 8389164252632262) (lf 34418268172) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 56913) (lf 8596414117465108) (lf 56913) (lf 56913))) (node (node (lf 24333593235) (lf 27431583820) (lf 24333593235) (lf 24333593235)) (node (lf 8471737899) (lf 13215371132958) (lf 8471737899) (lf 8471737899)) (node (lf 111255) (lf 16797525927972) (lf 111255) (lf 111255)) (node (lf 13378667733375068) (lf 8386822664648746) (lf 13378667733375068) (lf 13378667733375068))) (node (node (lf 26147) (lf 23393754136) (lf 26147) (lf 26147)) (node (lf 17480430476446) (lf 8949360842271790) (lf 17480430476446) (lf 17480430476446)) (node (lf 65119) (lf 14527776202812) (lf 65119) (lf 65119)) (node (lf 203021) (lf 8390126299830352) (lf 203021) (lf 203021)))))) (node (node (node (node (node (lf 5639) (lf 200975) (lf 17623922301032) (lf 5639)) (node (lf 84517) (lf 26883428376) (lf 84517) (lf 84517)) (node (lf 33341) (lf 13217518616622) (lf 33341) (lf 33341)) (node (lf 12391577405141072) (lf 16247776401468) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4758337233298133508) (lf 209221) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 16243074880676) (lf 24204830766) (lf 16243074880676) (lf 16243074880676)) (node (lf 8177095005538440) (lf 28485664852) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 16267907625) (lf 7329775102217224) (lf 16267907625) (lf 16267907625))) (node (node (lf 23526186631) (lf 14044983498768) (lf 23526186631) (lf 23526186631)) (node (lf 8201201189) (lf 54050894) (lf 8201201189) (lf 8201201189)) (node (lf 107089) (lf 14522663851022) (lf 107089) (lf 107089)) (node (lf 25303559753808) (lf 8175713477752852) (lf 25303559753808) (lf 25303559753808))) (node (node (lf 28635902613) (lf 17483252431956) (lf 28635902613) (lf 28635902613)) (node (lf 8471205403) (lf 14040011151390) (lf 8471205403) (lf 8471205403)) (node (lf 126687) (lf 14523743888422) (lf 126687) (lf 126687)) (node (lf 34560407285) (lf 17624174484522) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 83603) (lf 202021) (lf 83603) (lf 83603)) (node (lf 85543) (lf 13214572118040) (lf 85543) (lf 85543)) (node (lf 27567426181) (lf 14180396604468) (lf 27567426181) (lf 27567426181)) (node (lf 120551) (lf 16795922131006) (lf 120551) (lf 120551))) (node (node (lf 7085579) (lf 217431) (lf 7085579) (lf 7085579)) (node (lf 6319525391) (lf 27427641396) (lf 6319525391) (lf 6319525391)) (node (lf 10354461197) (lf 15347295998984) (lf 10354461197) (lf 10354461197)) (node (lf 62248651) (lf 8177086256685064) (lf 62248651) (lf 62248651))) (node (node (lf 7259959083474566) (lf 99898) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 32932981427) (lf 12528165343262) (lf 32932981427) (lf 32932981427)) (node (lf 21271057) (lf 16385203297294) (lf 21271057) (lf 21271057)) (node (lf 6705727369736931380) (lf 17614509198372) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 41758355) (lf 27686640656) (lf 41758355) (lf 41758355)) (node (lf 34007775917) (lf 23379074088) (lf 34007775917) (lf 34007775917)) (node (lf 56994505) (lf 16795915839526) (lf 56994505) (lf 56994505)) (node (lf 9024618898766012) (lf 17623908145202) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 43324037) (lf 201009) (lf 43324037) (lf 43324037)) (node (lf 5513169417) (lf 28495620126) (lf 5513169417) (lf 5513169417)) (node (lf 54365831) (lf 8951423500331062) (lf 54365831) (lf 54365831)) (node (lf 30722629) (lf 34418303056) (lf 30722629) (lf 30722629))) (node (node (lf 18418970661892) (lf 215409) (lf 18418970661892) (lf 18418970661892)) (node (lf 13080233331854) (lf 34139077686) (lf 13080233331854) (lf 13080233331854)) (node (lf 31864494733) (lf 16383591111688) (lf 31864494733) (lf 31864494733)) (node (lf 34019330733) (lf 17617724144652) (lf 34019330733) (lf 34019330733))) (node (node (lf 21242377) (lf 66160252) (lf 21242377) (lf 21242377)) (node (lf 10915272581735462) (lf 6767377853209630) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 15727897109) (lf 15972888006676) (lf 15727897109) (lf 15727897109)) (node (lf 66973427) (lf 17620146364452) (lf 66973427) (lf 66973427))) (node (node (lf 41760403) (lf 19352539152) (lf 41760403) (lf 41760403)) (node (lf 17062723103) (lf 14594320924712) (lf 17062723103) (lf 17062723103)) (node (lf 113355) (lf 16383600024618) (lf 113355) (lf 113355)) (node (lf 9024756340341950) (lf 8600954971672636) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 39654023) (lf 219447) (lf 39654023) (lf 39654023)) (node (lf 11980319310986) (lf 61480) (lf 11980319310986) (lf 11980319310986)) (node (lf 27030030985) (lf 8880231464079424) (lf 27030030985) (lf 27030030985)) (node (lf 31247911) (lf 34422236782) (lf 31247911) (lf 31247911))) (node (node (lf 14041896524426) (lf 211325) (lf 14041896524426) (lf 14041896524426)) (node (lf 7933291059) (lf 33873262656) (lf 7933291059) (lf 7933291059)) (node (lf 6020121941324106766) (lf 15350786721804) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 32138698415) (lf 8386818906552334) (lf 32138698415) (lf 32138698415))) (node (node (lf 47000211) (lf 14044993460278) (lf 47000211) (lf 47000211)) (node (lf 50687669) (lf 12528182651934) (lf 50687669) (lf 50687669)) (node (lf 45639) (lf 15349987703844) (lf 45639) (lf 45639)) (node (lf 66976507) (lf 17617462523942) (lf 66976507) (lf 66976507))) (node (node (lf 17055249) (lf 8950044010512400) (lf 17055249) (lf 17055249)) (node (lf 34276212399) (lf 24472745014) (lf 34276212399) (lf 34276212399)) (node (lf 32817757) (lf 16247773780018) (lf 32817757) (lf 32817757)) (node (lf 205711) (lf 17623911290942) (lf 205711) (lf 205711))))) (node (node (node (node (lf 69253) (lf 202005) (lf 17624191786092) (lf 69253)) (node (lf 10280715587439138) (lf 39895064) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 34410429628) (lf 17478134054958) (lf 34410429628) (lf 34410429628)) (node (lf 51779) (lf 16797532219452) (lf 51779) (lf 51779))) (node (node (lf 20573393541) (lf 211277) (lf 20573393541) (lf 20573393541)) (node (lf 16243074877580) (lf 26889195566) (lf 16243074877580) (lf 16243074877580)) (node (lf 104011) (lf 34124394592) (lf 104011) (lf 104011)) (node (lf 31333140680) (lf 7330049980126216) (lf 31333140680) (lf 31333140680))) (node (node (lf 27829019279) (lf 21917384728) (lf 27829019279) (lf 27829019279)) (node (lf 15717393957) (lf 55623764) (lf 15717393957) (lf 15717393957)) (node (lf 13040393801) (lf 14525079779342) (lf 13040393801) (lf 13040393801)) (node (lf 65923827) (lf 17617726241812) (lf 65923827) (lf 65923827))) (node (node (lf 14592728181394) (lf 20438855696) (lf 14592728181394) (lf 14592728181394)) (node (lf 5660817894048293914) (lf 14589760677918) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 14525354507302) (lf 126615) (lf 126615)) (node (lf 34023004861) (lf 8316454993688626) (lf 34023004861) (lf 34023004861)))) (node (node (node (lf 3412485) (lf 197927) (lf 3412485) (lf 3412485)) (node (lf 5299825684777029154) (lf 14588961663000) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 28642216581) (lf 17341499883572) (lf 28642216581) (lf 28642216581)) (node (lf 124651) (lf 16246167885892) (lf 124651) (lf 124651))) (node (node (lf 19682827) (lf 207763) (lf 19682827) (lf 19682827)) (node (lf 14910510607) (lf 47247412) (lf 14910510607) (lf 14910510607)) (node (lf 14649952781) (lf 15349711927304) (lf 14649952781) (lf 14649952781)) (node (lf 62772907) (lf 17620139024392) (lf 62772907) (lf 62772907))) (node (node (lf 4464141) (lf 53560908) (lf 4464141) (lf 4464141)) (node (lf 49638037) (lf 14039999598622) (lf 49638037) (lf 49638037)) (node (lf 28105872017) (lf 14521860114452) (lf 28105872017) (lf 28105872017)) (node (lf 34021427893) (lf 8175028430464036) (lf 34021427893) (lf 34021427893))) (node (node (lf 48049799) (lf 33860679696) (lf 48049799) (lf 48049799)) (node (lf 33873296044) (lf 13218315528232) (lf 33873296044) (lf 33873296044)) (node (lf 47699) (lf 14523744937002) (lf 47699) (lf 47699)) (node (lf 13449173917031518) (lf 8316593774820412) (lf 13449173917031518) (lf 13449173917031518)))) (node (node (node (lf 51714693) (lf 199987) (lf 51714693) (lf 51714693)) (node (lf 14103629321) (lf 34132786206) (lf 14103629321) (lf 14103629321)) (node (lf 9816541705) (lf 8954172279420982) (lf 9816541705) (lf 9816541705)) (node (lf 64344805) (lf 16386432490600) (lf 64344805) (lf 64344805))) (node (node (lf 18427023725572) (lf 205173) (lf 18427023725572) (lf 18427023725572)) (node (lf 16380782791822) (lf 54041658) (lf 16380782791822) (lf 16380782791822)) (node (lf 31867640461) (lf 34415120392) (lf 31867640461) (lf 31867640461)) (node (lf 17349179197612) (lf 17623898183692) (lf 17349179197612) (lf 17349179197612))) (node (node (lf 28089589385) (lf 23371471912) (lf 28089589385) (lf 28089589385)) (node (lf 48064167) (lf 8948808938970142) (lf 48064167) (lf 48064167)) (node (lf 6128983214411523092) (lf 16795911120916) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 64868023) (lf 17624172911652) (lf 64868023) (lf 64868023))) (node (node (lf 16530959) (lf 14041896491024) (lf 16530959) (lf 16530959)) (node (lf 8471207455) (lf 26868748328) (lf 8471207455) (lf 8471207455)) (node (lf 128735) (lf 34415137834) (lf 128735) (lf 128735)) (node (lf 34560932545) (lf 17623910766652) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 43851399) (lf 219451) (lf 43851399) (lf 43851399)) (node (lf 16103756350602) (lf 47274036) (lf 16103756350602) (lf 16103756350602)) (node (lf 29180138181) (lf 14594330372160) (lf 29180138181) (lf 29180138181)) (node (lf 61198023) (lf 5005819820644360) (lf 61198023) (lf 61198023))) (node (node (lf 6316368399) (lf 219517) (lf 6316368399) (lf 6316368399)) (node (lf 5516420955310679586) (lf 28506630216) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 32132931271) (lf 15972885909516) (lf 32132931271) (lf 32132931271)) (node (lf 16455422287022) (lf 5851895635134484) (lf 16455422287022) (lf 16455422287022))) (node (node (lf 76309) (lf 14183106911304) (lf 76309) (lf 76309)) (node (lf 25817606296) (lf 14039999607838) (lf 25817606296) (lf 25817606296)) (node (lf 60999) (lf 15971281588260) (lf 60999) (lf 60999)) (node (lf 66975467) (lf 8600952018882598) (lf 66975467) (lf 66975467))) (node (node (lf 25440785) (lf 7262018771392528) (lf 25440785) (lf 25440785)) (node (lf 34275683999) (lf 26888695880) (lf 34275683999) (lf 34275683999)) (node (lf 58043085) (lf 16797529598002) (lf 58043085) (lf 58043085)) (node (lf 220075) (lf 8177094309748804) (lf 220075) (lf 220075))))) (node (node (node (node (lf 99973) (lf 210207) (lf 99973) (lf 99973)) (node (lf 24338844293) (lf 10878088920088) (lf 24338844293) (lf 24338844293)) (node (lf 104131) (lf 8949361647578164) (lf 104131) (lf 104131)) (node (lf 58987) (lf 34418292796) (lf 58987) (lf 58987))) (node (node (lf 10464723799172) (lf 216399) (lf 10464723799172) (lf 10464723799172)) (node (lf 12342799) (lf 45662254) (lf 12342799) (lf 12342799)) (node (lf 54368971) (lf 15343537888264) (lf 54368971) (lf 54368971)) (node (lf 29153899) (lf 7331286930716680) (lf 29153899) (lf 29153899))) (node (node (lf 23529856647) (lf 99880) (lf 23529856647) (lf 23529856647)) (node (lf 15719492117) (lf 61536) (lf 15719492117) (lf 15719492117)) (node (lf 21274129) (lf 14526153525262) (lf 21274129) (lf 21274129)) (node (lf 65922739) (lf 8601224480872468) (lf 65922739) (lf 65922739))) (node (node (lf 77335) (lf 45162512) (lf 77335) (lf 77335)) (node (lf 8740173365) (lf 17338547093534) (lf 8740173365) (lf 8740173365)) (node (lf 31765077) (lf 14527770435622) (lf 31765077) (lf 31765077)) (node (lf 34560391869) (lf 8175854943239218) (lf 34560391869) (lf 34560391869)))) (node (node (node (lf 5511685) (lf 207143) (lf 5511685) (lf 5511685)) (node (lf 31052357287) (lf 23395327006) (lf 31052357287) (lf 31052357287)) (node (lf 8036632260609156) (lf 24459113526) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 124579) (lf 16797534316612) (lf 124579) (lf 124579))) (node (node (lf 53287563) (lf 217441) (lf 53287563) (lf 53287563)) (node (lf 32123999911) (lf 25817546806) (lf 32123999911) (lf 32123999911)) (node (lf 28105348749) (lf 14311926571016) (lf 28105348749) (lf 28105348749)) (node (lf 121453) (lf 17623897135112) (lf 121453) (lf 121453))) (node (node (lf 21242383) (lf 55674452) (lf 21242383) (lf 21242383)) (node (lf 64318101) (lf 21237878814) (lf 64318101) (lf 64318101)) (node (lf 28105609360) (lf 14523739169812) (lf 28105609360) (lf 28105609360)) (node (lf 17350255028404) (lf 7331290688813092) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 40185493) (lf 6344063994313744) (lf 40185493) (lf 40185493)) (node (lf 8740697647) (lf 24442858536) (lf 8740697647) (lf 8740697647)) (node (lf 42571) (lf 15349989276714) (lf 42571) (lf 42571)) (node (lf 34560931575) (lf 8317006091683900) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 6907426824589445) (lf 211253) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 27546121) (lf 47737896) (lf 27546121) (lf 27546121)) (node (lf 14112033289) (lf 27674057786) (lf 14112033289) (lf 14112033289)) (node (lf 62245573) (lf 34420670056) (lf 62245573) (lf 62245573))) (node (node (lf 27560057483) (lf 213369) (lf 27560057483) (lf 27560057483)) (node (lf 33327) (lf 66123834) (lf 33327) (lf 33327)) (node (lf 8318658068976780) (lf 14522126453772) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17349177612460) (lf 17614234994702) (lf 17349177612460) (lf 17349177612460))) (node (node (lf 14313150027912) (lf 24204363316) (lf 14313150027912) (lf 14313150027912)) (node (lf 50163351) (lf 12390737405982) (lf 50163351) (lf 50163351)) (node (lf 29718055573) (lf 14522132745252) (lf 29718055573) (lf 29718055573)) (node (lf 25854794590296) (lf 8315766188303398) (lf 25854794590296) (lf 25854794590296))) (node (node (lf 15277104901262) (lf 6767788291024912) (lf 15277104901262) (lf 15277104901262)) (node (lf 17062194735) (lf 17482429013032) (lf 17062194735) (lf 17062194735)) (node (lf 108187) (lf 13080613125170) (lf 108187) (lf 108187)) (node (lf 34560669888) (lf 17618542561342) (lf 34560669888) (lf 34560669888)))) (node (node (node (lf 6977933276680327) (lf 207165) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 25412589197) (lf 52516936) (lf 25412589197) (lf 25412589197)) (node (lf 29178038921) (lf 14045642004552) (lf 29178038921) (lf 29178038921)) (node (lf 62770855) (lf 7328538151626760) (lf 62770855) (lf 62770855))) (node (node (lf 4866634042318787590) (lf 215423) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 24609384083) (lf 34143796296) (lf 24609384083) (lf 24609384083)) (node (lf 27836386959) (lf 16795909023756) (lf 27836386959) (lf 27836386959)) (node (lf 29153897) (lf 8596276678510612) (lf 29153897) (lf 29153897))) (node (node (lf 4974933052512019460) (lf 14183643782220) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 50424984) (lf 17338547074078) (lf 50424984) (lf 50424984)) (node (lf 114393) (lf 16383598451748) (lf 114393) (lf 114393)) (node (lf 16807942717) (lf 6697972791801898) (lf 16807942717) (lf 16807942717))) (node (node (lf 18979) (lf 21246262296) (lf 18979) (lf 18979)) (node (lf 17480567057566) (lf 12530313882670) (lf 17480567057566) (lf 17480567057566)) (node (lf 114271) (lf 15349993995324) (lf 114271) (lf 114271)) (node (lf 206089) (lf 8319482677219408) (lf 206089) (lf 206089))))) (node (node (node (node (lf 99975) (lf 220447) (lf 99975) (lf 99975)) (node (lf 15692245060258) (lf 8878439388961816) (lf 15692245060258) (lf 15692245060258)) (node (lf 5840189336398889988) (lf 13218330214452) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120549) (lf 15972899016766) (lf 120549) (lf 120549))) (node (node (lf 13764334260868) (lf 214357) (lf 13764334260868) (lf 13764334260868)) (node (lf 29122087) (lf 24474840116) (lf 29122087) (lf 29122087)) (node (lf 61707915) (lf 15346490689544) (lf 61707915) (lf 61707915)) (node (lf 32298539) (lf 7331424369671176) (lf 32298539) (lf 32298539))) (node (node (lf 6132957785691270) (lf 51210292) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 49638067) (lf 66649208) (lf 49638067) (lf 49638067)) (node (lf 13040392721) (lf 15972886433806) (lf 13040392721) (lf 13040392721)) (node (lf 16808995381) (lf 6626091413294116) (lf 16808995381) (lf 16808995381))) (node (node (lf 40185491) (lf 37778448) (lf 40185491) (lf 40185491)) (node (lf 21723960603700) (lf 45150248) (lf 21723960603700) (lf 21723960603700)) (node (lf 25473561) (lf 16246160021542) (lf 25473561) (lf 25473561)) (node (lf 34019326653) (lf 8317004749506610) (lf 34019326653) (lf 34019326653)))) (node (node (node (lf 18098693) (lf 204075) (lf 18098693) (lf 18098693)) (node (lf 15828877395078) (lf 25811255326) (lf 15828877395078) (lf 15828877395078)) (node (lf 54366919) (lf 8950049110786102) (lf 54366919) (lf 54366919)) (node (lf 27576869) (lf 16247781644368) (lf 27576869) (lf 27576869))) (node (node (lf 44906123) (lf 207203) (lf 44906123) (lf 44906123)) (node (lf 25681546895) (lf 28501911606) (lf 25681546895) (lf 25681546895)) (node (lf 29717011141) (lf 15971274248200) (lf 29717011141) (lf 29717011141)) (node (lf 34019333837) (lf 17612086978572) (lf 34019333837) (lf 34019333837))) (node (node (lf 8717) (lf 83576) (lf 8717) (lf 8717)) (node (lf 93751) (lf 14041900161054) (lf 93751) (lf 93751)) (node (lf 108227) (lf 14526155098132) (lf 108227) (lf 108227)) (node (lf 126583) (lf 17617461999652) (lf 126583) (lf 126583))) (node (node (lf 56963721) (lf 23123218448) (lf 56963721) (lf 56963721)) (node (lf 8740695583) (lf 25786610728) (lf 8740695583) (lf 8740695583)) (node (lf 63003) (lf 15352405205034) (lf 63003) (lf 63003)) (node (lf 34560925375) (lf 8388199470112828) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 10231303) (lf 220469) (lf 10231303) (lf 10231303)) (node (lf 10492233332311050) (lf 53516328) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5912387943877872648) (lf 17488603052090) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 60132005) (lf 16799286225004) (lf 60132005) (lf 60132005))) (node (node (lf 27560057477) (lf 219513) (lf 27560057477) (lf 27560057477)) (node (lf 21009) (lf 27699223616) (lf 21009) (lf 21009)) (node (lf 10892381711) (lf 14525079255052) (lf 10892381711) (lf 10892381711)) (node (lf 29138479) (lf 17616114050062) (lf 29138479) (lf 29138479))) (node (node (lf 75283) (lf 51206264) (lf 75283) (lf 75283)) (node (lf 25683650215) (lf 6767927609027614) (lf 25683650215) (lf 25683650215)) (node (lf 8600134121530516) (lf 15348377084964) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 128635) (lf 7331290957248550) (lf 128635) (lf 128635))) (node (node (lf 7824008685366414) (lf 7190825392963600) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 25954184879) (lf 12392904812590) (lf 25954184879) (lf 25954184879)) (node (lf 8811378329097370) (lf 15350796683314) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 199555) (lf 8389849006002238) (lf 199555) (lf 199555)))) (node (node (node (lf 4757210232804084740) (lf 198981) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31859235493) (lf 88160) (lf 31859235493) (lf 31859235493)) (node (lf 31327621769) (lf 14595940984908) (lf 31327621769) (lf 31327621769)) (node (lf 119401) (lf 7329637663262728) (lf 119401) (lf 119401))) (node (node (lf 21378702987) (lf 42803216) (lf 21378702987) (lf 21378702987)) (node (lf 8527149196461202) (lf 53538892) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 7825252091006094) (lf 14519711049742) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 28627537) (lf 17615041877012) (lf 28627537) (lf 28627537))) (node (node (lf 28628560531) (lf 27431596108) (lf 28628560531) (lf 28628560531)) (node (lf 8202774059) (lf 8950045889560606) (lf 8202774059) (lf 8202774059)) (node (lf 108231) (lf 34415134756) (lf 108231) (lf 108231)) (node (lf 13378667733375036) (lf 17617463572522) (lf 13378667733375036) (lf 13378667733375036))) (node (node (lf 84643) (lf 24199063576) (lf 84643) (lf 84643)) (node (lf 98881) (lf 13217510224942) (lf 98881) (lf 98881)) (node (lf 48671) (lf 15352409923644) (lf 48671) (lf 48671)) (node (lf 204045) (lf 17623916009552) (lf 204045) (lf 204045)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3238a922104fbf196844936bd01e4698ff9264cb4e2af497326489722ef46531949d5a84b9d2e83f8026016809a02a80a27389d4a73b8fca3bb9d5232c8652756a0fe00983fe36b8e123859d22190860136be0fe0289cee1949d5a02a9d4a2a4a12e74b809a0168022461a10a10b864274883fa0b082f24068fbe42685e61bf8dae747610b84b9d2e1949d5a83f8026016809a73880aa75280a273b8fca3bb9d523b98a9246183fe10f84ea747a10a0fda15e85f9d3e85c9d220b086fe0bc85e6406a183471909985fc8021be873d85cdd5e2058fcf1a686e13f2ca9232391860ff8fca1d0880274f8fce46882c274886421a685f53f3c3fe3848e1674886421a685fd3f2ca9243990ea3f28fce4078ffe0bc801685960ff83fa17185ecf7e1fa613f2ec89ad468ce520bc8fd646860ff84f9cee84b9d2e1949d5a46183fe32c844211184ea1909d1e8429d220fd86fe38582c2179a0fe85dd0a2469907985cdd5285ca139858ce52251a16185ccca63458cd680e613f0ff866684f84453d5c58274f4f473d18b923d5616f15f9ce985acce2345616709f818d858ca8a2a48872752615f05283f643890ea3ef8fce41c8ffe12f819e34aa15b2518d99855c82621c61373df8dd984bc65a84fa12d84cc3fe02684fa10e612f1949d5a8529d4a32388220ff843e11184e213e84fe01680a2747a10a7389d5273b83f60528d362578a9212f884241c91c643f6113037847d82cc47611e803231384dd194c65284484e632e84ea0ffa0b27389d5246180aa10b9d4a26a895e553611332e83fe8444daf7389d4a0ff86f613684ce74f8d5215c9d5226a8dad194ccba0ff8652844c66a10f60b319a8445194e12e7478cba0ff84fe74ba0b21bf9d22194a0b6009844582cc66a82c610b747a09614ba10a0379ce982cdd1e32e91860ff8446007a10a82c9759842dd1e0ff8522825853211f8cee75560b31409ce213f9d2e016814a0fd918683fa0ea41c85b63ef8ff206351870ff860a84ca10a461a13e111802682c9d5a84ba0b613a84fe7489d1e1bf9d2d82cc60a0ffa13e11180a273b809a738805a00991868529d4a84c862218b9d2274b85f613884fe8449d1e754a136052895e12fa0da82c613f32ca13d854dd4e850ce02754518718283fe10f8cb28504fdb3f69185853d1c641761330fd9d1e18283fe84c8cb213a843d84ce12e850a132756610b18283fe8538cb210f844613f80a274b9cee18b8612756a10a748614f182a14a75283fe754a12e756a136850a132747a13e111805a0269ce2052895e82ca0da130613f84f9d51852c3fe02a8cbe1116147320882201d895e2108e4a35e6143754860a0ff843e84fcca684ece02753613784b9d5a754860a0ff8d2a34b8d367559d1e84ca0ca10e9d4a008809a1359ce226a857a36bc95e36b613318283fe1389d2e185862e7489cee02882ce1118c42180612f32e9d52380a03a753a12b3358d15849c5ea0048459848cfca419611f7559cea357817613750434629041846c82a03889f633a8895845cd4a3538bbd844dd1e825852a1af9d3d843d05e4719089842ce2239a8f2275760ff83f84ba7388d361409d51841cf2639a610334d84b983fc14a12d60fb418a0f7472907583cc2c217660ef3f390a583ac14a1cf84b683690e1839e0da3fc60e320980aa32f8869837cf7e3ec502720980aa32f886d3f5cfd640960db4719071427d062472909d26dc3fa00480b2178867e12049ab26d8b8e26a60d74579001834cffa833d1a644160cb0ff80aa32f8441831c09a07060c3469904d82fcc8a01e842982ecd6606084d982dce2218060b33fc819d45ecfca45e8c354e7cd5e1354daf7389cea0ab825e4e74da73698c3e36b60af0fd80be153846140bd1e640b60ab3358d11093cca2344424b092803209360a773f9d2e1899ced4f5d3d62938a3682953d782aa0a628693d582aca4228b98e9828e0a280560a74f78a224f45e0f7839dea18b9e71783c62a18c9e0d5f7c0ba33184614dac39e4da573f5cf8d0a5f760a38088dee809609f0608bbd5c0c17635484dd596ccee3518de9349cd265968d065c0609b46e911b4659119825dd0e1499d1d349cd0a340966d348cd2630e8d21740c49a1229d0181acc0281a609315ba089823c8ea2328b21822cd5e377608730187f66b360833558dd5389cb222ef8e2631c8ede3a8606381883be246c392015490f2468af2243607f2098ab232d8871356cf7a3ec4d573568d562ef607b459913b475913981dd1d6459607335d9895258c92225851333018b223db8bbd3e0cc062c88f822ef4fdf3f7913181bcc0221f892e29589fd81ac87e2814de735784dd378cde63138de1819c17e13660630d3838e0ef605f1618485816cc9e3444d7f35fa0573628c71814cd823638c71813c76a812c5ce1a46047173872e18e60432d28ead80fc3b20e3831580edd5637c9d5105bc16605b8bbd80dc3f615686fa12e60330b385fd80bc3ee108602b02581c5) (ReplayFast.packedGroup 6 0x748865273fa1e2182861e1839d5a74b881280e84f265b61e31949cfe0fb841a107805a020807a01c8c8a3249d4a73b9ce27549d5a266a07d876cd5205a84f61364e4f05f8bbd075c40a39341cf0738022075618b862904d875ccb639a615b34ea15986cdd5673aa19334e855e05484bd85ec0be15383ee85e84623048c22107a0a6857617b0fb905e41891c6472904641d841e305a15d036c0da2c850eb46290e9858ccd6376615f054854e12f615b1548cca86c613b03a847d847c8222578841842c096074a15e1d860a78369045825d15e4426037853904565dcc4e345497b25e899e2ef596f3cd87615efcd3635e575b3368c71467c88601540c3102865273f83ee65c997a030848a1299d0e753869e338848200d80e617d860618286461928c4238a9cee756807a324842a4158d1e457889a823910a75291872088a9220f50e70fb815212d907a469904e10a4e5314b8703054a1dd030c0c21a7840a1c08e523148479394c40a1a7860600d847521cc40a3138c5e12180361814703030869e21c840a467918600d80de17d860673a863e3109d2e1c0904647190723949d1e34590e5467c0c233b8ce27558df67534e530548e51461c0c21a7840a120518334ea035439dd4e0308f5715b8df67554e531949cfe0fb84be8778d3a1be8f567554873102852221c8e4f00c80421218c521814873148840a21c848600d80de1819cea317852e87848731488c4e33b84de755853274740c31029d0e030852214ea09614fa11d030c40a1949cfe0fb997265e80c247190461c09d2e18f8872108805a020807a01c9d4a73b9ce220982ce0c583260de836e2ab8c263108e2e38a816e2c8805622180e221a89762ef839617d869a0ee4c270b38a8f102860121cc63e1949cfe3249d5a388865273f8c763229d523cd8e691c0c65273f83ee1ca82be756864a38887027548c8a107842282980827528cb62ac8e711c0c40a388a1d6192865273f83ee65c997a32a85ca10684228298c9631fa0327529d4e1a988260298ab2823886d172ccaa1949cfe016808201e80727529cee73888262ac91850afc3ee324862a10740c374385ca102865273f83ee417907221c82be182864618f864a73b9d2e75690e674782ee1c186fa1c09d3e46080c23b99d5e2a39d563328d3a86c4a8f2058f7e3e940c31949cfe0fb807a1069052462919e324997665b8c2612f8c2230b8d4211784623938e520308e862a386922e090c64759159309c65273f8c920fb800e05284627388c263318e527538a923269d4a027a109460c65273f83ee7548d3680e84be0549d5e73a881685e50e74398d5e354a039439c65273f83ee74b807a106904e46990e63fe9182738897273a817613684de147857a7558cca1188df60039d4e326a159460c65273f83ee01e841a414918a467904e469918241291ca4238c9205a84da13784f67548eee80e857615e9d3e73a880202f85c611882563088c2635e8e522518a92071809e7524973051825e063487341c905e102865273f83ee19fa1da1168c22332800e02f9d5673a84be8649d1d0afc40a0af85f50bbd07241784ba12d8c2200384610afdd0e102865273f83ee010802601482be0b582d20b39cee01e975a17e8c423148c5e3848e2e38a8e227568c9218c84264139052469918a460902246782ee136887274b84f275489723948ee6757881a1d6497365c997a2a28a92752886e823a13921cc65273f863232488727548eee8588d7921cc65273f863201e997265e82f22a28a92752897221c42ef1949cfe01e83ee18c8c921099052462902241c905e747a1b212e84be3318cca003814a0549d4e755845a7389cea5ef82ee143a10a0bc42ef1949cfe01e83ee18c8c92109905246290220bb617b162a1790bbc65273f863201e997265e9d5e2068d121b9a08e0d89d4a2a482ed5efd97a5ef858a74f87960ec96795d6c65273f905e74383ee308845e118800e02f975a73a61df0fb84b55d6cc1634a865273f82ce73b807a0b482d6010840a0fb997a17e8c423889d5a18c842641391a63fe90e68779d525d0975a8569d1e34e9d561629d3e1e583b259261df34a8d36877a1e31379d1d856c65273f807a15c84da13d9d3e13c9ce274b88021d0819e3b9a159877cd3634b9d1e15e9d55876c65273f83ee19f869e743848a11761d719286a20b485fd874cb4e2c861cf3268d15872cf3639e61c703a8481870c0a681f61bf18284021949cfe74ba0a6183862a7489d5a1a78e2280c61bb74b881a75761b70fd86fa200a0e986cc3f64179072118800e12f4ff74728ff586bd1e646a61ab41ea12282b61a709f85c5868cc5e3764fbb3ee8019867c25e1716137335a135866d05e471908a17161973f08019864c17615e8de5863d01e862d1a643961871ff86e585fc3f2148845e118868202f9d3e15c9ce9358cd622ef617346991813efc09a0ff8fbd857cf3e3c7816d84bc26a73a610b2a28a92752a0ff209918726688713f2c822)) (q (ReplayFast.packedGroup 6 0x40876341791c63f8470333d8cf22c846533578dd9180ce9a3e345d31008cf687145cb10086e21ae8b2233da139104cc5e31982d618042ef101a1d9030c096074401317485220309d221949cfe0fb84120bb801274385ca75384a6878904647190724268762179801687787011d8c2ee1949cfe1729d4e129a1e241191c641c801274385d214883ee30b84ba3d59d1d1c0dd1e15aa12d17ad17640a45cb0309d221729d5a385865273f8c920bb80127438ce21008412174876233880c2748865273f83ee65c997a19f86b61ae85de41990a6752918a0208701172c2ee004899674342ef10482ee7438402172867e17a8ce21d8c482037a12d17add5e1949cfe0309d221839d2e1879d5a18284123c9881a09f9ce285485061d845cb0bb9d0e0309d221949cfe1839d2e1879d5a1869cee18285d214883ee38985ca3cd8caa2659d4e1298c7e108904641591c64579072426910a4398e6a39e9d4a3178e122a2882217a884200589468778daa13c9d1d389c2ee74380c2748865273f861e756a152265cce281f42ef0309d221949cfe1879d5a0bb9d3e14883ee1a0848a2659d4e31f8cc6117905e471904610885ca850499775780c2748865273f861e7568c9e12282ee74f86821839d2e1869cee18285d214883ee3c9a1064398e127528c96020842241191c6417909a84944130bb9d3e2028411004c65273f848a0309d220bb9d3e1a085d214883ee8789046471905e426845a00485d91eee18241147034148429104c5d20bb9d3e14880c2748865273f83ee1c09cea1049d0e161856a7559d1e34e84ba41d91ca42385c61299001104c68212285c642491a610489951c0c2ee74f85220309d221949cfe0fb8702743868212280be171a10e11647031ee80c2748865273f83ee7578702469904e389860a186861e86f9cee7568f264399d4a325808210884a61b89d4e11ba07d439ccb62ac8e791c0c5d2148865273f907a42487021719d1e129856e400dd4e80e8fc3338a1cd389c5d20309d221949cfe0fb904e428a1e21299d4e338a07e7568c92385842a00285e51eec65273f8e263f0909242291a6471904e43ca1e212284a67439d4e338840207685d20bb9d3e148997a0ad839e1ee867e12080e60ee93713f0ce2617485221949cfe171848a1299d0e7538ce23458c763268ca280e9d4a15b80824399d1d389c0c2748865273f860e86e45d30bb9d3e0309d221c29d1e174856e15a8e260ab865273f9ce273a825e3f084a67538ce2400a039419cca28238d1d400dcea74f80c2748870a74784061bd9d2e65e8d5213ca066136803212086b60ef93693f0c2ee74f80c2748870a74785d215a9cea3899ce2097865273f80720ab86f674b83ee3f084223229d5213c937d3f0c2ee74f80c2748870a74785d215a9cea3899ce209781461949cfe01c856e75586f674b904e4698ffa065a03a37d894635484f27538c9a3684e270bb9d3e0309d221c29d1e174856e101a1da80e45d30bb9d3e0309d221c29d1e10186f674b85221949cfe0fb9d0e1a0848a1749cea15e9d56332845e41791c64118fc2738a1da7548c8a3894fc31949cfe12280c274883ee01ca1e2108860a186861e31d8c963229cee65b9d59174c65273f9d0e12280c274882ee74f86821bd9d2e1c29d1e14883ee07680be167845a357905e41891c647290463f0a1e21749002738807205184223078019400c40605a84ee13644133068c120fb9066428845e10485dd105c3ee1c2a1010bbc2ee1059d1d0bbc2ee1949cfe159848a74344170bb865273f83ee10591a641e848a743858215fa1b1105c416428904e0bb865273f848a7438582400a03981fcc9e34550030309d221949cfe0fb997265e9002756861e385842a002808201e80721799d4a73b9ce21bf899a74b8812197850684250031aa865273f83ee172842a182a1be20486e1105d0a20bb80c2748865273f83ee3068c921049d5a1059cee0b085e2179867e1bf9d2e20486621b844171949cfe3249d5a3229d523259d4a0bb841630585220fb80a681f89462669ce205284be420915e40081960bb865273f848a097a16e74342ef0309d221949cfe0fb82ee7438566160857e7479d5673aa19241e91a6413a1e2182861a187860e73b9d5a74b8e2631d8c96322996f7529d522aca1c9389c0c2748865273fa1e21879d5a0fb8422172a0390bbc5220309d221949cfe0fb996e747a17e7548c8a34da15a182861a1879cee75682ee1738996469907a12f8006003842280d8459265c3ee4139066108800211642ef1949cfe32283ee65c997a84082ee41e91c64699046419842201680020208072118845a7529ce23308cc619f882632d8ab281f8996753886e0ca89760c988ea232836e01382ca389617f879a17e74b61e70309d221949cfe183a15985fc0c2748865273fa15a182861e7568f362048759856d96e747865273fa1e285e904673a91c6162a15a755596f0309d2215d9d56332a17e41791c641180c2) (ReplayFast.packedGroup 6 0x74f62c335d8e0d8afcd5e136627b02a8cbe112622f3b38f8d86dcd023ae61973b38f89857c922272611f748a0f3029886983ae0b206560bf24b89fd82cc01a3fe6087415a0d6068606302280922ae605f0d7a03f0358b21740c35201557df2f3a27926dc40226d51e70fda0e9475cc0a81851cb302a03d471ce8a88b51b714aa1b546ccc0a82144233258421469c40682c518b0fca15d45fcc8684751771259d01457c3fa83c515b12797dd455c3ee82f445b0fc845943ec40281745e30fe85e1177c3fa17745e70fe85e5176c3fa17644630fc8461117c3f211744bf0fd84bd12dc3f612d44c30fd84c112ec3f612e483b208883920fc82220f48432088841107c3ee107442b0fb8429273cbf62734a9f29d8a9d2a5ca762a54c0f2fc8c0d3d8cbfa3d843a32ff83a13d9cbfa3d94f5f2fe8f5d275cbf627549cb2fd89c9274cbf627444270fb8425106c3ee10650bf43e90bd452d176452401b4698019407d1a64074feb4698fe9454d1ca86551034729101412d1ca412514f46d91b142dd1b642d5123475914d443d1d644850b347590b12e0d1e62e050d747990d543dd0f6443501745790153fbd15e3fb502346290213eed1c63ee500b471900930dd17e30d4b834558b81453d15a2e04ae74538ae5452d1522b94fc74528ae5006cfc600644670fc8465849cbf284962bb1928e220b486a217f51972d38bde46562b70d083b13dacbfa3da60433a1a0412adcbe22ad504f301904d898cb568984f573028f5504fc40a04f4fcb01f8fc9864c3f68646113100a111384c4063845703101970182dc40a82d609333ba091379c406379444b0ff8449111c3fe1114863209886121bc82621b4e332a08e31819c40681942db2a182d910fc3fe10f44430ff844110ec3fe10e44831008481121c40212144cf10184cd11fc40211f447b100847911dc40211d4ac729e8ac52aeca7a2ae4ac329e8ac1250c82e2504867209886521ac82621a49ff30089fd225c82a22544df10184dd134c40613444db10184d9135c4061354a033008a0127ecc0227e4a073008a05282cc022824f9b3018f993e2cc063e24f933018f91181c40a18145ff10285fd17dc40a17d45fb10285f980cc40a80c43bb30283b90ebcc0a0eb43b330283b13e3cc063e34f973018f9587cc7c687c5d573a39d5582ec40682e62b30cf83818abc35a1f583bf30283bd8aac8822c862a728e8d767ff62a321f8a5e245629f24b89ad0edcc0a0ed629b86e8ead8a5cc9e399a2933148d158a3cbce3b08e8289e46970cd86952adca7a3968ab5413ce964136173300887e2c8539f302939d441e172441514345091dd8a2cca6346628707f820a0156283243890a3278cde345627b2cea27989fce863ab627b87f8f0189dd1ae3a96273287a249841c3fe841626f2d08d0e3ad626b3b58ed231c62672e58bba3d4511746d9115898c34204a8381897ceb646a91e34798bfa4788f61428d1a6428625b4008eb5895ceca2fe879a3a28f61754cc0a21f8a5e75462533a18eb5850cb52850460330287de180624f06d80552a6ca762a6624b21e88bd891d1b246d918d3f4c01a4578fd1850ce6285062433268c712afca7a2f88abd88fc3820d286e188ec90a88dcb1a0e0514345d9141449d1e644962333558cd6375537f101937d88bc7ae8885d2f2b58ad21a5519729e9d2d389ca7a3895193465919188acbe63d04ab72148ab5264ca7a2f88e6226462273158055850ca7a2f8a141888c4521a5621f29ea14187fceae474e1fe474621b8798ead885c3120c08055884cd0222f620f2f88f51882c92e2ef62070bf8055880c69e19e61ff47591ad87ecec638fa1f71cd8f0187cce9a85bcc063e7a16d87bca7638e8a9d87ac65e1bc596f2e58b8665b61e744e91ad878c11e0448055877ce423ab505f3a0905d876c71e43190db47590d9872cec243c50c347990c1871cdc686c61bf3aba1af86b90c186ed13e46a514747991462b961b33a38e9631c4abf2d48abd85fd1f244bd19644b616f3b38f8d856ce3e3ab61533a1a049850c30e2af613b2d0a12f3408eb5849cb362918c0d843cce2346610b05b8055841cca610f6103087a06d40fd0fa40f60772ee8f4980ec692432d1b64325d5f30187d23e38bba0ec5d5b3b78eda31c5d572a08eda38c5d5308689fd752ca7a7525d4f21d8b21752cbde2af5d3f29e8abd74bc8462ad5d2329e8ab545cd17645c413f0b385f504ec13a007813d747ccd673fcc9a3465cef3718dca31c5ce319f87967385ceb3b187323c05ce318285fa1cd85ce7c5597330287c265bc35a0ec539f0e481fe0eb50d343e90d14dfcd52135536b458913f47991e1442cbfa3a287823d850f32fe8e8a1ec8f61429c46e1b2509b47591d141dd13e3c091b6476463b173863941cc5ce1c7505f2fe8ec23f88f6247491d647a504f3358f8940ee076474502b45d9039400d17245d91bd3f8cec23c04f570e483b1108c0821084e272f788462ae4e1305a856e4e74dab))) (q (q (ReplayFast.packedGroup 6 0x2c08ece3e48c060308046012816e815843d030c74a1d3a1f21baa16e48280c210fc74e3e78ece3e48d463688c9a1d2843e87ca532528929a4ac97ca3419f494accf363cfa16e2bd874e3e78ece3e48d463688cae748a1f21d2a53296395024ab94e61e594e14abd6823909f554a6de5a1299f2d482c74a1d38f3e3e78ece3e48d4687ca16e3a58e8e2c08c06362a59648283962ef882e24ba056377840216381da4ab92b64a692ba93492b1482cc063b38f9e3e4a16e2c78b023a5874e3518d8a960a596966a1f21d2a5323a383ba964a59e815a58a482659f1d39235966cd4625e81c20e5a5920ee6597013805286c40c32c78af603081ce074811e0e0658f3e7881e1d3a16e2c783ba3b38f923518e96963a593927821a377658f4cba58b09f9d8110fccb210f65870258325960c02a00ba1b195fd0c6436871543eccee43e657b91ba02d95dccda3a865733968f4195bcf923e58e96756656b3128869959cbca30365631f4a285957cbca28e8c0d08ccbca28c8c0d089c2320898055956c09e955c162071655305a81c5953c0a22b1654b02880aa2ae654730f8ddd950ca265544b6f2db89c994fd0220bc653b2dd89c994dccaa39a652f748a52e74f648308ea48194cc5fa38b8e2a3e3652f02983153abcec23aba1ba3d7652b24e8055949cbb60ef4e272d38e25948cb4e245651f1f4881d946c0960278ab98a1e4da8a1891b93683ba0ed8356246651786c8f95944c202083805590bc09a90b650f3b18f01942dd5a871cf8e8718f91941cc4217e65033b2832993fcbb226864fb05d8de593dcafa2c6891193cca6224364ef0f2947193ad6a228596a5939c3d24c764e33178e71937c33a8fb64db0e3834e0ec56eb17396e98e7e39e20e62db0e3a2d9935c38a1cd8ec687664d31e5833a91f838a433902a0e86057351a055933c2165c064cb2f9a4c73658f4d930cd9626c64bf0e38bbd92ec9e629a64b702181c592cca1692bc92227464ab2ec8f918bdc3568bd64a708583b5876c5ce1e5a1da91f51e33a191e1922cece92264a33a18e82563649f1f282160ee63938e48eb5926c51e5c08509925c7d23e364931f283b9923c922448648b3d2881285b64873b18d763c1647f0cea47d920c9422ef647f1e5a1518fecbce8fe647b3a191c191de0067d1861e7a3647315e84cd91be0c23fe63fb38fa3f991ace3e1cda28d919ce3e38e98515fbccba112568791996861ed87a25ae56875a187a65fb6467918879a1ec9689918c7aa1e487ae5bc545b2ce9459917c0a6855645b08782b5915e1ba3ad645343291ee895644f3daa44b4da8c0d516cb2e2d29459911c8f62348b21910ccde3368b21643cbc62a7545f5178b3e643643f3b48cba39c643b8798a9d8f6cc9e8f664370fd8421862e18a1d064333a2832b0ca8c0d90bccb2140844990acc0a30187f9909c33685464232cb8e422f4a349907dcc63bb9cd9906cb2e2f48e423a1a349905ce3e8a6cec28a68f61623ce823a1988d904d172303640f3aba40b4008c0d707ce823a198996f7c15214b84b56afdabe7079ac61879ba96afe40a6f7862a6af640b185860e6be537f13d937d901db0270b860e6f950d343491f9470cb2e38e8bd68d250bf42f91c118ec73618e6403810a3ff86ea2558fee1fe87e63f7895879a0cd85ce8fcce8a80e63ef3a1a2561e685ce80ee03a47b63eb83d908d478e29a895432b47891610c7c32a009831d8f9e36627563e338e8ead8f7c17601563db3268f458f5c9e629b63d3357856e13563cf05a84d58f2c82e2ef63c73358c9e31c63c31e8a3358efccaa8eecd4631c61f73b1a1f58edcc3682588398ecc58637763af3b08e823be8ea637b8f5d8eae0d220e63a7338a3a300784818e7d0f6416639b32b88698e5c8962c8639345291bd8e3cc5239a4e1f3878e698e2c162070638715ea0898e0caf62c783818dfc09e219637b21ea15d466cbc62c98a3220d91998ddc22208b805543ec0de43e6373343a2518dbe33e3d462ef3a2a2ed8daccbe855636744b916d8d8ca16857635f21f8a692a6c90a20c8a998d6cd46368635720c8e3674863532c58a098d3c7de0ec634b8868a9d8d1c09e21a51434508ef98c9e32647c6343272a17e3d7633f2ec89b18cece9a1f78f998ccce828cc503744b90358cdcdba3d9633336d8f5d8cbc93231c632b2dd8f5d8c9d12e27463233b0a05b3a08f5d3f1ca76245890e21d88323f1913a2a545ef327a05a3148e650d4c35217b4d7335c8ef98c7ceca8c6ce823d849f335589f2250631721f89fd8c4c936269630f02488658c2cade3a9630732a8d9d740c35e740607b81e8a958c0cf1e2ef62ff4538eb58b7cbc6390a2dd8bec9d685f8f65466ca9a44e91663034fdf2728e0e3f791998bdc34e01562f33a0a2ef3b08f618bac18601545ef17b82d98b9ccb621a4e7b8798a9539bce7a3108e6d8b8cbc638ea2df303a07a2a762db0d382d98b5cd5637762d31ee85e18b3ce9a3e362cb32888698b1cb4e) (ReplayFast.packedGroup 6 0x65e88a6195898e1c446573008c0a6df9bfe34ea19246084be68d9c36050800e98986566cc597b6ef8c02302883a251871265e8256099828e68d816209080b2037a6266cc597b0408dfa0039b7e2fbcd3a12f47133008a651c1c0f23008b0a2bb889a242898e29a82560a685c604080b62039a21056d9360208c9635b870637d81591c1dbbe37e870626381ba3008c0a6df997a34ea19212f9a3605099c11c1dbbe3008c0a37e8a666df997a34ea19212f9a36050815f0a599c1056d936226883e20e8a762f49bbe3008bee6a08d3a86484ba12f8142003815e056a62637e89664478b821c487066fb9a226c6995e15f829603282456a0d94e6e188fe6a0593764d8d3a6dd5a6b002809e2668cae21a9a6a37d9a8d002c60a106800a1075a8f6ef8cae027899a21a9a8e34e904683684be05081c609585c637e9bf62039c056fde58e238997969ac60a37d9a8e34e806669aa0a61065a6b6ef860a019841a4158fee37d9a696efcc02302852214c853e1529b9b6c29a126cac0de058825169ada6a6a3db862389a8337e9b7d69ac89a02784be050800e0409a3309581c564dcc023029b766fd853286484be4609a32050800e70ca6266ca8657037857e094400b3248c7e3258c1a3058c76182805a001800a019807a69a853212f907a42899366fd9a8271b86566ef86fe1795937266886a64da1c2729a58e666593764d88f26a35a970fb9092422a0c28368422106841e001806601e8c763058c7e3248c8a67584f669a853212f5a6b6dd9a6a6e6899a2aca45d675da9672559cf9869432147850a99a860a301a6621079056412a09642399fa67387fe3ec59cf30085c637e82566758a6e29a89822268946673808220e666b148853e15299b297a99a5998cc0632499f299899f9999cc063e866633c88fa1997c6aa1fd665b02f856298966573018c0a1fc66530348055993cc0630287f2992c6ce90a66471e598095e1c7a659356535df96521e397856a5d98a6a59cbe7188ab296f66433eb9ba198fc0be118663b054a17a12f9b4241e8c8a98de0c2107662b1d1a62998cccd63008c063518dd598bc256171662b1d48c063ea9b01989ccca11866233008c0637856873018c0a5a1661b985a619987cd8631c661b50c8c063ec9b01982c6d250b4deb3008c063578cee37a5bab3008c063578cd637a538b300938a289938d670c0ca090543350b943220386da52d543350c865a67084e66d954333018c0a98694b250b864219a86da1b487ee1968b9e3018b8667085026ea8f523ea870a715542f50ba60a532542f30294654c8d32259a942e0f793654c8d4320f283d24c8543350c83c24e3661b20394b6985cc0a53294660f2a6131b693f1983d4ca519a60b0f293f16a8daa23bb9a95981ceee5346603054852e8fae3ea17165ff33ba11197ec60a1d4a5f197dc07210665f33018df23eb9cc614184f213f99fa6e89b0201c853234e814a106a0a612f65eb3008c0a97a65ef1488c02302852a1509b92693a5eb05d80de09465e751a8ae34fd868f0f294fd1a2c68e2b88689135c17615a84d5064c07620ea0d206465e3019a02d8eccd4633b89e68ec65df01ca02d976c8e683863eb8fa84bd975ccee20984068f4a26a008817e060a5722ef65d3052852612f64a71f2a4a5973c87a28789cd4bdcdbe28989d14bcd2f64bc80551b0cb1e3e28f8e33b85821b08485955c0860a5a55563aca3a63a65cb2868a2263b58eb2898a4663a65c73518d99970c29e29c65bf23c8ca2024886d96ecb362878c0d96dc2ca05c805596ccb3696bcbce30363c33b2a3c196ac35a1f083b9969ca2636da5a23d78ad22b78c0e8d989c9968d1f247d912e45c89ca966cace30365972d4811e0c28381964cb362918329134c4d2137816a147658f0248ca223c8869962cd5232c84ea368579f3418d025e741d3139809a074658334092594abd62e4ab949595fc60619e65732f88be6855640b32b8cb63d163db34194b98f3cd0252e5cf7129849a12b9cf585bccba19a8e7182ec0260716067357a3cd5cfd4a2341973d815c08a04d5f2f11494a14b8d31234092e1796c98e29a5e3732c84414c1d3062918a3a4b653074b88a224c157cb0f494695f0c56e11e4eb32cea40a3ac56eb8f68d15030c0c23e7881d5a0c02a070567b1879e354aee40a3ad52b735784d14acd33e0f49479030c74e53980c21d3874a87c94e217394dd4abc3ca508529b56195aa173955d3e4d6b25ba96cd3d5d85a62d85ce62440c385ba1f21d28f9e94c874e1ca8b022c78ece3e48c0603084b282e8d5e136a0663d58bbe2f88f3a540929a59e97c25f187967ce529b4ab94e65388dc70e2a47e1e5a57d10fc0420c940c3030874a85b8e962c78af63e78ece3e4a1f210f840211e8482371801e00d803e034a1b21ba83820c98be295c443f10fa16e1d2a1f23e7a5321d2874e4a68f9e79994a21229eb54a6cb1e2bd843a023920b028838110fe1f21d286e9030cf3e3e7a16e3a58e8e)) (q (ReplayFast.packedGroup 6 0x80da659460d9921519181664da4e1509c49002c00a52d597b302947d64dd4920f993255e6c3ce0f59355002c00a64da60a5e6542f302942e519593710798eb2039bed5aec78e1e087765ae57ab91b818d5e6cc0630287ed594c03e31c5433835818d50bc3d6532441f3018c0a5948c06302841e59587a65e6441f3018c0a1dc877659d42bf1ec879a5b6424b3018c0a5ff968e1e99811002c65a98a841e002840e1d48746062851209282bd4e2c56a97a4e5302ea6251c4c796629441f182800a97d87521d18c02301841e39485221c45183148854a14f9a2a97a9b21394d0468538d6e301a5f24608fae73446571e787a25bf455733b847d107c60a002a5f610387521d1818a09282be1449046853a5f272d91823018c0a14887f237a9c4214d9b410afc4f2155424b182800a97d90568359046836807210387521d1818a12c814a144841e092852a0af424b062840e12c851297d9056835807209fa5f20529c4a3518249107c00a062840e12c8512052860a97d9056835904683680721d487463018c0a1fc85220afe5fa12f8d2a09f824b3008c0606589463eb8d9a30e8dd6734400b182a61a00287461d4824a0af850613b841e14184ee3018c0a195942d107c6561078557301a641107c60a10790468368556057998a105863e65545571559a46105863e686441f0fb8422106841e01e8c7e3249935155c5563948d361c2863e6f34557155815212f424b182a61a019841a411a14e00287521d18c06302824a0af8506195938a50bd42e1fca5f23eb9cd26e89cc6162858234da63a696542f3018fae715538b182806610690468368c063eb9ba2731841618f9be51c4e5f23eb8de273446573008c0630285221fc865614a854214d9b991c1cc06302878a1e1876e5bc46571488c023029b6e14b852668a9b2a6c842bf3018fae67e424b13b84f2092a5f267a424b4608c06302852237a87f266c8536671400b98694321828c02301800a0af80661069046415904a853a0da3fb908e092865614799ea98c99de65e8522378465700282be182a61a019841a411a14e412908e50ca0da4158fee09284f619585223008c063788705119c0ba119470700282be182a61a019841a411a14e412908e50ca0da4158fee09284f619585222e78b8672d8e027279cd21c18f529994707327997613446fb3018fb1195cc060a285c61ff91823ec9cd1092c0660fb850e142824a50b86561bea6324e287060999a3e4569a091c1cd4698c8c0230185c63758cc21c1915a1c4538b98c80f23008b0a2bb9a6a171938a06e829a245999263aa5ca5ea59932039bfd4e2d38a6645a6b095828e664cc0a300816209080b23518c063758cc21189b32263a4b91becc023018c0a7059b4a02e845a118867e30884ba1be9c4a1fb87fe17182560a39a81195cc02302865605880de0908252095858615f85c6705880271246573018c0a1959c16693826639485c61bf86fa1ff9bd671286be1fb542f3008c066d99b9298c9b864569b0a59685821619b6e684880209985c5092cc02302852269a8162094824a02c825603f836250b42bf002a61a50c860a3008c0a0af850e14299921489a6a058815e094994e03785266515a6b1488c0230199d65969a6a68485266825a6b14b853a6c259d76e4852e69359936759b9270599920579a4e0549a6a095880e171a3ea4248c1698d5a6b0579a4e85e9b4a0218c0269a9c9e3829a837969c8569ac0d204c88fe72182724e2415f3008c0a05759d73008c0a98c99d66e1998269a815e68f5a6b98ca17a1959b39675cc023018c7e107904683699d6653995e69a992e85e8e5265186fa59685826595a6b3008c063828de2004898e0a6a4b9675cc02302865668d99d6057c1620575a37300898e0a88a69675ce0a6df9a3685e9b31195cd463008c0633b8dd50afc00a986860a0af84f667a992698c99de31f841e411a14e195997b65e99b2669c56e37a597b3008c0a331846202c80be669817615e8251195cc023018c0a148965a66c853a669817665e42bf002a61a50c860a300851e0af904a4238656675999272d8e023819c9e72188fe0a88a6d675c16a1488de5673cc02302997b03282510afc41e0af8c8a703465765e8256171880e195597b1828c0219582be411a14e460999272d8e023819c9e72188fe29b51833008c063578de28248dd615e8cc233587063809a4698f9b411c1db3a98f9a3d195cc023019c0e7058e023578dd63359c05002e61a673800a13d86561c18df246099891c1c70637c99890afc3ee108841a10782be01e8c7e64dcc8a67547070a88705460cc0237c8df61c18a6e23f9c951c4c80e6c6465713d86561c1cdfa37c9c7d195c60a019841a4158fee05a84f6195889a1c18712095829a0408df202d9a451c4cc0229a47070198c0230281ba0a2810237c80b202d824269146573008712056c1ba29b400b182a61a6739a9650c850e6ef800a4119056853a0da8258fee69a993632580820568706) (ReplayFast.packedGroup 6 0x12287f62e1881e9998d223d488fe98c99ea37e9b4967cdb521fd9c0567adb321229ad9673c7f667a4e5f19a99ce1d0881619b8b122e8864a0b6866a1b686ce46c855a002a6663978f22143851e101815e691974a84a859d673c7421b3800a65edb0212284a66d687f672b592f6e191b667758eb302827e4c9935662fc3ca4c7589f30088fe0a78a6d61cc4ea98c85915ceceee50f56ef23f8131596e6323f0859150fcc06302943e61c98be1ec96ed50fcc06302943e62787965ce543f1e9879a5b4543b6a88b862e6882626c943a72f99f271b895e498543b2098eee7188a9249b474364b91b20028742199866e301997a3ea8c063029c566c087ee1aa94391d0d92e46c8c06302874265e8faa71587ee1b499ce596474319a992e46c800a50f8ee61d086ee596880e63a86aa6d44743192866a46c860a3018c0a0d886d21fb9bee69e9ace6ed82c201e880e0baa18e1d0543f64b800a3018c0a3ea943e1b487ee715543f3018faa1bb943e1aa9c555ead7aa10a5a8331584720155a4702180d204b8482069a22568ae6326848596688cce21205a1303480ca16559cf2039c2d65ecb9e3018b86659cfb23d251b31d191b264bc80a301997a629d5d21e995914edd37a1dc93b51c4c7125bf58671e99865606c63e1b251b346c865a3028c061d187ee1d4800a1aa943d5fee0d625c569b411a0da8645687829842950fcc063ea9b7550ec48a6d651b346c865a6b351b3002860a197863e1989a7a6ed9c5201e8e160b08c9210a904686085e219f84a612284a270f9b2265987f733887070348481157cd3612f455b1568746002860a196865e18f8662157951a3029bce51b455f3028c061fc855e19f87066b39c5269e9bb6324807a1edce160b0a2d210a470730287061fd87b61e896d91fdcc0630296fe1e798a5157cc0a30187f2157a4625a1870661f455f6b39c5269e9bb6324807a38582c210a904686085e21149b2250d84764699c4a0379b6e1579a29156c00a50e943e156847a11d969a33880d290a99cd156d1b219a864250f943a156800a2e78c063028b865fe87f620586da3d297555fed7fa6c8849a14f852670f9c4a6ea9b6d5fecc06302853691896866c69b121bd98755a6c54650da5ed50fd43a46c855a002969a1828b862bb864219a866674f943e5fe9b227149a7a6ed84961268e160b0996670fa5be70c807e2a48c8e468543f3018c0a50f569b3018c0a11e847633880d219a969a50fc7f62e78b861b688163d2943d5a6d7fa673543b1b3943950fcc0a606969a0f2943d5d5cc0a5d1d42652683ca58c543b5d1943a1aa824a63a57471b4965b302940a51f83ca571543b46c8b0e2c4864299586c946cc00a596992e6d491b21b386d25d5848a5d1880e30294395d5c00a46c86ce64b8c0630287f20929b2146cc00a64b965a3018c0a46c848a6d29a121fd9755684c00a64b91b2122965a6d29a125d5db2215197f946cc00a64b9b5259697466ac91b268497fa6b351b35d591b1684c8166a0592f64b847a11d8ce20349a126b8993f12b993d684c4a61289a8d64bc6ce1aa824a6b384a61289c3e6919965195c07210a424b3018c0a1c19a12195824950dccee11e50ef1d0818e3ebe0d643b4deb0be8351156cdea992855937adbbe0029b7e156992e3008c063789b9a15686ce5fe455b3008c0650d8de23b98fae37aa6567349c566e8855a200824950ddb7e6889bfe9959bee6f59b6650d5bff6df9a221b3a64a6f55bf703784756f5dbee5fe9b6714d852a6c6938a6d95b9b14d85466d2592f6e6992e68f8ce21b3847964bc4ae64b86ce69a5b9b03786ce11d59cf65984ae70f575720085360924deb37a8ee60028c064e2817667391823ea9755684da121c1c7066e65a133018c0a09296da682c7b66295183460848a125993d460d9461289ab137adb7e9959a2a2009a1209285364608dea6825a1368a9a1214a82496f3c3d654b5b9b3018c0a6e6980a1e396896e6cc0630287721dd969d6dfe64e6df9b9a6f397fa50dcee630186ce3ea94355fecc0630296865a7a6465fe5bcf9939bbf3b9a6667155b9b150852e6db5b7f99381da6df918237a853a1509b216dfdb7e3b98c063ea86da302952e6e4d3fa0f2946d6dfe64e076800a5d5965a4609a8250dc6ce1b494363029b7e50ed68e60383ca50e5b7f1cc9c2d50dcc0a5ff968a0f194356dddb5a1229b016d4dac61229b196d0c06e50c5b3b6d08eee6d45b2b7258eee7295a97034847d6a3c47a11d8ce203499816a0db0212284a26d699a269ac0d211d59d76ef99d5693c6fe479575713a9755691c0d2338847d5ebe41e70b575770b866a907565b596850e6ea8dea5d2565b3008c0698c965a5d2d74a6ac84a66ce574b126848a6b856773008c0659d97563008c0659d8dbe5eb57476ac853e6bc567736e8db65d2564f302967659396461ec974559dcc0630296765d587aa5de564f1ed87ae593400b9858009686c89a29959eb98c859d671c69a1fb5993)))) (q (q (q (ReplayFast.packedGroup 6 0x6dbcc5a10084063198dd616456d71da87765b55b670f683e24d54eaf3a08ead371c5ce3715b532f6a4856d2c38a8765b3b3e7a4896cccb3684b5b2b2cea2dd6c8cb3686d5a831009a810afc7820af5b1b0d383ad6c4c4a2978545f516945d450cbc6450471b32d87196c2cec24425afb335a1cd5f0ccee5f046c303986c1074c16a07444230d6a34d0fbc3ee108517f01d917d6bcce2a3178c523778e2e3e64ab72d38ab56baceca1dda3196b8cdb694e8f656b1ca06280888e94a5ab329ea1d16a3ce3a8868a9569eca1e21e89c927ccbbe05e89f1693ce8287f8fe1691c0d6233889568aceca96959f31cca48566cc82620a8c563118b4e66c59eb3158c4634550773929075677e41247759cf2c98bd638e907741d8a9d66ccd16241599b38ea015657ca62657598b2098c6a3118b522ae9d220c38e693c2ce3a3c259837fb8df27fc530f3a0a501376cdda28252ef2ee8f4d43cd27a4c392ee660812a6628f9e4a0925a4a58e822918b3a84e91aa46f913e45c8c0e2d990f21b59245662cc6a31592ee96786d6660837229f837e20a930e48b8c4604a8d1e00b86da111803e120974a2c88ea220b881e01280520e683963e08be26628c6a3118e724a0923e49b8e42805598b9609281660d22e4bb802e3158c4600f8d161b584821b6844645ddcf645d9e461289d1165ec82620a8b56244530f49e83d248152ef49e83ca48552df3a6930d4b6d2da2858a324b752db4bb8a1e4b6595f209882a04a8b56242530f0d28b214c0e1ae91f52eb4c092ea20d930d655c20624e89fd653e5c63668d4a3e251432c98c0d3c2cbd64508a9d1c6cab221b47171c68b7e1c54eff3bf8b663c259472cea2e164fc17691c536b4da8f6564bcb4a8ffa2515e1c09e32ba0fd5dbd7865db59270f2a4e54dfc16a4df515b0fc91591eec7ba17958eb034812d627c09a78d5873329809a11057d7302946a5ebc3d653f5757829a5f55cec6aa3388479596ce1617953d712994a14e2cca6023844146cc95a53c50e33fb9055397d00a07c4ba30f194692e6ca92589499725797d5195cc92195455b0f495c5002c00a397855a19a918226594391d0e182438873d156ce5e46c800a5ce855a596851d156d73a39787421b391b2156800a2e88b9e2c38b122e18aee0ff842e10c86421998e320b69d3e2e6995e12584ae6c69c065948ce24f585152e6cba22e1973a46c86662bb9d3e2c486420b68b0e2e78e3210c842e0ff840e4e28e5e1d086da1b3855a148800a182975659485164f58ce22e69a8215f820264b84ae63a99254f5cc022c28aee120803e0378c72361a1ce85589120a98a664f5801212b9c75594c4ca1319a8259457571ff97ae13a98721259b3a5d55873666998a3bb97555ebd7ae12599266539a4e65557af6c299b26939b115ced8724e291b25cea6665eb565359484815ced38a5ce5873397800a140965b4608fc250ed43a66084a26b8538b397874246c855a0028b9e2e18f4a3d488164e284f6140965a61c943b129993d4e2ce5e00291b21d08b9e2e18f523d2881650e8fc261c84ae64986da63a938a0a95873397800a64b84a2660538b46c874250e84022e886da1b3855a2c4938a037850a120842e190866631582da015820263a543b1d091b22e18b9e3d288163d48e5e156800a460840e61c992e12684ae6514e5f39787421b686ce2e891b2156800a2c4943a62799ce5eb997a98c83fe10b864219984ea0b69a2a684812e0808056302921648983ca49e59cf6278ee6999589f00287421b3943a1fd99de3978b9e46c855a2e199f2205973a3d49872673a6326279af237e99e967cce5e46c8b862e78f4a5cec7421b6975550ece5e1d086da46c8b9e2e1943a2058f4a5d5800a397874250e881667c86ce0348482156857e5ce91b25eb997a1998b9b100855a2e88b9a2c4842e19085020b681866a059f30029cae1269b595ced1b22e18b9e1d088163d2855a0028b0a2c38406132856615d974a33e843219084ea38c97ae4a38c7150ed9de39787421b686ce156800a2e88b1264b849a67c943a6b3973a6c859f31d086da1b391b21568ba22c49ac66c6973b0ff842e190866603482da12099f21319a8150ed9de39787421b391b2156943a057973a163859a0349a3f33b84815cecb9e2e184e613d9afa3d4973a6ba543b0028e5e677992e126855a68f943a5d2856e37d9af150fc06e25c543b15684c61018e5e1d086ce2e78ba246c8b122e18aee10b864219984ea74f82da3d4943e6ce943a9945a3f1d086da1b391b2156860a2e88b1214283fe10b864219982da67c99b246d9b0967cc0d2120812e33b9a82080859964bc7421b391b21829ae27019c3e69e84ea140992d677ce5e1d086ce46c855a002860a691840e5d280d21208cee1299ca632499f265e881670f9a7a6a3850a677938a01c9a3e10a9aa391b89716a3c15e13d859969ecb9e2e19b2a3d4943d691c00a1d086ce1039a462059979691c00a1d086ce10391b22e78e5e) (ReplayFast.packedGroup 6 0xc3919693c8e1e327a6ad387cb522f78a7a389884604a8e1e0bf890a2c2919e05b89369d14e7b7108e7a24267779dda6c19decd0652d677746b909a610677336ca24588ece8688e675f9d7a73650261f787da7519dac0de12061f79daa7362ce8bce56e954638f8a3a3039166426a1f6564676f72980559dae75e9cda75250295ba2ce8bce1b4a76728e94b655b8c0e896cd063a1a259888c33a1eaa2218d8e36256f676306e94e99d7c3ca9d4675b2d28e868e46757389866e46567539cd95c582fca5a82f58131e798119d3c21e27f674b34394b563cca4628998f188ecb562f38b3a4709a8e90382de20c8a0e88e587787e8d0e61d42e72f582e59d1ca6221189a5036c0e2036674334194d19cfc0ca015673b1cc95a59cdc3d69ccc5ba53263732d0a3718dfc9868df575316b85ba5d4672f0449cb60ac672b38e9ce99c9c92e29689ad9c8cc7e10a671f16e94c539ec83239e671b1798c1a10a67173a0a3e32cba3e19c4cc9610a670f94681c58dec856818a51a95280ad284ca128de670b73ba6b99c1cd0e3aa64f3211812a93c67032118b4e467811624266ff93595818a0d196211812a298a2819b1e6c647666fb06e82b99bdc1620ae4e1f2ec8b9246588463878caa26866f32f3a40f2cea40d9bbce423aa66eb2778b21875caba8759d3d9b9d4a616d93319b8cd022d0914e22d8ade84e58671ec9865919c3466ac5913644a46661762ab3a7a2a99b7ca823a48b219b6c4a63aa66d732b886170dc87e2979c359b4df3a787861a7a05913182a46639099119b3e1223fe66cb45d94a18d5e0e28d588699b1d14e9b0cd063aa66bf3598941467c82a467635732b850d463e26a4634ebb3fd8fe522dd14e4458eba8d588b59aece9a1f68f999adce9a3e242e70b990755d3c5ae16e974d9accfb63e362ff3969d3d7fcce5a3638f51079ca1a0799ff140dca1a07983a240d9ff1463cf4e3d28e568144fdf3838fde4638ade8bf62473aaa2463834adb24891262e08ada85766af31b8e699aac2ba27982a59a9c09a8f3638f30ea38d9a8c70212065ef30ea5ed78bde2e3809e25796cc5631a8ea2796669f3118c56344669b71a895e72e66979108d11376cc5620a8c6220b8dd9077c1de93466933128c5a345668f30ea45d9a2c21e29966872cba3499a0c16299f494b2ff838a3b1894999fc0ca08f5aab6c09aaa1869be58dac0aa8da667b34196e999dcd52137667334396eb3a08eca1e9a25d413d04e5ba597730f997599bc66699ac0a2111666723f8d21916ca5e916666315c9701112c0a2112665b058823d995ce9e3a4a051915ce82915a319993cc4a3198da1992e4428736457341a455991c47611e80e61c066430e789cd98fcfa2207436b2d283320da663b06084dd6acc8866ac66370ff8406142662b98a87a61e5989998ad8ba1ec98698c5cf9e8c562cb86ea139622c8e28b24f0b3c29889986ccb2111618f2ef8d5686366170208c9620fa60b82590560fb65fb3548d9997ccc9e8e38d1597bcc4e36665eb3bba00d94de47294d65cb032812d969c7c68b3659f3a18e825de653b30f8c5e3994eaf3708ead94ac6be18164e732d809e85564e391ca34d922ce9a3e54aef2bb8bbd921ccaa32b8ac591ccc423178d9963dcb2e2d098f591be4d65e064632488a16370a41f9688f69905ca16959444b32c8449904c2120ad63ff05a81c98fac21e0ac63db852890d8f3ccba111635f3a0a4158d3ccaa39963432238a098c5cece3d362e3300887e6ac423708d80558b7cbb627f496328589618b4cb3a2f28e4281e62b31e8832988dc42e14762271e9a31d886c7d208683b587fc9128d7890d876d7862435bff32ba45d655c87e6554a970348131252d09a44e8bda2cb8e3a2a5894a6ff607b28c883681e8c0d874ccba39a61bf1a7859186dca02282887e29c618f3748941252c94a3be617f30fa4e12a7ce422a7612f1f380c183fe0620e060a716e85c24e458774748ea95b5c77e1dc98755aed6ba5b596f17fccdbe92b58e32a386c9610ce3e35d8efd60ed84238f8e3a60e58436108e426385fef7248df672c5e5b20a8a7e2c85e4748183e649e5e378f68d0e8f35d133018a7a2f88ece05b5cbf48983d649e5cb706981b20155ca72d482fe8ac522349d83d64884e7b2cb8e7964dd79a64d5c9f083846a67a5c872ba8b060e05c7f0cf82d971dc34603b5c6f2d5812a88f5c637519fc212a9e81710caf288d59eb22180ed65ec12a67a99795b5c7725b55c37245890a328a15570cc0ca02181314faca4228e8a1a4fa5c176ba8eca1cb85ce701d1ea436871d6ffca762f49121043d26a49b8055042d2464908055000c10a000810d3aaceaa2b48eb96fbd1aa44f9ae96f5ce826f3cdb63daa17e92b4e7b39e8eb96efce8686fa47d3c2cb2e3c25bb70d1811a0e05bab3b387e23e35b9b0878a5e8c55b873a08eca36da3416dfce9a3a385fd6ddc7761da958d2fec35a1f583b9281c21e3748a052dccbfa44f91462dca319)) (q (ReplayFast.packedGroup 6 0x2f8a37a944a1421d38446926680b53587b25309bce52f664b460a64a45d680704a8b5624289120a68d163389c7510ee61a1458439a00cb2e2ce985160bce823a1982d400d55e1b587d20309562556953e2f394aa2cea7d646f91723038a52289933608695513a9cb3a340a1264008ea59ffd1724505fc3476914e8f85ed37b4849a125848a7f09d467a0a7fb023a7f732984459fcca8629e83258c0cf3e8c067eb37e8df67fd60ff2d4830a83f67df38885f999ac38a0ce87960e8467719da669440cc7a456883a44090619f2e7ca147a66214267cb028a61a111851630f817615c84dd99fc022091621f2d4a21d8cac296058812e015a67e0e39c7d280d12644fa32908fc9fa280888e08f67c701b818d9eec66a8f3677b129a5dd9d9c0be14e84619d8c0d204d674f2a48632611674b0b2831539dca7a2a08e759b8c7fe081663b3a1a221975ce9a3e6632b27589d22b7a3298fec3420ee63cb22b883970cc15212d5bb72cea3f95b5dd5a9c256bb5b596b9643cb2664358f72ce98f56c6c29670c4d672d59bb521cc38e6c646bf359a639075c6be15981d621c84dd594c4025946393669a5d567ccbda67c63538d48f958d8c93235a634b145a61a14250772f38b2641d628320b882626c620b3b08f0575ec27675e575f374975d6b8cf6a2b79ae1645cbce2f1991522dcb3a22d4a072978a05655ca5e6555b232be86c96accbce87e5a7b29fa3c9657ce9a752885a2bea78a75658d739f9ab14eeca4629493b961ec9b226a892e29b575f087912b2968e1f24b8a012a7cd963d448c3390a27d22dcbc62a7485f300a20908dc85e2ae422b08a823503dc0f622f42079cd95c622d987a081a736291975d22de75e44a8376387a75e22d820644a8b5203c8b422f99d4a2ae8e3620c8d023aa91ba4468a46230512b9cd95c661e86e222d98d62968a0e61e82063878be69d7a73644a975f5d7954657098db3909142400a7055d7d78e636975d44acb5252d95be9b8912a45a85aa849951a2d89a7a36c8db639e95d1635e73663588b5636ce426c89141635e7620ae587b0818b429d788b69cd8e1e2ffa1429fa995e61e98da5e4833a3a18a76343a2528e491aa21d887a43098d68888a5a24ba74e603595f9fa8e1e9d7a142081a7365708bc6849916a453a7493f1e7ba47a4e7b3b3a6b9081cfc608188b68d88a629d7812a8a0a73639e4fc79cd95c69d7a36204a8b560d283820b782068a0a7365518a9b570a23a52d42079d7a36204a8b561b48e1e22d8a628a0a7362ffa7c655b95c62f1833a08182de3a18b2e29d94b69dea7d68e491ae21d913a2a642072cb9252571812a2d586d255ba7d2298995e6ed9c4252d890a9f5884e46f805645c82064508a2656f4e7b2d58bfe551956e57095c6390833a3a18b2e2f1a34a3f182de33f8e798a0e75e22d8b528a0a36122dc8b69d4610b2c18346842578b2228b2122de73656ea76622d978a9cda2d257048b79cd95ba2ce8bca5e28a32303a73622d916a453956e6ccce866cc67679cda7ca551674b9f7956d22de73656e8bca9cda75e5e28e1e22d95d23a08a322ce8c0e45a914e9d28eb522dcbe22d4834a29e8c063a68b2221d8d0256e8b3a28c8bca303916a2d488b55e2e736571978a9cd95ba9cd8bca2ce95d29de8e8228e92b9918cbca91863639cd95b55e2e736571a7369d7978a04a95b55e2d78a630623b2ce8bc6390a239630e73656e578b5e2a7362f28b3a9d9578b9f28bca9cda3625e2a7ca28ea75e2d5a23e0b7a73660d9b2a55158379cd95c15e2cb3a60d978a63198c2390a7ef30390029b063639d7834a2d48c063a68a7a2c888763878ece9cd95b685c8bca2ce95be28e8c0e45891268d881e654667eb1b4a75d9f9cd0e9f8ceca89767df8dc94b59f6c6d255b67d7341a2519f4c33e0be83819f3cdb656f67cb9cd8e1e9d7a7c62cb95ba5718a3a959916a453a77a9cda75e1b4956e3a18b2e3ad67c785095c19f0dd3e2b18b4e83867bf2178ac5630ca4628e98c19eed0da1c867b732ba1558d8e6ba36c8dd28d867b302883254bec8364be67af28382b19eae1ae84e471b02987199e9e4de58d67a32aea2e674f679f1dc878e56c625f3a0a25d9e6ce86894a1ae88867972f981ba365a7259e4c75253f678f0a982ba2978251081dc36081a06d8decb560c2a3799e2c40a10086c99e1e44234567830a982ba0768a0e2735bbf2cb8e426ef56d71e396d59dfc4963945c9f076a06d281c87e281435f045835e7276773902a1559abce569c264f3298a6f98b1cbe28b1620f398a20d90ed59e285959988ecd0690e8ea987bd11a45b61e7826a139387e736573a75e3878e3a2f5a7369d4a1e656da1266c8d16a4539b21879ce3a04aa1e688e956d879cb562cb8e3a2f5834a0e094b60b7a6c2879a1ed87de7723e64e1f9cda75e570a1f6387a7369d48b3a2f3a4f245a914e9ab956e3a19b3256d4e1f2988e1d9abc6d255194b638fa6c193ccc0e8498a0e56d8e1f389830a) (ReplayFast.packedGroup 6 0x40f8ee62fa91323018bbe3af90764479556523957e93595a1447cee665196926735077557962256a873641d503f447963e40f9639447d13240f911e5fc958940fd6729ee903d592dee21259d6540fc74e030850e1f384d12e1c2ca8a183ae2e188129f2829a8764f833e09176852890e2838d065854f839679666597a4225924b870b280428a1a49e0eb88129f284de0a6a3da14342531b686d604a8b560e082ce310a03230f8c3a93c821270d82de65e804e33f8c9a3278ca20c980360108a860b289422e18f8223482b607682521d38f4659c8816936903e47e56174ae982e4ae9b2a62351fb47e948e525947288e946547ed1325858b3a47e96ea550561756195fe58487b23a29bcd47ecb3a6ca96ea5685133535962a58fa23a559503f44c961690ea66a40f91fa8958a2658651332898a3a5c142530ad89422fa8bbe3af8ee2958913209487ce5a5881a447a2a65a8ca2657c56975a4911e585a43a9509ce241d948d5a4d11e90e8736950513344c97f254f9b2a55f513357f963a4a68d767d04f832d583820b28a8633f82de1b586da2428a0e2c88e7e95d96722fa8bbe3e091323af881e1ca9692557963a41d96215a4d6622f292b959cc74e3e78f452e1cc063758b863e890e37348df27314b872e78b861d38f510b3c6d61b6812a2d58382084a4f291784460b38882244890a33f8ce228396729108c0646094ce4388bc62f297a159cca860c950e396792b90b3c6da111812a2d58382084832600d82ce1d3812a93c82121b584822d5838291786da34591762438a0e5934f332c28bbd0b3c6da04aa4f22d58382084a45e0c980422a182ca0b38f321b580361208446438566f2cea56659850e304aa4f22d58382084a45e3459176243829a0eb90e1593d4ae5fc94cd438c6d61b6946652b94aa53394c66ef94b13ccc44604aa4f22d5821270d997a013851e8d28d1635489122508c723668b162c28ed238c8f322ef404f084812a93c8b563128c5a00a804e85586da3e483260e04f9304a8d1693d49633a19bb5084c2120ff84023168c4a04a8d1645d9229084d97a08447ab43883ed084c12a7298a7a93c8b563e481b20699cb64678d660d1830e1b5a81e084874e2ad8be2a01a1c21ea966e13d967259380de258564f0d186d604a8a7a2d599ea992829a245a1ce6bea44259d964e90a9c4959cd67299294a559ce64611e8c5233885fe50e9abe5d0566f1438f523b584dd258e64650d99d51eac74e04a9cb63ac81b2069919e9449c766a0a26a3d48f4a36084f63e788163758599084c12a7298f9272d86d6359830e93c82121ea896259b958258c955a93595a559bcb3a5988bca5fc958a52b953e38fa7ed4aecb3a4ae5663580954e55d8e3e3a1a6f1258c7aa084812a7298f9272d8eb22d58d660c381b2069919e1b5a4f228382b624581da9448cfe2588b3a5858e863ad91aa4309662285952298e94bd598d52698e94c1585d57a2859575447d6022859615258e80e56047ab084812a7298f9272d8eb22d58d660c381b2069919e0d1a81e1b5818a29ea4f225896961ea8a0e0ad891624280de33fa1c244796ca5ab96925cb966a1148e3e79284a2745511f93a911e2f38e3e3aa91ae426a1fa5b88a165b7511f5c68a165c447ab04a87aa3acca5e90449631b5812a927a45a94482b628387ab52487aa2f28bce58047ab1ea96a259796c23ac97111eac9621ea89225b196a65988eb33a18e3e3418eb1258cb3a5b4a25a59c47ab2cea566459910e35d8965084cb5604a9ca63e49cb6359830e06c81a64678346a0786d693c8212927a45a94482b671d8a0e113949658b818a561961257f963a35d8bda2488966447910e43091264598c0e2b3a64274b42131b58a7a04a8b565a5966e084a64611e8ce250e94cd084c346062812a2d599ea076829a084890a20c94ce561918263595320ce87aa88890c6433910e40a83a22da961258b896257f5697302820a9919c7559bc3461b58a7a04a8b5659b96ce5c396961149776991847a33894395ddd9ea0a682125c5972a2859d0e1289e413e4c12a729a4f22d582a60ae8a0e297a49a1b686d6608a512a08872a204881a17da286a0a9bf65dd966e5b38f925a584527ad57771b586da60097f661b97761e79ed1600c12a0ae8a5e0a981da93c833a600682b1b686d63f768279928511a08e34a05d919ea07851e3548d9a214a5ee8738911a07e14aa05c44632989113f7cfde5fca8159ddce3e9dd681754b9632556960e57ea81653257f32ce97f258094d2896e25a95957f32ce8e862f3a6f23038e3e45a94aa453a7d53f7d7f22ce957a52b951255d958a36f8d062488d763f757f362597f2621982a6209772a05ce3e36f8d76341a24597cc176137582304a8b56215a5960c28ac297ca4f5600d8025fd986e1e7a815600e81e6009822a06c796a06681f1ea963a56aa81b3b1838a99a9032436929a1c7681755e951255d956aa04c38a40d680f556a4d2569649b04a82a67298ab6))) (q (ReplayFast.packedGroup 6 0x532997a10d82de2e1983261298522f486d660a985a3a18b560c980360b38a860db87963b8d85a470a6867b4985e38d88123d1a42e9924b8765e86d61b688168a1982a5ab985a6149832a008e86470985e3e7a67a618432f079812a93c95fa02b8212013997a10d82de07986d60cb443704a8b5635983820cf9cb50cbc32e58b9c1e908961d0cbc1b2958962e0cb986a90698b10cbd5825249bbe5874253173958102bd97a1b586da079804e04a82a607682521d38f0a3e0812a93c821207986da1b582a607682ba2978252013997a1d38f0a2e18b5610d832e02b881e3c8851e9eea16e8528cba0288c523e4838102bc12a1b686d60a982523b8a4f208481e607682ba297804e65e874e3c28b869f287fa02b85721454ee31d38b563b380c23e7904e1f3a7ca6fd9c423f74b8760a96ae613984a61498320ce8bfe44c892229d8bd20e2879640c903644897ea3b2a12e618443717d813e0b483810cbc04e1b6997a094874e3c2812a0ae8a5e28382a607686d6079821293c8ee23d580ae0b7a7ca030832e98a84362e198866209bd66264b87934911e62e432f5b2972a5c2971e5cc8e8a90840af094874e04a82a61b586da2d58d6602b84762e1856a852850902bc12a2d583820cf832e7108d661b686d60a98f56013997a094874e3c282ba079a4f23f788e240f850a02ba3dd40fc2ba2978a0e0a981da986a58a008a78e16487661f3903e58d9582447ce8a44798aa6f398ad447e4d258b503f5b2972a5b9a3ee5cc4fdf244a14a45d4f572d59afa43e9176852a61a93d92093b8c74e59c8f4614588163b8857a3784ee33d596ca5b997321e68ee13c2c12a0a9a2620d0a49e3c24f5798a8ee33b88f5637c9f621859fd13d5df5e1859fc93b8df3637c9f3110dd9063d5991e36d9f35094c12a0ae8a5e0a981da65e86d61b681e6013821293c8b5639b82528988d667108382721a3822fa8b120cf85f63e08fde852a81e10d8b8693d80223e48cfe0e589c69e38c4e3148cd62508bbe3b887ce3e5881a40f972a64698926169ce262d503f6448eaa46a902e40f9492447913360aa66a60c511f44784967b286127ac511f75c8df275a503f77e849673c4fdf3f79176120847615aa5ee1444fdf23889c602ba3de1444f8359a903e5ed425304a82a665e86d61b681e6013821293c8b560b7836e094820a92781fe0b38f0a204881a8a1a2b60288bae3e0a8265ec97725e997b690697693e0ce6e13c84de3798c3e3138d1645d97b6644a0a13c2c1fe9f2a28602888d3142a6761474253079962e09481e6524821204a82ba1b681e664482a639b8a5e28381da1b5a4f22d58fde40f820e0b38f823c288d23419d621259edd3e0d176271851d3c2c0a2a0742cf120a68e2e1425304a82ba2978a0e0a981da1b586da079a4f21ca82523f781e61b686d604a82a607682ba0b7872a094a4f23c2903e084991220688120db8e6e2978b56083820241d8f820b380a2a0788d234196493e0c5d21208cf233b8f810b3c1da40f82ce45d50770b2839540fd7725daa4d25e042cf6448bea39b81da23489c614484ca15e89423e08b022c38bbe3afa80e0b34f833e5a62a7139c522c84f0b5c296ae59aa7765cb49c797ba1cd0b3d896620a0723c242535ca991a624a81a62d41e7013821204aa4f265e82520cb83420cf83460d29cb60a982ba2838a5e07982ce52595fe584907658f80c21f395aa1d9a81254c41e72ce812a93c8212013997a09483460cf9cb62b282ba2978a0e0a9834a0d089c6303916245a902e449914e2ce81e6519a7d651d41e70768f8255e9576079a4ae5448db684b958d3e0cb3a99aa7d652c4bf3531a7d655f4acb2f18bca57d49c72ce82ba2838c0e2ce916a45389c645891262b294ae55e957655f8d062488e3a8c2a7812b2d16a4538e869f5a3e253149c7534a7d656242cf58e9916076834a0d095aa56194963b18bf20e2a66a40c902e4588c0e4508aca63fa48e6404253084812a93c8b560e086d6094801e00881b202880a60ae8a0e2e189c614785121d38812206812a1b586da0b384de30f8c4e345917659342cf04a8b560e082de1b586da92782ce59b96625fc916651d958a55f894a55a42cf1b586da0b3958652595aa1e59ed1271cb5604a86d6094801e0e080a62e181b20ae8a5e28382a607680a20b7821293c89c52e1c5d21208ce224449c71b686d60b391769929cf6326a1ce2e28b022a08baa2eba5ee39c874e6ce8f4a205a2b647e42cf53394ae52a94c690694bd094c6d61b6821204aa4f22d582ce09489c6363a7b6986890e2448a0e2bf85d2992964d271c2520b38c3e30e812a93c8b560849c360e082de1b586da65e804e0c980360108a860b28b86120894293c903e3d690762dc8f82271953e52ba23a55f4f8352394862f48f812dcca3a5a849c727195f66ca954d271c7b20ce8e822ce8f5a2f2a5665859162341913e2dc94c2a0289c63da507756195fe58494961ec8e8a2f2892228e8db6907503f) (ReplayFast.packedGroup 2 0x79cdf6380a01d02bc01e00d8326359404f65e86d61b681e6013821204aa4f22d580ae06c94ca10d82de0db832600d8a860b3832e2e1982a616984a6148e862f48f0a5aba2861d98ee13c2c6da0cb81e604aa4f2084804e02b81b2))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,58550957),(4,14317174956040),(6,7154040715702963204),(19,13838564274833),(43,14595554095751),(48,34291942078),(54,8670640303840903),(61,3027142627265470812689),(66,6413607321012278),(67,7469138483677268),(78,26883465353),(79,24474904213),(86,7367717545925261),(87,29968112265),(91,8811378329066123),(100,1804118820294498826),(115,27425579149),(116,27425327757),(117,25682597543),(119,2181821884297657873),(121,34422249577),(129,25807876639),(137,3735817413582200452),(138,3735818307338051204),(140,24202298038857),(141,7755433908709509),(143,2198916836731160961162),(146,29980974143),(147,31333126341),(148,12519845161523),(175,13215379258935),(182,12252775786643),(185,2256098365818300953),(187,62215821),(199,28501422229),(202,1173570163732780195902),(212,12599998097555),(215,13837222617735),(218,9859943408871432),(232,10066995192540174),(235,21381065870),(236,25543128214),(237,25543128206),(238,25543126158),(239,13078081645710),(251,39209685029),(260,31588443803),(261,5372130188567533093),(262,20073077033476),(263,29980917288),(264,34273574554),(265,10280715587439108),(266,20079522630148),(270,6627054318852228),(271,14592727389828),(272,30646815364),(273,30648912516),(274,16310720350869),(278,10347922430381574),(279,10351222040580135),(280,10351220965264902),(281,10351222039006729),(285,24473325190),(286,30917876903),(287,30915776134),(288,30917873286),(289,15829952974470),(301,20486200776202),(302,20492646374443),(303,20492643227146),(304,20492646372874),(307,23399061130),(308,8319617449154212),(309,16103487917711),(310,31452124810),(311,31452649098),(341,32123735686),(342,25786596881),(343,20493045880330),(370,2051487104196291415702),(372,52260007),(374,10770410850248210),(375,10774259678341171),(376,10774259140945426),(377,10774259677816338),(378,219929),(379,17350252669128),(381,24474904210),(382,32528492723),(383,16654588274322),(384,17626477194911),(385,32528492178),(398,5552840766824147476),(404,17486885510315),(405,20081804331533),(413,32943196821),(418,21311373730854),(419,45104665),(421,10915272581729305),(431,53304491),(432,17626477186711),(446,67485376),(448,8142874722520726),(449,30917873289),(452,4582423495455047223),(453,11052161512006698),(454,32935873173),(464,21105485313076),(472,151305),(490,35585806373),(493,1080937871699317369348),(494,10316862840661522),(509,31320526473),(526,11406618723912196),(527,11406619797654020),(528,11406619798702596),(535,8811239547181722),(536,15696548434117),(537,14595962014340),(538,15695473642116),(539,15696547383940),(540,41756302),(549,15833181032070),(557,11971014608316948),(560,13237650795556405),(564,6626642404382858),(579,15970888681608),(582,6838846670838916),(592,16108059989642),(594,7516410551450498591),(600,4406374602403381),(604,35974289924),(606,4511953607518925965),(612,17414668774036),(613,3681986004750731789),(618,16245767637132),(621,5520509840949011975),(625,33885115084),(626,11759150178276422),(627,11757088458443790),(628,11759150178276366),(629,11759150178274318),(636,2310156276534588028047),(638,16383207118022),(639,14321487285390),(640,14539887831195150),(641,17551302418065),(642,16383071587470),(644,22967089928777),(675,32527967890),(677,13766347526788),(678,3825816211543845396),(679,4566455713055209645),(685,34017225417),(686,15147331848340),(687,17418832654996),(688,16796599290004),(689,16797136160916),(690,28507685469),(694,1951464593711159725300250),(696,45166623),(697,7642263195390348310),(699,8811240487490714),(731,11759150581194310),(732,27702379089),(736,7444245549811274778),(742,8881046969158165),(744,23126901273),(763,20493314315786),(764,13243916893859924),(766,24607800974),(771,24202299093072),(777,32527967893),(781,7281835314229838882),(840,119496),(841,26885018142),(853,8425243860378778),(854,34558804159),(856,4241209726855632538),(857,27017947271),(860,13378667733371484),(863,4566173758384342178),(873,33885100204),(874,5316783586016496644),(875,142093),(881,2181857343817667615),(886,17482581367950),(888,34154060974),(889,32123737738),(890,12599998100115),(900,16447085301389),(903,16383207119502),(905,28642218644),(908,17212950832818),(915,4511425704497862283),(916,10351839440555529),(919,7010348564458771462),(923,33887201460),(925,17350251357876),(926,17557486137007),(937,4265433515735113),(938,50497644648),(939,2292234987864366639),(940,14251947528327),(942,137993),(959,26130208839740),(972,8811239545867930),(977,17626207213756),(983,26267917806702),(984,26267917806654),(985,26267917802558),(986,26267916753982),(994,17626477227246),(995,17626477227198),(997,17626476174526),(998,17557085609150),(1003,162573),(1006,7009925527627107332),(1007,15693453019789),(1008,62247591),(1009,6903811391202546714),(1010,22280833894933),(1011,25819965619),(1012,7298155903778819076),(1013,207637),(1014,208749),(1016,13378805574973500),(1018,203529),(1019,207625),(1021,201485),(1024,4600474594617663028),(1026,199439),(1029,207631),(1031,203541),(1032,204565),(1033,28506688165),(1034,219935),(1035,211743),(1038,195425),(1040,204577),(1042,201509),(1043,9024756744049340),(1047,2292234987865406524),(1049,4439755827360402070),(1052,2898338761752727808538),(1053,21247109770),(1062,213885),(1063,157479),(1064,203571),(1065,4439682704594263702),(1068,213813),(1069,215861),(1071,193333),(1072,211767),(1074,215863),(1076,196407),(1077,211771),(1078,213819),(1080,34422249695),(1081,17350243215509),(1082,204605),(1083,1144853203896860152836),(1084,34008302111),(1085,208709),(1086,32125832847),(1088,969825696179090625028),(1089,187205),(1090,26267917779511),(1091,213837),(1093,215881),(1094,217929),(1096,7516303143849202714),(1097,211791),(1098,16383072346766),(1099,217935),(1102,213845),(1103,211839),(1104,47270111824),(1105,7444104811786046486),(1106,7732335187937758230),(1107,215929),(1108,7081983121665035268),(1109,20080730589717),(1110,20217631100425),(1111,10770410850248213),(1116,220001),(1117,15965241806889),(1118,7155734524663464994),(1119,22279762250253),(1120,15346766516265),(1121,5840788570236004868),(1122,20492642438671),(1123,620166903853462719644654242),(1124,217969),(1125,32805067465),(1126,6677217972756),(1127,7085755747341444),(1128,586654635569794725979140),(1129,24473327271),(1132,14041887318541),(1133,4337527969293),(1137,10915890115400214),(1138,3429079850614860420),(1140,195449),(1141,1792762621681473227908),(1144,4476745904322103),(1145,1155071744025318925),(1160,42810433),(1190,24474873907),(1195,41496696),(1196,21244199482),(1197,32123738283),(1198,4265431905122384),(1206,7262026318266961),(1207,4601497422166322841),(1208,26894717536),(1210,4583130353959238725),(1211,9024617015507099),(1212,1959034955528779376716),(1213,11758256689536526),(1214,7191025111306821),(1216,13272831267465759),(1217,14183645152849),(1219,1173551410118320487483),(1224,21246320680),(1242,24275052977214),(1247,31855302285),(1250,31317904009),(1255,21380014731),(1261,4581226264731614736),(1262,7050087910122048),(1269,45142565),(1274,27686642253),(1291,58491432),(1292,27833538974724),(1293,32125836455),(1294,15972892217385),(1295,35975863821),(1302,28494066265),(1303,28494049876),(1428,1144918902468562336425092),(1430,10774465836246546),(1437,29976223272),(1438,4620281182826547732),(1440,11841665309322),(1441,20560558967300),(1446,39354914319),(1454,17479216169535),(1461,2356327461936969899682),(1466,4476744293709343),(1467,8212340430670980),(1472,31855302287),(1486,31322889383),(1487,52516969),(1489,33864364156),(1490,15972892756009),(1491,45662273),(1492,33868544065),(1493,20554113370637),(1494,4458087161577702562),(1495,17551303466641),(1499,6414430459685928),(1505,31865277069),(1506,4439684908055109270),(1510,37782047),(1511,26875318880),(1514,1803271983068353540),(1515,45122079),(1519,12815647311435819),(1520,32125834919),(1522,23126917649),(1525,58546241),(1527,2256100638004920892),(1531,16860476164740),(1534,54362118660),(1540,2346201392622937601567),(1542,4438240076619926678),(1549,28504533023),(1550,4547100729602796096),(1552,13378667588909109),(1561,6767923448282655),(1564,31317904013),(1565,1155105334545661848105),(1566,4259152724485021836),(1570,16039743163012),(1575,31854774925),(1577,17480533704223),(1583,10464713260560),(1584,27430787103),(1590,2183160955652041257),(1592,2273315703136133393554),(1594,11496591528580),(1596,7473269964056657),(1597,28506649177),(1603,23380216818196),(1609,20438893087),(1611,4476744286105113),(1613,41492545),(1615,32123213455),(1619,4620675383697983692),(1621,27835835019),(1623,316282745161860195857632685716),(1625,4584576080222978236),(1627,29712019103),(1628,25952075418),(1629,120553),(1630,27028959889),(1632,8390129546743888),(1634,17346891974297),(1636,20149715357199),(1638,4620286964944654421),(1641,32136582823),(1644,28643005123),(1648,7258857692533897),(1649,17480567056030),(1655,26195163918416),(1660,26130198594107),(1666,4582417027366936095),(1668,16378768200327),(1670,28105611337),(1672,31320526470),(1674,4475093413303355),(1676,14037734197265),(1677,16316501400201),(1679,32125832838),(1681,15833180768905),(1683,2292234987865419836),(1690,24473325193),(1694,17209723291290),(1699,2256065243977394756),(1701,30915776137),(1704,39329733124),(1706,9022547631876149),(1708,13378667594151477),(1713,2198916836179791387780),(1720,6893260553058295358),(1722,26267917517371),(1724,8988741414250158),(1726,62773993),(1730,26267918565943),(1732,39217809929),(1734,26881104521),(1736,8670293209736358),(1740,25854789063223),(1744,27834210851338),(1746,2202018058281445919),(1748,26130198591547),(1753,37782041),(1755,17482445840035),(1757,17479191789115),(1759,17556665624210),(1761,2292091427907734587),(1764,11978435248686),(1766,14252096446097),(1770,9024756742971039),(1773,4406377430939189),(1775,4263158111562271),(1779,2291985874792250382),(1783,40012109327),(1787,25924320133691),(1789,24473325199),(1791,16315023723157),(1793,6903811391202550810),(1797,1173550282152930470426),(1804,20486200776207),(1808,26749511816),(1816,4619861871499967529),(1819,7085277128763537),(1823,12252776573075),(1825,28360124552),(1831,27836912143),(1833,28628559496),(1837,3500891359399975558),(1839,51199041),(1850,13378666921755195),(1851,4602202692570930850),(1855,31870799048),(1856,6838365632402564),(1860,17557479561867),(1863,32140284616),(1864,16797136956100),(1871,16797136956052),(1874,16796599294612),(1875,8670640303844423),(1876,14252096437905),(1877,34289608370),(1878,8989294401258658),(1879,9024755789545110),(1886,3752000702277491721),(1923,4185966406041653301),(1931,8601235763554324),(1933,52490857),(1937,51191873),(1942,8952115276639382),(1972,9020280158059561),(1995,23099891239),(2032,26198929632341),(2043,16386971772524),(2044,4566454682265155757),(2058,14038809516682),(2059,20079519484420),(2061,151333),(2062,13483731744220182),(2063,4439367835568378503),(2064,25854794034713),(2065,5552520602782034452),(2066,5588619562386745878),(2067,5588619768545176086),(2068,4566173758381447842),(2069,13764335571590),(2070,26267917808238),(2071,4439367835577029255),(2072,15147331818117),(2073,16447354001037),(2074,16383207117454),(2075,27836912270),(2077,9024618089248923),(2078,2093089445217868361),(2079,64344806),(2080,2347050046295766572186),(2081,20145011431940),(2082,16454879108267),(2083,4439755275991616150),(2084,32132126375),(2085,207685),(2086,193353),(2087,4511425704489727115),(2089,33860679745),(2090,32139233480),(2091,10351220562611727),(2092,4848197706489269252),(2093,32930621074),(2094,14038541081226),(2095,14252498297486),(2096,203557),(2097,11841933744778),(2098,51730597),(2099,203589),(2100,166669),(2101,207629),(2102,199467),(2103,34556707007),(2104,27432946341),(2105,153357),(2106,359509208376494730513412),(2107,204595),(2108,15695473642133),(2109,201515),(2110,153383),(2111,15146913442949),(2112,14252499099281),(2113,31320004773),(2114,605513307808863470144264836),(2115,31332602023),(2116,30915776143),(2117,8354875116201114),(2118,32130567823),(2119,2254617815286635663509),(2120,203559),(2121,47270115401),(2122,62771940),(2123,34291942063),(2124,25414421133),(2125,9058839049895598),(2126,50497645641),(2127,8847524773337740),(2128,34013014681),(2129,3363148210608413108749),(2130,51734693),(2131,199463),(2132,5588725115503012374),(2133,15696548432516),(2134,13237930111316021),(2135,11759150178277958),(2136,17486886589102),(2137,35973764100),(2138,61196455),(2139,32946890917),(2140,8670227180917398),(2141,157483),(2142,1832547665070607),(2143,32945055924),(2144,199475),(2145,24474890305),(2146,20151466490420),(2147,617734968017046588176020618),(2148,40026002959),(2149,17626478013678),(2150,20280847650832),(2151,10700453346024973),(2152,17487424769198),(2153,20899322941453),(2154,10527142423055887),(2155,193335),(2156,8989020060222626),(2157,8388132922269838),(2158,196473),(2159,8386961866579626),(2160,32936921749),(2161,2365785724841891552930),(2162,26267918560799),(2163,62247654),(2164,17350255012005),(2165,4548158189766797460),(2167,13237654822890037),(2168,3500503712831706249),(2169,44189412425),(2170,25819426965),(2171,181065),(2172,34291942071),(2173,1206513734376367907197008),(2175,4186954324373479560),(2176,4402140498267818132),(2177,1968078747563299769476),(2178,13378805572876348),(2179,8918857738975413),(2180,5912986078203382792),(2181,3843905110712587398),(2182,8986265760117905),(2183,16797136153241),(2185,26267917514271),(2186,9024618900871373),(2187,17626478013630),(2188,2347050151848882838682),(2189,8316455413422213),(2190,4263986234413588),(2191,7613042710096008),(2192,4367839247170372770),(2193,4265295274365008),(2194,5912387943879447048),(2195,1894291770786889143430),(2196,25854790905911),(2197,51304494647),(2199,4476815299096638),(2200,13833995626641),(2201,17418838702235),(2202,8918925657080994),(2203,25854794568233),(2204,5912388563428479496),(2205,14645029713793112),(2206,26488166565),(2207,25854794051639),(2208,16247378249356),(2209,6838846670840452),(2210,31333126309),(2211,4477021460677180),(2212,63820516),(2213,33887212244),(2214,2292234988140146750),(2215,8318658069502604),(2216,8177645567419016),(2218,4169151857939541654),(2219,12599194104974),(2220,600867923831183460300335),(2221,25543128217),(2222,64317079),(2223,32123213450),(2224,12956453654536269),(2225,17418832679572),(2226,51437169737),(2227,17626477198519),(2228,4263986240721461),(2229,2208537054542600690842),(2230,23932512403),(2231,14321486214798),(2232,16933634019990),(2233,16863704746628),(2234,489323741118994167041690756),(2235,26267918564407),(2236,26267918594622),(2237,6836922120737924),(2238,1173569881087822822414),(2239,8917412483279508),(2240,4565996803046603418),(2241,17350253728940),(2243,14595962014345),(2244,7754883076790411),(2245,8989432643420860),(2246,26267917808190),(2247,26267917515835),(2248,26267918594670),(2249,13483184410629134),(2250,469905407034711020816108676),(2251,4367592540483716258),(2252,26267917808207),(2253,26267917777967),(2254,17557083483807),(2255,8847524772546700),(2256,16383071558791),(2257,15695473642125),(2258,6627054722816132),(2259,17350255041236),(2260,4620674416381623438),(2261,3681987733367379076),(2262,16455824414892),(2263,4477021453319221),(2264,8812479994763946),(2265,181071),(2266,28507736741),(2267,2337916957218235840652),(2268,25854782762537),(2269,3500961729889246852),(2270,15146926027397),(2271,14596633102989),(2272,33191962760),(2273,16454879106703),(2274,11839114910340),(2275,33887211188),(2276,2337826603062436910759),(2277,1163827537165161588665478),(2278,16313948932740),(2279,10315903189158404),(2280,30917873285),(2281,31320526469),(2282,9471478259026436),(2283,1807455655721070312339544),(2284,16455819415183),(2285,276136600307386213720409092),(2286,4367909821669803170),(2287,4422058708693517474),(2288,51304494639),(2289,4422058708291650722),(2290,5840366358307803652),(2291,32930613892),(2292,16447085301386),(2293,16452058947727),(2295,3500820990655270020),(2296,25855332248661),(2297,12427653247962126),(2298,14321480180364),(2299,4476738245257750),(2300,13484350219510806),(2301,8735306836505),(2302,25543127694),(2303,7189454645172868),(2304,4476745896717849),(2305,9022548977731637),(2306,17626203261628),(2307,4265433515735120),(2309,24202298039885),(2313,5588725115503012377),(2315,31856872077),(2316,1173569424516829969463),(2317,20075359522853),(2319,8918927666145445),(2320,8213862748890262),(2321,4439755275993715350),(2322,26332602871888),(2323,1173497824663765557310),(2324,41775035959),(2325,4476815294889001),(2327,15696548432533),(2328,2291987043023354927),(2329,8670639898833543),(2330,4477021455676981),(2331,2256063727173652511),(2332,33886689996),(2333,4620285322802012213),(2334,8606197247508),(2335,10915478337514015),(2336,310051837503215973694018494090),(2337,16317309627028),(2338,17626474052791),(2340,13286388870286),(2341,9024756340327071),(2343,13286388870289),(2344,34139075191),(2345,13286388872337),(2346,17626474059454),(2348,11759152459979278),(2349,14038137640073),(2350,16452059996303),(2351,4511425704497856147),(2352,4565397499414665868),(2353,4620604874016782509),(2354,9024618890623149),(2355,16309508973199),(2356,4261370867760654),(2357,4406369501080095),(2358,49888915),(2359,4476738245257759),(2360,17350253717708),(2361,16864779537037),(2363,12390737668121),(2364,14114515919496),(2366,32123737743),(2367,8847524773337796),(2368,1173497366922792041531),(2369,30783662259),(2370,2365785021154449776290),(2371,13378666921752635),(2372,3500961728144154244),(2373,2365785303046307806370),(2374,15147331820165),(2375,17626462255263),(2376,8177439543233672),(2377,13975596903566),(2378,16655795965586),(2379,4403268670215762066),(2380,9024748270479539),(2381,17350253713588),(2382,33887213268),(2383,14044343884325892),(2385,16454885153966),(2386,15147331832453),(2387,8600133714397829),(2388,14041762306692),(2389,27417975433),(2390,14045251968653),(2391,47270113357),(2392,4600510672747176580),(2393,24202298040397),(2394,14045668525700),(2395,4620674419198098594),(2396,17416687291012),(2397,17487962428086),(2398,18498971519492),(2399,2254868888625093879954),(2400,26894725737),(2401,14592727393421),(2402,31863166629),(2403,31326309001),(2404,2292129226040578622),(2405,14657823253125),(2406,24202299088967),(2407,17479206497832),(2408,6903391588219657802),(2409,17626477200055),(2410,25952075406),(2411,24206058500176),(2412,24206058496073),(2413,3500503850672786564),(2414,24202299088457),(2415,31328406153),(2416,14389803556489),(2417,17349448419532),(2418,10464725373572),(2419,11758256689549838),(2420,20492642438669),(2421,17557083487415),(2422,14389802781321),(2423,20079519484429),(2424,20079519484425),(2425,45169816),(2426,4620005489966895165),(2427,33885114060),(2428,31452649103),(2429,20073077033485),(2430,17349177612459),(2431,32123735695),(2432,3733947269783567),(2433,17333040216616),(2434,43638870053),(2435,41496616),(2436,25951490072),(2437,5782117830693),(2438,31856872068),(2439,2236333553466789681826),(2440,62766766),(2441,10351839440555526),(2443,20910199299112),(2444,32140284639),(2445,25278367372),(2446,10915477798539807),(2447,17488620649660),(2449,7825802244218023),(2451,31863167139),(2452,3500680253165605508),(2453,4566349675407170210),(2454,6132957785692806),(2455,8950050331381406),(2456,31859758735),(2457,61186697),(2458,19661703626254),(2459,59853461),(2460,2292091976854295071),(2461,31855302282),(2462,4476742138614303),(2463,7259957204159621),(2464,6132957785692809),(2466,7367579429315215),(2468,119459),(2469,4205392174315573398),(2470,4403831274273282573),(2471,61182147),(2472,4006810749037784198),(2473,32930613901),(2474,16451776092296),(2475,617749236988200448027352738),(2476,8989365809807550),(2477,17626477223095),(2478,17557083483823),(2479,14183645927050),(2480,50497644585),(2481,51168733225),(2482,15966047651976),(2483,151309),(2484,4618383303241661493),(2485,16315023724741),(2486,25854794027557),(2487,8565087184449174),(2488,19493323295),(2489,23391666734),(2490,2273262788112292355734),(2491,25854790904373),(2492,4406377435939408),(2493,14313150289544),(2494,14321211220616),(2495,3283026903193905695),(2496,515986545802140491084009092),(2497,25854794043945),(2498,2356471999337510821538),(2499,3970782161124006538),(2500,20075361880580),(2501,25855601734229),(2502,2827614091916178891780),(2503,55617601),(2504,20080193718788),(2505,8318657934729868),(2506,6849877807541289531),(2507,984044684813380163542153),(2508,49217),(2509,33311),(2510,16802415165),(2511,3500503231390880388),(2512,33855435369),(2513,3970676057998434956),(2514,12390349482628),(2515,1959036150346520218133),(2516,50380831),(2517,28642218677),(2518,1117904826879797113366),(2519,50409503),(2520,13766349623940),(2521,20217226874383),(2522,30917873295),(2523,1968078747561822850180),(2524,4620602260527085700),(2525,4406371918309929),(2526,20080206301709),(2527,20218436406793),(2529,8213656590460054),(2530,16930540701334),(2532,34006723168),(2533,17413864512145),(2534,2183407449052828191),(2535,34108374559),(2536,3970782161138690180),(2537,4579921135434230303),(2538,41773493321),(2539,19498866769),(2540,14592731589266),(2541,16315023723140),(2542,64309892),(2543,8600133716748421),(2544,8600133716494996),(2545,18419642538506),(2547,14182015360576),(2548,14867740567176),(2549,25854786694697),(2550,13218473082934),(2551,32931145907),(2552,4476744293710907),(2553,2292091976855090729),(2554,34420662383),(2556,28367202948),(2557,31320001156),(2558,31320001161),(2559,57604876880),(2563,6341514932010510),(2565,1995876234059930996868)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35179,get4 s35179 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35179 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x86ac3369d643173988315863c776417615f08596b5842c7e20858599834ca7e20a8b524b759933b3999182bcf02426a275070c9a62688d9607060a3161824581ecb2681e4f432ee8f4181cc3e64d460630f89279745cb52745604b2ea8b9e2c860332cda27106dc1b604882b9135cd5213552ef2e592ed7f4cbe27485f4332a8c717cdce9a3ec5f3334da5d17adc9860715eb37ac87ca1f487667ad952d7cbc3de4d45f27547952220d95297b2c326007a67d392ce4a6435eb72ce951654e94a63b2a4557acc7ca54c5ea72cb9e7b895a1ba2305e639418445785dcfa1259e3d781de0678587ca5365e17781867e5368c0a085a4a69279e162eb83922be8b1e1748c4e33b84da1665e17085a4a6163859e0e4a2bd781c5aa52852f734192f5779c40610082161f2858d4bdca264ae51c70868de1217cbe621749d796e887a8f9468b5429e0653a94fe1a289d678587a253949d71e694e51a2d23248d868a14882161f2a4a69279e16620891a5398b962be8e8a89593f63b2989247d8b3e53e91729578bc653ca592779468b53694e636ea3c247c91f644b91721a294e296a97b607694f628992f62758b62966468b47193f68f091ee43286da53785ce7cb8689795ca4645051c78f091ee432833647194a1785d4e262e94d9781d4fe78198ba16b94d9781d4e25399e0389591ee45395022ce9dfb9f594a177bcdb65d056e72898db65b95de761a94ed778c3ae2ed9d5175ccd028975d6b817a06204b4f6b3a0a2ca3da5d632ed89a174bc3368125d170c38ac1743c7e273dc2168fe5ae344f912636d8a2e6b85c171e09c155fbe54a5fb5cf32a1a4bd738c8fe29c5cc70cd91c571dc3de4cb5c53058a02970dc3d24cb5c1f3a385f9613c06a6135c0729889ad6f5cbba0ec59cf11499cd675c4526755bcf0f893f56cec6aa50d5b2b260a3996afc37687089116a0c47a50d8e968655a7b0ee83b62c78bba92559eb11e9bf611d8c560078919675c5ce673c7927a9599301280520e59a79367cc9a367594718f85f9153c54e02fa0ae07a901641b59372619889647cca28d1591b2c886ba9a859172d49d21461c07e4615913033837204b565b0b09659641c0928e659034cd8e3e4d751a32a4807e0b08e1618891a163fe37647558b721e98b5639c0aa95358df6bc8a8d635c4222eea33962ec2162fe58b7370a2f95b9d6e645058b33b2a43162bcb3a2878b76973912644b916247c8c0e2d9a3192ddcb3a3a08b762d8832962ace3a3a0a299626cdf23809c99625c0ca021a329624c2168a1a51a81882a5623e4aa8d458872f88bbd620c3429244f930d0939e3e4a1e161bd86a2ed8b962988e269d18f0a0b2a74a06aa702885586b2ed8b96298884e06d89a5618cbe6365a36d617c986956585b329a78519dccba19d585352994d21e880c2535584f31ea3c9462e14e836a0ae30891893dace823da584b2f78846268583f7e89efe1549ecd5cdc7e208e8f9a2ec8bba2828b1a0ef505f2f58e3a4175723037856a11d56ab5c896a95c9ca822a356b70d083ad5acd7225ac56ab5aa96b55c8d7265cd8e4a5c8572738f8e425c9583b834819d5aace3a5aa52df30192dd60ccf7a2c8582f32297a960ae53a8c1582360e98e66378e4a60f5803100840616557f70d283421f957f30cfa1095facc063dca18d336ccda8238d215edc21a96a57b30e483ad5e9e5ea805504f3b3904d5e0c11204a83728e54467019846680da02d172e6461ad85c95ddcc8a97741e337081e28c98f5d5d0d12644fa15e2b78f5d5ccce823a9572f02283255cac7ca207503b40ea5655c7ceca1e685ce701a2555c6cec28cd571347a91ee43690ca1c5c71614986895c3c6025c2cbba108570703a847d5b9ca0245856e33f490815b7e0629e856d306b81be01556cf0d683b15b2c7a29f856c79758e9a97f86c95b0c8228ed56af86a91891eecc1630b87ba10a56a79218ac674f899a2d3a3455a8cf7e1628de15a5c56a338a111061c93e35a8bba0615693328886d59cc9522298839218c8e2218566f3488c9e8ae864a3888d169108b4e39c56672be86b6174566341ea0c2428a719597cce2174c5d212080e62c8564f18c9155585c8f20934427122999210953ab09c89c24ea455b585979a1569341585d93651f554f00c802204c520b13a938918ad616482954e18a860e781564b4cd955a0f49471585d6165929e7a1889e55592c61218b9e61585dde2779861677b554f4829e021879e15482c632189861a7c951fb3868e2a19e51c30df890204e513318c8c8e10a8a9294f9051447ce1617847ab01a87aa040503f00c802211f84c61105037956a55624250331f480c13f7c7de1b84f930a7838e0eb4f8308e8bf93d5c34608283ad3c2c12a2d58bde2118e26298a37a24282fe46781aa8c44ee32869bcd2f4cece27c8f892e1c69a17d42eb0b082e910de1fe29c432f0cb843677c86127994437189860e782432f79f9e1a1869f290b3dd3a22b9f71084c0360108245) (ReplayFast.packedGroup 6 0x32580824f988fe04e954e0dd9a665938a92415a09645f884266d894692d53e73278c9a6e28c4a4568a7a96f9b722e98b8a6de89a225493e65a482836839fc20a099b55a4d15a29ea5be6dc8c9a3278b8a2e989a26e29b7a254826e4f9db966e2915a2ea8a7a2e293522a49a665cb9b623d48eee4f9515b4569b7a5a4a06337e9b8d5a4d15a6de96923829b815a4d94a4569b7a0a38066128a15a4158fee29e8cd6818a07a100802a6c180ba040889a22996926dc60634569b7a3819b89456d94a456889a8188d226e0515b6528066128a15a4158fee183840e7fd9a0e45699b6144827604080ba6c1a18a3f09b81456d94a128806685690563fb9ff66839046853829a4569b8287ea4ba6e3a1ba37c9b063f09b89456c4a2019a15a4158fee7fd9a0e411a14e37d9b8e73a9b0602e915a16c8101862c60e10385128ec8df66e36063183840e818a18a14461fb251898659e9b71876c5866e361bb14fa77d862ca7a22688ae6dc89829b5615b80b841a3248c7e1829b968289b81842ccd681e606329ea0615f8ca9225797e15cbca7a2a1865e5cb60fb1979fe1440c8ae440582b3c8982982bca8229e8e7139dc66239d60a32a08a7a7a257c72a49a65183d4a21839b9e20694ea129848a1289b826c1994a1fd86aa2029b691d7c81a1d7460f18393d66e0460f1839b0612294a1183db6252884a265287f61aa869e6da9b5e200860e1bd94ea1b397c581eca8229f8c9a8ee606322688ae22c9b728df9b79811ca926e55ff702d82660405fe3025a7f139dcf3639d509314e90917f7ceee5415fc30218a7e2a181629cf4aef2ba8aed7b5d06e40581f139dccaa39d5ea32569c5d63bd8ee2908a3a4f658ef4f48a5263b5e9b3008afe27b8bbd7a2cc9e39c455334e8552394a0fa12f5e5b017827a040575b3a49759791d5c66d9db6650783e64c75e43228967977ccbce2cea44a8c85d6f862842973ac1620a689e6037a0a1599cb1e599513301e913160bc07260b53ab15293a9440c06a440597b2f5997959ec08259e41b729881b5468cc8e4685a7b1f49a7959ccc8659c4eb30458eb16cecbca81e573732597356ccc5826ce565b1889659367cd4636759471a69945617c29a6175a8f0a5a681461cc8e461599b023a761664c5763794ddb3768109662c08e9ee589f140989d060c1829af595f209995d2b6cbf62b6597b2cb9a8d63dcb4a85648c32cb88c1619cbde9d157431e398655cdc082210571b0d0a5968a1567b325a39e0fb531b8039e9a12a9d6d4c5c7ea7ac87f94c4c09e5e1899a948a399161c58697f530b322a02d355c52e054855d098c0722568262065464f19382d682d44131048d554c1c61a1889ea108dcbde08d52ff4bf848a1269e894bfded61299e414bed67a77c52f39368a8d136c02213652eb322a5e14b9cb5604983814b8d32a4fc83de532484f26b8a6e21389b1424c48a09a85c6424a0c284892db80b8c129d952d315ea4f94b1e75e51f93ee0f89491499cc428a444bb14c8d3a1bf84b948fc78a5c64f5f37497352d8c82638d8e3e38e923e745926d2b4c206156410b042924d274cbca248a5a25d08f5e4588ad23034317342a249056c3d6495410b4a0927a499815a0c5928e2898b3a2f38c0e45a914e00b8052012803e274810a9f5922d274d27a499815a0c5928e2898b3a2f38c0e459909a6ac86ce48f43172898b3a4b4916230391422f08b662d890f249b92c648992963028db68cc9b8647c887a44b925a27483162d381da0d083ba1f09e594b4d13e4b292964b3d03243c92254b1cc064b152cb3b2a3314b1d03266443172d38be2209802e0148aba0c59d214aace824aa52c30d0a49d4aacb3a3b2a2b14a9c7d28ad52a37f0a729284c7322f58b2e3b18e3a82b415b05681c2284997a4854a138189255070de46495415b4a0925605681c22f888262848b528508aba74882de38d92a29608ea94a8c02e014804a00f91aa46b913e42c9aea4a5923e834a0460424a13495927a0f89215070c1c24c18a66495815a4a098f69a792664aa8ece2848db236f925a2098d027f792c24a8a55e20d916a4b2914e9ae9b324b452a300b8052012803e4bc92c6450a6ba45a92ce4539b31284d30629998f69a7926620992a23409fde4b08a1216e92a5284e55e8d98a114b0d2fa4c252a316e92a14aad30629992662098c623158dd63eca0027f88db64ba41c349b925a495815a4a098f6499927a2f18a1e303916245b91924af81c244f9aea4998a1e2f9882620b8d024aa89b206e92354aacc620128d6e3658e0e13685ae36c92aa84292c1070cbe6209802e20b804a29b81c14afdcbe495415b4a08c6a31192563ed815a399a69e4af92e24c5999a4c252bf4a392664958fb60568a2663d802e014804a00f8bce30391664269cea3c1ce3a043415b499882620b92da4c492e64c68a2696c8ec61cc8bce459909a67c8f064bf8d6e4af8bde8a0815a26852db9a7998a2f7927a96092da2999ff5662e0626629215)) (q (ReplayFast.packedGroup 6 0x229ab606b9b820c684fe3809b890c6db820a0808a6ad81ae196994a2bf8aea89e9b7224488ae0c88e761129b960c69a650c8db7266d8ba62e29b8a26c89950c6d94a0229ab606b865a89e9b7222b8a7a2a497d90a0c08a6ad81ae09bc65a84c41af0229ab609b86660a0808a6ad81ae0269b626279b8a3bba7ba6e542830229ab609b831a2e28baa19a8f526e586426d78282699431b69981ae09b808a6ad8a7a5e19b72190866a6d791a26e542f71d0915d0a0db6206b808a6ad989e6e28eee5418a7a4689b728da81ba4d785be53441af09b9b620229ab629e82f60c681ae190866a6999b5e6e583226dc8282409432329e8a9256886f66e788166da431b652808a6ad826e66d82f60c6843214582761ff83226e09afa85a9b8e6c1843b86e853e125a1990c8c08a6ad826e1999a660bd86da12b83664fc431b0229ab652884ae1259b826c18ca633886ce8e884410bddb6209b808a6ad82f6007842e02394a253a994a12b84962009b826c19b6a1aa9a210bdca7a2a182f60c69b62699826e0229ab629e864219a9b5e6e583226dc902610e828396f88e60a09b8110eca7a0229ab66d89a6666d826e1909b5e19a9b960c89b728da894601b860a65282760688ffa40783660ba43232a491a2568873257042f766d826e182808a6ad8b062ba83620bd9a6601b86426d782ea4088ffe25c9a0e0e0806e0229ab60ff8a7e2a180ca015814285942f709b808a1999ab509bca860229ab629ea7b26d88a822a18a8e6d7826e6da86f66998612550426f2a08a862a39b5e6d8808a6ad826e0bd86aa6c1832202380a26529a66125861252a4323022843a6ad42f70229ab690b9b8a026a7f63809b8109bca822a18a8e6d79b620229ab629e860e2a08a862a39b5e0bd99b609b994a0229ab6026a7f66e084ae0c8426f6d8808a6ada42e09b9b8a6d8808a6ad8baa29e8b8a66281ae8529b963d49a666dc8eee185ca9261542f70229ab606282f6652808e10e42f72a08a862a39b5e6d882f66c1826e06294de52aa34a12b801e6889b810bddb622a08a862a39b5e0229ab629e82f6183c61685b9b950bdc4960bd83236e080f20229ab62bf8aea8529b7224488ae5d842f70229ab629e8ca60bda0a299b9b725d997c66e542f7022a14a6ad426f0229ab6184861669986766e541af0238a7a2a186660dd8321022c08a6999692456408b0229b82456860e1038bae29f8a862c1807a06b9b9609b9a0e0eb82f6129826a85690468538dfe6c184020349cb64d9839e37d9b6a6cc9b8d3f5d2224944dff331a76509bc26e06b9b96456860e1038a8229e8dfe1988e761448e723129fc137fc50a143898e955426f09b9b7206b9b960229b824568ba62bf8b8a2ba9b7a24188a237f808666d89a625595d537fc40e183915a37f80ca04c426f01e808a6e084a6856826e6c18df68764dff0a582f71428e7614441af01e808a6e08c7e456860e1038a7a18c842a415a0d682581ae09582f60a5829e66d85126dea07a0689b722518843024a7b50bdc1ae01e808a6e08c7e18c842a415a096835915a68382f66dc91862289b7a0a8943e66d42f7456860e2eb8ba629f8a86024826e6c184020349cb68ba41af01e808a6e08c7e18c842a0bd9b7237f81ae6c1826f0229b8233184924568092411a14e183840e29ea766683826e21b88e60a0ce0a6de426f3128cae7f0851106bd15a024840203481322399b7a06b826e0a041af29f8a86456809210080d20158142183808a6e08c7e10a90568358a7a06599b67f081ae8558c3a2104dff45680920229b8229e89468c3a7b62399b8a37f9b79210d15a0348bae2c184821aa812e1b583be1b4936e5e693ad0bdc07a0229b8231f863210a90568259052408915a2a482f5109c63e142408b4568a7a96f9b720208c96109808a69988424c89b962a4863210a90568258fd60bdd186226813a0d882f54c8c662828408b109915a2eb8b060dd808a04ba5ca0349b060eb848a4c848436d884264568a7a96f9b723258082189842a41490222109b7a23f813a0d882ea0bd9b5e2a49b96192a0a1210c60e103850e6bea061109c60e1038842142840e183915a5a49a6629ea5be6dc8c96020954e6de88fe0a793e673f9a0e39d8ce23359b966c19b8e18c8425553d15a210969269999b629ea5be6dc8ba62e28a0e25589a655395f6198a0455a4ca7a2a183760228319210d15a1838a7a2a1808606e82a26de96921419b62203884269983760c64843210915a29ea5be6dc8c960208a82189842a75b90563b9a09681e8e666e5607b2a48fca4618a3258756934568a7a96f9b723258082183840e6e2850e254972e699954e182866210a9b96415a0963f2554f4568a7a96f9b72828a74e6e548434568a7a96f9b72183840e2eb8ba629f8a862c18b8a3128c9a3279b8a6e588424f99b7a2688952553808672d9fc214381120c683ae69992c61d1a74d553c60e10385114f9c2a214448433279b963269b8a4568a7a96f9b72) (ReplayFast.packedGroup 6 0x6e99c1a69c9c026fa9a1e3079b1530ccd5e1018a8229f8cee15b8c7210c92b5307c2c21a0849a37f909e4474c1b2a08a7e3358ca631c4bef6a28e026a444b769d943e689444b6a4895e69f44272a08a7e8f1431b112863e112831a1828a822a186426b091b66b2840b1a686050c6c44a12d814a1828072109831a1928bee6a78c925ea431b01c840a052860a192831a8428bee9f18ffa830915610a8c9272e4bef16f94a10c6c64a01c814a182831a26de72210a8c927284427103844a12c818a10945e701c806e69744fb2559ea1112c4b611284b20629a6e13e85e66f089b6306850a0ff8bed306d2322fbe10a3829bc526ddbc20628ba62e29bca14589ae46c45e7112860a69b84b613e9ba646d9bb201b814a062827e9f18ffa3fca0da1799bca3559a166f8865727996a1179e0ce8309a6e12c860a179865629889462609bba3f29bda32aa0aa6f18c7a10a866a6ae465712c86566f1a10a0ff850a9934657848a0c218286569c89ab9195cd462a08a7e0ff8cb231c8cee6c385261268dfe529858a68545e73518a8229f932e47f850a10ca10a31c932a6f18cee1269b0d13ec06e052831a13e44b7112814a12d9bd21799a6d12dc64205284b66979aee179c06e17944b706284b212d860a11289b618f850a29e864a19594a212284a61289b4e6cd994296f94fa2a49b2526dc14a6f49b0e6ae808a122975512dc65612d844a052860a01b89b6190864a18f9c126b09c1a0228c925a149b70529bd26e9808a41ea0c213ec60a19686626ae84fa6f64657112814a1829a6e6a6808a190864a41e9a5e6a7a0c219544fb324842912dc44a13e8ce212d9a9a37d9a89169c64269744b7052860a01b91b6169808a12d90826eca0d625c9a16178c6aa15f9bf5169ca822a185e113ec44a16984f9178dbd294a9c45169c60a46d806e05284b66f49bb20229082835a7c625c8276685995215f9a9513ec44a69b84b72a08a861a78605112c44a1bf84b6052860a1789a6213e852214c852e6a6a5fe67f44b7052860a52c84b616985a29f189973eb873d12dc14a12d91e642085b66d045e3182844a1bf814a14984fb12d907e43a880e1cf444b052860a112870a13e80721789a7269d86622049a9e324842a411a14e836808a6a69b32698848a149a17a97499fe308858a117867e1fa8f7e6a945e313e807205283f618282c2265808a41e908283090a2106842a129848a3068c1e32485e23f4867e02c8bee19889b52fbdb166889c0126ddca26889b4d265c4fa26d8072052860a2fb807205284a61229b366c593222659b4d26dc4fa01c844a1c2814a18289b66fa86622659c4d26dc4fa6cc89b52fbc31a97d49b701c814a1829c121989cca265cc9210a831b0c69055121ccee16084851eeca8229fa3bd183ccca11744fb05284fa18387ba34e808a41e9082835814a12c83f6062860a29e865a19a9a72706806e0b089966fca36a8328946145819626082866fe499738590a22088c8e3f4917a33089b51eec44a1c2865a6fa9b32704460f13e844a1c29ac26979aca1aa881218387ea5ce9ade37d8bee6bb460f6b2806e052858215f9aee680808a5fe908113ec44a05284fa6ab9ac2697866201b82c26bd87ba18385e66bb460f0b0806e1c29aca052860e01b852605283f6157a5d26b98d2a30c8c2226590623ef9ade3268cd6408858a68080be9d98fba12590fe346993a22688f24619ad1408e1366bf4fbf1268dfe680858a4c58bef3df9afd265c06e0528ff685947bb149814a182867e447a0ee41a907e157808a9749ae66bb8c226be845e1d0c49a6b744fb112870a052860a196866a69c9b166fa9c1a0b085261d084fa19f911e83b906a41f855e022a5d27029c123089afa117849a70047432059c2513ec65a6c5806e05284fa179c60e02244fb70485266fa8bae2c19c263df93161fb858a0eb444b052844a13e85e6196866a69c9b167068526596a17612d45e76ab9ac2697852619884b66bd907a428965913ec14a182840e01c85e60b084f9112c44a052860a13e806e0b085e61d09ac241e8662428965a6bd474312d9bde1489a0297f808a6bb45e71ee966213044fb052860a69c9a5e19880726a78c9210a904683684fa0229a99112c44a1969a71112c14a01b844a0b0806e052860a1798c2e130860f0c6908117fc06e85944fb836a18213084b66f78c2e14985de179867e0b099fe43e9a61112d0aa0c6e0d685942832a08a7a3278f2639941af0628b8a20c8ba626c8a7a66197e264c408b14c8bed016c08a6ad81ae0168282196a7f90a0c08a6ad805a02381ae2e98a8229e8a862e29b820c69b720a099b66629b965cb865a699a61a2a49b8a26c895e5e8984612686226c19b5e1a785fd0c6c08a6ad81ae32f831a13e8fbd0c6ca7a0229ab6409805a239a36a06b8ba62e289ae13f865a89e405b0229ab606b865a652831a32993229fd9b9684ca106852a66e01699b613f9b7269982766e2895e3f2832343d9006068431b))) (q (q (ReplayFast.packedGroup 6 0xc6805a2ea8b022c1856a1598f9a0ef874212080d23eb8b9a3ee4dff37f9ac12e6ca822a18b9a95f4fbb538950a1ec94693ebdaca12899611d0cb060c6805a15a8bae15983be06ba2020628b9a1b486ce1d04dff12899592e6c4062a08a7e1329f4214747434fd8ba253a41af169831a01684060628ba629e8b8a1d08c1e2e681ae6a58fae131903e8328cba26c865a7029c1a5f89bf106bcb9a0c6805a1d08c1e19a8dfe6569996138a0ca06b996937fcb9a19a831a016874230785a612b865a01b818a7029c1a70086425a58c2a6e99a1e6fc83fa0b0814602d88222a48fba43f917d2e6c31a016874216982622e6866a1ca8c1e1018baa2a08a7e2e28f5237f8c7240f8fae663998666587ba3bb84ca844953615299293ebca7e2a1808e9944dff2e28baa1ca8f520628ba629e8cbe10c89b253e950653ca69a2a48eee7174c333bb9ca12e6cc1e12b866a01b818a2e69ca2190969630a9bda6949c6a0fe82c205180b625c882282c4b9b2e28baa1ca8f520628c1a5a58c2a29e864230c9bca6ee8eee2e64c3309d80f201b818a29e83fa0b08c322a482a64d44c337179a2e3bb814602d89724a2a0b130acba629e8b8a8da902623889ad306cc1a7264c1f1018a8229f8d5232c8c711d0c5a6098831a0168a7a338874212b9c9a19a9ca230684ea83294fa2a49c59306cdf2724474333885a6098831a0168742663997e19a99961ee84ea37b99851eeca7a83294fa2a499691d0cce230e82620c6805a023844213a9fee33886830989899169c2620c6805a1829a9a1a085a630e8ce26a284ae64c808e11084ea37b9a91169c60a0c6805a1a0840e0989a9a1018baa2a08a7e2e2874264c84ae1699a8a19a865a69b96963299a9e69c99fe31c854a3549a923d48eee54184ca5ce98061bd9a751d0c4060628bae2ea8ba629f8a862c08b062e2808e6a580d2015856a15984c640f8f9a0ef9a768328cb211289b25f4967e1e997e51a0c4062a08a7e29e85e669784a61289a8a64c9696338a5be67f9a7e051825e325842a415a0d6065844a12dcd5289042630c6805a12d8262697868212284a2698993233b873f15b9a951a0c4b61798262697868267f860a1cf46830c692d201642630c6805a4b48261109c48a1d0426312d831a01682621ca84261a087ba6809a061288cee15b9a9664a47bb12d85e60c6805a062860a051825e25c8ffa83087ba1478c1a6ab982e6cf47bb101a10a30787ba33b9aae1299b35307c60a19e89b66ab869e5f0468310984b6179831a016860a1a089723fea0c297d8bee6ab46832fb9a05109c72a12d85e60c6805a3578406062860a2ea8b8a1a0848a10690568358972307a10a109851e3d49a427f79a51307c4b6179831a01684063578682122860a10690568358972062872a2a08a7a68e8c7e4f5851e3078ee653194ce38ea34e6944c1f182880e75b46830629a0225c8ffa84886826b789971268dfd1a0c72a2ea8b8a84284261478f526b99fde6bd426312d85e60c6805a29e899609883f21a09a026b0863e6ae814609780be13c82c26b98c1e125849a64e9ade96f9ad2208895e83a4c1f0518c1e3fc943d307c0be0fca14e3ee8c2a9d94683182848a1069046415a1828358972687874618f86626859a520b0911e19f868268985761fa8f7e695426326584b6179831a016818a30784f2357863e1988bee6ab9b4e6c39a066cf8146097964e4119056412900a860a0d63fb908e596819609889462579b2e6c98c3200880921379942148857612880b68679b1e1dc81e930cca7a62288666cd889a23984a67fd99412fbccee15b8bee3794c1f1019b161478cee15b87ba19e869e11e499712d85e60c6805a2658c1e3069b15307c60a18f86623069b4e6c39aae0b09b56324881a10a94ea411a182447965a1da92b615d9b1d306ccee15ba3d22fbc03211f499712d831a01684060628ba629e8b8a528848a125849a6b09ade64e8662842a5be6bd9ae626c97e26b4473f6a8841912dc31a0168d5e1018c1a190865a12d85766cc873e6e99a727009b160fe82c201b849a33192d2687814614e80be9d990624a791511cfc4b62e2865a19a831a01684063578c1a2ea873e2659a8a6a7849a2fb993e13a9a923d4a6052fbc4063578c1a6a2857667f8bee097853a13a939a382a58a6a99a862968f7e378499715d865a19a84063578c1a29e92d22658c1e53694fa14e8a928329a2d307cbaa2e284ea3d48c1e1269c9268e8eee14e9535307d4a6534853a3bb9a41265da52728853a12694a51cfc4b66cc831a0168576196866a69892d201b860a2ea8b8a30c92b63799b4e68184ea050825e3d49b3e3bb953653485a243b44b7196866a190831a01684063578c1a1828b022c192d230c86ca30784b66c79a626c39a06200806e1bd899625c44b712d873e2fb9a6e13a86f61a097cd12dda2670e84b6126a6ce37f473f1cf9a161bd868255a473f14d880201b89723ffa0d643a90961cfa19e1bd849a6f14c1f) (ReplayFast.packedGroup 6 0x1b5963a2ff95ae17e958a0ce87961739bbe3a1a47e6eb96264338b52179836e75391491edcca23279d211dcd866612919606ea305151cece55844fb00981310c6cece0c695620c684fa54387722008bba1f8a2b513ecece1ff875a0c682821ed87ba13e85222008ede2ee955a21883421518f767e883ae97c85327bf4547200831a5568546218c3d651c48031eda1851eec76e1de98251edcbba10887730c6840b9cd94710c6c7fe0c68bba10886e10c6c75e202831a1ce8ece1ff875a1dc8f761ed83d6525896251d87da102946d1dcc80a0c68ece1ff875a3b687721ede73652447731ce83d65258e3e6ac9f66476a1d245394669b69e691d7d47a0f595a510cc4327b0474387883811a0ccea225465b539876e53646071089479179cb52875456343e9ecd151cbba8ad44fb3e18f727da431b3b382f61ff875a3b695ae0c685fa562876a1739f163dd9f290c6cece0c682f63b395ae54d876e1ff875a3b7840a3dc8f767d884fa97c854a77044fb54d876e14c9eed12dc3e64d7440b3b79f6a1aa8f867b39fa260f85621378176774431b3b394d21f6831a3b38bba102935e0f396ce526443312a9e3d102d5ae0bd87fe1d68426526877210244270d682160ef440b7ae848a126849679a9f5a9fe9d290c6c7da3b387fe2ee86b60c6949a102820658e440b3b38bba1f686b60c6949a0f3935d0c6d4d20ef821616d935d0bdc72e56b42831cc9541098ca865c941970c6840a10c860a06582f6179842610690568358262112827e0a0989a37c84fa06842831128a7a6a49fee8598282068801672e894644c84b6717444b1128df23819c81112dcb237e9c790c6c31a016843210284f23ca875d102c4320bd865a151840a2a08a7a19e8caa112454718182621519c4637d9c39151c65a098831a01686821488542151970269246830c6805a06582f610c865a0988b022ea8f9a1d086821ed867e30e8a822a1a57e2a08a7a11247b730e8a8229e87b6112a2011edcbae2c197225de83be5db46830bd865a1d0831a0168d521018a8229f8c7232aa2021a0474318182622bf8b0233e87426d18df66cd4743181860a06582f617984261069046853826214d8742169845e3319c991d0c67e1a0c31a016818a06582f65288b9a52946070988b022ea82f619684321a08f2219e840a3e68a822a186061b38fb1102ca822a184091a0cc9a2ea8a822a18b021a0867a3e8840a3e646832a08a7a399465b06582f60628659183c276068443306582f60628432183865b14794a1183c43218281960bd85e6109831a016841a412908e415a0d67098972695880e5c08522869443309881960c6805a52884f210c45a714f860d13eca7a251895e71984b7328886110cdcce37c9cc1109c2f60989aee3eb82f610982621d044270bd82626bb81960c6805a2ea8a8229e8a8632684b63389aae14f842652994b26bf8432535a6ba181867a112cf2239944336bb8ba62bf8db65308a0a08e857251987a66b2442713c94a10bdc1965338b8a19681960c6805a2ea94a213a84320bd842619a8f51109ca7a5318a8239994d238e9cb90bdc2f61a043f36a49cba2a49c5d0bdc18a1698c2a06582620bd844a1ed9c5e29e94c62a4866a72e42f70628b8a1698ba630a89b252f8197098831a0168a7a2bf8b0206582f612583f21098c1e13a8cfa4e2999e64c982a1ee9995109c2f6109848a125993a0989aee9998dfa6b543f30bd848a09887420fc82f61268496098866a3068b8a2ea872a3d4818a2e98c2a26c84fa661880266544fb0628b8a2e98c2a26c8baa1ca8f5229e89b66a49cba7178a9257d84fa9999c7926dc80237c9cc9200ceee58087b72578df271943f30bd849a0fc8262062865a69c9c0a7049c02190866a34b8cca30a9ba67069bf23858c822a4882230da09645f42f706582f66cf826237c9b451bde0d609f81a10bdc2f6169c31a01684db35484ea32c84da11042f70658a7a6ab84a61289b36650a5be6c982f6255a6666cb42f71829aae698806e325842a415a09620e81af2268d21065c2620c6805a1828a7a169806e06b82f61bd969633884b620084a226d87f696f867e1ed915637c90566929c668358146097895e06547b71829c5e18f86623259bca1ed9cb926dc60a64a9986051825e60b480333884b61d0daee37c9ae512dc4062a08a7e12d46f706b82f616982620c6805a3ef806e18284a618f86626f189b672882c24119056860a0d6447897219f972268e42f706b85a6098831a016860a1d08c3a33886f637f806e2ea8b020bd9a6a1598f9a2008fbf6bb8faf37d9add200cb065c88bae69a85660ef8a822a184a668e9c3a25c8fba3fe9652830809210a8c9671646f76b084a670042f719f86f61a786aa6ae82f66b246f719f84a61a786aa6f19c3a0bdc6f620082f537fcdfe12984a265f4dff64e84ae6b7474306b82621d09a9611e8dfe3ef86aa3eb4fbf2008fca3ef9aed3f2c4a26638fbf1b38546546474306b8bae0628262)) (q (ReplayFast.packedGroup 6 0x49b90321f496262f396223a183de4d4a56258092ba2918a26577960a61aa219580d26a49b8d0258095dd5a4d692570967e5cb96a25a496865c8970253e572f4d496920f995c15a8d72e5a4c6d646d968687c962649a926e0d696929588422927a5aa5ed986a54a81da58298f25778dbe21ea3e696c56934d483de5a8568758a969258a8eca5a195c21dd96222cea45653156875a196a31b594195a1df2e5a894625a1835a58a8eca49a926e1f0a49e96a97b68a183b254a81da582986a1e88a2662d95dd5a8cb3e58a957e58896a28955687523975646d86d65a1575758a969355f962289591ee4538b3a5a4572f57097270f8941959ad57e588896259a57033658ece8ce87de0d08e9a9e28be606e939e743a2821088de68a18bb65c057231088bba3ed86015c0c9b261a97015c2e4da8dd83b95c0d02614456df2f9874e365a3155a8d1ee45396939f594c55a1c3d6570567f0f5948d59ac6da555566306fa235593ca6204aa6f9280ca2628041ab06aa24d580c1b68a1554f261851d518c3e2570545f2d9a331516c23a949a1b53efc12a3ef4b47288a1e603e43171f0a28503ecb4603e831550fe60a5cd53e70a095454ebc50a528539b026a7f50bdc73a0bd42830a095614e4c2b602182b14e1ce864ae536f2d483765b753230df97814adcaf22bd8cf94a7defa1529db527ec82a20b89fa042528b0f29465488cbe23b48e563d251e729e9885468cc6e3a491a201551b7506948e0f2961d46cc5f21b251a317c8e3145fcc523a798e145ed49e0f29429457e37624651332d49131456c17e0eb51572ce8c0d44ccbe289e97ee7f4511f0b58395441cd4685850ff29492b910fc02210f50fb0a3826675e50f73298d1543bd8d616183b943aceda3868f99433c7026a550c7326a69542dc04282e50ab2ee8b9693150a32c998b1427cc52868506b4e18d764e44a9f2f98a9d414ca5228e938540fdab229499dd40eca6236589a93f2d46653294ce0e68ee60f583ca3f2a61252d502353283d652d4fcb3f28fd352a94b252b89625344fcb5da97725eea46e59a4fbf2d5a2a13ebc2127b24f6f28ea2c13c0c78290c4edf3218e164418d793aad55e1cb95a939ac3e64cb4d8b36289b1394cbe28bf424715e80ca279829e0914e17321807620e424705d82451d8c0fe1d88e51372cc7e12aa02d34bca3a5074c8356e95fa0f89411154c14a123855130dcbe626b4c1f1ab8b21306c3e25464b9b0428dde9428dd52d6e55674e4b33517945a2c98b325184ac715a82a51f1ceda3b79cee94542e72cc82e51eec8de2d6477378194e1151c402101859110cca3a40e9b510dac432742431b151836a0c68772550940656987c61ee95691f1c7720c6836a1b594051eed5aa38f8bce3a18ea6903959629494e6013933d1dccbba0c687c64a987ba1dc85463af87362e68bce2b185ce25894960e287960f4871e4d690de45ca126579804e5404ac72b18b9b58ba6fe5244ac756194ae29fce3e26de6c66ac48630f493391f1c7ba15187720da941e500896250847bb0da87ba5078772151942238f9ab2476914e9b093f11eec6d60c6477355685465578b3a2f3836a4ff831a52a87ba54387c6552a12645a914e9f587711f1cd0655685462f38bba0c6836a4ff92a61b5953e3a192ba5928a2628195511eed55e52a8d065568b3a2ee831a0da93fe4a994721b5a79a54f479f86ba6391dcc6d654f431b0c68bba151959255195ca571896255b842218ecad251f46079b094b517ac3ca51d45e70f7933d0dac36a17995590dac60617985463b68ece58b95a61cd836a39a8cb632a94ca3418e3e5248bb22e48eaa46b909a61094fe57e89b206e83c30f093550dac77218e85e6151962e524879e0b795a61cd94ca38fa6c29dd91be57e85ea465836a03e95e11e7c546569962e93595821f18e9a1cd8e3e3b68ece2e4a1d62b18af22d395e23408eaa46b909a61095fa65787ba1e7952e11b8dca3488cf91eedfda2069f651dcc5e615195a658b87362d28ebe0b9961d18ec5e60c695c5179c362151831a2ee85e65729592551896255b84224b145e7179a4ee181d70a0d886e9179c5e62cf836218183de0f286ea1518e3e2f38ede3b38bba2ec842251e93266ac91de47691724538c0e3aa8a0e340a55e520877252146071818bba10883624ab460715195aa1cd85e62f38eda3b38bba3af8b9256183ca52587d21818e360ec8afa87582de18e90b64768f01181c3622ee8b920eca4da2bea52d179c3621ba8bba17983ca1089471179c5462ee85e60f28605179cb3e2ee8ebe1cd82e60f2842252345473b3854650987ba17948030f294991eed6323b38bba0f2842252647270f7935d179c6ea151cece56b831a57385462ee8ebe4a9949a17987661f187ce562953658e85ce0e2a4d291f90c6436852e1c945e70c68ece57385e62ee92a652685463af86d658e95ae5629b4a1ca881d179cece2ee831a57392a652685463b68baa2e48c063db963a58c8b3a) (ReplayFast.packedGroup 6 0x762805e09d9e7e1288c9695e81a1680df82017827625781a23fe8ff2833900a6138df27e49fa229989ba2799dd202d814607c99eb148853a1509ece5ce9f69663c00e79653d328e93d1064c8a22558c7a06453d329193d1647ccae8d1590b22c88a67e4991e7dc581f25689567e799067dc48374d188364d458170629f9e147895e5ca580f256895e7e088e67dc427b25682795e4dfa20919dd1096c146096818d09ec27a4d2572b8389f71334d05e4d440c733480c611853c3279a3854e3d74e5e485aa60351cf605938e4f04eb39f395d1371cdc66dd95b21e09569371d592574879a55b477b371877a545876a5444dc7564951a1e4956d1efcdc61ef876e1e295b11efd5161dd95391dec76e1de9569121c4869b99519121c5b216b93410d5c7be36d8dba54943330cc95fa47383565caa732571435754b835616b95c50d5d27649e83567e08a3628695e23ac960d0d5c35694784850d5d52e569821a5ed9a7a56096361e4a2563b29f6a47a835643683861588721473d356473981717095c5473c3325ca935616c952d36fca364f844873789fa21218dba60544876428dbe60743577ac8dba7e889e677483ae0d5848614e9ecd40ac2065724b5b0a182720a38b591fed4ce62a94d10ccc7fa0cc92c51efd53a36f96190ccd1ce1fe962e569949258d87a67da8eca50783320e2a22647a91f6436902a1c883a267a87be66359eb5249636569a22647b914e2d295829f594c9158c52614b85321584e4f35486be39384dd473d1ce84b99df54b85aa53258a79e798a5371d51a56487a257447fb66d9492371962e58d95a61e99f6a3b287fa1ef86da5609b4a55647fb1b587f9371d1ce524962e87c958284b952e56986da556a80e14b8dc5473d49266d91ce58c95a658b86d6560a4d61b6955966de752524596b5728e3a57051cf52492c665a963257e95a6507838a3b19b520cc91ce40b90d620787661f383a21c8998f14b952d4dcc7764dc597f2f6a2092d6ddd22d69d8965bd3fa36e942965ad2c6207963257e95a658d94926d491ce44fa3c2872952e1ef9581358c6be358596758c8d7657e59638398089657ca927ea59531259e4d605cdb66054ad30e68ad1615d8568d24e2729e8e25652d0d273159431f5834265ba0fe5c2593b396a6ad606c35a1f78e9a60645637e8856277459373c98f227c88df27c7592b343a25d376c10a0868dd95a0e5969db4047011968163ce39a147463f18fa2d91edc7b634547171c591a9280cdb628058e30c48bde9ef56b39cb82b5274ca1627456ab0279eb54a8cbd64a84467123846527ed6aa5ac42f727e9ac50a0c2f60a04d8b2f98d8940ec1ba40e58ab2cb98a9599cb065994dcb0198dc9385c95e38544271f5842559cc06a59c58b731fa779570cb3257042372d4823562cc09e64d58531d998515c4c7925c44bd33018bd1624c37a6af57f32c497f1621c40267a454f054854d619c66288749174678915389c16e9c3467338986724655857952850922ecd022d088b92b6ca1a2b6584b1f887c5611c2165f19891344c7b6344570b0d287d65c258438b6874160fcb520c3a21e1d0864a8b6582f33891815e2cc023a7978960acc72396885a6455827946a54a14447430d0939e1d0580717286c95fecece2f88e529ab9d3d1f1c7c687157db5f68bf95fbcd6a8d88b8e8479d3d08dc30a08d57e729e9d695f8dd565cb57db0bf830a8dd57d32158ac15f3c9fe04257c7100840616357c3042a5115eecb962ee99655eac3860eb484b36489aa26b884a8cb57072c887025c156cf1f596cd5e8d01607a579b0d0939e0eb838e87882a51c5d0c24358715364cd9298757831f88f5e936810a4574f5f1f88f5e08e8b1e0ee577b3ca8fb55d5caf62be97555dcce9a1f78bf53e5ccd6951a1292fdcf962fd8f995dbe196360a1b15dac7e2166515b37992d2456496f25b898a2ef5767143939a145576300d833e8e557576f58f8d5c0cc525c0564716b85ba591572f374810a73b538f17085ba4e357232eb83ad5c0cc5e37756a3365a22944ac21a44a5693086a0bd03eca2203e56232eb85c957dc7de0ee526f08280ed2fdcece3ed435f0d68426085835e61a91d52fcc23a81b4b6f2fd8e863408a2284e887a46aa1aa4498b6d2ccd61e49b95f628e8bca5888b3a303916a4538b322fc5687954850d59ae6f60ad4b331b58b3158acb428975557341938554ae1b629a545b0c6a5a52ccd5a258795562cc926e57d9626588a55e458913e5a4966a58a948e3b28e82895a31e8f0a332816957e1d9952a5828db25a1835a516569340c91b5555cb3249b95f658795a25a495561cd84315a4d61e1b3957e5888e8649b95f62f68a3a4ae8d06531568749b95f65ed98ba582952a1e8a4613acc21a3ac995621c9392015566b58aa226588526f251926b58795f6568968649a926e57083e64d496030f5948e743946316b952949bd68649b96265b794f949bd26a5a4966949ad41a46d94625a4957e5a1926a)))) (q (q (q (ReplayFast.packedGroup 6 0x17814232c83fe13a89266929efe3fc9f72052a0da209a36a0229fa2335a5c6488a051253e0e27dc895622995d50b3dd3a0c89d8a09d805e04081420b3889a2539f929629efe052818e6958ff9253c89a2839d8a0508d6e0cc8cfe238a58a7dc9efe052818e3fe8ff2833a0da385808a305883e450916e4648e0d0b3dd3a0c89d8a09d805e050810232ca0e21ea9f920b39a563fe89268d6894d249c4ea063814a7bf47ab76281429629efe052818e3fca0da0229d1e7e84323040825b6278141040dd3a7099c2e79f84a20c88256096889a1ea9f820409d8a50c998e7dc905662da5de97d9f92324860a23a88ca7e9a1c20cba2ba2c886a69f7410374e832209687aa7e08102106ce0a7e441031ea81420cc9f822269e7e12880667099c2e5a684f67bf89267dc8102978841a3249fa6870966e0cb41030959046415a0da3fb9ff60409dd200380ba0229ece1619fa1249c4a228e96791eac89a0959e7e128806605087aa76294327dc88e27e498b669590563fe8d3d1eade7e12880660a69dd27fd8fe641287aa3729f911eade7e12898b20fb9f71096dd3a0969f8279f83321ea8a3a57547ab128833228c94bd096c3220959d3a79f84a201981421ea9d8a0969f9262d90568358fee063800e03f81020b3836632ba0f2786425b05083221ea9d8a74e9e7e12880667099c2e3268a66096a5de0fb841a3249f727e9a6d683c8aa20cb8c9a8aea695096c2560cc90568358fee096818e774800e086928a03f47ab0959d3a647829a77489261ea9f91249c0b66479f7279f84a23258a6613d89ba0fb9efe411815214b8e5d0c8dd3a79f84a20c89d8a09d93290c8dd3a05083320c8889a2499f822d68a3a4d2492779f89267e4937e372432374e8a727e08b5a642934509ec3e64ca41437e79a9a09e82560509d8a7e7896674e8a169769f722578dee0c88df27e894be6839f9234395fd285c27a2599d3a0a79dd20509d8a7e79e7e147807253c89722578ffa7dca0c296398b67e44967283827a09581427629f9e2858d4222683222594d430509d8a7e79a025ca4a17762805e0959f9e79f851e1289776415a0d6096818e774814a7bf993e256cdf27e8427b0509d8a7e7827a7e08b5a256934909ec27a74e81427629f9e285851e9769f7237b8a71285c27a74e81427629f9e53c980e29c427b0509d8a7e7827609e934a4cb9f822579816259df722389ab5050df9e05089660a89a99259c1427e783324149aae6a641437e7833274e8966074809a7bf81426a6825634d829a77480b6355815214b908240581ea0e783d67daa60212b849637c9f927b39fa21609739050c33207181420589dd209980b6355852e4d2908240581f226e8a1629a9f81259dd3a7e7833279f806612892ea415904a3fb908e2599aa26ad82560a69dd202d80fe0f899ea171496774e9f9e79f84a24ba90563fba09601981ce143816a071809e7dc96727e08df27e8a4ba29c9dd22269ff5072de7e0218d6e0628a0e0a89ce27e484a6350a3fe0729efe05081626af9dd27e8852e8d68a72369a40a2268965350c2a27389f921298a0e35b818a13d9efe6af9fa292e8a72774889a239852e05489677dca436985967a4118bc6450a0da45984be4438d422595abf7388df67e4569b3269f828d68da337e9fa11eade7e74e80b61289f720b387a9325de7e32698b2368a35a7dc8d527e88c967bf969a6c4537f12880664158fee7fd8df6774a4ba7e8492779f98b27dc8c9629c889a28384a20198d6e062a5e2985967a41190562f19142853a0da3fb91667fd910e774896692e89267e8808a86e9efe7b3856a4df5abb1ae8b216abc0867099c2e0a89aae7e4849a7b380d2646d91204c88d623e99196abc2a273850536ab90527e05aaf7e79aae23f9ab73809f916abc2a229c56ef02182a25bb53d329493d16a8df9e6a6ce067e05a6777485867b3598f017a0d63fb998e0634ebb017825a3ae9ff534fcfee063800e040470f7bf870e699494f37d9fa11c3cc7a052983a2538bca01d9c2270a897214b8ffa3fca122833a0da265883e12f808a6f79ece4508d3e7e88cee6a591621608b821c39f6969edd8a7e09a77255828601d9a5e0688c1631e8ff27e4a0da4828e167bf4def226980e3218322697983a0979f820529dd237b9efd69bd8b6415a0d625c9a6737d9dd27e8829e92e5a5f01d8286255a3aa068583b01d983a20e4def23f82467e48dee7e85a5712b8fea37d81027fd9fa202e9dd28ec9ecd692c89a74e82760c89f9e01d88327e0890e25581a23fe8ff2833a0da20e8c16385a58a7bf4e17052a5d212f9ece148852e338a112774432301d895e0c88e1550cdd8a09d807679f84a20fb87aa415800e50c5a3b051899602f9ed568bc29e04c5a1f7bf814a0225a176859e7d064c14a01d828668781923fc9f928369a0e0229fa1689dd8a01d9e7e685905683589727749a1e9709f81687c28660781a1685c3ee62d848a7e49ece326a10d683ccd68a25a07) (ReplayFast.packedGroup 6 0x46144d722b9ff511fc08e63a445b3f294d1068c09a02a89b1066c19a00181a1110c7da922442b06599bd106c2767614417329a1690ccdc1a6fc8a9269c42cf4a7853214b9dcd07ec0d202182a264641f707d9cfa12b9e7107dc4a61289d31067de16128848a74241930a49f79040c53e98940ff1599739031c89a21a40730679f82106807207e819e7e080c603f938a1409d1e762889a23c9a767dc407379f80727e484a60679f820318102251819101cde7e04080fe03181fa07d9ece122819e7e089460b39efe0cc9d8a01c82860688ffa3fca0c2836a02e305a5d10ccc1f67b3848a251899a7dc967a2269d1d07dccd63268d461009d1e6a5858681b81f50b3c1fa0679f8203180fe04089460bb9d8a01c82860688ffa830a1224b49dd20b39ece12292d90b3ccd61cf41930649d8a2669e427dc41fb0b3819f03181fa32c80fe040898e76289827dc807625184167e88d4607b9f9231e83327bf814a067983a3fe889a848842a7b38996774829e8f5442b02383fe0348cee6a581321608a5a2e6433303f81fa0318cb20238331105c0c607e8cb203f808e040898e76289827dc8076251825a7bf833313a8441096c14a658819d07ec0c6040898e79f9d8a2609f7201d89460969f9207e98b5096c0c6040898e76289827dc807603f894623f9a1607ec6f641540c77e780c66ad41cb0329a2d031c0fe0319f9e0729a9a07bc8fe68341cb2569f9d064c28601ca08662d41572268131031df9e6a69f9e79f80c676281927b381566ad419301c80fe122930a4119056836a0d67cc8191055c0fe23f9e7e01c8c8a0348ce21fd847e14886aa1a79f6a7ca81560cb842a4119056836a0d6105819325c8df25e49efd055c37681540c77e780fe04089462619f726ad9e7e0209f9e33f81427b3848a4c2967a50f90462caa14e37c9fa2031850e52840c728380f27089c2a05a8246774853a02fa766031845a33388be44491461a199927da414303496ed03fc1560509d3a040894603f9f820a381ca762805e0688ffa3fca1223faa0da07b81927e484ae22c9e5a3ae80ba699419304081420559d3a03f81ca762805e2519f820a381a23fea1223fca0da07b81927bf8e1630881fa7b380ba125852611841fb3358d4632c83fe1619d1e81b8dde07dc5822e6419305581020509d3a03f81ca762805e2519f820a381a23fea1223fca0da07b900a13a993e77482ae06480b60519ece125853a4e98eba28781f107bdd8a74e9fa286e9ece6879fa274e9f820a384ea1359dd20ab8e1e27093a1072dd3a03f9f82040899a1409f72229987224394ed03fc10225189822639f72762806a09d81a23fe8ff2835a1228338fea83690966139f923f09ece02e849686e9fa203f9efe3858526308846103fd00a09d805e33593c277480b605181927b3849614e80fe17183c607a41933358ca6824a06e34641577e79ab60508df27e8814f329a129050dd3a04089467099c2e79f806612881420539d8a68182767dc81a2209898232b8ffa3fc9f82830a12283698b6978a5f67e48c123058c927e9815637e9fa23518d9e3358f160649efe052a5d212f9ece148856210091065d686c28239cfd064dc2664fa392774a7667b3415718289827e08826053a6363658dfa7e88cd63648e22439832d053de7e1288946263899a7e09f722299679050dd3a79f84a201981022519f9e4c2905683581421839d89050df9e6a681022519f9e79f8c8a74e8066128930a37c9fa2412908e415a096411900a836a14e7089c2a28389867dc883a22688aa22781420539dd209980b63559efe384a0667b3852215da76611685c67da8cce1a1877e2b981ea07e912e05589c9053c29a8f5414304089467e79e7e3228066128930a37c9fa2415a0962619f726139f92335883a22697363fb850e06e93c2774826602d80fe4d58102251905a3f68a8a2839c2270a8bc64508a6e45889ba05081560538b823af8d329328d7a3ba85ee7e94143411900a0f281ed040c10205081ca32c808e11081ca09681f60408142064889a69e9f728da8a8a7629f822d6808e32c84ea8d2860a99b86427869f2a01b82c2249832336b82f1064c25a76281f67e081927e481ca040a0e26079f7222895d5096c25a07241f704081ca023814232c844207d889a04081ca9769f72050832276281927e48a0e0cc84ea1c341f70508102072808e32c844204081ca9769f72050832276280760649f92023833213a9efe0528a6629c89ba095829e2499dd23fc852e68e900a7b381f666683d68d29e361b695c90c8c5020a881cd064c1ca0408142482938a9639efe1409f7276283227e09a7a22681910c8c14207281024e28502762a58e7dc807673888fe09587a9072c1ca7e0841a05081ca6be82cf3689f81072de7e04081420cc81ca76280720b388fe69b9f910b3c332040814207299066899f71040c2ce7e0841a0b39f822559d3a0408322762894e692a0ca7dc495774e81020c89d8a0b39f822538276)) (q (ReplayFast.packedGroup 6 0x47d917212d928e4a1863e197962679595e9183c4321838d7b10c87465414c1728383292a8d39e376a1e1259d4124fe940e84094151e0cc164cc468f62e97b654944331a384321b490521b3959110cc7821a389661b4872a3b087760f88bce5088e822cea59210c8aa1259c68e1b4868e1b38965305c23a4d3496750283b61e08ec21a38bce1ca8b3e10c89664b183de57295ba4d08e8219c98ba56d87be96447831a383b61e083e21b494291e0c3b65748746542468f1a38c1635e878216e83d65194783414956a3b08bce1ca8e8a442878296491ea0f9909a3f1a20a2ce8e063c050530f8940535ec3b656c8c171a383b632283b635e87762f383d63b1872a51d94963a28b3a417a59210c8c1659f4d7b1dd872a0f990525619242491933a35e83e218f9401414c7761ca8bce0f98ec60f88e8a895a59247a909a67ca20a2a88fc62ce8e060ca4fc7579865e4d64aa31ff872a508940e32086722a84c8b16e94d5285c5e6501468f1a38a16322468f1a383b632287463f195021d194e22ce900b89591ee3f8d14e77e4fc73f186da50a4fc70d89179322c68e270c63a572468f1a389c2285c74653949c3564868f1a383b627087467809509276cb3a9f549c34028ec60ed8bce1ca95d21e68e8a895a59247a91f642691723f89b524148e3628589da19792d63f189c1276c3b61ca944e32289d9414cbce3038b3a5724a171ca8a524ee93c64ef8672285500b0ed868e40287467819c75402d5d257294b62f5cd0664b468f55b874653843b71a383b658b47c734b94111a3c68e0ed87c60f993591f1c68e0ed87c616b95311f1c3b61a387c67438bd51f1c68e0ed83e2508468f1a386da1f14fcb1e595913e1c4068f791d51a3c68e1f14ebf2e58afa61147c70ed95c9110c7c61108109350d3ee0f79325200d4060f29479198c80250943b70ed86625d38ebe57186630ed86625d486623af95cd2d8ca4634092b9197c65e89846630ed8ebe1988b624b18ad2350946e19f85a23f24b6319883b60f98eda3e18b621b4951216894ad2d8cb624cc85a24ca4b633b1872a3a197de2d88e364a894623f1c3422d4830e18f9d169659d4a898a5693e1c3b619883e216b93f93b6d51616894b1198cebe18e8ebe0ed95923b6a7da1ca8e863e18fc64d0867e0d0951a3018a7a2d4830e61983822e58bde1989a6a0ec83ae56e94b674580ca28f8452024813223988ce60c9ed93e1ce8649592521ca863e3f14edb3af83b63b6956e1f7835a43b98193b6d40a564951a2ce879252d8d9f1148a131a5874343091aa9f5463f2d4830e18f87410edc3b63b68ebe2b494990edcd9e58c8ebe3e18d9e56983b608587e249d9b665e083428ad83064b98b962ee94ca57898669ac8d0e5878e7e2844d9f3e18ebe36783e60ed82164d74d9f3e187e23af872a0f983b60859b668ad933e2e58bba619a6b24d48e7e3674f873af95ce3af87e21ca8f868ad8b962ee98669ac8e7e5648fc736795c13e1cebe0ed82163bac1ce4d043b71f883b60ee8bba2c7a6b13b6ceda3ba86d216e8fc93bacebe18e4bd70f5949529dca762f591213b6d2c63afc6da1a3c74654195024fd874653f8bce2cf94e648d92321ca843253c868e51a8ebe4cba5623b6a50e47791da45c914e849a04253b94e261a84213b6ce3638e98e22cc4ebf1d18ebb0f794fd1a3c7461a343130c48b4e5f44c173059485397d4865d79489385c7e2374823a62344433748441384ddaa76f861a76b4def39095c1370c5267c94daf0659921369dd76749861e7414d7f4368d7d368d13e48f95311f1c7da1f14d9f38e8bd68f891d294342bf5ae82bd259c9665724d7f3b2872135ed58e417957d259d5d225995c1350c6d251d4d3f2d0a21134cd63e56a87a65254d1b0a2826a09f9cdd334c7a61e8968d1c4ceca3f142bf0af871261f4ccf4f38ae72b993750afd7420af4c971e6a455322d44619c9441308e4da45742bf0af96bd307c7e20858b5a5f181b22464c1719c94811a5ce861a54c1316e85c24ca4b9b1e393712e0cd7665f4b5b08582a52cac6b23074ae71e993b12a8d41a86394050a1c2720a19cdd285ccd24f249db51594524179449272d53258f8dc258449c363198d263298ce259cbd638e8b2e69344eb13aa0c9118e19a118495b1ad9ab9011e05201149572a08eda2558f8d1a1cdd204284061a149573018f8620942d30b485f5073db660739409253e26a38ca051249c08e111490f20a882e5f348bf101a66295b48b300985f522ac9da06041cf0f79e45011c04635f81cd229cd8e5db44d315b8d5e13442cf6fd94360b3465333b856e194489f23f808e2a5483b05a84e683148272ef817e37947f72268a711eaccd6279a089033c0ce80f477f4709912910473f023a3cd1c3cb9675846f72e4a13d1b0cb928cf449f0eb92c5123ca4e63b436b0da848e124849e73e448f79c9d321239ec11a1c5761f1460f57383e250945ef0b08019161cd5e82299561374563139a065140e0ce) (ReplayFast.packedGroup 6 0x3a18bce2588b62552474756b95a652c87461b686ce501880247485220f2947a7ac89a1200c6da0ed924e49281de2188b3220087d23afa286008842e06c88d1218c6ce55a95aa3a186da0ed8bce493924a0778e3a200a40e1f4a286283842e06c9392142a4ce147474756995ae1d1954252c81de1ba95aa38f94062cf8bce9b091be45c8c0e2008a2696a821a56747475508bce07786d601395aa55a95963a18e3e3a9422f2589359077c22e077874508bc862077932a4fc86da08b94aa52c94ca52b8a525338b3a3a183d25199032535879a4788eca0ca9d7238d8e422f294ba2cc919652f486307785e61d1c3624b845e7984822e0c4d4ce52c94d252a94ca25894ad08bc6d64fc41df077822e0c443c356a95a69288bc64ae422f1b386da0f085e608b87461e0481f2cf8b4a58b47833b2941e50894022ce8c951d1c7460f7962e2f595811d1d35a2f593390f0c6da40c83c118fd33a8fd931d08bc63e58d41df08b81de1d1881e1e0935a40f962d1e0c6ea0d687c20ee91a634181da18f8b3a3b28e825b28eb646a913e280a05a1e083de65b823a505481f08b83c11d1c22e179d40617995a508bc3121b581de1d392ea148822e2079eb21d1422f1b588161d18342936a2b66208b96076822e08e810a6db98fe83f8b3221889da560962e5569ea658d49db4c8a4a24888b262768e4e3b28c95393cbc65598e42294a40d276d33679e9361218c5be4cf47474ac964a1d19492560a7a658b47471d191fe19c91ee45388620f494962769475218d35a2769339077c3123e7935e07796de3b3a12e301874e29e8be22d48e268c58e4e61541df0c4941a84ba1f240c8b3250d937e0f4964a218962e077952d50dd35a4ce93366ef9325506d0324acd2b256953a3500a63a4fe535f51686e9474d5aa50195ae56c95164749569488c5be4ce51ff1e9879a51d50ff4f187a25444a171e6a3ee2b5a35d1c9d3c654487a2563431346987260c449b750aa46a4ff47271b586ce26d8a164d7872640fc3de50847270f78b3a2f3903e4ff431350d86da1c992ea50d92221b690fe2859362481935a4ce91fe4c7879a64ba40250698aa3438e362cc93460c48479488d2ea50d86da1c994361b6944a43fd3a22f390fe488544b2f3935a4ce8e865068f5e3418d424ae54435109586511e4a26ed544325885ce58f91fa5c783868ad543716f89b543fce8634190fd4d7c6d60f7942526dd35e4d6933e64089b64cd42cf0b39ecd50cd5362589531506d8be4c953c74f187921eb95b14f1d5161e695394efd632569873655653bb560952e56999d655653a758d9632560952e434941d4e8c3de500538b524963256095a6556a4d658b537f16a946d4ddd2667a253732f8936d4d3e4ee4ff532358496e658f48ab22a8bbd443c0a6443530b199a7c14b5d2d612899514bac5aa16f93314b6cf469ee851d47ed49647e958509ddd4609d9d8d4b5dd061229d194a7c98255347fb1fe94d5488d4220f79359482ce8263d51fb0ce87b28fca1c9476c3ca50050d373187ae434a2ed474dcc61eb90ca47ba2f1471c5aa54c47271c99425470cb322f19e364ae51a716f9355468d582524a63a54b4d432898a524d343c335099260f0941d218c862560479f1e7a7d5350cd425244efb2f68ef913ec03613e4e4738ea3ad35cce4635c518736ea44d44cc3b65984ea304aa2622d583424e783060be86d23a89131457c75a3ed8071451d6861475133015919e49b510b0ee91c67f54e730869de111ec7ca30844770d0847611e8ea23d58c3a3148b5239c9109444d2c20d0a2b693683ba6218b962ed820a086911245d51230a6a7e9444c3fe8529cb60aea4c22994ea33029bf65c8a64531bc11e4b08dda0d08c0a8ad83ba8a18bae0868c5a31b8ea24c8510f83898f1442cb9681d4ebf1f2a49e3afa4a50b3d1a60b34b9b2869ded2b9cb9a2b951070979a39123c25612341cf09581cd1eac57a1ea465f1f7865d43be14244c50e70eda20d2c4cb1259950970ed91f919ec3b619e47570ed87551d6c3b61d6505f30f97ed416ca865d8435f1f5835d104c2621044edf31a91a135ec95e3b74cd308e810a8dd4a5724393928a149a30eda63d197c35a43b43b70ed865e9e4492f24b8a5681ba29e33489a1305cb1e5fd8f8d1d4cb262cf94191d2ceca305465f0ed87521d283d651a874a35e83e60ed87524cb83b6850875219786d254094e253e94ee2f18fc73a18b6135ec3b61d49bce1d2c3b61d2875253a4cd3027a3892e0dc764fd474752783d24d84673895a31e561463f50a83de4d844b7905a5ba58181b657b44331dd8cd10edc43258c84b60ed843258d460f44fa2264ab44b710c95a612d860e10c872a571877658ba2f241791ea587909a6198b822f795f9183c43256984b610c95c65078ec21ca877658b8b4a4179aea75c961e47a95e242686722e095f912dc74653f843312d8d7a10c949a0f595cd12dc3b610c964212d843256b44b735e843218395ce58e9aea))) (q (q (ReplayFast.packedGroup 6 0x895881e64ba40247d9e3638d917295794be36581ba29886f62a742cf07780fa0b8804e1b683ca0b382e620783c289591ee4329cc67aca25647d91722f5a55e4a0927e57fa28636591310f0c1de1d392924a5963e9f591be45ca55e5818d9606e91328a188164b642cf492924e0b395aa1f282163af8d062958b3228383c10f2c3ca11382e5013c2e210b95a656096361e686ea56982e258d8eca077804e58b95e25e7962910bc2e2077842e52c94d652b94aa3b28e8a1e685ce3d8a3f647b93f2432804e1a494ce2b5845910bc2e210b958e11486ea563956a3b281de01392c256190fe2ce845b78da25d114d476476956a077804e5618b3a78d96e910bc1de10b84524b086e9114c6ea07782e20f2804e114929a525963e34c833a3a2a03a19c44532cea7d621891aa430913e91fa25652743cb077947a56c87b23a283ca501804e56a95962ce8b622d99d7110bc2e207780fa10b8dda114931611686e9114c2e210b84521ba82e20778dda03e874e0138d22116881611d9ee278d91c5116c04e3488c6e444442f4f182ce16a953a543946e3a285ce0cea4521a442e303ea12e67780fa84ba1f25b7903210b82e21b685aa6e4442f077946652b94be2f283ca4fc804e5338fc652e42e303ea1f20b886e90cdc8b279842e307780fa40ca1f23e7a12e6a082ce03087661d3804e41382e216a95110b8d1c62ce9e364dfa2527b8833a46a8452430a15254342cf16a951503ec7460b386da1b382e203e842e1c9845a0cd9426534958a590963a54d994a8c7445b4e994c90cdc7460b386ce03e82e210b87262f383361fe85e653394d696794ae2cc881e64ba50278da75628e94bd0cdc7463b182ce1b380fa0b8842e1c986da0cd9402561958e207a4550cdc2ce0b880fa10b86da0cd942258f90d254c442f1f289a10cdc0fa0b386ce2ce87460b886da1c989a27ac845228482e503ec2e20b386ce1b683b6077833603e9286534928e562963a958845a008842e06c8bc6142851e2cc8d523af84dd0cdc3b6532927a49d962e560941e9588e86008842e06c850a1478d521378f5e307960e0488b4657840fb07782ce0ed82e21b38bce03e922e48a94ce52ba5623a1802210b81b22d893ae14794ba354812230784dd03ecbce07782ce0ed82e21f486ce1b6833603e845a49192429588d06008842e06c850a1478d6e35484de3d78ebe929a49e55e8b322ee8b1e2898e3a87d40fb0ed928249fa562008842e06c850a1478d521378f5e3af8c1e5848b320488a26579914287b80f9116c1de1f48e8612d810a1169de63af8216307a562295812228391c1116c1de3a184b64bd845912dc7d2086a21a0ee8bb62c69d5227f9e3628392b9116c5aa5494337484921650094229588e863418b624ae940e06d87c50b8c2ce1b3874611682e21b386da0cd845758b958258d8bd650743371b3833617a844f0f294962f5949d0cdc6ce1b682e71e094290b8c2ce1b3845a1b687465d186ce1b682e658b941e524881e12d87ce1b395821e5838a2ff86da507881e0cd962e3a18ec6341a7d646a91ae46f902e43090d699a8696076844e115859e1638db237484b258387220b88b5e3bc8ef645289be89142e358b86da50786ce5608b6e57883363a187964308692175838a49c8ec60b88b329d58ada57e42e3426838a2ff8e863b1a47a65e82e22528a7635c892a5b044b7560874246842e71b386da0778bce0b9881e17a8bce07783ca5258e8612d8d064ae8a2628e8e5d12dc3ca51b879236742e74fb94025088e862ce82e61488d062d892ba34b8a2625942e750087424e842cf1d181de0b386ea0b9a5aa62e87c25ed835a65ca4da2ee860e12d963e54c89ca1e88fa244244b712d96325569636507952e5838e3e2078ead12dcb3a12d94d2590871e54d44b72ce84b652a9566543871f34196c912dcbce2ce810a0d69ab26ed91de39f8e8245ca78a58684b68a1460f63796c50b9c2ce4ab82ce1d182e61c7963255696365079492482860e46a471f19889b693b873638fa28e45e42e70b38746077935e206871e532963255693be5078ec638f82e69dda6c22cc95fa46b91ba06e8bde426911a3bf8d6e9c9851e583a14a03e89aa29895e11c7c2ce19887461c7928a179471f29f934d0b3c74607786d601383121c788d24b082ce560953e561944656242cf1b587260c489da58e962e55795321cd9442114881620482cd276c9da58c955a2859635276cb3a27696429f995e9276cb3a3b18962559992a55248d34e289da2cea4a223488626ed9589276d63a4a691fa58f48d33a18b3a2189bb6590a4de5264863559947299c95491c7c6d60c481de1d1871e4b083424a987d20ee838e621900217d93ba200958629f9589200c5ce67394311c7c6d60c481de01387464e2871e54f9586562957238f8bce61d471f1d186d64e28312077804e200963a557929a57994962f38ec61cd838a1e5871e43791728494803077804e3a1880255895ea526930289b4803) (ReplayFast.packedGroup 3 0x3b894ba06d94bd0b3c1de03e82e201386d60b382e662e83c262e91c696a81da2ce8e823418eb65b291aa280868d0f0c5aa54e42e703e82e201386d645e81de0b382e620792ae3a08d063ad96ea46a91be44f91724b2a55e522a79652142e74fb94222cea6790b3d5b250195aa2078e823418eb646a91be44f9172957959a9e5959e51792f5013c2e201386da0b394ca11595a50b3c1de0b8804e1b682ce52b956a491924256394025618eca207a4a234196ca3ad96ea897951246f94761d982163af91722958b3228391410b3c1de03e82e201386da1d382ce52c94d64fc94ce)) (q (ReplayFast.packedGroup 1 0x6d82ce5699636507962e2078d065b296ea54b98ba52441b748b922a52c94d64fc94ce3b2881e3a0a60e96a98ba5ed831607698525309d72) (ReplayFast.packedGroup 0 0x6dd3564ce933e08b933503ecbc6903404f07780fa3b982e201386d6)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(17,2337880964291298402445),(19,98989),(22,55399466),(28,67205180),(34,40026002954),(49,15695472822345),(51,8670640303837831),(62,4265433515731536),(63,31322887847),(64,20218434833926),(66,105667),(80,16039733435017),(83,62771877),(85,9914027673673),(86,26222838303),(96,27702433451),(97,4295746529001019531),(100,8317830725400593),(101,28367464461),(102,35990282253),(103,6626091433228329),(104,8318657665518213),(106,3699788614818142854),(107,119369),(109,12531141769744),(112,51216528),(114,14389251740292),(115,50409489),(120,1173570162562800573969),(123,16455282543241),(125,8175715633625129),(126,7825389789190793),(132,14179604701327),(141,28642194053),(145,16452051345033),(150,7638073743876),(152,55404723),(155,49629837),(157,9020274781486097),(158,19352814120),(160,33870086717),(161,5005819838210568),(175,17480564685887),(180,24474904215),(186,9714466960714244),(189,4294759441364491396),(196,33870669864),(198,66975412),(200,9470375512777732),(203,9020142450190389),(204,4402950633113561660),(205,24474904229),(213,34145393775),(215,1894419000023015046801),(218,4185966545633048617),(237,96949),(252,4403831274281687125),(258,24200643124),(260,8425243860363443),(261,61165221),(262,4258022345428443657),(265,12599194104977),(266,7436846104647740),(268,6767377869733435),(269,4186954668373516424),(270,7636462084105),(271,28501420683),(272,9024753371012770),(274,32005793488),(280,1839723614255718406),(281,3595685158734345),(286,6839054574894724),(287,11498338459785),(289,50420880),(291,27432886801),(295,13214848986254),(302,20493318252075),(308,8425308003585700),(309,4759500312589111812),(310,62215845),(314,31861331621),(318,26882154633),(320,27297354648085),(337,31993716387),(339,1838984329988415503),(340,3908425483557385),(342,50412688),(344,16447353735821),(353,8424897432344209),(361,20218438504487),(370,4006810750383381671),(372,4439649723683007655),(376,50155151),(379,3662869445675231742980),(383,35975862794),(385,25864324835392),(387,617734663068004732280317071),(389,2328115147495326378005),(394,8597929985124405),(398,25811284544),(399,3283978465949018640),(403,32932980379),(404,34154043047),(405,17693038444175),(406,23399006783),(407,34273578655),(408,17338554447969),(413,64309909),(414,16791892478100),(416,16451656322694),(417,9024754859204267),(418,34136473233),(432,17280317884556),(451,16245767637147),(452,6903987313062990874),(453,6793613800246109231),(457,17479220362811),(463,32930613897),(466,1929976742747419212859),(468,28494053977),(469,50428588),(470,66158781),(471,41452090),(472,524607676662008246438916),(476,13287331806865),(478,25817603135),(479,4205497726609199748),(487,4263363731018271),(490,16455282546319),(493,16042565939413),(494,14940635499160),(495,34141723711),(497,27420303896),(509,28105056329),(512,610197507618093516931754537),(519,45593),(521,2310156276534587514027),(525,7472850125752848),(526,22994559117),(528,16315023723145),(530,586208273880610171956577420),(531,2180686230465105959045),(535,8918854247750298),(551,8212343525023881),(553,2365785831087974996642),(554,1182643179880373084304527),(558,11548798918101000),(559,2365785303252466226831),(560,25854785908277),(579,54625934),(581,1097585026463819270525060),(585,30648912521),(587,4259152862596389008),(595,612880421660085834142538402),(597,1211282219592316428573867),(598,7825802248416935),(603,4511425017169654925),(613,39487557135),(624,50412608),(628,4476813820862029),(629,1985003053085659662),(638,8881054496123422),(640,28398215011854),(671,4406374602402345),(679,8918858810620077),(680,1201088877320710564422281),(689,6169038598510728),(692,50393631),(697,6766276479057424),(699,17209454072986),(708,60378775),(714,7825802248421047),(716,55673428),(721,4265428543361561),(726,12047287130248),(728,8330919852105),(733,4476743352096318),(736,23125368929),(737,25682863762),(742,28398221565517),(756,1211282345797352099493007),(763,62740135),(764,14252499099295),(765,17556546617534),(772,73793),(773,4620675238994719383),(774,13217518869529),(776,6838848416464516),(778,8319551822711436),(780,4403690527253647421),(781,8917891906114700),(800,27430826060),(802,66649153),(819,4582423497870966288),(820,6168419049741956),(822,8213862747310742),(836,8213793760979656),(838,19095687185),(847,11548799858412552),(848,27686650449),(853,40025478671),(856,4241209726848292506),(862,4370366807968269),(863,7516476862385378330),(866,8917410466334860),(868,4367838968524921506),(872,14543119940120641),(873,4620283259331308040),(875,7436360637026312),(879,7187520416944656),(880,3826243863183644199),(881,34141727807),(882,39219120649),(886,17480965242513),(891,14584800116789),(895,15971281604649),(900,4617960126554860046),(901,17626465918623),(905,2309849961116707397773),(913,1807455655721070306046037),(914,11971289486223892),(916,17416820206228),(922,23123247681),(924,14251951205521),(925,32945579709),(936,1857398953068971504273),(938,24190681661),(940,17482446331456),(942,45101585),(950,45646394),(951,4512201337591106692),(954,25809723456),(958,13378667733375053),(960,1173569424516829970999),(961,1957989838665104552565),(962,7508385767961233),(976,9024618093459611),(981,10947106513543),(983,34279874207),(986,8743642763838),(987,12956453654544973),(992,27831131807),(993,1792762938340823075972),(996,3771846210603000457),(997,32139222190),(1003,3826312857559310479),(1006,17479219887167),(1007,15970754441873),(1010,13202746011167),(1012,8878992902111784),(1013,50415262),(1015,17549286533279),(1016,28954016919607),(1026,6060455636268599),(1032,50352159),(1034,25807847455),(1036,34291942047),(1037,1996002546301737705101),(1038,8915760660437649),(1044,20426555962),(1046,2273100658525167760019),(1047,1182846419240939062399146),(1050,8880499895586832),(1060,4403290709508),(1061,17006373193876),(1063,34155126446),(1064,1173118888150117676599),(1066,9024612846361243),(1069,27419025549),(1073,4277625690213945494),(1075,4006810747964042377),(1081,17419644021429),(1082,17556413734078),(1083,17414661163673),(1085,61197477),(1086,14312746787337),(1088,3699591022661129),(1089,3699725372759565),(1091,3681987733367368332),(1095,24066471562),(1096,9023161672473199),(1098,16383072353937),(1105,4258588602668228740),(1109,24205521631312),(1110,16447353732758),(1111,66158652),(1119,4168023686254242962),(1121,1173497366922792041519),(1122,26737658318351),(1132,4440104917056171155),(1133,28495654996),(1139,50405472),(1145,8918855859934362),(1167,26267918565935),(1177,124649),(1178,55617612),(1179,3572702457211719815),(1191,7367647749560996),(1192,4406377427796539),(1193,17549412349081),(1194,2292092597885236783),(1197,16386434642598),(1199,51216542),(1201,50412696),(1203,34291943105),(1204,62740111),(1205,17614509248553),(1207,8986886527348377),(1209,13833189533829),(1211,17626205091995),(1212,16655662016159),(1213,4265430964280873),(1214,4620282295089391124),(1215,8177090298945577),(1217,9023988832691733),(1218,8600133716503205),(1220,4277589541349825160),(1222,4620005495206369321),(1243,7755226541011593),(1244,8916310819943049),(1245,32944531636),(1249,4264468891607095),(1251,50420832),(1254,31320001165),(1258,7259957195743759),(1264,16454879893135),(1265,34136948279),(1268,14045654598225),(1273,17343125158452),(1295,5782654701605),(1354,8388270361223310),(1365,4263987181022761),(1392,55617600),(1405,17548070169742),(1408,4601141240367720513),(1413,31333124745),(1416,4006809511820611227),(1425,23395336734),(1427,14114515923601),(1430,21043878585877),(1431,4439755276799274151),(1434,27955369608),(1438,5232362016805),(1440,1007656318752479142023302),(1444,14252498304657),(1445,31317642895),(1448,9024618900855469),(1449,8601302889474189),(1450,14388849351306),(1451,3736558609911311),(1452,1921962275026133131918),(1453,21381067406),(1457,2356470166655635893391),(1458,4476744293709359),(1459,24607800986),(1460,3699789372880132742),(1464,5388629661773728772),(1465,8740414987790),(1467,16039726617222),(1472,32677665966),(1473,4439367835574685334),(1474,3501244098625221252),(1475,34426678943),(1476,13479745611916335),(1478,3843905729190507153),(1479,4472546357176858),(1481,14588955633729),(1483,8988677133917858),(1484,4476745906698313),(1493,17626468547743),(1494,4457805617201508002),(1497,8319548731251370),(1498,8988393650863758),(1500,17555460812447),(1502,34556182717),(1504,17546997218948),(1506,8142461599575702),(1510,3500504126088092812),(1512,7297451941192012806),(1513,4620287254184906813),(1514,21380013083),(1516,21380013195),(1517,14250883759761),(1518,8954249337731227),(1520,3717134510257938052),(1526,1968079487948692468373),(1528,4602273061310914210),(1529,1163753714160272790331529),(1530,1216004459163160929973386),(1532,2309813013807095421572),(1534,1206540864874789277090964),(1536,31989778062),(1537,305071034699646332706010782870),(1544,8881056112503360),(1545,4259153482138080389),(1546,612861439833980324415095961),(1547,8213862869438505),(1551,2032985753218765894289),(1552,1995749427243638925457),(1554,4620673727434933407),(1558,8213243466697366),(1559,28103220877),(1560,4566241923537394316),(1563,3844293517493483153),(1569,13081173905055),(1572,4421704454950695573),(1573,1792546871317714770569),(1574,32004744813),(1575,62212749),(1577,34141666847),(1579,2292092596138572814),(1580,31327619725),(1581,39219120653),(1582,24607800977),(1589,34288004767),(1591,4600932681474989202),(1593,16797136145029),(1601,16313948932745),(1604,20304695940),(1605,16797136160921),(1613,4638618931337656370),(1614,1206541478491545654877858),(1616,3843905249899789977),(1617,32530856627),(1623,2180253315890979044373),(1625,33876400736),(1626,14594331699776),(1634,64309897),(1645,50412640),(1687,6882838219277),(1699,11978432912009),(1720,28398210284561),(1738,16314620021380),(1742,7984500742729),(1753,39919681),(1793,4259152724754768524),(1797,2292090394426239514),(1799,17556666149043),(1805,23123247647),(1812,14038809517709),(1850,16452050296461),(1852,8811378326978195),(1853,13080230441617),(1859,17546996429457),(1867,5588619562386745881),(1916,4477021459104336),(1921,13285986214455),(1958,8811239142405263),(1997,34558804151),(2032,14521590422153),(2036,17418833472196),(2040,28367202957),(2060,11547633910583816),(2066,17281662946454),(2076,14587881891905),(2091,32943220404),(2100,17552106155673),(2110,28369562253),(2114,16455825729186),(2135,12047289496209),(2158,39489129993)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x69182a905ec5ea08f8f7e1f68e9a0388ab62d4a0d20018ece1758a7a4b78c0647986be0e5919e744817a24f818617c8c710e5c34a0bf869a0b6423f3b3a5d63a68c06038a4660d2a2e22ad8b52834800687c85d62f88a7a4b7823e5fe993a5cb97da64591963b79a462319d120e589f218343971758e9a30180e29198ece83480060d2a2e208f993a2ada5d65cb8ede7448a7a2d492de2f899162319a465fe97da87ca5b6183423f3b3a5d6001a1422f88c06377841213340e317a8b5283480063b3a1f2175a1422f88a7a4b78c060d28d12038888e0e5823e3df8dd227789ea2ef84ce10782d6119441f3018a7a3b38be22efa1420bf9076744a0b63099916310841e83c44cf87ca1423a68c060d28b5229e9805107e1422f889ae2168f2a10794ea13385e653f8a4653b45e75cf9f75133ceaa53f84ce2918d022019fb1133d5961cb954908fc5ea038834a8348a7a2d492de175a1f2001888e0e5823e3b38be230184ce0bf80560bd9d1224e8bbe05f81866459b2a2f8a0d200185ea038834a29e8b524b785d687c888e0e5823e13382fe0159d123018ece24e8bbe05f818664582f61798c4283c8a5a15645e787c85d629e8b524b780e2223a0d200185ea0d2839608f84ce0bf80567448c063b38be224e8bbe05f81863d48756417991631c8cbe14441873968e563c8818631c44cf17a80e20d2a0d229e8b524b785d687c8006223839608f8be2344a1423018abe2aea7a23c98f220b88e1e296898604c851e179423f1758a7a2d492de2238ece0018be283489f627889ee7a6a5b605ca6ba08f8abe394a7a23958f229e58c721338d690e5d7721f7a11a47540e30018a7a2d492de0d2889603895f60e5446782d8abd0e5ca7a2d492de00188960388e9a301a05e00c905a17aa0d22f88ece87c846664ea6ba645839647997ea25d896a183c2aa156446729e8b524b7800622580323018e9a41685ea8348ece2f8839647986be8b58466250982a29e8b524b7800622580323018ece3a6905a0e58be28b58f9a39585f31a68e31119cc063b38e9a2d48a7a4b78006225a05e0d28be2344a0d287c85d6845905e3c9a7ba11985e517acece87c860213dc9c213d853316e946513dc3d69d444b7691a23d119e1422f882e21b58006175834a2d48a7a11984aa0b9a34a143a656365a0523c8841e253a1ce1be8b2238985f2645812a231816e24544ab2f89ff1119e1422f882e2143922a2d48be200187b6365840285082e2175a34a5d291764db812a389441f2f88f22365886a645424b6c09cae12a99a1001cb5229e834a5e28e9e3168c5630e85d68508be200186d60b8824a8aaa4422c88cea224841e2af99160bf837683c805624d84f611981aa59a82a6260817612d44f72f88a7a3c48f2a05b8bbe05f84b71448755119ca6e117e7ea8048e0a800441f0d28a7a2d48e9e0928b2233a80063c9a4423cd81e7079a00e37ca011092e1422f882e21b580060928f263cd841e1178cd6438445f5d2815d107ccee33884666c0424b8508be20b886d62af837612d815f30294ce50b8ad2595400700190ee0d28b5229e86d6057870211b8ce21aa824a6b393d670f415f00186d605797d653a415f00190ee3a7834a2d48be229ea2aa9108b2221d815e38d94a245d80f20dd8aba20c950253ba70682688b9060de961229ee1057d0ee2af83769b240070018be20578b9e3d3804e1be415f1758a7a2d4834a8aa8e9e2c888920018c5a3158be2057851e143816a01582fe9e881ba04c9c41057e1422f882e1041d98237e8e06802400f37d8e0a7fe40078508be20b88d9601385d60d28b522f88a7a06084f60019916183a355001c1823658e9e3168c56175834a2d483622f88a7a3c88f16001816e8aa8b229e888920bf9cb680a400713d8cc219f9b026e8841e734853234e84663389b5a122845e5ab906241b9a5a412a0f63fb815e0fb84be6689c72001800e8d5889a04144677348b0a3a78cfa72b846e1299675107db02330a63233b9cae6d68c7e11999a268d8e0a7234183365804e1758be214286723c88f1606085ea98899a698c85765d2841e71545eb2f885d6365850a19c8f160608f222d48a7a0d2978a0d88a8a17a8a6a299825604a889a6c099fa66884a2000a6163f99c72412988a62d9cad19ccd96013834a2d48be229e8abe645910e183e2aa2e786fa3d245eb1758be23c88f160609cd237e9c8d060cb5229e834a5e281823a78c5a315a2aa2c88bbe9e8889205fa205179cf0e29e8fb27cd993a5c1a6c9175cbe20d2a0fd12dd82e50e447711d804e54186d687c804e979868a2e0448f1b387c20d683b22eea4da96a98ba5ed860d11dc6ce01394de54094e629f94a1115cb3e2cd940d06dcee611585be06d445b1c993c655a44573f494cd114cb3e96b444f2f2832910bca3a56643cb08797c10f0ca5e66c431712393d236f93d90b9cbe246342e32d4a14a952a3ce64542cf3a08b3a4ae8b66897422f1eb8a5246141df35884dd) (ReplayFast.packedGroup 6 0x224c056223c666190a2d921ddd8275f862276944ab6309485030c4aa030402f00b80c1218d64e030478b1e280c11e0c782030485b45180c1212d29e03047471d180c11c4c712030483360980c11b5c6d603046cf1b380c120bd766030482b5a880c1205e4ca03048139e580c1200d03a03047ff61880c11fee4f203045eb17a80c1179c5e603047d359480c1002c00a03044b712d80c11f3cd8603047cb36080c113fc4fe030450714180c1139c4e603044ef13b80c106fc1be03044f313c80c1138c4e203044cb13280c1131c4c6030451314480c11f0cd8e030450b14280c1069c1a603041b306c80c11edca9e03047b336580c106ec1ba03047af021809674d836678447a71f6a2cd1e8cbbe84589411e7e33a1f7834262ea4da0ee821a5c08a8e5b147971ff86e11e4d7b2015425309495a51e3d33a173933d05cc38a05c42e7357848d00bc02e0b9478b00b884908ac02e08a478700b98411e0c02e5b4422700b82251dcc02e5b5475700b8ea11d3c02e3e1474b00b8c211d1c02e253404700b80451d0c02e22f472700ba56d1c8c02e5a0471f00b99411c5c02e612471300b96b11bec02e5c246f700b97d91bac02e60f46db00b97991b5c02e36446cf00b88a50d7c02e0d741ab00b81a91a5c02e5c6469300b97591a3c02e61b468b00b8f9119cc02e8bd465b00b97f1183c02e62545f300ba70917ac02e99545e700b9cb5175c02e740452300ba285147c02e246451b00ba269145c02e885450f00ba1b1133c02e75644b700ba051123c02e31c405700b805511ed55a8fd95a5119c51e030445b10c98125bf441f0f59645104db663ba43df0f893f10f3d02251943c30d292c50e8dad66b68bbd0e5d3ea0e58a2628b93e10e5d3ea4f78a5263e433b013925216e92290cbc04e1b8431342a80c1070d3064be415b3ea832d043e636030410b14380c1014d55a2ce805204294aa341810e5598e823ad91aa44f9aea550410f0d087fe74386e210887de1978e9a0e383ba1b2821a637410b0f893fd014e6e251c404b2e4a4fd00fc02e101a3dd00bc04e00f9282042882a495922649381c25a4802e498927a4968232458913e6ba83964a5403f4a0820648183ce495402f00b83c2042402f0139256013810e3ed8c4600f8c62366815a16b923a31a8e66042882e00ba0221708e0235da0164839b9a9a7403f0139256013810a20a8312070402f043802e014804a00f928e3c19281056d28e043c10e489927a43c8159043c04e49e833a042802e014804a00f92964a0810e4958e822ce8bc60f992060868dda62e890e371874a493433b4b392560ce83970428f5e16b92390ced2ce4af43135a49cbd08ccb3608c404f01380c10b3c51603042ab0e7854d08fc51a030423708d968a602878e5ff423708d878668242375bc878a5b6422f173872e1c588c1078c3ca0a941b72ce930d061ce82877417b45a914e459909a458913e39141731e987128c740c305e93f606194ea2e8818653a80c205c94e21da94e505cc18653a80c205c98ba196418705c818651a94fe11d8771061cae205ec0c205c817a06194ea06d86d63ee41b71d99cf61b58459061c17a54280c21dd94e505ec17a51a81865eb94e9061d4e605e946a030879606d417b030817274394e653687921db94e212394e9030d4fe540817a11d8b3a538818651a833a030950a5288d069f5a25e0b391aa2df8a2628e8a4640b83a253d94f272794ed030c17a11d94e22ce80c21f394da1e794a1030c17a11d94e23a18b3a05c80c25418bce5288d062d892f69e694ee53d8a06536418705e84765389e0605c417b53a85ba528417354094fe05e932e05c818654281e2538822e51a8e1653983de0f993f653a83424a986da1f49032757838e62194de0c49b7e200422f70d94fd078c186542817253f932e5c397c9061d4fe06194e211d8e6a53a418753f8b3a40294e505cd4fe06194ea11d94e22ce932e05c94f228f822e959417353f8e6a07894ee53f817254194ea11d94e22ce932e294a5ae08bcfe245a417353f94ea11d94e23a18b3a05e932e3e78be6542892e0f48f2251a91962fc81725368bc608b41e353f94ea11d94e24cb8a4a07895063e7950a34094e61e682cd078d4ea11d94e22cea5ae45a914e8dc94a106dc6d6538417b4cb94fe5f294fe06194ea11d932e05e94da078950a84b95060f793f61b681b5078d32e05e94f653f818653a94da11d94e248d923211e94e636d8a2a3b2879a2749ae253c91620f791424fd823653e417b4cb85223ae93f653f83d251a950239a8179061ce6a53f417b4cb94f653694ea53994fe11d94e23a18792061950a40c95062588179061ca2a3b28b76078417b1b694dd05ccb3253a400f0038105038ce9a0d2a1f2038a78a1f78fd5038e1f2001a1422f88a7a2d492de3a6834a038a2e208f87de05e817241d84b62ae417308f87de87c855a29e8b524b780e22f8a0d200185ea05e817e08f8f7e05c9d1206199162318e9a0d2a2e2)) (q (ReplayFast.packedGroup 6 0x709e660e99f55057c2420e888be13f85060ed833a014804e3cd87c23ca85fa91d844217a87460578dce2998a6a0f087560a943c3013805213f83a23cd8f2a0ce85fa110858a0f08915057c04e01484fe0e882423cd8f2a0ce85fa11087c217a874611b88be91d84f2057859633e88821a844430af87ee7f69e821879f39057c05213f88be0908f363caa4760ce85fa0e884f2141804e057926612d415f338844216587ee1ab86a223f88f64b5815e8aa805a6d59cce67d9afe154999d1a8e68a29c45fb1f097e21b344433358ce216442430e884fe0ed833a013826209085f617e80420b5a47238b8f3e3ca87a21fb8715090c3a222f84f213f833a013875a1f08f2a1f284423cf8f1e1a6869e16385921a7869a1a883b60989afa1b68dd645f803601082d609089f205792fe0a791751e8cc061b38dd21e847170ed813e9f7805294c82be1b7dfda7a0863278746db08785590e8c3a2225463f7a39e221869f4511ede8e801863278843a718c9e090e8c7c20ed833a3ca87161f28f3e3c78f360e888be141804e0e9847a08586da1b7447b0ed847a014872a247823a2348a7224b93624cf933a18f971e0d097a924bcdc634688e623e9fd22b283e655b95d256490a257048d32348051247c3b611e805229a88d37d1878e0f9956e173959111ecc0a09885f6010838e92088710e9c7c20ed833a3ca87161f28f3613c87d60d68bfa245a4da08e891d0e8cc0a22f84f213f83b60ce88963cd87c23ca87ca1c5847a085823a0888a6a25083a20ea838e0e988d2245891f2a38c52375a1bd245c5ea1f090a61d148d356980520ed958217d85ce7d1447b22587c20ce8f2a1c5804e56980522fe958211e83420eb838658b95c6705963511ec3b611e43a33cf8f1e3cd80520eda3020988bbe0e89bc21879c8922fc91623488be28385062948a468fa804e4d1891e24ad3269cd9341247cbf24d24917234804e1d687b257e48d322f8a0e28e8a42141a3ea4d548bf22288bb2dc95fa286960d222c7b2225481301397791d5c12a1bc47535be8a265bd468f9cd90291a2de4a777862278e46131aa8595157c2fe01540530ed955a01483b6115c04e551405301483b655740530ed83e60149335114c50e3e343bf19c926e015435f99b8381096d6329ce95c505ec55e013817a36c912a0d58eb222e8bce0968a62245a126458913e0d78db6322435f085961a6c28bfa55e425b05e8db244a835606e82590c8c6660c9417b013817a0c895c60d78a4628995b684095bd0d7c04e0c895c6574855e77c95c90c8c17a0858c8a06e83220d782b229895e23da962d0d7c776569432305e81ba085a7ae0ff804e157817a32283222f38ec208581ba0ac8b5a1a2845662e8c0e37193690c8cbce3b08216298835e06e82ae16e812a4fc94ae2cf8f01096c2160ac417b013817a54e85ae574417b157891a01383fe05e825a571832237895be28983be8008b3629895b50c8ca5a0868e1e06e83210efcbce3b08a26303916244f87be3d9425b1578ec2246804e09683fe11483be2c683420d696925d38bce16b93fa54995122cf8a263c0445305e875a11495a61cc81ba0c89fa1114cec21ef8f6647d91721d68bb62f3a1260f88452247868e503445301c87320a0875656543bf4e38bce0ef9136458a1261148f560eb939e076821a37886121d488d2577a0020a787211d4ca623c288be80044530ef91620f88bce849940e2988e72378881250543bf3b0913e3d9923e1d983be076821a280952505ecbde05e961e571952e48f91ee453a71658b417b2f78bc22e3888a1d4891e50295c2114817a57244532f08b8e849845256d8a2675495bd247c7525c9891e0f8a12696b940e2899d52505491f458817a368488b2f78bc22e58ec20d0a2b60eb8766076821a3d98de247a91f644e91728498612577960a2988813289a001184d6e6576a2621d582de3929551157c25a109c04e57385ba5344323378909e5a4a72622286d5096c3222f98ee624686121ec8812109a14a16e81ba302894626c8ba62ed891e0969f0a3808df27c0a2327c3425b095819a3fca0da052825a7fa85ae157491f2ed8ba67678e0237c9d9688c9da1096cbb62e98256302819a01d8ff24018fda200825a8078de28208cee0859ee64629dd9200cc865ef461301395c6184804e5748be61ec81ba20495be5648a26852880226c95b6247887a6e195c9184c91a109c3b61ec81ba2058f462ec8be63c58e6226c9c0640943230c88be6013891a1ec81ba1388f4620592ee2ec86c28578426701902639886e50c8cbe6246825625187b206e88121388f4637888161af8ed21b08ed6701871a13790260108a8a3988a8e0d59da27e89f5278c819a0b0806e1848321246c04e3ec491757b8db6576490f234960e28895e1234ca4628995d922fca2658248bb58d8db6583410719c83ad003c00e380810511ed41e58d847a56048b333e848d229c3e25034897013875906acc0a73c83fe01581aa02a89a5) (ReplayFast.packedGroup 6 0x289786238844a335807e32f8d15028c07e06a805a2388a7a96f80aa8da83fe2a08a862e28c2a1e28dae8428ce202882560ab83ca065975266b843a67940a310a819682980a266e433301f8a7a8da8baa1ed804e0cc43f30658e0a67443333ed963a9d09ca9074ca7a191a36906ac4e61368c29028c6fe628407f0288666028866a01f40af14b8d5609980b65e8908101fc3fe2eb8a862c181aa013807e1c586da127407f0cc81aa07480a20ed989e72e8baa2e28f5271a88226a7807e02680ae0fc9996190805a706804e2a19bda1bf82c21859a5217e9b4e125906a170977d185c3f60548d5602d96e10fcc33206a81d201680a20ed9c1a01383fe7f09a521909bda203826a1bf93b10ccc1aa02883b602b83fe2ea8b8a0cc9bf2013989e3d49c5e3bb86ce198a0a61c085be5e5433306a80a20ed8bae29e8b060fc833218587160a8829a72183ae46d47170ff8a862bf8aea1b68909185ca7a4d48a7a01386150fcc1aa074805a02680a20ed80ae0ff8baa2e2804e62786ce3d483f22a48eee19887167f099fe35590863f688022548e026a188fe6a247172a199321c0826667f85fa698849682997951c0d06a16e93c9198c3f22eb8a862bf8b062ba86da242829a6599c860eb8661074c0ae07446cf06a80a20ff8a8662786ce7f086da29e93522ea8b8a0ed8f520138bae29e8b060eb948e0f482591b6c11617946cf0138bae29e8afe2c18aea24286164d4849f0a69c86127461716f85c25e341ab028861606a82f5185ca7a185442b0ed842906ac19606a42f706599ed06ad9aa2a499c9028c1aa1b386da138805a66280a222682f51b9c04e10446db1b3808e98681aa01386ce02383fe2a182ce1b6812a046805613184851b6c6ce9fe8bae0138afe2ba89060238b064b183ae0a7a5c91b3c04e0289c861bc462f16e85aa54646179c795c10bdc15e01380522a08a861d68a8e3b982f6185862e34d8d7918bd9aa67b862266e46176a49cba1889bc90bddc6a69f86226ee41ab7f8804e0268afe2baa8162bf8aea9fe89060a8a42e09ba6a60bd8baa2e28f521b38a7a06a42f72ea8b8a3d48bae29e9c026a29ca271682f618b86151b3ce0272e41ab304982102bc6ce0288ba62e280ae26c86ce0138b0606a92e698646cf2e98b8a02b89b21ec804e1998fb606599f502bc3fe29e8a861e08646359866602b464701381ab2eb8baa2e98b062e284124b18a624e783ae08281a9028c0a29fc462b1918c250e5c67a18a8455089e4da089851d0c5ca0e0e5a06a0c544fb2c18afe2a184f91abc2622c84457115840b10287961ab93360f995591abd8ba16b950d1a8d5e2587a2c658c421310082111a0cece1e7464f14e910518cc04e0814613020a71117ec40217e42e710182e5180c3422a845df15d8825176ce8e255452701397b913ec0ee015421308485f90bdcbaa2e9852630c9c010a1e06a13e82f5004d0fa0a18011130c176101803e17591b1005e0da86085da177801630b84c117ec1620378055172c0ba36aa1b9149dc967248bbd141caf66c844ff527948e52494825b98bc65cc97150a1d0fa0a142e733582e513ccc9e9a5445b1848681113c44e37e8e06807444f7ff8df28004433150852a76e413722681350dbc3e653242d72aa8e6d0b4c8a231e9a5d09dc6ae4d942370138559060c23611684321dba7365a7415f0db804e5de818209d815e13c84fe014804e10782d60b4844e79486327c442d31108a8238a815e0ed804e0b442d7060844238a84fe09d841e05784f20ed804e6a99dfe11382d31a682d61d682d21fa83ae3cf87b22f4444f01486de14a880a54644430ed99464bc441f8ae8e2219399460ec418301392c6204827605784f213f804e11083ce0df83720148182070844e39d855a04a841d060c506156812a060441f4e3841e1729e52793852654645cb129848a6d690c67b84183156868e3488d2606045071a79a69113c0520ed81c26aa8f3639d85ca2d48e6d110c44209d83822d58b52014804e156868e22294925219482523a2d252544430ed834a0cf85f60dbc81209d84fe0148442070427709d836e013977a05792c614183b615485ae50295c657495ca2078e821d695921ef87b25b28eca56e8e0a11345530c68601141c15e013952e30693f90dbc15e013836e52985ae52d436f01382765de837a0dd836e05784fe0ed92d61a786aa141855a30296228ad450713f804e5de92d6057850601482a6110a1121548ce237f870109dc04e5de804e09d8f361d644433cd83b6222a53509dc04e1d685fa0de83760db815e13f85060ed833a014804e04f86a215486ce1fa84420ee877a1b682767ce821a1e346cf1f287c21b3850e2c88cea1d146db37883567a79f52187a0251abe7364e046a301483b60989be26bf861e7354613300a6e917ec3b6162c04e1b945536f99b021879cd90b5c3b60b585f5057c88a05743c31848599078c1e215643a701392c50e8c3b61b842433a686c9057c15e22541c3))) (q (q (ReplayFast.packedGroup 6 0x22c2420228f1210a835a1f7a33a4b483b9022c81a09489c22068252112808a03e8fb220695ca4d095c603895c20fa8a52450916a453860503ec252206808a4d095c61128f260ce956e0c795ca3a18a5203e8abe0c2978212140fb57195c20fa80f90c7d56e56495c6014872a5748dc65c7a2563a283862da8b7a47ca2b65ad912e1fa81da08e95be28a89ce2b3a501022c33a02281b21988521094c3b6094881a1bc425309085fe10a408b02282432068fb1022c406206842a17c8f2a144808a10182420f884b9090e736103881a0ce80521ca95a658b9492090825256086361da8e8642b90b243091ae74b88c250791ce58785321a5424358b8f2a3c9824201483b617f83da2a28e420c79e2d0f6d41e9cd94921f7835a58b8f2e3c983b658798e647283d917fc81a17c44070228f2a144844a206840e3ec881a56495c63cb8f26014872a5728b3a17f9916038956e10185ce340863656d90ba211917295795b917fd5ca5718a9a014408b022844912ec5ba4fc43db13fa7363c983e252483da12e935513fd052569408b02282de2068fb210a84fe17cc5ba53283e60ed83ce1a0932913fc81a3c98abe57295c257183ea52da6c246f8e069ff408b11286a23ca808a14443eb13f8051022cf260b78abe206805202283ea13fcdee57243eb022880a3048f260b78abe3caa26240983ea198995e13f43eb3c982de2afa26240980521888f2a0ed833a09083ea9369faa73d9fba18085f275043eb05ea262409832e1a69eea62e869a1aa9f3e3709ead022c39a0d8881a3ca8f267c19d9a052827e17f8ff23ffa0da410808a0faa01a202a0de7f246a33c982de1128abe2068f2a0148652156868e51f9496390880a7f286632068531194d836523464777d9eaa1889edd18ec206520461737d9fc517cc8ae2a495dd176de9277a8622797457b1cb907114cc57a176a73614c45db572863a15ecfb20ed8fdd157c05254b958208b961d13ac3e256944bb12e98ba0f8974d12eca8a12e88963b980521da8e860f8a4269ea86a112ec3e2560438b96182ca80a885e3eb42e7865838a0b986be176449f0c2855d0bfca924d4417357495ca564817251f42430bf881a0ed8fb20c682423f3849d090c24284a42ff090881a3ec83b60c682fe1b8a12a8ce42ff206855a090881a0bf8fb20ed831a0cea12a1b885f25dc84ba13a44ff587960257044eb1a3947d0bfc2fe20682420ed833a3179d563ea8f1238c86921b842ff2068f261d6416f05b82fe14444db5248a3a52144bb9cd9645127cf9a9759c1d11de4da4b14407014872a57295c6564956e2ce8e861738eb642f8635090ccfe206840610a844a31083b63ec8fb634884769cd824258b94960f986824d6424333f84769cd834a014a6ee46b913a12794921f784421978241127c0520ed88b60b79c6e304447701483b652d95ca5718b2e88ea6ee2f182de46f91723038a5271b9341112c81a10dc3b61bc440720683b61bc881a10a83b63ec8fb603895c2101a7361a0948d10ac3b620686e1101d61e81c95c10fcc17605885110e2c6863e242ff05fa09d0bdc57215e8bf5078c04e2258f2619b833a87a86e219d83760bd86f60bf830a078855a1a385e6519846a4b542f719b8896013a1ea1b883760de82f63ce8f1a0ce82de10f83f283e809696186fa0b28406156866e4dda17e0dd87fa3ef838a2508f31101c55a1a381ba524948e520919a52143f319d8f3614442f73c68f261e986763ce8f360ce8e3613b84ca0c993760bd83f28708cb6029886e21886fa15643f300384c613b83f22448afe2c2887e10198ba0a98a6241d88a9101c55a10d96ce1be8bb621342f719492d24b582a60bd43f300383f262e987a10d43f315682a6087868e07684fd0c9ce5a3958006123407f0a98d1a01fa7360c942f734682f50e4c8161ec86c10e2d376624436f0ff8406042422b08aa3420154333684812d0cacae64ed8ccd088c39208883ad01fc07e4f3432701f93790c8c07e4d842770a382750bdc07e4e5428f0db94b509cdf864409f6d074cd5e3518109065c04e4d041871cd9591028c0ca015407f4cf8eca01f9356014872a02893264ce878e3a2a3f6895971e1e6931e47b83862da804e432934281397122b593320ca96b608e8d41028d33e01f80521ca838a5c7933901fd33e01f80a24d4935a4d58b2601493426fb8185028c07e028841201f833a1c78485028c92a01fc4764d5405b01f83220ed866a19080a229ea36a0ff81965e1898613981ba01681d27029bca71e86fe4cf828e09c99867f09a41074c3b63819c8a3bb9bf9065c32219a81d20bd80a210a8eee01f864229ea36a0ff8a8206599aa67899ba26084ea1b5805a1bf965a83b907e12e99e633583f26764323852807d074c07e02a8a7a2a1832106ac49652940a32a18a7a02883b601f80aa0c9a36a09b8ba62e2815e26b88e62c18aea0e081d201f40a30288a7a2a0a16d028ca7a01fa36a0cc80aa013a7f619986422ea87b6) (ReplayFast.packedGroup 6 0x14c04e09b86e6010808a014855a0d0807e0e080fa107a2da057816e06f80ee0ea85fa9b497561418dc503bc04e01f855a09b80421b980fa107a2da0ce816e1e081be01483420e08b52710851e05280ee1d9826a1aa93420c8935a4cf93524ce978208b933105bc15e013826e01f808a15680421b980fa1078e360d083822d58b528e0889605b87660ea814a09a93420c8934a4d6933e4d493465c39baa6ce855d05bc08a014a6d220295c256e95b66ce95c5057c04e09b807e15680421b980fa0579c8630288963c68f3a05b83b60d083822d4a17e5ad8aee062894208e8485062c04e09b86e615696b601f808a014804203e841e8b688963c69c8630281be25b85fa18f92d60a4932903ec04e09b86e601f855a0d0815e225808a01483b612981c20ec8b8665190b638b882901fc04e156815e225826e1b9804202280520ed807e12996b6714882a0c68ed20c88c260a28da501fc04e057a0fa1568c0a2258f1a09b8f3a05b83b6078807e961838a21c407f013826e010855a078815e83e8c0a2258f1a3ce816e80a8946025833a0228a8a2ac807e089851e08492d603e87be7a0943e7eb40fb013855a0ed808a03e407f013855a0ed81e2022807e03ed70e1b8407f013826e010808a0c887ea1aa92d60a34043013807e094818a010829603ea2da0e883b60ce808a1548bfa18086f103ec05201f82520a8818a022826e010863e4b1812a1a394925208a3206e9485010c07e094829603e83b6388841e65186e21a78042163808a0ed83ce1a39ed210c946d094c25210440a30218162028425301f80fa09b808606283b60ce808a1b8855a1be841e154860e0c8826a05240fb0ed86f201f80860949912014808a062826e07083b60ce837e1b8869e1a686a61b780fa0589fc20329b1a015a172098e4da67040fb010833a022851e163827603e85421229db1094c07e09b818a0ce808a01482a20a581ba11e84361c4812a1a38872521949228c948103ec042022858e1509dad01fc18a01f808a01483b601380fa0238926662a61a8528c4276988761bc837e09484422b084a6181425301f818a0229d7e0ed80fa8529d926629da62a4805221d89263109946013837e8ad8ac2194418b0ed81730dd8635052c08a384805101fc07e06280fb010815e144407f05c825601f814a02383b61118c3a852a3ce057a7fa02281e603ea00e7fa8e0a01d9ffe063829e3fe8ff2776a122836852e70c89967b987066a585827f3870a1a79f4d03ec15e02280f905cc07e052808e0ed844631da14a8f3815e9fe808a0148172803a0227fa827e01d82d20639ffe3fe8ff2833825222683da20f42532a581ca7b99dda126918905cc07e02283b69fe808e057a14a8f3827e03ec0fa257852103ec15e022819a3fe90068338fda148808a0148d36380a146805407f0ed815e9fe80420229f023809f09010c0fa01084e213b804e02282e605c92d6094969601f425303e808a13881724b583b601386e21aa82e60108622718856e06041730b98646138808a01483760c282529b4880a05c425310f86224b4830a19183720df83b601386e20b980fa13884ee098869e1a9974a1568252033812a11682b110fc64601382e6156812a348430b19183720df83760ed804e1b882e601084e2022805267187f21ac861a6aa85fe15d8b2218888da13c42e71918896057804e0ed833a02283420b986e20dd837e05f86220c287d61a68786121430b0d08c0a0eea2b693680ca2eb84a600f812613c42e703e84e2013808a0ed92d61b886aa191834205f83ba5a5862105cc04201384b21ca817103ec04e532804212c872a53394b62ce94d652c8eca1dd80fa382a25d010c64619880420d0817f4b483ba15d9159010c17e0108c420b988961988ece3018646138804e02280520ed858645d86e20dd8e9a1e9a22e1af99460c28f3a17f85dd05fcbee1984043198808a1a18de600c855619188963b3808a01386621a18c163578452010817e45687e505fc3b6022855216140431a083b62258662022868637986be3b38c0605f91e610f80420b984e201486160c24683225866202286863798ece30184e205783b63cea0ae05b458701383cd0b9c2e62258ece022866201383b61b887a61568cd61618d210b9c08a22582e605784a619186624b496b50b9c66235788963b3833a0228f3a327850e0b946630ed808a2258ece9ad832d191c3b618dc04e1bc4623057808a079461b02280521a681c1150c5420e7880a5a3461702283b66df8b863e346070ed98229cd89f9114c3b60ce808a0c6845117fc08a0149be26bf861a6a945f318b94b5176c18657345333128c66366836d148dfea3809fe512ec93206844a72e58f41112d89a7fb442b357a135103ce063809f75101df8637d9f950fac0de99643db39093590c7c31e3808df27ef431f1859fb90c2c30a1a2849a176430b129848a19142531ab86c9090cafe2a088b1022c896206808a09489c103edaea06d91ea2da8d7d)) (q (ReplayFast.packedGroup 6 0x2e801a000883a010837e00080ba006809a644803e36c9c0a7039ef60129f861269ec603490ce0f0a6a1012c0420dd9e120df800202e801a02699129ee9f9a00f9dca7029c0e329877e86496169a5907a7db889a140401b01080ba0129d36023803e7729d86000805e249a66e18286427849f1e0b083fa01b825e480814625c8ffa407801a0ba80b20d8812d017c04202e8db23298405012c04200f9dca761825e0b3854a02e80b612b84960179f867b18ca633880fe99b8042784803e7729d8605180ba0ff8db2000804e4cc84ca123804a190869e0cd404b0109f5e00092027c783fa0b0915240381ea0e6832a43a9d5500fc04202e803e74d804a07882cd037c5ee41e404b010809a05880027029c0e12b84967e19ec6329939a0379a2217e8ce299b86ba1ad8352347a446823870e071403f01080ba0ff8002032808e04c803e05880a20409f8623f804202e803e05883fe02881027e184e601241030108002023a5ca0cf80ca04c8b567029c0e1269ec6178a6a2936895a21f99c1012c04202e8002023a5ca0ff80a20cf80ca04c8b5636c9c0a7038ca64e688da23ca4420be8b2240d870e0129c7e8d88e2a123403f02e8042000808e97280ca04c8b567029c0e0b3803e0cf81027b1849a7e1877e43d410315a90cd02ec04279d80ba04081421289d3603284660109c0a70396ee7e1849201a41430108466042836e04080ba0009c0a70381aa0509ec603783ea05380a21e085fa74d809e02587ae0a29f6e4c783420e0934a4b98b5220d414f0faa4da075814e8b6898a714414301081aa11980ba0509d3605d9a8d050c042119810279da1ba80d814105dc04206a80ba0db846605d9f5e0fc810a04080027029c0e053898a92d41770108766202817674d80a29369a8d06ac042119810a0db810202e9e7636c856a15c9ec67d7880a05d9d36028a4da06a906241283ee7db98b210141ab202804e1698fca59541770a28439053c1760ea81dd040c04202f40bb01080be0109dca02e9d3679d814a042804209984a202d854a36c8142411904a853908e04085c67b18406010880a03f9f5d050c04237283ee7e198b27db40bb01080ba02fcdfa7de40bb010814a042816a7729e7600080ba7b180be1228102418904a0fb96aa7db40bb010814a36c8142101406b07e9ec5019c89a1c64003010800210180420009f9601a9ec601981c274d406701080ba77280660009f9615281a901ac04201980ba77280027e5854a3389a961059d3679d84a2529406701080027e5836e02e9dca01a9e76042846637e84067de82a20139d3612880667b185667d7880a0e7965662ea3a61474067010806a79d84660009f9637e9f7a0a89d3601984a2101825606b85c901ac0ba000806a0538595070c04237ea6667de414f01080027e58dfa1019f7a139a66602e82a501ac0420008416101400301080027b1814e10580427e1804205380027b181c20b3822e010814e0009ec607082ce02680ba772836e74d84ae01a85827d7851e202839e013965501ac04205380027b181c27bd9d3602e82b601a82ce026836e7728de27e7804e3df9f5e147854101ac04212b80ba77280b6054852e09589ba2978a5a07ca0e24049f6e3fa806a13541c333b856e82485626a5a6a9053c0420009ec61348109000c04202e9dca000814e79d810a11981ba0709092019808274da58e7db41c3010880a7e79f5e15d8429053c14e000c04202e9dca14e80be7e1899641b901609581c27bd815207c89ba1268cc615382ce042809a853908a3fb906283d82aa7d782060a89d367e78f7e06e85c612f83c634a80023758c3a08442070108225070c0427e181c274d820608bc2a2089ce0a7de420701080ba772899641b901614e80be0959d86051864e07a89ba0e79f5e15d8de23df9f9d070c04203c80ba7728996418904a0a981c22029f5e15d85623729e75070c04202e9dca265a14e422849a14ea62d02ec04209582060a7829a74d82ce07082264f087aa19589e68248cc27e19f5e7b184ae20280ba14d8461089c042081829e74d829a761805e11982567e5840632984167b182260d9a66e784422712580ba14f8761081c0420819f7a37e8e0a7e59f86335824e01082067de8e0a7e188f20ae81ba01082067de81c20138e0a7e188f20ae8dfa7e58fb23dc8fb60108e0a7e18ca2027a5723d480420a59d36027804e0db9c0a870a4e67848b4e43983663ec82260e99c424b7832d081c0427de8e0a7e18dfa7e581c20139c0a3ec8fb68378f727d7880a572820608b821a0858f9508bc752136870e217422708281fe19c87221f14213010889a22b886a7db41e3010849612b9ec65a59f85070c0427e7418b0138fb505bcb02090415f4f98282176414b0108465022c042042407f2d4a51a196404301f804e010808a62e80fb17c862e03bc5ae52940af05480ad022c04e0e8407f01384f5014c04e88f4043010804e156808a0c8970e0e8404309f8052010808a0a29ce5) (ReplayFast.packedGroup 6 0x22814a05a81ba95582a208987120a482fa2a1803e06c8112010833e04a800a447867a0df86d213ca6a24bf863213640df05281ba95582a208987120a4803e06c8112010812a37a8d2218c800e1369a3e4bf406b499891a65d8069035cece05d40d319a930902fc14a32a83a902ec14a998808d02bc2a602b40b72b1856a02bcd1a065404b1438019010c3420ed40030f6803e02f8002012829218c8d06034810207280420a680ba13980ae02d40d30a88041012c04a00f829218c809b16e82cd012e692348804a021829604a811603583b5012e692012809a4e690f610581a6337888e0ef404b00f80be0348afa24682660128ce2197a07e9da81c60eb40d30348342035c35a09140d300f80d649980be022804a5a580d20ee86c63dea575035c1421288131034cc0a597835a62e970502fc3c60c486e606e989e00f82a20c483ce16e83a603588720b480be179848a03480dd035c3a603592760b483e209440d721c81a60a88086179867204580d60eba2de24343130f682a204a83de00f817a3428d220a4810a18c85ba29183110f7c12a03b89190f6c3da00f43cf627803e0f3a5561ec81890f6c5be06543cf0f381c90f1d89e0f1803e0f3cfc201243c762781ca00f43b721c87910eac14a97e808d0e8c87e05e439f341803d065c18e065439b1ec801901bc2420a4404f013806d017c04e017406b01380690e5c04e11d439301384a9061c04e06142f701382f5096c04e096418301381810e2c04e66d42bf01382bd0dbc04e997436b01399690d9c04e371435301398a50cdc04e2fd43330138c810cac04e7cd43270138d590c8c04e55b431b01387e90c4c04e5be430b01387ed0bfc04e99b802611186420d49c7e1bb42eb45d803d0b9c226266810d016ca7a01690250b4c04e49442cf013947d0aac04e574415f89f8291038c12a05e402f013815d001c04e03880063ec802d0a7ca1e2754293013818e572428f01395c50a1cd0e00f428387ba03103bc18e0a0804e06395ca0a1956e3a1817a2d08d023d7827e21e803e8948b4646e940a4469d0e03b93410a1c04e06380fa52d804e62e85be4d0428309b85aa00f427f01395bd09ec04e5024277013959109cccb236642630138ee6291825903ec04e03e417b05e934609883e6578417b579804e18e826205e95ee57882725479d0e229427316b826105ec26257995e20f9934601395e20f582723d694820d0939e3ec959605e95ea1cc826505ecc0a2ce8f5a6ba91f645ca55e5758be605e806207c81f62eaa15e077427322995e1063c5ba00f40f7168803d03bcd0a29380f500fc27203b804e00f94ae09c94ca0f383e662e932900fc27253283de013827253294b209d94d689583d651991ee45391ea4368e8a1dd8eca48a83e64caa15e2e583862ee94ce15e8b3a89f840a38d86ea00f8fb2063427709c94ca0f794ca09c827652983d65199d0e09e427716b827301394b509bc04e5464267013915d098c04e56d415b0138159073c04e073425f01395b9094d21e28e9219093ca3a29195d5091c04e1bb42430138ad108fcce63754043010840d08bc04214c4227010836d084c0429dc4207010839107ec0420e541d301081d107dc0420c441f3010881507bc0421ff415b0108159043c04204340c301080c100bc04200b41eb0108859078c04221240730108071072c04207d41c7010a265070c04214941ab010a405067c0420b3419b0109e0d064c04279c418f0108f4905dc0423d441630108f45054c0423d3414f0109f7d051c0427e241430109ac104ec0427c641330109959042c0427dd41030109d3103fc0427e340df0109ebd02fc04279b40bb0109dc502dc0427bc40b30109f91023c042142406b5cb806901dc33e015406f85083261b8406b1438bf5018c7b2022405f14684ce3ea404b010819d00fd4c653394b24a894d1006c04e3e9400301380427e7801a7e58002202a0de7d7400300f80024d0403f010805e010801a7e5806200089e692e8a6e251889a01a9e76042846600f87aa09189860da804901ac042018801a7e5806a0919d36139841901ac04201880020069f967e7a4ba0b3898673a9ec605886567d79ef614a89e6251836e01a827274d8262028406b01080620069f9607b828a74d40630108191017c26a772404b59e9f6d00fc04233b9cea4f0823d006c04202f804200f9d3600680020a2932900fc04201280ca00f82ce36c96ee101404b010803e0b39c0a703806a0109dca7bd8d3a0068cca5ab403f010801a02e84e6761804a7b18cca0179dca9d9825e05190623fd803d017c042023a7ba7e68002072a5ca23e88e60dd9f6e7848ac209f82fd012c04202e8db2000889e101403f01080ba063819a01d89469769f6d006c04200f9dca02e8002006804a74d80b609984ae4809f86139882e329a66e7bd864278483f6054a1927c78062037404b01080ba006809a00f9dca0ff8db2000804a11f813a7b1849a7e184e623f83327de82864ea404b)))) (q (q (q (ReplayFast.packedGroup 6 0xf85b60a395c2636829107cc1f22d4822107cc7b207c9fd2261819d07cc7b22f9883207c422307387b206e819d058c0622f9816209483120f186767f4416305880d606fc7b207c81be06741f38f38061058c0621ec81f290f8161049c7b205880d7035891903fc19a03f9e261899e91046c2160ac40bb0d0822200d80ba9f483820c19a3233480ad02ec34208881260469a321d283b6015888e02e43d703883d5080cb8e2ec8175057c34605741c372981c202b820201543d70c2824d0f3c982031434b022899a02342a703881160a98c5a910834a09143cb05a9a310f0c0ce04d434b021834a175812e06943ab1cc80f509dc2162fe40f7569827603d42df1ec816109dc3e609d41430338b2205582c903dc14254580f609d41d33a6834a10887de197838e1b281d20ee821a6bc42630698055093c1ba0654143093947a08582762fe814255a424f56983d609d423306e83a9083c21a0ed41f707f83b5070c20e02b415f0938b21050d5a60f984ea501814210995a607095a20f382920f58e8638e947a91ea6f20d082de0988319050d5a6414815e56983d651e834207d959a0c6823245a914e050803d0c6c036038838107dd5a60f5947a0d0867e0f2831a24681f5057d5a607095a22c9867e0b783e250183c20f5947a0f68e36643913a46b815d0f6c7b203581c60c643c307095a25698bc6569829200f842e55541c319f95a60f683e250181b3850832d04fcbe20d0a0fe8508b5229e8abe645813e0708ece0359d5603080c60f081b1070c1c20c643db56984262f383ce00b924a0f883d6501947a0d08b520c383820a4811e04480e200f8042343821a4e18a1e56743cf1d784fe0d095a60f9807224683cb0f28ed90c6c3428ad83ae08583190f2c7e208583b908ec23a8ab43c709483122ae43c308d80dd095c3a227f415709581550aec2561fd412f095812d065c2ba06542b30ac81950adc2b6065430b0c281950c0c30206541230488195045c11606540e3038819506ec1ba06543bf29681950a8c2a2065421f0878195085c21606542970a58195082c20a065420f0838195086c21a06541ff07f8195069c1a606541130448195047c11e0654203080819506dc09e06d41871ce81850b5c66e0b543ab1ec8c350dec89a21b4367226886505ec90a05e434f21581790cdc8e205e431723981790c4c84605e430b29881790c0ca5e05e42fb23a8179048c12205e42e323581790b2c8ce05e42c723281790afc8c605e42af21481790a9c90205e429b23c81790a2c8de05e426b23b8179045c11605e411b0468179049c12605e42532d38179093c88605e4237220817908ac33a12341eb3a484c1074c6ca1b48a8d035cbe61ec80d506cc51a12d817504ac2ae06540df3018e962c8403b024803a0378cbe8daa57285082e1037c03a02480de32da2e6855833a04a87ca01340df00e80de21083762af40df00e8092037812b04a81e9037c03a4dca30d00ec63600e81d202480de07a403b074a58e02487c2210990695c88e6233863609189922d3800a29e895a00f803a045822a14581b24bf422b00f925e4bf8a3a49d403b5f9812e00e85e9074c09232fa5728da80d224941b306c995622e4053014863506dc98685541b305e824e28d95f9050e3720a441334aa829103bc36603ac1b60a440271328025025c336246845d011c25608d40372d58179009c08e0228c3e3138c6631781d2011809600986d612d80365da80ee0a8818a03a40ef07480361658c4e04c870601182b600dcc3e3138c66009808e0118216022825231784b61b5809600d80eb653a3820e940373198c5e0228c4e12d8189009c04600d80260748c6602385e60839a120ad403701181d2023808a263802602581323538c6617981b2069822a2998d660914027022808e3138c6631784b6011813207480ee26780260c282be166829a08780e9009c02600d834e0a240ef2a181320228d4a35380ee0c28c0a92f40ef022808e3138c6631784b60118132074859a0a6821e08582be09a80eb00688ba7ed40973198c5e0228c4e02380ea12d80ee011803602582c604c81d200681420a2c2160ed41430c282be164859a7f59a2244840ef022808e03a82ca3528a863538c062ef8c4e3198c5e25e84b62fa830203b826503ac08e01181ba3138c66074808a04c808e02580460f2859635385e60699a1203a822a00fa1ce05080ee091837a0c382b65e18912299426b06e808d011c08a1f3808a0238c663178c4e011818a022819635381d20a2952a0c582690a2c08e04c82a60228c660748c3e094857e1c981960d9828a75142a7022808e074859609492d600f426b09a9dd504cc1d2023808a04c83c2094c7ce9554143313a1ce07241333178c4e30f8c661dc808a0a484b6006803e8738d06040dd661289e9503bcc5e3198c4e12d802d037c14a06e81b2022816a08982a295580de04083a619c83b604580ee246844d040c0de052808a05a81b208983a619c817d037c0de) (ReplayFast.packedGroup 6 0xbc05a2a18a7a1f4802d00acc5a00080a6016974a45d92b605b803a33e802a0f0823500ec00e00e8c5a029804900ec7b200e404b012845d00ac3724ad800200380a60168cfa0508236031834a26687b20ac818a1d080fd004c002006803e029805a00980125d2917600a804e09181620dc805e0ce816d017cb2205082ca69180c60878e1d013c05a006803e004917600080a6009822a2a0805e023804e16780ca07a404f016801a00f91765d2800200380a61f680e685580c6013405f016801a00f91765d2800200380a626697860bb80c6164804f09482ca2ca402b029802a1ac8e92151848d00ac0a60cb82460dd9096123810e60082e69554013000801a00380a60168026100848e00a8b163a4a76a1c19312004402b0168002006802a0298026100848e2a0800e02980961178566062891a00b808e395a57239e96a62a985d100acb0e00280961aa832d006c03e00080a6016802600a809e963a1560318a7a0be82c601a805e100848e01d8b121008a7a419a04a301800a11586360cb869e38c81aa013801901dc69238a8e1a07e8aae091a21e0cb405f0b182fa016802646092d68738226022848e01784c601d8b220128e1a95c817501dd1822c785d6091815e01d406b00a8002029809e8558a7a963803e0168c5a33891824b5891a336806a0628f769ae80d695c807e091409f06b80020298d160b1829a0be82e6016834a00a803e00080a633892d6246806a0628f760358be6037402b00f8002029805a00a809e02480b6035806a4b540df1f684c615c84fa037865a09140ff006845d039c39a11740d7000805a052808e0bb857200440b70278092023856a004c01204a40a732b8ca200340530599a31000c00200f402f0229786023401f192832d000c5be00780020c5833601682e9007c002007834e0ab8a7a014803e0c0830a0cd82be0c5828a016802e009943a029895a74fa57236681a100bc02e3028c069888356060836e71240a729e943a25682460c3832d007c052000830a0cd801e0299bfe05f40a701480020c2801e029a45e6ff821230e81c62c4840200f80020c083360af83160a2805a50e81ca052808a61781a682481061128b220c98292067831d007c052000830a0c5805a03e806661781b60458c3a0078481019c0b6023401f100801e039a7b60c680660354053000830a0c5805a32d805203fa155045c6b61aa831a0ee83a5014c0020c2a1c200f83360af83160a2805a29e8052045a5ee0628b12092831a2568245045c42600f818a4c68d7616e825d03fc022027808e05280b699d406702281d6088402f256a645000c292000805a340802e04580660ae80c60d9988a32d80fe115867a05282a20ba869e068c17e2af8245067c2420684053398805100bc02e016819e027808d067c11602240d719e858900bc092027802e01681e205280ae0ae9a1a087a67500bc02200b40030358002029802f045805a00b81a6052402f045802d035c0a625f8aae0d9406701681e1000c0a6045800200bc05a07880d5000c0a60458066016819e261985e62c82a20d980c6089808a0ba8c3e137856e15981e6147802e11a800206c83a500bc0561278395000c0020e9a21e00b419f0298116051c05a052411732b83cd042c3520b340db09b8dba0aa40d7052808a02783c902ec10a3828dfa051405b016a14902ace0202c405b01680da0ff80d632f80aa031a36a0c380fa0d080ba0c640db03e80d68da805a0c38cbe02a80c60ff82920e282420b383e6038831a72981c20d18261034c11a08581a621c82b60458055016c1ce035a36a32f80aa0318252002805a03482462e582fe0ff83a60d683b207d83ae1ac80da015417f06281f209940d708f81ba03580aa0ff83a607f8b1e077820a0ac80ae1478982999819e0c9817e07941df0ff80aa08f8b1e07d8af606e800a32f805a0ed820e01582160e381de260985a08141df067817e077897e2f7819696f800d07fc0d60e9823e06e80aa01683fe07f8afa09381f700c81f5093c05a02a80d608f81ba07f8afa0e983fe093820a0ac80ae04189821eea6662ee819e439817e06281e5093c0aa03583a60ff889107fc3a600283fe09382de07f88910b7c2b202b83c20c2424f033820a02b42230e98396088851d08fc0d607342070ff87ce1ec850e062823e11740d7035820600f85be03840d719a820603d83fe09383460d0833e1e080d601c82de109825a1cc82ce0f4830a06540d70358189093ccbe02a81620d7420732f80aa058820508cc3d20b342070818379088c20a1d342079eea66e752420306e82b107cc03e109829234197a5068c8060b3414f062845d042c10a37d814d049c5c216c826d018c0621ec823208081ba049998a05241270938063018812607c84e685282062f987b28f384ba1cf8cba0ce891a02b81a297c41f31ec81be06e814906fc5be00f41a3132850e0bd416300d8b520de40632f987b201881be08081a207c816228384468528d8a06e8456)) (q (ReplayFast.packedGroup 5 0xa340170198bda0a4801e45b91920e78e0d003c00e46b8015007c04a0a3401700fa6c20a4400f4268d6e1098efe00780f5002c00e32781ae8a58d1600f81be29ea38e338800a19a80be0a9818a4b5400f003818a005400f0a4803e341800e0cb866a0628101005c03e0a48d0610980161b4809611580aa803401700f8636091860a19b866a1928015007cec61cc806635d8ef9003d98a00b800e007803200f81be010860a0098246005c67e0054043007832e1158e9a056403319b8171007c6a6007402f662837e0b58636091860a192867e00c400f0038c0a0028636011802d003c00e00b824619f8636192866e182998a00cc03e005c292341818a0069e2a7a59f4a01e82c200ca00e32a809201d8a8a35482f27c0901a1bf801500cc42635d80a500bc03e009d98a02f8112047829602d8042009400f0458086662800e02580e5003c0b600c83720dd8116021998a19281060338b22055800e0b882da0288056010816a0228caa01f802e02e410729e8092039c1060224033045808604b8032039411766280bd02ac0aa1ce8d76019410f1708065041c16a03940ff09580c9014e7d600f400f003805103ec00e0ae40f30039a19039c00e68c40e30039605037c00e55d40bf00380bd035c00e54840d30038391032c00e22e40c7003827102dc00e08b40b30038ac902bc00e49740a70038331027c00e271409b003a471025c00e94d4093003a4e1023c00e653407f003a5c501dc00e366406f003941101ac00e57c4067003825d018c00e57e405f3b280f500ec03a0c8404f0c698ae0a4404b3038b3a0a4403b89580f5003c1be003402f03d8426096873208c402b38f8291003c00e00a80621ec81ba00081ee19a814900ac00e0c2803e34280fa10983be28381ba063802a03c80ae085802500ac27e0a3828296c40270a48242026400f00380f9006c2920628d0602c401301b82cd003c20208781da0048292003801a1ec818a109a7ea0e282420e98bce522829e0f5401306e8119003c01a32681ba87381ae84a8cde003802606583a60488011009c0360388179006c1ba05189a9003c002016803e006800e02480b645d40130859802034400f000801a003803e0168026004802a33d802e4c4806500bc05a00f801a004802600a846e00e847200080a600b826a058813500ec00a0cb402f000801a029803e0048c52016802600a846e00b8cf211c8cf63168b22012808e00e8056069837204b404b1f4803b0cf8245) (ReplayFast.packedGroup 4 0x1896b62ed800e49a801e006d16a45382922c98051003c0d200180de005806e0d080f65ad838621c83ba02b800a109a14211585f61cb85ce5c7807204f80e23df9935001c0d2005806e01880ae002842609d80f6035876e00680e28f091f645c800e5ad8bb62ee801e0308005007c06249a80b2450a12628380fd003c0ae0038342076820a086806a01396e61279269006c27607440170f88061003c0220d081f5002cee6000c00e33f8002109800a0a4818a00980660a38d762f68a3a455938680892ba45b832238f8e8246484560aa8f6e1b48db263583a5003c002002817d000c18e00384260da801600080c6353805a32c809e0038426002801a1998029006c07e2b08af22bd82520a4818a02380fa03c828680480da0878a09005c00232c807e027814d000c01a005809e000401b03d8032027800e0268426006819a061862a00b8191006c03e027801a109800e02780320108ef21cc825a0198a3a007916a4458056011818a7f9405700c809e0629e95011c06628e803e12886120209056825829238e92ba20f8ade34f40433248c8e7a1403337d8015000cdb2000814d00ac02a115402f1878139005c016009c4260ea8265005cd6e10980660058a3a))) (q (ReplayFast.packedGroup 3 0x3d828e2f28a3a000810a03a400300180f60a38a3a2f28f5a03b800a09e834203d828e003827e00583a200d8c0200082d29b7801a09b823a2e58bae2ee978a2c884b60ca8151006c00603d828e28e8bca04c401700180f60a3800e09f8bca849916244fa3c2895826e0c8801600180f60a38bca849916244fa2260a440173e082cd003c0062f2892268a400b00283620e9400b001828e28e8b3e959916244f800e09b805e0028b9a09f400f8f080f5002cf8200e4007019810e0028426005806e00181b2034800e08680ca00180de018926a0069141003c0d200180de005806e) (ReplayFast.packedGroup 2 0x3e16e8012001828e00580020aa87de635835a0ee800a36c81da92c800e09f4017001828e28e8bca0c882922ce915645a914e014400f3d78126086400b001828e28e8bca449916201240030018f5a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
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
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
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
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2003:=zu 38 0 [39,34,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2832:=zu 54 1 [50,38,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3163:=zu 61 0 [60,57,53] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3177:=zu 61 0 [57,45,29] (by decide)
  have Z3178:=zu 61 0 [53,45,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3193:=zu 61 1 [60,53,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3204:=zu 61 1 [53,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  intro h14 h16 h22 h24 h56 h64 h78 h84 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35179 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 5 4 (by decide)),(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u24 Z1627 24),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [29,51] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z164,(zb 33 1 (by decide)),Z164,Z164⟩,⟨Z1140,(R (R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u124 124),Z1140,Z1140⟩,⟨Z1883,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),Z1883,Z1883⟩,⟨(R u56 Z2645 56),(zp false [3,17,51] [] 0 0 (by decide)),(R u56 Z2645 56),(R u56 Z2645 56)⟩⟩,⟨⟨Z329,(R (R (zp true [7,13] [32] 0 0 (by decide)) u14 14) u78 78),Z329,Z329⟩,⟨(R Z1305 u93 93),(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2046,(zp false [6,17] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R u56 (R u24 Z2853 24) 56),(zp false [9,24,29] [] 0 0 (by decide)),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨Z495,(zp true [37,62] [32] 0 1 (by decide)),Z495,Z495⟩,⟨Z1474,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1474,Z1474⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3181 u64 64),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 15 3 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R Z932 u84 84),(zp true [11,31,35] [] 0 0 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1756,(zp true [25,31,61] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨Z194,(zb 41 4 (by decide)),Z194,Z194⟩,⟨(R u24 Z1156 24),(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1939,(zp false [3,18] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨bk49.2.1.2.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z348,(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),Z348,Z348⟩,⟨(R u92 Z1335 92),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u56 Z2065 56),(zp false [6,53] [40] 1 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨Z2962,(zp false [17,18,39] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R (R Z1545 u14 14) u22 22),(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨bk43.2.1.1.2.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3205,(zp false [24,39,53] [] 0 0 (by decide)),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z986 u84 84),(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [26,37,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.1,(zp false [39,54] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 53 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1192,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1192,Z1192⟩,⟨Z1981,(zp false [3,51] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2769,(R (zp false [5,24,63] [] 0 0 (by decide)) u64 64),Z2769,Z2769⟩⟩,⟨⟨(R u16 Z368 16),(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1371,(R (zp true [14,21,41] [] 0 0 (by decide)) u22 22),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [9,33] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,30,63] [] 0 0 (by decide)) u64 64),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1579,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u84 84) u93 93) u112 112),Z1579,Z1579⟩,⟨(R u45 Z2312 45),(zp false [20,51] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3250,(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 26 0 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨(R Z1067 u22 22),(R (R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,(zp true [31,35,37] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨Z2575,(R (zp false [53,63] [40] 1 0 (by decide)) u64 64),Z2575,Z2575⟩⟩,⟨⟨(R Z294 u78 78),(zb 59 5 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2006,(zp false [5,29] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2807,(zp false [6,29,30] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [21,62] [32] 0 1 (by decide)) u22 22),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1403,(zp true [14,26,37] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2205,(zp false [17,29] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨bk45.2.2.2.2.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1604,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1604,Z1604⟩,⟨Z2329,(zp false [24,39] [40] 1 0 (by decide)),Z2329,Z2329⟩,⟨Z3319,(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 6 2 (by decide)),(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.2⟩,⟨Z898,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z898,Z898⟩,⟨(R u92 Z1652 92),(zp true [22,31,62] [] 0 0 (by decide)),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨bk49.1.1.1.1.2.2,(zp false [29,54] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z172,(zb 35 0 (by decide)),Z172,Z172⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1887,(R (zp true [41,47,61] [] 0 0 (by decide)) u112 112),Z1887,Z1887⟩,⟨(R (R Z2675 u120 120) u124 124),(zp false [3,18,51] [] 0 0 (by decide)),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z333,(R (R (zp true [11,13] [16] 1 0 (by decide)) u14 14) u78 78),Z333,Z333⟩,⟨Z1313,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1313,Z1313⟩,⟨Z2050,(zp false [6,20] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2893,(zp false [9,29,53] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z505,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),Z505,Z505⟩,⟨Z1481,(zp true [14,37,61] [] 0 0 (by decide)),Z1481,Z1481⟩,⟨bk107.2.1.1.1.2.1,(zp false [18,24] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3188,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),Z3188,Z3188⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 3 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z941,(zp true [11,31,61] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1771,(R (zp true [25,41,47] [] 0 0 (by decide)) u112 112),Z1771,Z1771⟩,⟨bk113.1.1.2.2.1,(zp false [30,57] [46] 0 1 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 42 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1161,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z1955,(zp false [3,24] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.1.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z352,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),Z352,Z352⟩,⟨Z1342,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1342,Z1342⟩,⟨(R u56 Z2069 56),(zp false [6,57] [40] 1 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨Z2971,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2971,Z2971⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1563,(R (zp true [19,22,61] [] 0 0 (by decide)) u84 84),Z1563,Z1563⟩,⟨bk107.2.1.2.1.1,(zp false [18,57] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3209,(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 23 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z993,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z993,Z993⟩,⟨bk107.1.2.1.1.1,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u112 112) u124 124),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.2.1,(zp false [51,53] [40] 1 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z269 u14 14),(zb 55 3 (by decide)),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1986,(zp false [3,54] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨Z2779,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R Z1383 u28 28),(R (zp true [14,22,47] [] 0 0 (by decide)) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,(zp false [9,53] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1583,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u112 112),Z1583,Z1583⟩,⟨bk109.2.1.1.1.1,(zp false [20,54] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3261,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1090 u93 93),(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1869,(zp true [31,35,62] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.1.1.1,(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 61 1 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1260,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1260,Z1260⟩,⟨Z2020,(zp false [5,39] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2833,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2833,Z2833⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [26,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u92 Z1442 92),(zp true [14,26,61] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk43.2.1.1.1.1,(zp false [17,33] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z786 16),(zp true [7,35,37] [] 0 0 (by decide)),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1608,(R (R (zp true [21,28,37] [] 0 0 (by decide)) u22 22) u93 93),Z1608,Z1608⟩,⟨bk45.2.1.2.2.1,(zp false [24,54] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3325,(zp false [30,54,57] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 9 3 (by decide)),(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.1⟩,⟨(R Z906 u22 22),(R (R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [22,59,61] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z180,(zb 37 1 (by decide)),Z180,Z180⟩,⟨Z1148,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨bk45.1.1.2.2.1,(zp false [3,5] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(zp false [3,24,39] [] 0 0 (by decide)),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z340,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),Z340,Z340⟩,⟨Z1317,(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1317,Z1317⟩,⟨(R u56 Z2055 56),(zp false [6,29] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z509,(R (zp true [7,11,19] [] 0 0 (by decide)) u84 84),Z509,Z509⟩,⟨Z1490,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(zp false [18,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3195,(zp false [24,29,54] [] 0 0 (by decide)),Z3195,Z3195⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z959,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z959,Z959⟩,⟨Z1778,(R (zp true [25,47,62] [] 0 0 (by decide)) u112 112),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.2,(zp false [33,53] [46] 0 1 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 47 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1167,(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z1965,(zp false [3,30] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,51,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z357,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z357,Z357⟩,⟨(R u92 Z1346 92),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2088,(zp false [9,18] [40] 1 0 (by decide)),Z2088,Z2088⟩,⟨Z2991,(zp false [17,24,57] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z565,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),Z565,Z565⟩,⟨(R Z1571 u78 78),(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk45.1.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R Z3234 u64 64),(zp false [29,30,54] [] 0 0 (by decide)),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 24 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u24 Z1001 24),(R (R (R (R (zp true [13,19,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u84 84),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1849,(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),Z1849,Z1849⟩,⟨bk113.1.2.1.2.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(zb 57 4 (by decide)),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u24 Z1206 24),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z1990,(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),Z1990,Z1990⟩,⟨(R Z2783 u120 120),(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z392,(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),Z392,Z392⟩,⟨(R u92 Z1389 92),(zp true [14,25,37] [] 0 0 (by decide)),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2195,(zp false [9,57] [46] 0 1 (by decide)),Z2195,Z2195⟩,⟨(R Z3047 u124 124),(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z750,(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),Z750,Z750⟩,⟨Z1587,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1587,Z1587⟩,⟨bk109.2.1.1.1.2,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R (R (R Z3311 u112 112) u120 120) u124 124),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3311 u112 112) u120 120) u124 124),(R (R (R Z3311 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1126,(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨Z1875,(zp true [31,41,61] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.1.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z310,(zb 62 0 (by decide)),Z310,Z310⟩,⟨Z1278,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1278,Z1278⟩,⟨Z2029,(zp false [5,53] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R Z2837 u120 120),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z474,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),Z474,Z474⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨bk43.2.1.1.2.1.2,(zp false [17,51] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3153 u93 93),(R (zp false [18,51,63] [] 0 0 (by decide)) u64 64),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1618,(R (zp true [21,37,41] [] 0 0 (by decide)) u22 22),Z1618,Z1618⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [24,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3351,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z927,(R (R (zp true [11,19,47] [] 0 0 (by decide)) u84 84) u112 112),Z927,Z927⟩,⟨Z1731,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1731,Z1731⟩,⟨bk49.1.1.2.2.2.1,(zp false [30,33] [46] 0 1 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 38 4 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u24 Z1152 24),(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨bk109.1.1.2.2.1,(zp false [3,9] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.2.1.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.1,bk49.2.2.1.1.2.1⟩⟩,⟨⟨Z344,(R (R (R (zp true [13,21] [16] 1 0 (by decide)) u14 14) u22 22) u78 78),Z344,Z344⟩,⟨Z1327,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1327,Z1327⟩,⟨Z2060,(zp false [6,33] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2942,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),Z2942,Z2942⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1523,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1523,Z1523⟩,⟨bk43.2.1.2.1.1,(zp false [18,39] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3201,(zp false [24,30,53] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z981,(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),Z981,Z981⟩,⟨Z1782,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (zp false [33,63] [46] 0 1 (by decide)) u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 47 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1188,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z1975,(zp false [3,39] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨(R u56 Z2745 56),(zp false [3,54,57] [] 0 0 (by decide)),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1352,(R (zp true [14,19,61] [] 0 0 (by decide)) u84 84),Z1352,Z1352⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [9,29] [40] 1 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨(R Z2996 u124 124),(zp false [17,29,51] [] 0 0 (by decide)),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,14,28] [] 0 0 (by decide)) u93 93),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1575,(R (R (zp true [19,26,47] [] 0 0 (by decide)) u84 84) u112 112),Z1575,Z1575⟩,⟨bk45.1.2.2.1.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,⟨Z3239,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z88,(zb 25 1 (by decide)),Z88,Z88⟩,⟨Z1042,(R (R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u93 93),Z1042,Z1042⟩,⟨Z1856,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u93 93) u112 112),Z1856,Z1856⟩,⟨bk113.1.2.2.1.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z285,(zb 59 2 (by decide)),Z285,Z285⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z1994,(zp false [5,18] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨Z2787,(R (zp false [6,18,63] [] 0 0 (by decide)) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [21,26] [16] 1 0 (by decide)) u22 22),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1393 92),(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2201,(zp false [17,18] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R Z3076 u28 28),(zp false [18,24,57] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,28,31] [] 0 0 (by decide)) u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1591,(R (R (zp true [19,41,47] [] 0 0 (by decide)) u84 84) u112 112),Z1591,Z1591⟩,⟨bk109.1.2.1.2.1,(zp false [24,30] [40] 1 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(zp false [30,39,51] [] 0 0 (by decide)),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z141,(zb 30 0 (by decide)),Z141,Z141⟩,⟨Z1130,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1879,(zp true [35,38,41] [] 0 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,9,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z323,(zb 62 3 (by decide)),Z323,Z323⟩,⟨Z1296,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1296,Z1296⟩,⟨Z2038,(zp false [5,57] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨(R Z484 u14 14),(zp true [37,41] [16] 1 0 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.2.1.2,(zp false [17,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3177,(zp false [20,29,51] [] 0 0 (by decide)),Z3177,Z3177⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [11,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1622 u93 93),(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [29,33] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3372,(zp false [39,51,54] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 5 5 (by decide)),(R (zp false [39,57,63] [] 0 0 (by decide)) u64 64),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u16 Z1628 16),(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [29,51] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z165,(zb 33 2 (by decide)),Z165,Z165⟩,⟨Z1141,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1141,Z1141⟩,⟨Z1884,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1884,Z1884⟩,⟨(R u56 Z2646 56),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u56 Z2646 56),(R u56 Z2646 56)⟩⟩,⟨⟨Z330,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z330,Z330⟩,⟨(R Z1306 u93 93),(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2047,(zp false [6,18] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨(R u56 (R u24 Z2856 24) 56),(zp false [9,24,57] [] 0 0 (by decide)),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨Z499,(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),Z499,Z499⟩,⟨Z1475,(zp true [14,37,38] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk107.1.2.2.1.1,(zp false [18,20] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3182 u64 64),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 0 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z933 u84 84),(zp true [11,31,37] [] 0 0 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1768,(zp true [25,37,41] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.1.1.2.2,(zp false [30,54] [40] 1 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 42 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1157 24),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1943,(zp false [3,18] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨bk113.2.2.1.2.1,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z349,(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),Z349,Z349⟩,⟨(R u92 Z1336 92),(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u56 Z2066 56),(zp false [6,53] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨Z2963,(zp false [17,18,51] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1556,(R (zp true [19,22,26] [] 0 0 (by decide)) u84 84),Z1556,Z1556⟩,⟨bk43.2.1.1.2.2.1,(zp false [18,54] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3206,(R (zp false [24,39,63] [] 0 0 (by decide)) u64 64),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 20 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z988,(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [26,38,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.2,(zp false [39,54] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z244,(zb 53 5 (by decide)),Z244,Z244⟩,⟨Z1193,(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1193,Z1193⟩,⟨Z1982,(zp false [3,53] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2770,(zp false [5,29,53] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨(R u24 Z369 24),(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1377,(zp true [14,22,26] [] 0 0 (by decide)),Z1377,Z1377⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [9,39] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,33,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z618,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z618,Z618⟩,⟨Z1580,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z1580,Z1580⟩,⟨bk109.1.2.2.2.2.2,(zp false [20,51] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3252,(zp false [29,51,53] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 1 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1071,(R (R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1071,Z1071⟩,⟨Z1864,(zp true [31,35,41] [] 0 0 (by decide)),Z1864,Z1864⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z295 u78 78),(m.conC 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u24 (R Z1222 u22 22) 24),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u24 (R Z1222 u22 22) 24),(R u24 (R Z1222 u22 22) 24)⟩,⟨Z2015,(zp false [5,30] [46] 0 1 (by decide)),Z2015,Z2015⟩,⟨Z2828,(zp false [6,29,51] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [22,37] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1404,(zp true [14,26,38] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2206,(zp false [17,29] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨bk45.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1605,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u93 93),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3321,(zp false [30,53,54] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 6 4 (by decide)),(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.2.2.1⟩,⟨Z899,(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z899,Z899⟩,⟨(R u92 Z1658 92),(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk49.1.1.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z174,(zb 35 2 (by decide)),Z174,Z174⟩,⟨(R Z1145 u88 88),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1888,(R (zp true [41,59,61] [] 0 0 (by decide)) u124 124),Z1888,Z1888⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(zp false [3,18,57] [] 0 0 (by decide)),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z334,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z334,Z334⟩,⟨Z1314,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1314,Z1314⟩,⟨Z2051,(zp false [6,24] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨bk49.2.2.2.1.1,(zp false [9,29,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1487,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3189,(zp false [24,29,30] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 4 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z945,(zp true [11,31,62] [] 0 0 (by decide)),Z945,Z945⟩,⟨Z1772,(zp true [25,41,61] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 44 0 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1162,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z1162,Z1162⟩,⟨Z1956,(zp false [3,24] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.2.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z353,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨Z1343,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1343,Z1343⟩,⟨Z2076,(R (zp false [6,63] [40] 1 0 (by decide)) u64 64),Z2076,Z2076⟩,⟨Z2978,(zp false [17,24,29] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [19,22,62] [] 0 0 (by decide)) u84 84),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [18,63] [40] 1 0 (by decide)) u64 64),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3210,(R (zp false [24,57,63] [] 0 0 (by decide)) u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 23 4 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u24 Z995 24),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1833,(R (zp true [26,47,61] [] 0 0 (by decide)) u112 112),Z1833,Z1833⟩,⟨bk49.1.2.1.1.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z270 u22 22),(m.conC 9 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1987,(zp false [3,57] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨Z2780,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z2780,Z2780⟩⟩,⟨⟨Z380,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),Z380,Z380⟩,⟨(R Z1385 u28 28),(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,(zp false [9,53] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [17,51,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1584,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk109.1.2.2.1.2,(zp false [20,57] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3262,(zp false [29,53,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1091,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1091,Z1091⟩,⟨Z1870,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1870,Z1870⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [57,63] [40] 1 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 7 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1267,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1267,Z1267⟩,⟨Z2021,(zp false [5,39] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R Z2834 u120 120),(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [31,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u92 Z1445 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [17,39] [40] 1 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(zp false [18,39,51] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z787 16),(zp true [7,35,38] [] 0 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1615,(R (zp true [21,35,37] [] 0 0 (by decide)) u22 22),Z1615,Z1615⟩,⟨bk45.2.1.2.2.2.1,(zp false [24,54] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3326,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 9 4 (by decide)),(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.2.2.1⟩,⟨Z907,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),Z907,Z907⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z182,(zb 38 0 (by decide)),Z182,Z182⟩,⟨(R u24 Z1149 24),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨bk45.1.1.2.2.2.1,(zp false [3,5] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R (zp false [3,24,63] [] 0 0 (by decide)) u64 64),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z341,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z341,Z341⟩,⟨Z1324,(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),Z1324,Z1324⟩,⟨(R u56 Z2057 56),(zp false [6,30] [40] 1 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨bk113.2.2.2.2.2.1,(zp false [9,51,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,(zp true [14,41,61] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk43.2.1.2.1.2.2,(zp false [18,33] [40] 1 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3197,(zp false [24,29,57] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 2 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z960,(R (R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z960,Z960⟩,⟨Z1779,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1779,Z1779⟩,⟨bk113.1.1.2.2.2.1,(zp false [33,54] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 47 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1185,(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1967,(zp false [3,30] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [3,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R u24 Z359 24),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u92 Z1347 92),(R (zp true [14,19,41] [] 0 0 (by decide)) u84 84),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [9,20] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨(R Z2993 u124 124),(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1572,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1572,Z1572⟩,⟨bk45.2.1.1.1.1,(zp false [20,29] [46] 0 1 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R Z3235 u64 64),(zp false [29,30,57] [] 0 0 (by decide)),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 24 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u24 Z1002 24),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1850,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z276,(m.conC 2 (by decide)),Z276,Z276⟩,⟨(R u24 Z1207 24),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1991,(zp false [5,6] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R Z2784 u120 120),(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (zp true [19,37] [32] 0 1 (by decide)) u84 84),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1390 92),(zp true [14,25,38] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2196,(R (zp false [9,63] [40] 1 0 (by decide)) u64 64),Z2196,Z2196⟩,⟨(R Z3073 u64 64),(zp false [18,24,30] [] 0 0 (by decide)),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z761,(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),Z761,Z761⟩,⟨Z1588,(R (R (zp true [19,37,47] [] 0 0 (by decide)) u84 84) u112 112),Z1588,Z1588⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,29] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R (R Z3312 u120 120) u124 124),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 29 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1127,(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),Z1127,Z1127⟩,⟨Z1876,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1876,Z1876⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z320,(m.conC 6 (by decide)),Z320,Z320⟩,⟨Z1279,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1279,Z1279⟩,⟨Z2032,(zp false [5,54] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨(R Z2838 u120 120),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z475,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z475,Z475⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u43 Z2225 43),(zp false [17,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3158,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u16 Z797 16),(zp true [7,37,61] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R Z1619 u93 93),(R (zp true [21,37,62] [] 0 0 (by decide)) u22 22),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [24,63] [46] 0 1 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3352,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z928,(R (zp true [11,22,28] [] 0 0 (by decide)) u93 93),Z928,Z928⟩,⟨Z1742,(zp true [25,31,35] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨(R u49 Z2505 49),(zp false [30,39] [46] 0 1 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),(zb 41 0 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u24 Z1153 24),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨bk109.1.1.2.1.2,(zp false [3,9] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z345,(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),Z345,Z345⟩,⟨(R Z1328 u28 28),(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u56 Z2061 56),(zp false [6,39] [46] 0 1 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨Z2946,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2946,Z2946⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1526,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1526,Z1526⟩,⟨bk43.2.1.2.2.2.1,(zp false [18,51] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3202,(zp false [24,30,54] [] 0 0 (by decide)),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨(R Z983 u84 84),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1784,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1784,Z1784⟩,⟨Z2522,(zp false [39,51] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 10 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1189,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1189,Z1189⟩,⟨Z1976,(zp false [3,39] [46] 0 0 (by decide)),Z1976,Z1976⟩,⟨(R u56 Z2748 56),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1353,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1353,Z1353⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [9,30] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2997,(zp false [17,29,53] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R u92 Z605 92),(zp true [7,14,31] [] 0 0 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1576,(R (R (zp true [19,26,59] [] 0 0 (by decide)) u84 84) u124 124),Z1576,Z1576⟩,⟨bk45.1.2.1.2.2.1,(zp false [20,33] [46] 0 1 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3241,(zp false [29,39,51] [] 0 0 (by decide)),Z3241,Z3241⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 25 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1063 u22 22),(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1858,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u93 93) u112 112) u124 124),Z1858,Z1858⟩,⟨bk113.2.1.1.1.1,(zp false [53,54] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z286,(m.conC 8 (by decide)),Z286,Z286⟩,⟨(R u24 Z1218 24),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z1995,(zp false [5,20] [40] 1 0 (by decide)),Z1995,Z1995⟩,⟨(R u56 Z2795 56),(zp false [6,20,29] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [21,28] [16] 1 0 (by decide)) u22 22) u93 93),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1394 92),(zp true [14,25,61] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2202,(zp false [17,20] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R (R Z3077 u28 28) u64 64),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,28,62] [] 0 0 (by decide)) u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1592,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u84 84) u112 112) u124 124),Z1592,Z1592⟩,⟨bk109.1.2.1.1.2,(zp false [24,30] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R (R (R Z3316 u112 112) u120 120) u124 124),(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),(R (R (R Z3316 u112 112) u120 120) u124 124),(R (R (R Z3316 u112 112) u120 120) u124 124)⟩⟩⟩,⟨⟨⟨Z160,(m.conC 5 (by decide)),Z160,Z160⟩,⟨Z1131,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1131,Z1131⟩,⟨Z1880,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1880,Z1880⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z324,(zb 62 4 (by decide)),Z324,Z324⟩,⟨(R Z1301 u93 93),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2041,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z2041,Z2041⟩,⟨(R u56 (R u24 Z2847 24) 56),(zp false [9,18,51] [] 0 0 (by decide)),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z485 u14 14),(zp true [37,41] [32] 0 1 (by decide)),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1467,(zp true [14,31,38] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.1.1,(zp false [17,57] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3178,(zp false [20,29,53] [] 0 0 (by decide)),Z3178,Z3178⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1623,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1623,Z1623⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [29,33] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3373,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 6 0 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u24 (R u16 Z1633 16) 24),(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [29,53] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z166,(zb 33 4 (by decide)),Z166,Z166⟩,⟨(R Z1142 u88 88),(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1885,(R (zp true [38,47,62] [] 0 0 (by decide)) u112 112),Z1885,Z1885⟩,⟨(R u56 Z2647 56),(zp false [3,18,29] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z331,(R (zp true [7,21] [16] 1 0 (by decide)) u22 22),Z331,Z331⟩,⟨Z1307,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1307,Z1307⟩,⟨Z2048,(zp false [6,18] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R u56 (R u24 Z2859 24) 56),(R (zp false [9,24,63] [] 0 0 (by decide)) u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z500,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z500,Z500⟩,⟨Z1477,(R (zp true [14,37,47] [] 0 0 (by decide)) u112 112),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.2,(zp false [18,20] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3184 u64 64),(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z934,(zp true [11,31,41] [] 0 0 (by decide)),Z934,Z934⟩,⟨Z1769,(R (zp true [25,37,47] [] 0 0 (by decide)) u112 112),Z1769,Z1769⟩,⟨bk113.1.1.1.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 42 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1158 24),(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1949,(zp false [3,20] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,33,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z350,(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93),Z350,Z350⟩,⟨(R u92 Z1337 92),(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2067,(zp false [6,54] [40] 1 0 (by decide)),Z2067,Z2067⟩,⟨Z2965,(zp false [17,18,57] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1558,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1558,Z1558⟩,⟨bk43.2.2.1.1.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3207,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u24 Z990 24),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [26,41,47] [] 0 0 (by decide)) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.1,(zp false [39,57] [40] 1 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z247,(m.conC 3 (by decide)),Z247,Z247⟩,⟨Z1194,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1194,Z1194⟩,⟨Z1984,(zp false [3,53] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨Z2777,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R (zp true [13,61] [32] 0 0 (by decide)) u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R Z1381 u28 28),(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2155,(zp false [9,51] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,39,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1581,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1581,Z1581⟩,⟨bk109.1.2.2.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3258,(zp false [29,51,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 26 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1072,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u112 112),Z1072,Z1072⟩,⟨Z1866,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z1866,Z1866⟩,⟨bk49.2.1.1.1.2.1,(zp false [54,57] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z296,(m.conC 1 (by decide)),Z296,Z296⟩,⟨Z1254,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1254,Z1254⟩,⟨Z2017,(zp false [5,33] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2831,(zp false [6,29,53] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [22,41] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1412,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1412,Z1412⟩,⟨bk43.1.2.2.2.2.1,(zp false [17,30] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,29,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z784 16),(zp true [7,31,61] [] 0 0 (by decide)),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1606,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u22 22) u124 124),Z1606,Z1606⟩,⟨bk45.2.2.1.1.1,(zp false [24,53] [40] 1 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3322,(zp false [30,53,57] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 9 0 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z904 u22 22),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u92 Z1664 92),(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk49.1.1.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z176,(zb 35 3 (by decide)),Z176,Z176⟩,⟨Z1146,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z1146,Z1146⟩,⟨Z1889,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u112 112) u124 124),Z1889,Z1889⟩,⟨(R (R Z2677 u84 84) u120 120),(R (zp false [3,18,63] [] 0 0 (by decide)) u64 64),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z335,(zp true [11,37] [16] 1 0 (by decide)),Z335,Z335⟩,⟨Z1315,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1315,Z1315⟩,⟨(R u56 Z2052 56),(zp false [6,24] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1488,(zp true [14,38,61] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3191,(zp false [24,29,51] [] 0 0 (by decide)),Z3191,Z3191⟩⟩⟩,⟨⟨⟨Z35,(zb 17 5 (by decide)),Z35,Z35⟩,⟨Z957,(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),Z957,Z957⟩,⟨Z1774,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1774,Z1774⟩,⟨bk113.1.1.2.1.1,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 44 1 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1163,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1163,Z1163⟩,⟨Z1959,(zp false [3,29] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z354,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z354,Z354⟩,⟨(R u92 Z1344 92),(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2079,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z2079,Z2079⟩,⟨Z2989,(zp false [17,24,30] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R (zp true [19,25,28] [] 0 0 (by decide)) u84 84) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R (R Z2294 u112 112) u124 124),(R (zp false [18,63] [46] 0 1 (by decide)) u64 64),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3211,(zp false [29,30,51] [] 0 0 (by decide)),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u24 Z996 24),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1837,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1837,Z1837⟩,⟨bk113.1.2.2.1.1,(zp false [51,54] [40] 1 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(zb 55 4 (by decide)),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R Z1198 u88 88),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1988,(zp false [3,57] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R Z2781 u120 120),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z383,(R (zp true [14,21] [16] 1 0 (by decide)) u22 22),Z383,Z383⟩,⟨(R u92 Z1387 92),(zp true [14,22,61] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,(zp false [9,54] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z724,(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),Z724,Z724⟩,⟨Z1585,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1585,Z1585⟩,⟨bk109.2.1.1.2.1,(zp false [20,57] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3263,(zp false [29,53,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 28 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R Z1093 u93 93),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1873,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1873,Z1873⟩,⟨bk113.2.1.2.2.1,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 61 2 (by decide)),Z300,Z300⟩,⟨Z1275,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1275,Z1275⟩,⟨Z2026,(zp false [5,51] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R Z2835 u120 120),(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z455,(zp true [35,37] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u92 Z1451 92),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [18,39,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1616,(R (zp true [21,35,41] [] 0 0 (by decide)) u22 22),Z1616,Z1616⟩,⟨bk45.2.1.2.1.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3328,(R (zp false [30,57,63] [] 0 0 (by decide)) u64 64),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 4 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨(R Z908 u22 22),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.1.2.1.1,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩⟩,⟨⟨Z185,(zb 38 2 (by decide)),Z185,Z185⟩,⟨(R u24 Z1150 24),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,6] [40] 1 0 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2681,(zp false [3,29,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z342,(R (R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78) u84 84),Z342,Z342⟩,⟨Z1325,(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),Z1325,Z1325⟩,⟨Z2058,(zp false [6,30] [46] 0 1 (by decide)),Z2058,Z2058⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [9,51,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1519,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1519,Z1519⟩,⟨bk43.2.1.2.1.2.1,(zp false [18,33] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3199,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z979,(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z979,Z979⟩,⟨Z1780,(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1780,Z1780⟩,⟨bk113.1.2.1.1.2.2,(zp false [33,57] [40] 1 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 47 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1186,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1186,Z1186⟩,⟨Z1970,(zp false [3,33] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2731,(zp false [3,53,57] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u92 Z1348 92),(R (R (zp true [14,19,47] [] 0 0 (by decide)) u84 84) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [9,20] [46] 0 1 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨(R Z2994 u124 124),(zp false [17,29,30] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [7,14,21] [] 0 0 (by decide)) u22 22),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1573,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u112 112),Z1573,Z1573⟩,⟨bk45.1.2.2.1.2.2,(zp false [20,30] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R Z3236 u64 64),(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 24 4 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1005,(R (R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78) u84 84),Z1005,Z1005⟩,⟨Z1852,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u93 93) u112 112),Z1852,Z1852⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [51,63] [40] 1 0 (by decide)) u64 64),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z277,(zb 59 0 (by decide)),Z277,Z277⟩,⟨(R u56 (R u24 Z1208 24) 56),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z1992,(zp false [5,9] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨Z2785,(R (zp false [6,9,63] [] 0 0 (by decide)) u64 64),Z2785,Z2785⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [21,22] [32] 0 1 (by decide)) u22 22),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1391 92),(zp true [14,25,41] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2197,(R (zp false [9,63] [46] 0 1 (by decide)) u64 64),Z2197,Z2197⟩,⟨(R (R Z3074 u28 28) u64 64),(zp false [18,24,51] [] 0 0 (by decide)),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨Z764,(zp true [7,22,38] [] 0 0 (by decide)),Z764,Z764⟩,⟨Z1589,(R (R (zp true [19,38,47] [] 0 0 (by decide)) u84 84) u112 112),Z1589,Z1589⟩,⟨bk109.1.2.2.1.1,(zp false [24,29] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R (R Z3313 u112 112) u124 124),(zp false [30,33,53] [] 0 0 (by decide)),(R (R Z3313 u112 112) u124 124),(R (R Z3313 u112 112) u124 124)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1128,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨Z1877,(zp true [35,37,38] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z321,(zb 62 1 (by decide)),Z321,Z321⟩,⟨Z1280,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1280,Z1280⟩,⟨Z2034,(zp false [5,54] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨Z2839,(zp false [9,17,51] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨(R Z480 u14 14),(zp true [35,62] [32] 0 1 (by decide)),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (zp true [14,28,59] [] 0 0 (by decide)) u93 93) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3163,(zp false [20,24,53] [] 0 0 (by decide)),Z3163,Z3163⟩⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨(R Z1620 u93 93),(R (zp true [22,25,47] [] 0 0 (by decide)) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R (R Z2381 u78 78) u112 112),(zp false [29,30] [40] 1 0 (by decide)),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3353,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨(R Z930 u84 84),(zp true [11,22,31] [] 0 0 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1754,(zp true [25,31,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.1.2.1,(zp false [30,51] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z192 u84 84),(zb 41 1 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u24 Z1154 24),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,17] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.2.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z346,(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨(R Z1330 u28 28),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u56 Z2063 56),(zp false [6,51] [40] 1 0 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨Z2958,(zp false [17,18,24] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1532,(zp true [14,61,62] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨bk43.2.1.2.2.2.2,(zp false [18,51] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3203,(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 20 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z984 u84 84),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 48 2 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1190,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z1979,(zp false [3,39] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨(R Z2759 u22 22),(zp false [5,6,39] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z366,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z366,Z366⟩,⟨Z1358,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1358,Z1358⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [9,30] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2998 u124 124),(zp false [17,29,57] [] 0 0 (by decide)),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u92 Z607 92),(zp true [7,14,62] [] 0 0 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1577,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1577,Z1577⟩,⟨bk45.1.2.1.2.1,(zp false [20,39] [40] 1 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3244,(zp false [29,39,53] [] 0 0 (by decide)),Z3244,Z3244⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 25 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1064 u22 22),(R (R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1861,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1861,Z1861⟩,⟨bk113.1.2.2.2.2.2,(zp false [53,57] [40] 1 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z289,(zb 59 3 (by decide)),Z289,Z289⟩,⟨(R u56 (R u24 Z1219 24) 56),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z1996,(zp false [5,24] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2796 56),(R (zp false [6,20,63] [] 0 0 (by decide)) u64 64),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [21,59] [16] 1 0 (by decide)) u22 22) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1395 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2203,(zp false [17,24] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨(R (R Z3078 u28 28) u64 64),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,31,35] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1593,(R (R (zp true [19,47,61] [] 0 0 (by decide)) u84 84) u112 112),Z1593,Z1593⟩,⟨bk109.2.1.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3317,(zp false [30,51,53] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,(m.conC 11 (by decide)),Z161,Z161⟩,⟨Z1138,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1138,Z1138⟩,⟨Z1881,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1881,Z1881⟩,⟨Z2626,(zp false [3,17,29] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z325,(zb 62 5 (by decide)),Z325,Z325⟩,⟨(R Z1302 u93 93),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2043,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z2043,Z2043⟩,⟨(R u56 (R u24 Z2850 24) 56),(zp false [9,18,57] [] 0 0 (by decide)),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨Z488,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z488,Z488⟩,⟨Z1468,(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.2.2.1.1,(zp false [17,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R Z3179 u64 64),(zp false [20,29,54] [] 0 0 (by decide)),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R Z1624 u93 93),(zp true [22,26,62] [] 0 0 (by decide)),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [29,39] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3375,(zp false [39,53,54] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 6 1 (by decide)),(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk1.1.1.2.1.2.1⟩,⟨Z883,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z883,Z883⟩,⟨(R u24 (R u16 Z1639 16) 24),(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R Z2456 u64 64),(zp false [29,53] [46] 0 1 (by decide)),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z167,(zb 33 5 (by decide)),Z167,Z167⟩,⟨(R Z1143 u88 88),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1886,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u112 112) u124 124),Z1886,Z1886⟩,⟨Z2648,(zp false [3,18,39] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z332,(zp true [7,37] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1312,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2049,(zp false [6,20] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R (R u56 Z2861 56) u64 64),(zp false [9,29,51] [] 0 0 (by decide)),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨Z501,(zp true [41,62] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1480,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1480,Z1480⟩,⟨bk107.2.1.1.2.1.1,(zp false [18,24] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3185,(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 17 2 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z936,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨Z1770,(R (zp true [25,38,47] [] 0 0 (by decide)) u112 112),Z1770,Z1770⟩,⟨bk113.1.1.2.1.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 42 3 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1160,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z1950,(zp false [3,20] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z351,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),Z351,Z351⟩,⟨Z1340,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1340,Z1340⟩,⟨(R u56 Z2068 56),(zp false [6,54] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨Z2968,(R (zp false [17,18,63] [] 0 0 (by decide)) u64 64),Z2968,Z2968⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1560,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u112 112),Z1560,Z1560⟩,⟨bk107.2.1.2.1.2.1,(zp false [18,57] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3208,(R (zp false [24,53,63] [] 0 0 (by decide)) u64 64),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z992,(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨bk107.1.1.2.2.2.1,(zp true [26,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [39,63] [46] 0 1 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(zb 55 2 (by decide)),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1985,(zp false [3,54] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2778,(R (zp false [5,30,63] [] 0 0 (by decide)) u64 64),Z2778,Z2778⟩⟩,⟨⟨(R u24 Z372 24),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1382 u28 28),(zp true [14,22,31] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2174,(zp false [9,51] [46] 0 1 (by decide)),Z2174,Z2174⟩,⟨bk107.2.2.2.1.1,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u84 84) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1582,(R (zp true [19,31,41] [] 0 0 (by decide)) u84 84),Z1582,Z1582⟩,⟨bk109.1.2.2.2.1,(zp false [20,54] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3260,(zp false [29,51,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 26 4 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1089 u93 93),(R (R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u84 84) u124 124),(R Z1089 u93 93),(R Z1089 u93 93)⟩,⟨Z1867,(zp true [31,35,61] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [54,63] [40] 1 0 (by decide)) u64 64),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 61 0 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1255,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),Z1255,Z1255⟩,⟨Z2018,(zp false [5,33] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2832,(zp false [6,29,54] [] 0 0 (by decide)),Z2832,Z2832⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [26,37] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u92 Z1440 92),(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [17,30] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z785 16),(zp true [7,31,62] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1607,(R (R (zp true [21,26,28] [] 0 0 (by decide)) u22 22) u93 93),Z1607,Z1607⟩,⟨bk45.2.2.1.1.2.2,(zp false [24,53] [46] 0 1 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨Z3324,(R (zp false [30,53,63] [] 0 0 (by decide)) u64 64),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 9 2 (by decide)),(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk65.1.1.1.1.2.1⟩,⟨(R Z905 u22 22),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1675 u80 80) u88 88),(R (zp true [22,47,62] [] 0 0 (by decide)) u112 112),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.1.1.1.2.1,(zp false [29,57] [46] 0 1 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z178,(zb 37 0 (by decide)),Z178,Z178⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1890,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u112 112) u124 124),Z1890,Z1890⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z336,(R (zp true [11,47] [16] 1 0 (by decide)) u112 112),Z336,Z336⟩,⟨Z1316,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1316,Z1316⟩,⟨Z2054,(zp false [6,29] [40] 1 0 (by decide)),Z2054,Z2054⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1489,(R (zp true [14,41,47] [] 0 0 (by decide)) u112 112),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(zp false [18,30] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3193,(zp false [24,29,53] [] 0 0 (by decide)),Z3193,Z3193⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z958,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z958,Z958⟩,⟨Z1775,(R (zp true [25,47,61] [] 0 0 (by decide)) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.1.1.1,(zp false [33,53] [40] 1 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.1,(m.conC 4 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1164,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1164,Z1164⟩,⟨Z1962,(zp false [3,29] [46] 0 1 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u24 Z356 24),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u92 Z1345 92),(R (zp true [14,19,37] [] 0 0 (by decide)) u84 84),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2082,(zp false [9,17] [40] 1 0 (by decide)),Z2082,Z2082⟩,⟨Z2990,(zp false [17,24,51] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R (R Z1569 u78 78) u93 93),(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk45.1.2.2.2.2.1,(zp false [20,24] [40] 1 0 (by decide)),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3232 u64 64),(zp false [29,30,53] [] 0 0 (by decide)),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z999,(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨Z1841,(zp true [26,61,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.1,(zp false [51,54] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(zb 57 3 (by decide)),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R Z1199 u88 88),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1989,(R (zp false [3,63] [40] 1 0 (by decide)) u64 64),Z1989,Z1989⟩,⟨(R Z2782 u120 120),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z386,(R (zp true [19,22] [32] 0 0 (by decide)) u84 84),Z386,Z386⟩,⟨(R u92 Z1388 92),(zp true [14,22,62] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,(zp false [9,57] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1586,(R (R (zp true [19,35,47] [] 0 0 (by decide)) u84 84) u112 112),Z1586,Z1586⟩,⟨bk109.2.1.1.2.2.2,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3294,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 4 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1094 u93 93),(R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1874,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z1874,Z1874⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z308,(zb 61 4 (by decide)),Z308,Z308⟩,⟨Z1276,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1276,Z1276⟩,⟨Z2028,(zp false [5,51] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨(R Z2836 u120 120),(zp false [9,17,18] [] 0 0 (by decide)),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨Z459,(zp true [35,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (zp true [14,28,37] [] 0 0 (by decide)) u93 93),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨bk43.1.2.1.2.2.2,(zp false [17,51] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,51,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z795 16),(zp true [7,37,38] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1617,(R (R (zp true [21,35,59] [] 0 0 (by decide)) u22 22) u124 124),Z1617,Z1617⟩,⟨bk109.2.1.2.2.1,(zp false [24,57] [46] 0 1 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3337,(zp false [33,39,51] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z926,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z926,Z926⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [25,26,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨(R Z188 u84 84),(zb 38 3 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1151 24),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨bk109.1.1.2.1.1,(zp false [3,6] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z343,(R (R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78) u84 84),Z343,Z343⟩,⟨Z1326,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z1326,Z1326⟩,⟨(R u56 Z2059 56),(zp false [6,33] [40] 1 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,53,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z512,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z512,Z512⟩,⟨Z1520,(R (zp true [14,47,61] [] 0 0 (by decide)) u112 112),Z1520,Z1520⟩,⟨bk43.2.1.2.2.1.1,(zp false [18,39] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3200,(zp false [24,30,51] [] 0 0 (by decide)),Z3200,Z3200⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z980,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),Z980,Z980⟩,⟨Z1781,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u93 93) u124 124),Z1781,Z1781⟩,⟨bk113.1.2.1.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 47 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1187,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z1973,(zp false [3,39] [40] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2734,(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1349 92),(R (R (zp true [14,19,59] [] 0 0 (by decide)) u84 84) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [9,24] [40] 1 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨(R Z2995 u124 124),(zp false [17,29,39] [] 0 0 (by decide)),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u92 Z594 92),(zp true [7,14,25] [] 0 0 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1574,(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),Z1574,Z1574⟩,⟨bk45.1.2.2.1.1,(zp false [20,30] [46] 0 1 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3238,(zp false [29,33,53] [] 0 0 (by decide)),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z87,(zb 25 0 (by decide)),Z87,Z87⟩,⟨(R u24 Z1008 24),(R (R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1853,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1853,Z1853⟩,⟨bk113.1.2.2.2.1,(R (zp false [51,63] [46] 0 1 (by decide)) u64 64),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z283,(zb 59 1 (by decide)),Z283,Z283⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z1993,(zp false [5,18] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2786 u120 120),(R (zp false [6,17,63] [] 0 0 (by decide)) u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [21,25] [16] 1 0 (by decide)) u22 22),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1392 92),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2199,(zp false [17,18] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨(R (R Z3075 u28 28) u64 64),(zp false [18,24,53] [] 0 0 (by decide)),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,25,31] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1590,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1590,Z1590⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,30] [40] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R (R Z3314 u112 112) u120 120),(R (zp false [30,33,63] [] 0 0 (by decide)) u64 64),(R (R Z3314 u112 112) u120 120),(R (R Z3314 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨Z139,(zb 29 4 (by decide)),Z139,Z139⟩,⟨Z1129,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1129,Z1129⟩,⟨Z1878,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1878,Z1878⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z322,(zb 62 2 (by decide)),Z322,Z322⟩,⟨Z1283,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨Z2035,(zp false [5,57] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R u56 Z2841 56),(zp false [9,17,57] [] 0 0 (by decide)),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z483,(zp true [37,38] [32] 0 1 (by decide)),Z483,Z483⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (zp true [14,28,61] [] 0 0 (by decide)) u93 93),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨bk107.1.2.2.2.2.2,(zp false [17,54] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3176,(zp false [20,29,30] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1621 u93 93),(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2382,(zp false [29,30] [46] 0 1 (by decide)),Z2382,Z2382⟩,⟨Z3357,(zp false [39,51,53] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 14 5 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨(R Z931 u84 84),(zp true [11,22,61] [] 0 0 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1755,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1755,Z1755⟩,⟨bk113.1.1.1.2.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 41 2 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u24 Z1155 24),(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨bk109.1.2.1.1.1,(zp false [3,17] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨bk49.2.1.2.2.2.1,(zp false [3,30,39] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨Z347,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z347,Z347⟩,⟨(R u92 Z1334 92),(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2064,(zp false [6,51] [46] 0 1 (by decide)),Z2064,Z2064⟩,⟨Z2959,(zp false [17,18,29] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R (R Z1540 u14 14) u22 22),(R (R (R (zp true [19,21,59] [] 0 0 (by decide)) u22 22) u84 84) u124 124),(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨bk43.2.1.2.2.1.2,(zp false [18,53] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3204,(zp false [24,33,53] [] 0 0 (by decide)),Z3204,Z3204⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 20 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z985 u84 84),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨bk107.1.1.2.1.2.2,(zp true [26,31,62] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.1,(zp false [39,53] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 48 4 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1191,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z1980,(zp false [3,51] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2768,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1360,(R (zp true [14,21,37] [] 0 0 (by decide)) u22 22),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [9,33] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2999,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u92 Z611 92),(R (R (zp true [7,19,21] [] 0 0 (by decide)) u22 22) u84 84),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1578,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93),Z1578,Z1578⟩,⟨bk45.2.1.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3246,(zp false [29,39,54] [] 0 0 (by decide)),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 25 5 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1065 u22 22),(R (R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78) u84 84),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,(R (zp true [28,61,62] [] 0 0 (by decide)) u93 93),Z1862,Z1862⟩,⟨bk113.1.2.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z292,(zb 59 4 (by decide)),Z292,Z292⟩,⟨(R u56 (R u24 Z1220 24) 56),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2003,(zp false [5,29] [40] 1 0 (by decide)),Z2003,Z2003⟩,⟨(R u56 Z2797 56),(R (zp false [6,24,63] [] 0 0 (by decide)) u64 64),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z406,(R (R (zp true [21,59] [32] 0 1 (by decide)) u22 22) u124 124),Z406,Z406⟩,⟨Z1397,(zp true [14,26,31] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨Z2204,(zp false [17,24] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨Z3105,(zp false [18,29,39] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z776,(zp true [7,31,37] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1603,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1603,Z1603⟩,⟨(R u109 Z2328 109),(zp false [24,33] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3318,(zp false [30,51,54] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,(zb 33 0 (by decide)),Z162,Z162⟩,⟨Z1139,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z1139,Z1139⟩,⟨Z1882,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),Z1882,Z1882⟩,⟨Z2628,(zp false [3,17,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z328,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),Z328,Z328⟩,⟨Z1304,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2044,(zp false [6,9] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨(R u56 Z2852 56),(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z489,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),Z489,Z489⟩,⟨Z1471,(zp true [14,31,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [17,63] [40] 1 0 (by decide)) u64 64),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3180 u64 64),(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1625,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [29,39] [46] 0 1 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3376,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),Z3376,Z3376⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
